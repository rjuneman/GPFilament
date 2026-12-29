/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalIntegrand

/-! # Smooth evaluation of derivatives of the finite-dimensional kernel data -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative with a fixed direction, used for the offset and spatial Taylor variables. -/
def directionalDeriv (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

theorem directionalDeriv_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (directionalDeriv v f) U :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU (by simp))

theorem iteratedDirectionalDeriv_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : E) (n : ℕ) : ContDiffOn ℝ ∞ ((directionalDeriv v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [iterate_succ_apply']
    exact directionalDeriv_contDiffOn hU ih v

theorem iteratedDirectionalDeriv_eq {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (x v : E) (n : ℕ) (t : ℝ) (ht : x + t • v ∈ U) :
    (directionalDeriv v)^[n] f (x + t • v) = iteratedDeriv n (fun r : ℝ => f (x + r • v)) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iteratedDeriv_succ]
    have hline (r : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v r := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id r).smul_const v).const_add x
    have hh : ∀ᶠ r in 𝓝 t, x + r • v ∈ U := (hline t).continuousAt.eventually (hU.mem_nhds ht)
    have he : (fun r : ℝ => (directionalDeriv v)^[n] f (x + r • v)) =ᶠ[𝓝 t]
        iteratedDeriv n (fun r : ℝ => f (x + r • v)) := hh.mono (fun r hr => ih r hr)
    rw [← he.deriv_eq]
    have hf' := ((iteratedDirectionalDeriv_contDiffOn hU hf v n _ ht).contDiffAt
      (hU.mem_nhds ht)).differentiableAt (by simp)
    exact (hf'.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv.symm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The first frame vector evolves by the normal curvature and the given connection. -/
def frameVelocity (a : ℝ) (T T' e : ℝ³) : ℝ³ := (-⟪T', e⟫_ℝ) • T + a • Field.cross T e

theorem frameVelocity_smooth : ContDiff ℝ ∞
    (fun p : (ℝ³ × ℝ³) × ℝ³ × ℝ => frameVelocity p.2.2 p.1.1 p.1.2 p.2.1) := by
  have h : ContDiff ℝ ∞ (fun p : (ℝ³ × ℝ³) × ℝ³ × ℝ => ⟪p.1.2, p.2.1⟫_ℝ) :=
    (contDiff_snd.comp contDiff_fst).inner ℝ (contDiff_fst.comp contDiff_snd)
  unfold frameVelocity
  fun_prop

/-- At order `n`, only the first `n` derivatives of the tangent are needed. -/
abbrev FrameDerivData (n : ℕ) := (Fin (n + 1) → ℝ³) × ℝ³ × ℝ

def frameRestrict (n : ℕ) (u : FrameDerivData (n + 1)) : FrameDerivData n :=
  (fun j => u.1 j.castSucc, u.2)

def frameDirection (n : ℕ) (u : FrameDerivData (n + 1)) : FrameDerivData n :=
  (fun j => u.1 j.succ, frameVelocity u.2.2 (u.1 0) (u.1 1) u.2.1, 0)

/-- Recursively differentiate the first frame vector using its first-order equation and
the supplied tangent derivatives. -/
def frameDifferential : (n : ℕ) → FrameDerivData n → ℝ³
  | 0 => fun u => u.2.1
  | n + 1 => fun u => fderiv ℝ (frameDifferential n) (frameRestrict n u) (frameDirection n u)

theorem frameDifferential_smooth (n : ℕ) : ContDiff ℝ ∞ (frameDifferential n) := by
  induction n with
  | zero => exact contDiff_fst.comp contDiff_snd
  | succ n ih =>
    have hr : ContDiff ℝ ∞ (frameRestrict n) := by
      unfold frameRestrict
      fun_prop
    have hd : ContDiff ℝ ∞ (frameDirection n) := by
      unfold frameDirection
      have he := frameVelocity_smooth.comp (show ContDiff ℝ ∞
        (fun u : FrameDerivData (n + 1) => ((u.1 0, u.1 1), u.2.1, u.2.2)) by fun_prop)
      exact (contDiff_pi.mpr fun _ => by fun_prop).prodMk (he.prodMk contDiff_const)
    rw [frameDifferential]
    exact ((ih.fderiv_right (n := ∞) (by simp)).comp hr).clm_apply hd

theorem hasDerivAt_frameVelocity {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) :
    HasDerivAt e₁ (frameVelocity a (framedTangent lam Γ s) (deriv (framedTangent lam Γ) s) (e₁ s)) s := by
  have ht := (hasDerivAt_framedTangent F.framed s).deriv
  have he (v : ℝ²) : columns (e₁ s) (e₂ s) v = v 0 • e₁ s + v 1 • e₂ s := columns_apply _ _ v
  have hcross : Field.cross (framedTangent lam Γ s) (e₁ s) = e₂ s := by
    simpa only [he, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero,
      rotR_apply, neg_zero, zero_add] using cross_tangent_columns F.framed s !₂[1, 0]
  have hdot : ⟪deriv (framedTangent lam Γ) s, e₁ s⟫_ℝ = lam * normalCurvature lam Γ e₁ e₂ s 0 := by
    rw [ht, real_inner_smul_left, he, (F.framed.normal_coeffs s _).2.1]
  rw [frameVelocity, hcross, hdot, ← F.connection s, ← (F.framed.frame_derivatives s).1]
  exact (F.framed.smooth_fst.differentiable (by simp) s).hasDerivAt

theorem frameDifferential_eq {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) (s : ℝ) :
    frameDifferential n (fun j => iteratedDeriv (j : ℕ) (framedTangent lam Γ) s, e₁ s, a) = iteratedDeriv n e₁ s := by
  induction n generalizing s with
  | zero => simp [frameDifferential]
  | succ n ih =>
    let T := framedTangent lam Γ
    let u (t : ℝ) : FrameDerivData n := (fun j => iteratedDeriv (j : ℕ) T t, e₁ t, a)
    let w : FrameDerivData (n + 1) := (fun j => iteratedDeriv (j : ℕ) T s, e₁ s, a)
    have hT : ContDiff ℝ ∞ T := (Field.smooth_deriv F.framed.smooth).const_smul lam⁻¹
    have hrows : HasDerivAt (fun t : ℝ => fun j : Fin (n + 1) => iteratedDeriv (j : ℕ) T t)
        (fun j => w.1 j.succ) s := by
      apply hasDerivAt_pi.mpr
      intro j
      change HasDerivAt (iteratedDeriv (j : ℕ) T) (iteratedDeriv ((j : ℕ) + 1) T s) s
      rw [iteratedDeriv_succ]
      exact ((contDiffOn_univ.mp (smoothOn_iteratedDeriv isOpen_univ hT.contDiffOn _)).differentiable (by simp) s).hasDerivAt
    have hframe := hasDerivAt_frameVelocity F s
    have hu : HasDerivAt u (frameDirection n w) s := by
      have hd := hrows.prodMk (hframe.prodMk (hasDerivAt_const s a))
      simpa only [u, frameDirection, w, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one] using hd
    have hd := ((frameDifferential_smooth n).differentiable (by simp) (u s)).hasFDerivAt.comp_hasDerivAt s hu
    have he : frameDifferential n ∘ u = iteratedDeriv n e₁ := funext ih
    rw [he] at hd
    rw [iteratedDeriv_succ, hd.deriv, frameDifferential]
    rfl

end GPFilament.NormalKernel
