/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalOuterGeometry
public import GPFilament.Linear.TerminalOuterPhase
public import GPFilament.Linear.TerminalOuterModels
import GPFilament.Approximation.TubeCutoffGeometry
import GPFilament.Approximation.ModulationTime

/-! # Transfer of the exterior models to the field on a relative neighbourhood -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.TerminalOuter

open FarPhase PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem time_local_spatial {T : ℝ} {a b : ℝ³ → ℝ → ℝ} {W : Set ℝ³} {J : Set ℝ}
    (hW : IsOpen W) (hJ : IsOpen J) {x : ℝ³} {t : ℝ} (hx : x ∈ W) (ht : t ∈ J ∩ Icc 0 T)
    (he : ∀ y ∈ W, ∀ τ ∈ J ∩ Icc 0 T, a y τ = b y τ) (i q : ℕ) :
    iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin q (a y) (Icc 0 T) t) x =
      iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin q (b y) (Icc 0 T) t) x := by
  have H : (fun y ↦ iteratedDerivWithin q (a y) (Icc 0 T) t) =ᶠ[𝓝 x]
      (fun y ↦ iteratedDerivWithin q (b y) (Icc 0 T) t) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    have H' : a y =ᶠ[𝓝[Icc 0 T] t] b y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds ht.1),
        self_mem_nhdsWithin] with τ hτ hτ' using he y hy τ ⟨hτ,hτ'⟩
    exact H'.iteratedDerivWithin_eq (he y hy t ht)
  exact (H.iteratedFDeriv (𝕜 := ℝ) (n := i)).eq_of_nhds

set_option maxHeartbeats 1500000 in
theorem exterior_transfer {B : FilamentData} {r C : ℝ} (hL : 0 < B.L) (hT : 0 < B.T)
    (hε : 0 < B.ε) (hε₁ : B.ε ≤ 1) (hr : 0 < r) (hd : B.d = r/8)
    {Γ : ℝ → ℝ → ℝ³} {a b : ℝ³ → ℝ → ℝ} {V : ℝ³ → ℝ → ℂ}
    (hV : B.V = fun x t ↦ V (B.ε • x) t)
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 B.T))
    (hΓp : ∀ τ ∈ Icc 0 B.T, Periodic (Γ · τ) B.L)
    (hγ : ContDiffOn ℝ ∞ (uncurry B.γ) (univ ×ˢ Icc 0 B.T))
    (hγp : ∀ τ ∈ Icc 0 B.T, Periodic (B.γ · τ) B.L)
    (hNear : ∀ s τ, τ ∈ Icc 0 B.T → ‖B.γ s τ-Γ s τ‖ ≤ r/32)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (Slab B.T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (Slab B.T))
    (hExt : ∀ x τ, τ ∈ Icc 0 B.T → (∀ s, 2/3*r ≤ ‖x-Γ s τ‖) →
      V x τ = loopPhase B.L (B.γ · τ) x * Complex.exp (exponent a b x τ))
    {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hMod : ∀ i ≤ 2, ∀ q ≤ 2, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin q (fun τ ↦ -b (B.ε • y) τ) (Icc 0 B.T) t) x‖ ≤
        B.ε^((i:ℝ)+amplitudePower q))
    (hSlope : ∀ u : ℝ³, ∀ i ≤ 1, ∀ q ≤ 1, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin q
        (fun τ ↦ B.ε*phaseModel (r/2) B.L B.γ a u (B.ε • y) τ) (Icc 0 B.T) t) x‖ ≤
          C*B.ε^(i+1)*‖u‖)
    (hRate : ∀ x, |rateRegular (r/2) B.L (B.γ · t)
      (fun s ↦ derivWithin (B.γ s) (Icc 0 B.T) t) x + derivWithin (a x) (Icc 0 B.T) t| ≤ C) :
    IsOuterBackground C B t := by
  have exterior (x : ℝ³) (hx : 23/4*B.d/B.ε ≤ B.dist t x) :=
    physical_distance B hε hx
  have rectangular (x : ℝ³) (hx : 23/4*B.d/B.ε ≤ B.dist t x) :
      ∃ W J, IsOpen W ∧ x ∈ W ∧ IsOpen J ∧ t ∈ J ∧
        ∀ y ∈ W, ∀ τ ∈ J ∩ Icc 0 B.T,
        (∀ s, 2/3*r ≤ ‖B.ε • y-Γ s τ‖) ∧ (∀ s, r/2 ≤ ‖B.ε • y-B.γ s τ‖) := by
    have hSep (s : ℝ) : 2/3*r < ‖B.ε • x-Γ s t‖ := by
      have H := norm_add_le (B.ε • x-Γ s t) (Γ s t-B.γ s t)
      rw [sub_add_sub_cancel,norm_sub_rev (Γ s t)] at H
      have HD := exterior x hx s
      rw [hd] at HD
      linarith only [HD,H,hNear s t ht,hr]
    obtain ⟨O,hO,hp,hO'⟩ := TubeCutoff.separated_neighborhood hL hΓ hΓp
      (p := (B.ε • x,t)) ht hSep
    let P (z : ℝ³ × ℝ) : ℝ³ × ℝ := (B.ε • z.1,z.2)
    have hP : Continuous P := by
      unfold P
      fun_prop
    obtain ⟨W,J,hW,hx',hJ,ht',hSub⟩ := mem_nhds_prod_iff'.mp
      ((hO.preimage hP).mem_nhds (show (x,t) ∈ P ⁻¹' O from hp))
    refine ⟨W,J,hW,hx',hJ,ht',fun y hy τ hτ ↦ ?_⟩
    have H (s : ℝ) : 2/3*r < ‖B.ε • y-Γ s τ‖ :=
      hO' (P (y,τ)) ⟨⟨mem_univ _,hτ.2⟩,hSub ⟨hy,hτ.1⟩⟩ s
    refine ⟨fun s ↦ (H s).le,fun s ↦ ?_⟩
    have Hd := norm_add_le (B.ε • y-B.γ s τ) (B.γ s τ-Γ s τ)
    rw [sub_add_sub_cancel] at Hd
    linarith only [H s,Hd,hNear s τ hτ.2,hr]
  have hAway {x : ℝ³} {τ : ℝ} (h : ∀ s, r/2 ≤ ‖B.ε • x-B.γ s τ‖) :
      ∀ s, B.ε • x ≠ B.γ s τ := by
    intro s he
    have H := h s
    rw [he,sub_self,norm_zero] at H
    linarith only [H,hr]
  have hField {x τ} (hτ : τ ∈ Icc 0 B.T) (hx : ∀ s, 2/3*r ≤ ‖B.ε • x-Γ s τ‖) :
      B.V x τ = loopPhase B.L (B.γ · τ) (B.ε • x) * Complex.exp (exponent a b (B.ε • x) τ) := by
    rw [hV]
    exact hExt _ _ hτ hx
  constructor
  · intro x hx
    obtain ⟨W,J,hW,hx',hJ,ht',hReg⟩ := rectangular x hx
    have hFormula (y : ℝ³) (hy : y ∈ W) (τ : ℝ) (hτ : τ ∈ J ∩ Icc 0 B.T) :
        ‖B.V y τ‖ = Real.exp (-b (B.ε • y) τ) := by
      obtain ⟨hs,hc⟩ := hReg y hy τ hτ
      rw [hField hτ.2 hs]
      exact outer_norm hL (SolidAngle.smooth_slice hγ hτ.2) (hγp τ hτ.2)
        (fun ⟨s,hs⟩ ↦ hAway hc s hs.symm) _ _
    refine ⟨?_,fun i hi q hq ↦ ?_⟩
    · intro he
      have H := hFormula x hx' t ⟨ht',ht⟩
      rw [he,norm_zero] at H
      exact (Real.exp_pos _).ne' H.symm
    · rw [time_local_spatial hW hJ hx' ⟨ht',ht⟩
        (a := fun y τ ↦ Real.log ‖B.V y τ‖) (b := fun y τ ↦ -b (B.ε • y) τ)
        (fun y hy τ hτ ↦ by rw [hFormula y hy τ hτ,Real.log_exp]) i q]
      have hPower : ((if q = 0 then 15/8 else 17/8-q : ℕ) : ℝ) ≤ amplitudePower q := by
        interval_cases q <;> norm_num [amplitudePower]
      exact (hMod i hi q hq x).trans
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (add_le_add_right hPower (i : ℝ)))
  · intro x hx u i hi q hq
    obtain ⟨W,J,hW,hx',hJ,ht',hReg⟩ := rectangular x hx
    have hFormula (y : ℝ³) (hy : y ∈ W) (τ : ℝ) (hτ : τ ∈ J ∩ Icc 0 B.T) :
        phaseSlope (B.V · τ) y u = B.ε*phaseModel (r/2) B.L B.γ a u (B.ε • y) τ := by
      have hLoc : (B.V · τ) =ᶠ[𝓝 y] fun z ↦ loopPhase B.L (B.γ · τ) (B.ε • z) *
          Complex.exp (exponent a b (B.ε • z) τ) := by
        filter_upwards [hW.mem_nhds hy] with z hz using hField hτ.2 (hReg z hz τ hτ).1
      have hc := (hReg y hy τ hτ).2
      have H := phase_slope_at hL (SolidAngle.smooth_slice hγ hτ.2) (hγp τ hτ.2)
        (fun ⟨s,hs⟩ ↦ hAway hc s hs.symm)
        ((ModulationTime.space_slice ha hτ.2).differentiable (by simp) _)
        ((ModulationTime.space_slice hb hτ.2).differentiable (by simp) _) hLoc u
      rw [phaseModel,bsRegular_eq (half_pos hr) B.L _ _ hc]
      exact H
    rw [time_local_spatial hW hJ hx' ⟨ht',ht⟩ hFormula i q]
    exact hSlope u i hi q hq x
  · intro x hx
    obtain ⟨W,J,_,hx',hJ,ht',hReg⟩ := rectangular x hx
    have hLoc : B.V x =ᶠ[𝓝[Icc 0 B.T] t] fun τ ↦
        loopPhase B.L (B.γ · τ) (B.ε • x) * Complex.exp (exponent a b (B.ε • x) τ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds ht'),self_mem_nhdsWithin]
        with τ hτ hτ' using hField hτ' (hReg x hx' τ ⟨hτ,hτ'⟩).1
    have hSep := (hReg x hx' t ⟨ht',ht⟩).2
    rw [phase_rate_at hL hT hγ hγp ha hb ht (hAway hSep) hLoc (hLoc.eq_of_nhdsWithin ht),
      ← rateRegular_eq (half_pos hr) B.L _ _ _ hSep,abs_mul,abs_of_nonneg (sq_nonneg ‖B.V x t‖)]
    exact mul_le_mul_of_nonneg_right (hRate _) (sq_nonneg _)

end GPFilament.TerminalOuter
