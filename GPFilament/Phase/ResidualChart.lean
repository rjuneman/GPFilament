/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ResidualTube
public import GPFilament.Phase.ResidualRadial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import GPFilament.Analysis.TimeExtension
import GPFilament.Analysis.TimeExtensionWeights

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T lam : ℝ} {c e₁ e₂ : ℝ → ℝ³} {γ E₁ E₂ : ℝ → ℝ → ℝ³}

private def J (z : ℝ²) : ℝ² := !₂[-z 1, z 0]

private theorem tubeLinear_normal (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z w : ℝ²) :
    tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s) (0, w) =
      w 0 • e₁ s + w 1 • e₂ s := by simp [tubeLinear_apply]

private theorem tubeLinear_horizontal (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) :
    tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
        (1, -frameConnection e₁ e₂ s • J z) =
      (lam * tubeFactor lam c e₁ e₂ s z) • framedTangent lam c s := by
  rw [tubeLinear_apply, one_smul, h.tubeVelocity]
  change _ + (-frameConnection e₁ e₂ s * -z 1) • e₁ s +
    (-frameConnection e₁ e₂ s * z 0) • e₂ s = _
  module

private theorem tubeLinear_surjective (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²)
    (hh : 0 < tubeFactor lam c e₁ e₂ s z) :
    Surjective (tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)) := by
  let D := tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
  let A := lam * tubeFactor lam c e₁ e₂ s z
  have ha : A ≠ 0 := (mul_pos h.pos hh).ne'
  intro v
  let w : ℝ² := !₂[⟪v, e₁ s⟫_ℝ, ⟪v, e₂ s⟫_ℝ]
  refine ⟨(A⁻¹ * ⟪v, framedTangent lam c s⟫_ℝ) • (1, -frameConnection e₁ e₂ s • J z) + (0,w), ?_⟩
  change D (_ + _) = _
  rw [map_add, map_smul]
  dsimp only [D]
  rw [tubeLinear_horizontal h, tubeLinear_normal c e₁ e₂, smul_smul]
  change ((A⁻¹ * _) * A) • _ + _ = _
  rw [mul_comm _ A, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, ← add_assoc]
  exact h.expand s v

private theorem extendTime (hT : 0 < T) {G : ℝ → ℝ → ℝ³}
    (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 T)) :
    ∃ G' : ℝ → ℝ → ℝ³, ContDiff ℝ ∞ (uncurry G') ∧
      ∀ s t, t ∈ Icc 0 T → G' s t = G s t := by
  obtain ⟨a, ha⟩ := Prelim.exists_isExtensionWeight
  let η := T / 2
  have hη : 0 < η := half_pos hT
  let χ (x : ℝ) := 1 - Real.smoothTransition ((x - η / 2) / (η / 2))
  have hχ : Prelim.IsEndCutoff η χ := by
    refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)), ?_, ?_⟩
    · intro x hx
      exact sub_eq_self.2 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hη).le))
    · intro x hx
      exact sub_eq_zero.2 (Real.smoothTransition.one_of_one_le
        ((one_le_div (half_pos hη)).2 (by linarith))).symm
  let G' (s t : ℝ) := Prelim.timeExtend a χ 0 T (G s) t
  refine ⟨G', (ha.contDiff_timeExtend hη (by dsimp [η]; linarith) hχ
    (contDiffOn_time_first hG)).comp (contDiff_snd.prodMk contDiff_fst), ?_⟩
  exact fun s t ht ↦ (Prelim.timeExtend_eq hη hχ (G s)).1 t ht

/-- A local inverse of the normal chart at a point with positive tube factor. -/
theorem residual_local_chart (h : IsConstantSpeedFamily L T γ) (hT : 0 < T)
    (he : IsOrientedNormalFrame L T γ E₁ E₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (s₀ : ℝ) (z₀ : ℝ²)
    (hh : 0 < tubeFactor (speed γ t₀) (γ · t₀) (E₁ · t₀) (E₂ · t₀) s₀ z₀) :
    let x := tubePoint (γ · t₀) (E₁ · t₀) (E₂ · t₀) s₀ z₀
    ∃ Z : ℝ³ × ℝ → ℝ², ContDiffAt ℝ ∞ Z (x,t₀) ∧ Z (x,t₀) = z₀ ∧
      ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s₀,z₀),t₀),
        Z (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 p.1.2, p.2) = p.1.2 := by
  obtain ⟨c', hc', hc⟩ := extendTime hT h.embedded.smooth
  obtain ⟨e₁', he₁', he₁⟩ := extendTime hT he.smooth.1
  obtain ⟨e₂', he₂', he₂⟩ := extendTime hT he.smooth.2
  let X (p : (ℝ × ℝ²) × ℝ) := (tubePoint (c' · p.2) (e₁' · p.2) (e₂' · p.2) p.1.1 p.1.2, p.2)
  have hext (p : (ℝ × ℝ²) × ℝ) (hp : p.2 ∈ Icc 0 T) :
      X p = (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 p.1.2, p.2) := by
    simp [X, tubePoint, hc _ _ hp, he₁ _ _ hp, he₂ _ _ hp]
  have hX : ContDiff ℝ ∞ X := by
    have H (G : ℝ → ℝ → ℝ³) (hG : ContDiff ℝ ∞ (uncurry G)) :
        ContDiff ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ G p.1.1 p.2) :=
      hG.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have H' (i : Fin 2) : ContDiff ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ p.1.2 i) :=
      ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd)
    exact (((H c' hc').add ((H' 0).smul (H e₁' he₁'))).add
      ((H' 1).smul (H e₂' he₂'))).prodMk contDiff_snd
  let a := ((s₀,z₀),t₀)
  let D := fderiv ℝ X a
  have hD : HasFDerivAt X D a := (hX.differentiable (by simp) a).hasFDerivAt
  have hf := residual_framedSlice h he ht₀
  let B := tubeLinear (deriv (γ · t₀) s₀ + z₀ 0 • deriv (E₁ · t₀) s₀ +
    z₀ 1 • deriv (E₂ · t₀) s₀) (E₁ s₀ t₀) (E₂ s₀ t₀)
  have hB (w : ℝ × ℝ²) : D (w, 0) = (B w, 0) := by
    have h₁ := hD.comp (s₀,z₀) (hasFDerivAt_prodMk_left (s₀,z₀) t₀)
    have h₂ := (hf.hasFDerivAt_tubePoint s₀ z₀).prodMk
      (hasFDerivAt_const (s₀,z₀) (c := t₀))
    have heq : X ∘ (fun p : ℝ × ℝ² ↦ (p,t₀)) =
        fun p ↦ (tubePoint (γ · t₀) (E₁ · t₀) (E₂ · t₀) p.1 p.2, t₀) :=
      funext fun p ↦ hext (p,t₀) ht₀
    rw [heq] at h₁
    exact congrArg (fun l : (ℝ × ℝ²) →L[ℝ] (ℝ³ × ℝ) ↦ l w) (h₁.fderiv.symm.trans h₂.fderiv)
  have htD (q : (ℝ × ℝ²) × ℝ) : (D q).2 = q.2 :=
    congrArg (fun l : ((ℝ × ℝ²) × ℝ) →L[ℝ] ℝ ↦ l q)
      (hD.snd.fderiv.symm.trans hasFDerivAt_snd.fderiv)
  have hs : Surjective D := by
    intro q
    obtain ⟨w, hw⟩ := tubeLinear_surjective hf s₀ z₀ hh (q.1 - (D (0,q.2)).1)
    refine ⟨(w,0) + (0,q.2), ?_⟩
    rw [map_add, hB]
    exact Prod.ext (by change B w + _ = _; rw [hw]; abel)
      (by change 0 + (D (0,q.2)).2 = _; rw [htD, zero_add])
  have hi : Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Module.finrank_prod])).2 hs
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hXA : HasFDerivAt X (A : ((ℝ × ℝ²) × ℝ) →L[ℝ] (ℝ³ × ℝ)) a := hD
  let e := (hX.contDiffAt (x := a)).toOpenPartialHomeomorph X hXA (by simp)
  have ha : a ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hx := hext a ht₀
  refine ⟨fun p ↦ (e.symm p).1.2, ?_, ?_, ?_⟩
  · rw [← hx]
    have hd : HasFDerivAt (e : ((ℝ × ℝ²) × ℝ) → ℝ³ × ℝ) (A : _ →L[ℝ] _) (e.symm (e a)) := by
      rw [e.left_inv ha]
      exact hXA
    exact (e.contDiffAt_symm (e.map_source ha) hd hX.contDiffAt).fst.snd
  · rw [← hx]
    exact congrArg (fun p : (ℝ × ℝ²) × ℝ ↦ p.1.2) (e.left_inv ha)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds ha),
      self_mem_nhdsWithin] with p hp ht
    rw [← hext p ht.2]
    exact congrArg (fun p : (ℝ × ℝ²) × ℝ ↦ p.1.2) (e.left_inv hp)

end GPFilament
