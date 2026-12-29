/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyRates
public import GPFilament.Approximation.CurveStepInterpolation
public import GPFilament.Approximation.CurveStepLinear
public import GPFilament.Approximation.TubeComparisonSlices
import GPFilament.Approximation.DefectIncrementBounds

/-! # Interpolation of stage curves in an independent real coordinate -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def familyInterpolate (A : ℝ) (z g : ℝ → ℝ × P → State) (s : ℝ) (v : ℝ × (P × ℝ)) : State :=
  z s (v.1,v.2.1) + (v.2.2/A) • g s (v.1,v.2.1)

theorem family_interpolate_bound {T A B C : ℝ} {V : Set P} {k : ℕ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hA : 0 < A) (hA₁ : A ≤ 1)
    {z g : ℝ → ℝ × P → State}
    (hZ : JetBound k (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry z) B)
    (hG : JetBound k (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry g) (C*A)) :
    JetBound k (univ ×ˢ (Icc 0 T ×ˢ (V ×ˢ Icc 0 A))) (uncurry (familyInterpolate A z g))
      (interpolationBound k B C) := by
  let S := (univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ (V ×ˢ Icc 0 A))
  let S₀ := (univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ V)
  have hS : UniqueDiffOn ℝ S :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod (hV.prod (uniqueDiffOn_Icc hA)))
  have hS₀ : UniqueDiffOn ℝ S₀ := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV)
  have hf : MapsTo (TubeComparison.forget (P := P)) S S₀ := fun x hx ↦ ⟨hx.1,hx.2.1,hx.2.2.1⟩
  let F := (TubeComparison.forget (P := P)).toContinuousAffineMap
  have hZ' := hZ.affine F hS₀ hS hf TubeComparison.forget_norm
  have hG' := hG.affine F hS₀ hS hf TubeComparison.forget_norm
  let σ : (ℝ × (ℝ × (P × ℝ))) →L[ℝ] ℝ := (snd ℝ P ℝ).comp
    ((snd ℝ ℝ (P × ℝ)).comp (snd ℝ ℝ (ℝ × (P × ℝ))))
  have hσ : ‖σ‖ ≤ 1 := by
    refine σ.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖x.2.2.2‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  have hσJ : JetBound k S σ 1 :=
    JetBound.linear σ hS hσ (fun x hx ↦ by
      change ‖x.2.2.2‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg hx.2.2.2.1]
      exact hx.2.2.2.2.trans hA₁)
  have hGn := DefectIncrement.scale_jet hS hG' A⁻¹
  rw [abs_of_pos (inv_pos.mpr hA),← mul_left_comm,inv_mul_cancel₀ hA.ne',mul_one] at hGn
  have h := hZ'.add (hσJ.bilinear (lsmul ℝ ℝ (E := State)) hGn hS) hS
  refine (h.mono (by simp only [interpolationBound,mul_one]; exact le_rfl)).congr ?_
  intro x _
  change z x.1 (x.2.1,x.2.2.1) + (x.2.2.2/A) • g x.1 (x.2.1,x.2.2.1) =
    z x.1 (x.2.1,x.2.2.1) + x.2.2.2 • (A⁻¹ • g x.1 (x.2.1,x.2.2.1))
  rw [div_eq_mul_inv,smul_smul]

/-- The interpolating graph stays in the same pointwise graph ball. -/
theorem family_interpolate_graph {L T r A : ℝ} {V : Set P} (hA : 0 < A)
    {z g : ℝ → ℝ × P → State} (hz : IsGraphFamily L r (Icc 0 T ×ˢ V) z)
    (hz' : IsGraphFamily L r (Icc 0 T ×ˢ V) (z+g))
    (hs : ContDiffOn ℝ ∞ (uncurry z) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ (Icc 0 T ×ˢ V))) :
    IsGraphFamily L r (Icc 0 T ×ˢ (V ×ˢ Icc 0 A)) (familyInterpolate A z g) := by
  intro v hv
  let x := v.2.2/A
  have hx : x ∈ MotionTaylor.unitInterval := ⟨div_nonneg hv.2.2.1 hA.le,
    (div_le_one hA).mpr hv.2.2.2⟩
  let K := Icc 0 T ×ˢ (V ×ˢ Icc 0 A)
  let zD (s : ℝ) (p : ℝ × (P × ℝ)) := z s (p.1,p.2.1)
  let gD (s : ℝ) (p : ℝ × (P × ℝ)) := g s (p.1,p.2.1)
  have hsm (f : ℝ → ℝ × P → State) (H : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V))) :
      ContDiffOn ℝ ∞ (uncurry fun s (q : ℝ × (P × ℝ)) ↦ f s (q.1,q.2.1)) (univ ×ˢ K) :=
    H.comp (TubeComparison.forget (P := P)).contDiff.contDiffOn
      (fun x hx ↦ ⟨hx.1,hx.2.1,hx.2.2.1⟩)
  have h := ChartMotion.graph_segment (K := K) (u := zD) (h := gD)
    (fun p hp ↦ hz (p.1,p.2.1) ⟨hp.1,hp.2.1⟩)
    (fun p hp ↦ hz' (p.1,p.2.1) ⟨hp.1,hp.2.1⟩) (hsm z hs) (hsm g hg) hx
  exact h v hv

end GPFilament.CurveStep
