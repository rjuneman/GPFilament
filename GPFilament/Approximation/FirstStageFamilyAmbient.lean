/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FirstStageFamilyProfile
public import GPFilament.Approximation.FirstStageFamilyTime
import GPFilament.Approximation.StageResidualFamilyGlue
import GPFilament.Approximation.TubeStepFamilyJets

/-! # Joint fast-time jets of the outer factors -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstStageFamily

open PhaseKernel StageResidualFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint parameter, position and fast-time derivatives of the complex outer exponent. -/
theorem first_ambient_jet {V : Set P} {T₀ c B : ℝ} {n : ℕ}
    (ho : IsOpen V) (hT₀ : 0 < T₀) (hc : 0 < c) (hB : 0 ≤ B)
    {α β : P → ℝ³ → ℝ → ℝ} (hα : IsSmoothSlabFamily V T₀ α) (hβ : IsSmoothSlabFamily V T₀ β)
    (hαB : OnJets V n (fun p x τ ↦ α p x (c*τ)) (HasSlabBound (T₀/c) n B))
    (hβB : OnJets V n (fun p x τ ↦ β p x (c*τ)) (HasSlabBound (T₀/c) n B)) :
    JetBound n (univ ×ˢ (Icc 0 (T₀/c) ×ˢ V))
      (firstAmbient (fun p x τ ↦ α p x (c*τ)) (fun p x τ ↦ β p x (c*τ))) (2*((2:ℝ)^n*B)) := by
  let T := T₀/c
  have hT : 0 < T := div_pos hT₀ hc
  let S : Set (ℝ³ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ V)
  let W : Set (P × ℝ³ × ℝ) := V ×ˢ univ ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn)
  have hW : UniqueDiffOn ℝ W := ho.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hs {f : P → ℝ³ → ℝ → ℝ} (hf : IsSmoothSlabFamily V T₀ f) :
      IsSmoothSlabFamily V T (fun p x τ ↦ f p x (c*τ)) := by
    let A (z : P × ℝ³ × ℝ) := (z.1,z.2.1,c*z.2.2)
    have hAs : ContDiff ℝ ∞ A := by unfold A; fun_prop
    exact hf.comp hAs.contDiffOn (fun z hz ↦
      ⟨hz.1,hz.2.1,(timeMap_mapsTo (T := T₀) hc V (show (z.2.2,z.1) ∈ Icc 0 T ×ˢ V
        from ⟨hz.2.2,hz.1⟩)).1⟩)
  let L := (pointOrder (P := P)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x ↦ by
    change ‖pointOrder x‖ ≤ 1*‖x‖
    rw [one_mul, LinearIsometryEquiv.norm_map]
  have hm : MapsTo L S W := fun _ h ↦ ⟨h.2.2,h.1,h.2.1⟩
  have Hα := (TubeStep.joint_jet_of_onJets ho hT (hs hα) n hB hαB).affine
    L.toContinuousAffineMap hW hS hm hL
  have Hβ := (TubeStep.joint_jet_of_onJets ho hT (hs hβ) n hB hβB).affine
    L.toContinuousAffineMap hW hS hm hL
  let I₀ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let J₀ : ℝ →L[ℝ] ℂ := -Complex.ofRealCLM
  have hI : ‖I₀‖ ≤ 1 := I₀.opNorm_le_bound zero_le_one fun x ↦ by
    change ‖Complex.I * (x : ℂ)‖ ≤ 1*‖x‖
    simp
  have hJ : ‖J₀‖ ≤ 1 := J₀.opNorm_le_bound zero_le_one fun x ↦ by
    change ‖-(x : ℂ)‖ ≤ 1*‖x‖
    simp
  have H₁ := (Hα.clm I₀ hS).mono (mul_le_of_le_one_left Hα.nonneg hI)
  have H₂ := (Hβ.clm J₀ hS).mono (mul_le_of_le_one_left Hβ.nonneg hJ)
  refine ((H₁.add H₂ hS).mono (le_of_eq (by ring))).congr ?_
  intro z _
  change _ = Complex.I * (α z.2.2 z.1 (c*z.2.1) : ℂ) + -(β z.2.2 z.1 (c*z.2.1) : ℂ)
  simp only [firstAmbient, sub_eq_add_neg]

end GPFilament.FirstStageFamily

end
