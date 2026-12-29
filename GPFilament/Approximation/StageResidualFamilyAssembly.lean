/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyProduct
public import GPFilament.Approximation.StageResidualFamilyWave

/-! # Assembling compact and square-integrable exterior residuals -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open StageResidual (ComplexSquare)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
local notation "ComplexField" => ℝ³ → ℝ → ℂ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {n q : ℕ}

theorem ComplexJetSquare.add (hV : IsOpen V) (hT : 0 < T)
    {A B : ℝ} {f g : P → ComplexField}
    (hf : ComplexJetSquare V T q n A f) (hg : ComplexJetSquare V T q n B g) :
    ComplexJetSquare V T q n (2*(A+B)) (f+g) := by
  refine ⟨ContDiffOn.add hf.1 hg.1,fun j hj p hp v hv ↦ ?_⟩
  refine complexSquare_congr (complexSquare_add hT (hf.2 j hj p hp v hv) (hg.2 j hj p hp v hv)) ?_
  intro z hz
  exact jet_add hV hf.1 hg.1 hp j v z.1 hz.2

theorem complexSquare_mono {A B : ℝ} {f : ℝ³ × ℝ → ℂ} (h : ComplexSquare T n A f)
    (hAB : A ≤ B) : ComplexSquare T n B f := by
  refine ⟨h.1,h.2.1.trans hAB,fun t ht ↦ ?_⟩
  obtain ⟨a,ha,hA,hh⟩ := h.2.2 t ht
  exact ⟨a,ha,hA.trans (pow_le_pow_left₀ h.2.1 hAB _),hh⟩

theorem ComplexJetSquare.mul (hV : IsOpen V) (hT : 0 < T)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) {f g : P → ComplexField}
    (hf : ComplexJetBound V T q (fun F ↦ PhaseKernel.JetBound n (slab T) (uncurry F) B) f)
    (hg : ComplexJetSquare V T q n D g) :
    ComplexJetSquare V T q n ((4:ℝ)^q*(‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^n*B*D)) (f*g) := by
  refine complex_jet_product (N := fun C F ↦ ComplexSquare T n C (uncurry F))
    (growth := 4) hV hT (by norm_num)
    (fun h e ↦ h.congr (fun z hz ↦ e z.1 z.2 hz.2))
    (fun h e ↦ complexSquare_congr h (fun z hz ↦ e z.1 z.2 hz.2))
    (fun h e ↦ complexSquare_congr h (fun z hz ↦ e z.1 z.2 hz.2))
    (fun h k ↦ ?_) (fun h k ↦ complexSquare_mono k h)
    (fun h k ↦ complexSquare_mul hT h k) (by positivity) q hf hg
  convert complexSquare_add hT h k using 1
  · ring
  · rfl

theorem bounded_complex_family (hV : IsOpen V) (hT : 0 < T) {B : ℝ} {f : P → ComplexField}
    (hf : PhaseKernel.JetBound (q+n) (V ×ˢ slab T)
      (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) B) :
    ComplexJetBound V T q (fun F ↦ PhaseKernel.JetBound n (slab T) (uncurry F) B) f :=
  ⟨hf.smooth,fun j hj p hp v hv ↦
    ⟨hf.nonneg,((show Smooth V T f from hf.smooth).jet hV.uniqueDiffOn hT j v).slice hp,
      fun k hk z hz ↦
        (norm_mixed_jet_le hf.smooth hV.uniqueDiffOn hT hp z.1 hz.2 j k v hv).trans
          (hf.bound (j+k) (by omega) _ ⟨hp,hz⟩)⟩⟩

theorem complex_linear_lift (hV : IsOpen V) (hT : 0 < T)
    {B : ℝ} {f : P → ℝ³ → ℝ → ℝ} (L : ℝ →L[ℝ] ℂ)
    (hf : FarSourceFamily.JetBound V T q (FarSource.Square T n B) f) :
    ComplexJetSquare V T q n (‖L‖*B) (fun p x t ↦ L (f p x t)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1,fun j hj p hp v hv ↦ ?_⟩
  refine complexSquare_congr (complexSquare_of_real hT (hf.2 j hj p hp v hv) L) ?_
  intro z hz
  have hh := L.iteratedFDerivWithin_comp_left
    (IsSmoothSlabFamily.parameter hf.1 z.1 hz.2 p hp)
    hV.uniqueDiffOn hp (i := j) (by simp)
  exact congrArg (fun A : P [×j]→L[ℝ] ℂ ↦ A v) hh

/-- Assemble the compressed residual using the pointwise cutoff decomposition and
a uniform bound for the carrier's parameter jets. -/
theorem assemble_family_square (hV : IsOpen V) (hT : 0 < T)
    {A B D₁ D₂ : ℝ} (hB : 0 ≤ B) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    {f U E : P → ComplexField} {H₁ H₂ : P → ℝ³ → ℝ → ℝ}
    (hCore : ComplexJetSquare V T q n A E)
    (hU : PhaseKernel.JetBound (q+n) (V ×ˢ slab T)
      (fun z : P × ℝ³ × ℝ ↦ U z.1 z.2.1 z.2.2) B)
    (h₁ : FarSourceFamily.JetBound V T q (FarSource.Square T n D₁) H₁)
    (h₂ : FarSourceFamily.JetBound V T q (FarSource.Square T n D₂) H₂)
    (hEq : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T →
      f p x t = E p x t + Complex.I * U p x t * ((H₁ p x t : ℂ) + Complex.I * (H₂ p x t : ℂ))) :
    let D := 2*(‖Complex.ofRealCLM‖*D₁+‖(Complex.I • Complex.ofRealCLM)‖*D₂)
    ComplexJetSquare V T q n
      (2*(A+(4:ℝ)^q*(‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^n*B*D))) f := by
  intro D
  let L : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ ≤ 1 := by
    simpa only [L,norm_smul,Complex.norm_I,one_mul] using
      ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
  have hu : UniqueDiffOn ℝ (V ×ˢ slab T) :=
    hV.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hU' := (hU.clm L hu).mono (mul_le_of_le_one_left hB hL)
  have hc := (complex_linear_lift hV hT Complex.ofRealCLM h₁).add hV hT
    (complex_linear_lift hV hT (Complex.I • Complex.ofRealCLM) h₂)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  exact (hCore.add hV hT ((ComplexJetSquare.mul hV hT hB hD
    (bounded_complex_family hV hT hU') hc))).congr hEq

end GPFilament.StageResidualFamily

end
