/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseFourierNorm
public import GPFilament.Curve.Coordinates

/-! # Synthesis of chart directions -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.LinearInverse

open CurveMap TimeScaled KernelFourier

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

local instance : InnerProductSpace ℝ ℂ³ := InnerProductSpace.complexToReal

variable {L T : ℝ} [Fact (0 < L)]

/-- Apply the same real-linear map in each Euclidean coordinate. -/
def coordinateMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    EuclideanSpace E (Fin 3) →L[ℝ] EuclideanSpace F (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ F)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i ↦ A ∘L PiLp.proj 2 (fun _ : Fin 3 ↦ E) i)

@[simp] theorem coordinateMap_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F)
    (x : EuclideanSpace E (Fin 3)) (i : Fin 3) : coordinateMap A x i = A (x i) := rfl

def complexState : StateValue →L[ℝ] ℂ³ := coordinateMap Complex.ofRealCLM

def stateFourier (L : ℝ) [Fact (0 < L)] (z : ℝ → StateValue) : ℤ → ℂ³ :=
  AddCircle.fourierCoeff (toCircle L (complexState ∘ z))

private theorem stateFourier_as_direction {y : ℝ → StateValue} (hy : IsSmoothPeriodic L y)
    (hμ : ∀ s, y s 2 = y 0 2) :
    stateFourier L y = directionCoeff L (fun s ↦ !₂[y s 0,y s 1]) (y 0 2) := by
  funext n
  ext i
  have HC (i : Fin 3) : AddCircle.fourierCoeff (toCircle L (complexState ∘ y)) n i =
      AddCircle.fourierCoeff (toCircle L (fun s ↦ (y s i : ℂ))) n := by
    let A : ℂ³ →L[ℂ] ℂ := EuclideanSpace.proj i
    have H := coefficient_map A (toCircle L (complexState ∘ y)) n
    have he : A ∘ toCircle L (complexState ∘ y) = toCircle L (fun s ↦ (y s i : ℂ)) := by
      funext a
      obtain ⟨s,rfl⟩ := Quotient.exists_rep a
      simp only [comp_apply]
      have hcont : Continuous (fun s ↦ (y s i : ℂ)) := Complex.ofRealCLM.continuous.comp
        ((EuclideanSpace.proj i : StateValue →L[ℝ] ℝ).continuous.comp hy.smooth.continuous)
      rw [toCircle_apply (complexState.continuous.comp hy.smooth.continuous) (hy.periodic.comp complexState),
        toCircle_apply hcont (hy.periodic.comp (fun v ↦ (v i : ℂ)))]
      rfl
    change AddCircle.fourierCoeff (A ∘ toCircle L (complexState ∘ y)) n = _ at H
    rw [he] at H
    exact H.symm
  change AddCircle.fourierCoeff (toCircle L (complexState ∘ y)) n i = _
  rw [HC]
  fin_cases i
  · rfl
  · rfl
  · change AddCircle.fourierCoeff (toCircle L (fun s ↦ (y s 2 : ℂ))) n =
      if n = 0 then (y 0 2 : ℂ) else 0
    rw [show (fun s ↦ (y s 2 : ℂ)) = fun _ ↦ (y 0 2 : ℂ) from funext fun s ↦ by rw [hμ]]
    have h : (toCircle L (fun _ : ℝ ↦ (y 0 2 : ℂ)) : AddCircle L → ℂ) = fun _ ↦ (y 0 2 : ℂ) := by
      funext a
      obtain ⟨s,rfl⟩ := Quotient.exists_rep a
      exact toCircle_apply continuous_const (fun _ ↦ rfl) s
    rw [h,AddCircle.fourierCoeff_const,Pi.single_apply]

theorem graphCoeff_eq (z : graphSpace L T) (t : ℝ) :
    stateFourier L (fun s ↦ (z.1 : ℝ → ℝ → StateValue) s t) =
      directionCoeff L (graphOf z t) (meanOf z t) :=
  stateFourier_as_direction (pathSpace.smooth_space z.1 t) (fun s ↦ z.2 s 0 t)

omit [Fact (0 < L)] in
private theorem projected_graph {A : ℂ →L[ℝ] ℝ} {f : pathSpace L T ℂ³}
    (hf : ∀ s s' t, (f : ℝ → ℝ → ℂ³) s t 2 = (f : ℝ → ℝ → ℂ³) s' t 2) :
    mapPath (coordinateMap A) f ∈ graphSpace L T := by
  intro s s' t
  exact congrArg A (hf s s' t)

private theorem norm_coordinateMap_le {A : ℂ →L[ℝ] ℝ} (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (x : ℂ³) : ‖coordinateMap A x‖ ≤ ‖x‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  rw [← pow_two,← pow_two,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA (x i)) 2

/-- Smooth synthesis of complex mean-mode data into its two real chart directions.
Each mixed derivative is bounded by the sequence norm of exactly its spatial order. -/
theorem synthesize_chart_direction (hT : 0 < T) {V : ℝ → ℤ → ℂ³}
    (hV : IsSmoothSeq T V) (hmean : ∀ t ∈ Icc 0 T, HasMeanMode (V t)) :
    ∃ z₁ z₂ : graphSpace L T,
      (∀ t ∈ Icc 0 T, ∀ n, directionCoeff L (graphOf z₁ t) (meanOf z₁ t) n +
        Complex.I • directionCoeff L (graphOf z₂ t) (meanOf z₂ t) n = V t n) ∧
      ∀ (j q : ℕ) t, t ∈ Icc 0 T →
        let B := Real.sqrt L * (L⁻¹)^q * seqNorm q (seqJet T V j t)
        circleL2 L (mixedDeriv T j q (z₁.1 : ℝ → ℝ → StateValue) · t) ≤ B ∧
        circleL2 L (mixedDeriv T j q (z₂.1 : ℝ → ℝ → StateValue) · t) ≤ B := by
  obtain ⟨f,hf⟩ := synthesize_fourier_path (L := L) hT hV
  have hz (s s' t : ℝ) : (f : ℝ → ℝ → ℂ³) s t 2 = (f : ℝ → ℝ → ℂ³) s' t 2 := by
    by_cases ht : t ∈ Icc 0 T
    · have hsum (u : ℝ) := (EuclideanSpace.proj (𝕜 := ℂ) 2).hasSum
        (fourierJet_summable (L := L) hV 0 0 u t ht).of_norm.hasSum
      have hh (u : ℝ) : (f : ℝ → ℝ → ℂ³) u t 2 = V t 0 2 := by
        have h := (hsum u).tsum_eq
        have HF := hf 0 0 u t ht
        rw [mixedDeriv_zero_zero] at HF
        rw [HF]
        change (EuclideanSpace.proj (𝕜 := ℂ) 2) (∑' n, fourierJet L T V 0 0 u t n) = _
        rw [← h]
        have hv (n : ℤ) : (EuclideanSpace.proj (𝕜 := ℂ) 2) (fourierJet L T V 0 0 u t n) =
            if n = 0 then V t 0 2 else 0 := by
          change (fourierJet L T V 0 0 u t n) 2 = _
          by_cases hn : n = 0
          · subst n
            simp [fourierJet,wave,angularFrequency,seqJet]
          · simp [fourierJet,seqJet,hn,hmean t ht n hn]
        simp_rw [hv]
        exact tsum_ite_eq _ _
      rw [hh,hh]
    · rw [pathSpace.zero_outside f ht s,pathSpace.zero_outside f ht s']
  let z₁ : graphSpace L T := ⟨_,projected_graph (A := Complex.reCLM) hz⟩
  let z₂ : graphSpace L T := ⟨_,projected_graph (A := Complex.imCLM) hz⟩
  refine ⟨z₁,z₂,fun t ht n ↦ ?_,fun j q t ht ↦ ?_⟩
  · rw [← graphCoeff_eq,← graphCoeff_eq]
    let F (z : graphSpace L T) := toCircle L (complexState ∘ fun s ↦ (z.1 : ℝ → ℝ → StateValue) s t)
    have hsplit : F z₁ + Complex.I • F z₂ = toCircle L ((f : ℝ → ℝ → ℂ³) · t) := by
      apply ContinuousMap.ext
      intro a
      obtain ⟨s,rfl⟩ := Quotient.exists_rep a
      have hF (z : graphSpace L T) : F z (s : AddCircle L) = complexState ((z.1 : ℝ → ℝ → StateValue) s t) :=
        toCircle_apply (complexState.continuous.comp (pathSpace.smooth_space z.1 t).smooth.continuous)
          ((pathSpace.smooth_space z.1 t).periodic.comp complexState) s
      rw [add_apply,smul_apply,hF,hF,
        toCircle_apply (pathSpace.smooth_space f t).smooth.continuous (pathSpace.periodic f t)]
      ext i
      change (((f : ℝ → ℝ → ℂ³) s t i).re : ℂ) + Complex.I * (((f : ℝ → ℝ → ℂ³) s t i).im : ℂ) = _
      rw [mul_comm,Complex.re_add_im]
    change coefficient n (F z₁) + Complex.I • coefficient n (F z₂) = _
    rw [← (coefficient n).map_smul,← (coefficient n).map_add,hsplit,coefficient_apply]
    have H := congrFun (synthesized_coeff hV hf hT 0 0 ht) n
    rw [mixedDeriv_zero_zero] at H
    simpa [seqJet] using H
  · have hb := synthesized_mixed_bound hV hf hT j q ht
    have hcoord (A : ℂ →L[ℝ] ℝ) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
        circleL2 L (mixedDeriv T j q (mapPath (coordinateMap A) f : ℝ → ℝ → StateValue) · t) ≤
          Real.sqrt L * (L⁻¹)^q * seqNorm q (seqJet T V j t) := by
      refine le_trans ?_ hb
      have hc (g : pathSpace L T ℂ³) := (pathSpace.smooth_space g t).smooth.continuous
      have hr (g : pathSpace L T StateValue) := (pathSpace.smooth_space g t).smooth.continuous
      have hℝ := hr ⟨_,mixedDeriv_path hT j q (mapPath (coordinateMap A) f)⟩
      have hℂ := hc ⟨_,mixedDeriv_path hT j q f⟩
      refine (circleL2_le_of_bound (Fact.out : 0 < L).le hℝ hℂ zero_le_one (fun s ↦ ?_)).trans_eq (one_mul _)
      change ‖mixedDeriv T j q (mapPath (coordinateMap A) f : ℝ → ℝ → StateValue) s t‖ ≤ _
      rw [one_mul,mixedDeriv_mapPath hT]
      exact norm_coordinateMap_le hA _
    exact ⟨hcoord Complex.reCLM Complex.abs_re_le_norm,hcoord Complex.imCLM Complex.abs_im_le_norm⟩

end GPFilament.LinearInverse

end
