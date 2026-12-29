/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeTimeModels
import GPFilament.Approximation.ChartMotionModel
import GPFilament.Approximation.ChartMotionRates
public import GPFilament.Linear.TubeBackground
import GPFilament.Approximation.FarPhaseDirections

/-! # Joint curve jets and the separation of the exterior region -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalOuter

open PhaseKernel ChartMotion MotionTaylor

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod univ (Icc (0 : ℝ) T)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem split_derivative {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (Slab T)) {s t : ℝ} (ht : t ∈ Icc 0 T) (v : ℝ × ℝ) :
    fderivWithin ℝ (uncurry g) (Slab T) (s,t) v =
      v.1 • deriv (g · t) s + v.2 • TerminalTube.timeRate T g s t := by
  let A := fderivWithin ℝ (uncurry g) (Slab T) (s,t)
  have h₁ := FarPhase.direction_slice (S := (univ : Set ℝ)) uniqueDiffOn_univ
    (uniqueDiffOn_Icc hT) hg (mem_univ s) ht 1
  have h₂ := FarPhase.time_slice hT hg ht s
  rw [FarPhase.directionWithin, fderivWithin_univ, ← deriv] at h₁
  change deriv (g · t) s = A (1,0) at h₁
  change TerminalTube.timeRate T g s t = A (0,1) at h₂
  change A v = _
  rw [h₁,h₂,← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

private theorem first_derivative_bound {T B : ℝ} (hT : 0 < T) {g : ℝ → ℝ → E}
    (hB : 0 ≤ B) (hg : ContDiffOn ℝ ∞ (uncurry g) (Slab T)) {s t : ℝ} (ht : t ∈ Icc 0 T)
    (h₁ : ‖deriv (g · t) s‖ ≤ B) (h₂ : ‖TerminalTube.timeRate T g s t‖ ≤ B) :
    ‖fderivWithin ℝ (uncurry g) (Slab T) (s,t)‖ ≤ 2*B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [split_derivative hT hg ht]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,two_mul,add_mul]
  exact add_le_add ((mul_le_mul (norm_fst_le v) h₁ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    ((mul_le_mul (norm_snd_le v) h₂ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The two time derivatives and the spatial jets of a curve control its joint jet of order two. -/
theorem curve_jet {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) {g : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (Slab T))
    (hMixed : ∀ k ≤ 2, ∀ q ≤ 2, ∀ s t, t ∈ Icc 0 T →
      ‖iteratedDerivWithin q (fun τ ↦ iteratedDeriv k (g · τ) s) (Icc 0 T) t‖ ≤ B) :
    JetBound 2 (Slab T) (uncurry g) (4*B) := by
  let S : Set (ℝ × ℝ) := Slab T
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hI
  let a (s t : ℝ) := deriv (g · t) s
  let b := TerminalTube.timeRate T g
  let A : E × E →L[ℝ] (ℝ × ℝ) →L[ℝ] E :=
    (smulRightL ℝ ℝ ℝ (ℝ × ℝ) E (fst ℝ ℝ ℝ)).comp (fst ℝ E E) +
      (smulRightL ℝ ℝ ℝ (ℝ × ℝ) E (snd ℝ ℝ ℝ)).comp (snd ℝ E E)
  have hA (z : E × E) (v : ℝ × ℝ) : A z v = v.1 • z.1 + v.2 • z.2 := rfl
  have hAn : ‖A‖ ≤ 2 := by
    refine A.opNorm_le_bound (by norm_num) fun z ↦ (A z).opNorm_le_bound (by positivity) fun v ↦ ?_
    rw [hA]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,two_mul,add_mul]
    exact add_le_add
      ((mul_le_mul (norm_fst_le v) (norm_fst_le z) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
      ((mul_le_mul (norm_snd_le v) (norm_snd_le z) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hs : ContDiffOn ℝ ∞ (uncurry a) S :=
    spatial_deriv_smooth hI hg
  have ht : ContDiffOn ℝ ∞ (uncurry b) S :=
    TerminalTube.timeRate_smooth hT uniqueDiffOn_univ hg
  have hTime {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) S) {s t : ℝ}
      (ht : t ∈ Icc 0 T) :
      parameterRate (Icc 0 T) 1 (uncurry f) (s,t) = TerminalTube.timeRate T f s t := by
    rw [parameterRate_slice hI hf 1 ⟨mem_univ _,ht⟩]
    exact fderivWithin_derivWithin
  have hComm (s t : ℝ) (ht' : t ∈ Icc 0 T) :
      TerminalTube.timeRate T a s t = deriv (b · t) s := by
    have H := spatial_iterate_rate hI hg 1 1 ht' s
    have he : (fun s : ℝ ↦ parameterRate (Icc 0 T) 1 (uncurry g) (s,t)) = (b · t) :=
      funext fun _ ↦ hTime hg ht'
    simp only [iteratedDeriv_one,he] at H
    change parameterRate (Icc 0 T) 1 (uncurry a) (s,t) = deriv (b · t) s at H
    exact (hTime hs ht').symm.trans H
  have hSpace (s t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖g s t‖ ≤ B ∧ ‖a s t‖ ≤ B ∧ ‖deriv (a · t) s‖ ≤ B := by
    refine ⟨?_,?_,?_⟩
    · simpa only [iteratedDerivWithin_zero,iteratedDeriv_zero] using hMixed 0 (by decide) 0 (by decide) s t ht
    · simpa only [iteratedDerivWithin_zero,iteratedDeriv_one] using hMixed 1 (by decide) 0 (by decide) s t ht
    · simpa only [a,iteratedDerivWithin_zero,iteratedDeriv_succ,iteratedDeriv_zero]
        using hMixed 2 (by decide) 0 (by decide) s t ht
  have hTimeBounds (s t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖b s t‖ ≤ B ∧ ‖TerminalTube.timeRate T a s t‖ ≤ B ∧ ‖TerminalTube.timeRate T b s t‖ ≤ B := by
    refine ⟨?_,?_,?_⟩
    · simpa only [b,TerminalTube.timeRate,iteratedDerivWithin_one,iteratedDeriv_zero]
        using hMixed 0 (by decide) 1 (by decide) s t ht
    · simpa only [a,TerminalTube.timeRate,iteratedDerivWithin_one,iteratedDeriv_one]
        using hMixed 1 (by decide) 1 (by decide) s t ht
    · change ‖derivWithin (derivWithin (g s) (Icc 0 T)) (Icc 0 T) t‖ ≤ B
      simpa only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,iteratedDeriv_zero]
        using hMixed 0 (by decide) 2 (by decide) s t ht
  have ha : JetBound 1 S (uncurry a) (2*B) := by
    refine ⟨by positivity,hs,?_⟩
    rintro i hi ⟨s,t⟩ hz
    interval_cases i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (hSpace s t hz.2).2.1.trans (by linarith)
    · rw [norm_iteratedFDerivWithin_one _ (hS _ hz)]
      exact first_derivative_bound hT hB hs hz.2
        (hSpace s t hz.2).2.2 (hTimeBounds s t hz.2).2.1
  have hb : JetBound 1 S (uncurry b) (2*B) := by
    refine ⟨by positivity,ht,?_⟩
    rintro i hi ⟨s,t⟩ hz
    interval_cases i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (hTimeBounds s t hz.2).1.trans (by linarith)
    · rw [norm_iteratedFDerivWithin_one _ (hS _ hz)]
      exact first_derivative_bound hT hB ht hz.2
        ((hComm s t hz.2) ▸ (hTimeBounds s t hz.2).2.1)
        (hTimeBounds s t hz.2).2.2
  have hd : JetBound 1 S (fderivWithin ℝ (uncurry g) S) (4*B) := by
    refine (((ha.pair hb hS).clm A hS).mono (show ‖A‖*max (2*B) (2*B) ≤ 4*B by
      rw [max_self]
      exact (mul_le_mul_of_nonneg_right hAn (by positivity)).trans_eq (by ring))).congr ?_
    rintro ⟨s,t⟩ hz
    change fderivWithin ℝ (uncurry g) S (s,t) = A (a s t,b s t)
    apply ContinuousLinearMap.ext
    intro v
    exact (split_derivative hT hg hz.2 v).trans (hA (a s t,b s t) v).symm
  refine ⟨by positivity,hg,?_⟩
  rintro i hi ⟨s,t⟩ hz
  cases i with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero]
    exact (hSpace s t hz.2).1.trans (by linarith)
  | succ i =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hz]
    exact hd.bound i (by omega) _ hz

theorem physical_distance (B : FilamentData) (he : 0 < B.ε) {t : ℝ} {x : ℝ³}
    (hx : 23/4*B.d/B.ε ≤ B.dist t x) (s : ℝ) :
    23/4*B.d ≤ ‖B.ε • x - B.γ s t‖ := by
  have H := hx.trans (Metric.infDist_le_dist_of_mem (mem_range_self s : B.curve t s ∈ range (B.curve t)))
  apply (div_le_iff₀ he).mp at H
  rw [dist_eq_norm] at H
  convert H using 1
  have h := norm_smul B.ε (x - B.curve t s)
  rw [Real.norm_of_nonneg he.le,smul_sub,FilamentData.curve,smul_smul,mul_inv_cancel₀ he.ne',one_smul] at h
  exact h.trans (mul_comm _ _)

end GPFilament.TerminalOuter
