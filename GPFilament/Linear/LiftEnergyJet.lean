/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Approximation.UpdateVortex
import GPFilament.Phase.Derivatives
import GPFilament.Linear.RegionalGeometry

/-! # Pointwise calculus bounds used in the lift energy estimates -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A bounded value and derivative at a point of a real normed vector space. -/
structure EnergyJet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (a b : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  value : ‖f x‖ ≤ a
  gradient : ‖fderiv ℝ f x‖ ≤ b

namespace EnergyJet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} {a b c d : ℝ}

theorem mono (hf : EnergyJet f x a b) (ha : a ≤ c) (hb : b ≤ d) : EnergyJet f x c d :=
  ⟨hf.diff,hf.value.trans ha,hf.gradient.trans hb⟩

theorem congr (hf : EnergyJet f x a b) (h : f =ᶠ[𝓝 x] g) : EnergyJet g x a b := by
  refine ⟨hf.diff.congr_of_eventuallyEq h.symm, ?_, ?_⟩
  · rw [← h.eq_of_nhds]; exact hf.value
  · rw [← h.fderiv_eq]; exact hf.gradient

theorem const (v : F) (x : E) : EnergyJet (fun _ : E ↦ v) x ‖v‖ 0 := by
  exact ⟨differentiableAt_const _,le_rfl,by simp⟩

theorem add (hf : EnergyJet f x a b) (hg : EnergyJet g x c d) :
    EnergyJet (fun z ↦ f z + g z) x (a + c) (b + d) := by
  refine ⟨hf.diff.add hg.diff,(norm_add_le _ _).trans (add_le_add hf.value hg.value),?_⟩
  rw [fderiv_fun_add hf.diff hg.diff]
  exact (norm_add_le _ _).trans (add_le_add hf.gradient hg.gradient)

theorem sub (hf : EnergyJet f x a b) (hg : EnergyJet g x c d) :
    EnergyJet (fun z ↦ f z - g z) x (a + c) (b + d) := by
  refine ⟨hf.diff.sub hg.diff,(norm_sub_le _ _).trans (add_le_add hf.value hg.value),?_⟩
  rw [fderiv_fun_sub hf.diff hg.diff]
  exact (norm_sub_le _ _).trans (add_le_add hf.gradient hg.gradient)

theorem mul {f g : E → ℂ} (hf : EnergyJet f x a b) (hg : EnergyJet g x c d) :
    EnergyJet (fun z ↦ f z * g z) x (a * c) (a * d + c * b) := by
  have ha := (norm_nonneg _).trans hf.value
  have hc := (norm_nonneg _).trans hg.value
  refine ⟨hf.diff.mul hg.diff, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul hf.value hg.value (norm_nonneg _) ha
  · change ‖fderiv ℝ (f * g) x‖ ≤ _
    rw [(hf.diff.hasFDerivAt.mul hg.diff.hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    exact add_le_add (mul_le_mul hf.value hg.gradient (norm_nonneg _) ha)
      (mul_le_mul hg.value hf.gradient (norm_nonneg _) hc)

theorem const_mul {f : E → ℂ} (v : ℂ) (hf : EnergyJet f x a b) :
    EnergyJet (fun z ↦ v * f z) x (‖v‖ * a) (‖v‖ * b) := by
  simpa only [mul_zero,add_zero] using (EnergyJet.const v x).mul hf

theorem ofReal {f : E → ℝ} (hf : EnergyJet f x a b) :
    EnergyJet (fun z ↦ (f z : ℂ)) x a b := by
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x hf.diff.hasFDerivAt
  change HasFDerivAt (fun z ↦ (f z : ℂ)) _ x at hh
  refine ⟨hh.differentiableAt, by simpa only [Complex.norm_real] using hf.value,?_⟩
  rw [hh.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simpa using hf.gradient)

theorem exp {f : E → ℂ} (hf : EnergyJet f x a b) {M : ℝ}
    (hM : ‖Complex.exp (f x)‖ ≤ M) :
    EnergyJet (fun z ↦ Complex.exp (f z)) x M (M * b) := by
  have hh := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.diff.hasFDerivAt
  change HasFDerivAt (fun z ↦ Complex.exp (f z)) _ x at hh
  refine ⟨hh.differentiableAt,hM,?_⟩
  rw [hh.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton]
    exact mul_le_mul hM hf.gradient (norm_nonneg _) ((norm_nonneg _).trans hM))

/-- The derivative bound of a complex inverse follows from a pointwise lower bound. -/
theorem inv {f : E → ℂ} (hf : EnergyJet f x a b) {δ : ℝ} (hδ : 0 < δ)
    (hδf : δ ≤ ‖f x‖) : EnergyJet (fun z ↦ (f z)⁻¹) x δ⁻¹ (δ⁻¹ ^ 2 * b) := by
  have hn := hδ.trans_le hδf
  have hne := norm_pos_iff.mp hn
  have hh := ((hasFDerivAt_inv hne).restrictScalars ℝ).comp x hf.diff.hasFDerivAt
  have hi := inv_anti₀ hδ hδf
  change HasFDerivAt (fun z ↦ (f z)⁻¹) _ x at hh
  refine ⟨hh.differentiableAt, by simpa only [norm_inv] using hi,?_⟩
  rw [hh.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton,
    norm_neg,norm_inv,norm_pow,← inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hn.le) hi 2) hf.gradient
    (norm_nonneg _) (sq_nonneg _)

end EnergyJet

/-- Differentiating a first normal component costs one more Fréchet derivative. -/
theorem normal_component_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) {u : E} (hu : ‖u‖ ≤ 1) :
    EnergyJet (fun z ↦ fderiv ℝ f z u) x ‖fderiv ℝ f x‖ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  refine ⟨he.differentiableAt, ((fderiv ℝ f x).le_opNorm u).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu),?_⟩
  rw [he.fderiv]
  simp only [ContinuousLinearMap.comp_zero,zero_add]
  have hD : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [← hD]
  apply ContinuousLinearMap.opNorm_le_bound ((fderiv ℝ (fderiv ℝ f) x).flip u) (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))
  intro v
  exact (((fderiv ℝ (fderiv ℝ f) x v).le_opNorm u).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)).trans ((fderiv ℝ (fderiv ℝ f) x).le_opNorm v)

/-- Vortex derivatives of order at most two with regularized inverse-radius decay. -/
theorem lift_vortex_jets_two {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ i ≤ 2, ∀ y : ℝ²,
      ‖iteratedFDeriv ℝ i (GLSolvability.vortex w) y‖ ≤ C * (max 1 ‖y‖)⁻¹ ^ i := by
  obtain ⟨A,hA,hAw⟩ := ProfileUpdate.vortex_jets hw 2
  have hc (i : ℕ) : Continuous (iteratedFDeriv ℝ i (GLSolvability.vortex w)) :=
    hw.toGL.contDiff_vortex.continuous_iteratedFDeriv (by simp)
  choose C hC using fun i : ℕ ↦
    (isCompact_closedBall (0 : ℝ²) (3 : ℝ)).exists_bound_of_continuousOn (hc i).continuousOn
  let M := max 0 (max (C 0) (max (C 1) (C 2)))
  refine ⟨max A (9 * M),hA.trans (le_max_left _ _),?_⟩
  intro i hi y
  have hM : 0 ≤ M := le_max_left _ _
  have hr : 0 < max 1 ‖y‖ := zero_lt_one.trans_le (le_max_left _ _)
  by_cases hy : 3 < ‖y‖
  · rw [max_eq_right (by linarith : 1 ≤ ‖y‖)]
    refine (hAw i hi y hy).trans ?_
    have he : (1 + ‖y‖) ^ (0 - (i : ℝ)) = (1 + ‖y‖)⁻¹ ^ i := by
      rw [zero_sub,Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]
    rw [he]
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by linarith) (by linarith)) _) (by positivity) (hA.trans (le_max_left _ _))
  · have hy' : ‖y‖ ≤ 3 := le_of_not_gt hy
    have hCi : C i ≤ M := by
      interval_cases i <;> dsimp only [M] <;> exact le_max_of_le_right (by simp)
    have hpow : (max 1 ‖y‖) ^ i ≤ 9 := by
      have hh := pow_le_pow_left₀ hr.le (max_le (by norm_num) hy') i
      exact hh.trans (by interval_cases i <;> norm_num)
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hr _)).2
    exact (mul_le_mul ((hC i y (mem_closedBall_zero_iff.mpr hy')).trans hCi) hpow
      (by positivity) hM).trans (by rw [mul_comm]; exact le_max_right _ _)

end GPFilament.LiftSize

end
