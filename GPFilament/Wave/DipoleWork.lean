/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleSignal
import all GPFilament.Wave.Global
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.DipoleBalance

/-! # The spatial work identity after removal of spatial cutoffs -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)
local notation "ω" => decayWeight 2

private def workCut (n : ℕ) (x : ℝ³) : ℝ :=
  GPFilament.cutoff (((n:ℝ)+1)⁻¹ • x)

private theorem workCut_smooth (n : ℕ) : ContDiff ℝ ∞ (workCut n) :=
  GPFilament.cutoff.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ³ ↦ ((n:ℝ)+1)⁻¹ • x))

private theorem workCut_compact (n : ℕ) : HasCompactSupport (workCut n) := by
  let R := (n:ℝ)+1
  have hR : 0 < R := by dsimp [R]; positivity
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : ℝ³) (2*R)) isClosed_closedBall
  intro x hx
  have hx' : 2*R < ‖x‖ := lt_of_not_ge (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))
  exact GPFilament.spatialCutoff_zero (R := R) (p := (x,0)) hR hx'

private theorem workCut_eventual (x : ℝ³) :
    ∀ᶠ n in atTop, workCut n x = 1 ∧ fderiv ℝ (workCut n) x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  let R := (n:ℝ)+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hNR : ‖x‖ < R := by
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [R]
    linarith
  have he : workCut n =ᶠ[𝓝 x] 1 := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hNR] with y hy
    exact GPFilament.spatialCutoff_one (R := R) (p := (y,0)) hR hy
  exact ⟨he.eq_of_nhds,he.fderiv_eq.trans (by simp)⟩

private theorem workCut_derivative : ∃ K ≥ 0, ∀ n x v, ‖v‖ ≤ 1 →
    ‖fderiv ℝ (workCut n) x v‖ ≤ K * decayWeight 1 x := by
  have hs : HasCompactSupport (fderiv ℝ (GPFilament.cutoff : ℝ³ → ℝ)) :=
    GPFilament.cutoff.hasCompactSupport.fderiv ℝ
  have hcutSmooth : ContDiff ℝ ∞ (GPFilament.cutoff : ℝ³ → ℝ) := GPFilament.cutoff.contDiff
  have hc : Continuous (fderiv ℝ (GPFilament.cutoff : ℝ³ → ℝ)) := hcutSmooth.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨3*K,by positivity,fun n x v hv ↦ ?_⟩
  let R := (n:ℝ)+1
  have hR : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  by_cases hx : ‖x‖ ≤ 2*R
  · have hM' (y : ℝ³) : ‖fderiv ℝ (GPFilament.cutoff : ℝ³ → ℝ) y‖ ≤ K := by
      by_cases hy : y ∈ tsupport (fderiv ℝ (GPFilament.cutoff : ℝ³ → ℝ))
      · exact (hM y hy).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
        exact hK
    have hcomp := ((hcutSmooth.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv
    change fderiv ℝ (workCut n) x = _ at hcomp
    rw [hcomp]
    change ‖fderiv ℝ (GPFilament.cutoff : ℝ³ → ℝ) (R⁻¹ • x) (R⁻¹ • v)‖ ≤ _
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)]
    have hh := ((fderiv ℝ (GPFilament.cutoff : ℝ³ → ℝ) (R⁻¹ • x)).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hM' _))
    have hbr : bracket x ≤ 3*R := (bracket_le_one_add_norm x).trans (by linarith)
    refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR₀.le)).trans ?_
    unfold decayWeight
    rw [pow_one]
    rw [mul_comm R⁻¹ K,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hR₀ (bracket_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left hbr hK]
  · have he : workCut n =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)] with y hy
      exact GPFilament.spatialCutoff_zero (R := R) (p := (y,0)) hR₀ hy
    rw [he.fderiv_eq,fderiv_zero]
    change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg (by positivity) (decayWeight_pos _ _).le

private theorem divergence_work {f : Fin 3 → ℝ³ → ℝ} {g : ℝ³ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ContDiff ℝ ∞ g)
    {A B D : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hfB : ∀ i x, ‖f i x‖ ≤ A*ω x) (hgB : ∀ x, ‖g x‖ ≤ B*decayWeight 1 x)
    (hgD : ∀ i x, ‖fderiv ℝ g x (e i)‖ ≤ D*ω x)
    (hdiv : HasCompactSupport (fun x ↦ ∑ i, fderiv ℝ (f i) x (e i))) :
    (∫ x, ∑ i, f i x * fderiv ℝ g x (e i)) =
      -(∫ x, (∑ i, fderiv ℝ (f i) x (e i)) * g x) := by
  obtain ⟨K,hK,hcut⟩ := workCut_derivative
  let L (n : ℕ) (x : ℝ³) := ∑ i, f i x * fderiv ℝ (workCut n*g) x (e i)
  let R (n : ℕ) (x : ℝ³) := (∑ i, fderiv ℝ (f i) x (e i)) * (workCut n*g) x
  have hbal (n : ℕ) : (∫ x, L n x) = -(∫ x, R n x) := by
    have hc : ContDiff ℝ ∞ (workCut n*g) := (workCut_smooth n).mul hg
    have hs : HasCompactSupport (workCut n*g) := (workCut_compact n).mul_right
    have hi₁ (i : Fin 3) : Integrable (fun x ↦ fderiv ℝ (f i) x (e i)*(workCut n*g) x) :=
      (((smooth_direction (hf i) _).continuous).mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left
    have hi₂ (i : Fin 3) : Integrable (fun x ↦ f i x * fderiv ℝ (workCut n*g) x (e i)) :=
      ((hf i).continuous.mul (smooth_direction hc _).continuous).integrable_of_hasCompactSupport
        (directional_compact hs _).mul_left
    have hh (i : Fin 3) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e i)
      (hi₁ i) (hi₂ i) (((hf i).continuous.mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ ↦ (hf i).differentiable (by simp) x) (fun x _ ↦ hc.differentiable (by simp) x)
    simp only [L,R,Finset.sum_mul,integral_finsetSum Finset.univ (fun i _ ↦ hi₁ i),
      integral_finsetSum Finset.univ (fun i _ ↦ hi₂ i)]
    simp_rw [hh,Finset.sum_neg_distrib]
  have hcutB (n : ℕ) (x : ℝ³) : ‖workCut n x‖ ≤ 1 := by
    exact (abs_of_nonneg (GPFilament.cutoff.nonneg)).trans_le (GPFilament.cutoff.le_one)
  have he (n : ℕ) (x : ℝ³) (i : Fin 3) :
      fderiv ℝ (workCut n*g) x (e i) =
        workCut n x * fderiv ℝ g x (e i) + fderiv ℝ (workCut n) x (e i) * g x := by
    rw [fderiv_mul ((workCut_smooth n).differentiable (by simp) x) (hg.differentiable (by simp) x)]
    change workCut n x * fderiv ℝ g x (e i) + g x * fderiv ℝ (workCut n) x (e i) = _
    ring
  have hL (n : ℕ) (x : ℝ³) : ‖L n x‖ ≤ 3*(A*(D+K*B))*ω x^2 := by
    have hD' (i : Fin 3) : ‖fderiv ℝ (workCut n*g) x (e i)‖ ≤ (D+K*B)*ω x := by
      have hv : ‖(e i : ℝ³)‖ ≤ 1 := by simp [EuclideanSpace.single,PiLp.norm_single]
      rw [he]
      have h₁ : ‖workCut n x * fderiv ℝ g x (e i)‖ ≤ D*ω x := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hcutB n x)).trans (hgD i x)
      have h₂ : ‖fderiv ℝ (workCut n) x (e i) * g x‖ ≤ K*B*ω x := by
        rw [norm_mul]
        exact (mul_le_mul (hcut n x _ hv) (hgB x) (norm_nonneg _)
          (mul_nonneg hK (decayWeight_pos _ _).le)).trans_eq (by
            unfold decayWeight
            rw [pow_one,← inv_pow]
            ring)
      exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, (A*(D+K*B))*ω x^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact (mul_le_mul (hfB i x) (hD' i) (norm_nonneg _) (mul_nonneg hA (decayWeight_pos _ _).le)).trans_eq (by ring)
      _ = _ := by simp; ring
  have hR (n : ℕ) (x : ℝ³) : ‖R n x‖ ≤ ‖(∑ i, fderiv ℝ (f i) x (e i))*g x‖ := by
    change ‖(∑ i, fderiv ℝ (f i) x (e i)) * (workCut n x * g x)‖ ≤ _
    rw [← mul_left_comm, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcutB n x)
  have hLt : Tendsto (fun n ↦ ∫ x, L n x) atTop
      (𝓝 (∫ x, ∑ i, f i x * fderiv ℝ g x (e i))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun x ↦ 3*(A*(D+K*B))*ω x^2)
    · exact .of_forall fun n ↦ (continuous_finsetSum _ fun i _ ↦
        (hf i).continuous.mul (smooth_direction ((workCut_smooth n).mul hg) _).continuous).aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall (hL n)
    · exact decayWeight_sq_integrable.const_mul _
    · exact .of_forall fun x ↦ by
        apply tendsto_const_nhds.congr'
        filter_upwards [workCut_eventual x] with n hn
        simp [L,he,hn.1,hn.2]
  have hRt : Tendsto (fun n ↦ ∫ x, R n x) atTop
      (𝓝 (∫ x, (∑ i, fderiv ℝ (f i) x (e i))*g x)) := by
    have hc : Continuous (fun x ↦ ∑ i, fderiv ℝ (f i) x (e i)) :=
      continuous_finsetSum _ fun i _ ↦ (smooth_direction (hf i) _).continuous
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun x ↦ ‖(∑ i, fderiv ℝ (f i) x (e i))*g x‖)
    · exact .of_forall fun n ↦ (hc.mul ((workCut_smooth n).continuous.mul hg.continuous)).aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall (hR n)
    · exact ((hc.mul hg.continuous).integrable_of_hasCompactSupport hdiv.mul_right).norm
    · exact .of_forall fun x ↦ by
        apply tendsto_const_nhds.congr'
        filter_upwards [workCut_eventual x] with n hn
        simp [R,hn.1]
  exact tendsto_nhds_unique hLt (hRt.neg.congr' (.of_forall fun n ↦ (hbal n).symm))

end GPFilament.Wave

end
