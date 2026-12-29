/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.HighTail
import GLSolvability.Preliminaries.Analysis.ODE.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exterior comparison for nonzero angular modes -/

@[expose] public noncomputable section

open Set Filter Asymptotics
open scoped ContDiff Topology Real ENat

namespace GPFilament.Matching

def modeLog (r : ℝ) : ℝ := 3 + Real.log r

def exteriorWeight (r : ℝ) : ℝ := r⁻¹ * modeLog r ^ 2

def eulerMode (k : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + r⁻¹ * deriv u r - k^2 / r^2 * u r

theorem exteriorWeight_smooth : ContDiffOn ℝ ∞ exteriorWeight (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ modeLog (Ioi 0) :=
    contDiffOn_const.add (Real.contDiffOn_log.mono (fun _ hx ↦ hx.ne'))
  have hi : ContDiffOn ℝ ∞ (fun r : ℝ ↦ r⁻¹) (Ioi 0) :=
    (contDiffOn_id (s := Ioi (0:ℝ))).inv (fun s hx ↦ (show 0 < s from hx).ne')
  exact hi.mul (h.pow 2)

private theorem exteriorWeight_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt exteriorWeight ((2*modeLog r - modeLog r^2) / r^2) r := by
  have hlog : HasDerivAt modeLog r⁻¹ r := (Real.hasDerivAt_log hr.ne').const_add _
  have h := (hasDerivAt_inv hr.ne').mul (hlog.pow 2)
  apply h.congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hr.ne']
  ring

private theorem exteriorWeight_deriv_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv exteriorWeight) ((2 * modeLog r^2 - 6 * modeLog r + 2) / r^3) r := by
  have hlog : HasDerivAt modeLog r⁻¹ r := (Real.hasDerivAt_log hr.ne').const_add _
  have h := ((hlog.const_mul 2).sub (hlog.pow 2)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne')
  have he : deriv exteriorWeight =ᶠ[𝓝 r] fun s ↦ (2*modeLog s - modeLog s^2) / s^2 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (exteriorWeight_deriv hs).deriv
  apply (h.congr_of_eventuallyEq he).congr_deriv
  simp only [Pi.pow_apply,Pi.sub_apply,id_eq]
  field_simp [hr.ne']
  ring

theorem eulerMode_weight {k r : ℝ} (hr : 1 ≤ r) :
    eulerMode k exteriorWeight r ≤
      -(r⁻¹^3 * ((k^2 - 1) * modeLog r^2 + modeLog r)) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hl : 3 ≤ modeLog r := by unfold modeLog; linarith [Real.log_nonneg hr]
  rw [eulerMode,(exteriorWeight_deriv hr₀).deriv,(exteriorWeight_deriv_deriv hr₀).deriv]
  unfold exteriorWeight
  have he : (2 * modeLog r ^ 2 - 6 * modeLog r + 2) / r ^ 3 +
      r⁻¹ * ((2 * modeLog r - modeLog r ^ 2) / r ^ 2) -
      k ^ 2 / r ^ 2 * (r⁻¹ * modeLog r ^ 2) =
      r⁻¹^3 * ((1 - k^2) * modeLog r^2 - 4*modeLog r + 2) := by
    field_simp [hr₀.ne']
    ring
  rw [he,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem eulerMode_linear {k r : ℝ} (hk : 1 ≤ k) (hr : 0 < r) :
    eulerMode k id r ≤ 0 := by
  have h : eulerMode k id r = (1-k^2)*r⁻¹ := by
    simp only [eulerMode,deriv_id',deriv_const,zero_add,mul_one,id_eq]
    field_simp [hr.ne']
  rw [h]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

theorem logSquare_littleO : (fun r : ℝ ↦ (1+Real.log r)^2) =o[atTop] id := by
  have h : (fun r : ℝ ↦ (Real.log r)^2) =o[atTop] id := by
    have H := isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)
    have h₁ : (fun r : ℝ ↦ Real.log r ^ (2:ℝ)) = fun r ↦ Real.log r ^ (2:ℕ) :=
      funext fun _ ↦ Real.rpow_two _
    have h₂ : (fun r : ℝ ↦ r ^ (1:ℝ)) = id := funext Real.rpow_one
    rw [h₁,h₂] at H
    exact H
  refine (IsBigO.of_bound 4 ?_).trans_isLittleO h
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

theorem mode_abs_bound {k M : ℝ} (hk : 1 ≤ k) (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : ∀ r > 0, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r)
    (hInf : u =o[atTop] id) (h₁ : |u 1| ≤ M)
    (he : ∀ r ≥ 1, |eulerMode k u r| ≤
      M * r⁻¹^3 * ((k^2 - 1) * modeLog r^2 + modeLog r)) :
    ∀ r ≥ 1, |u r| ≤ M * exteriorWeight r := by
  have hw₁ : 1 ≤ exteriorWeight 1 := by norm_num [exteriorWeight,modeLog]
  have hposw r (hr : 0 < r) : 0 ≤ exteriorWeight r := by unfold exteriorWeight; positivity
  have upper {v : ℝ → ℝ}
      (hv : ∀ r > 0, DifferentiableAt ℝ v r ∧ DifferentiableAt ℝ (deriv v) r)
      (hvInf : v =o[atTop] id)
      (hv₁ : v 1 ≤ M)
      (hLv : ∀ r ≥ 1, -(M*r⁻¹^3*((k^2-1)*modeLog r^2+modeLog r)) ≤ eulerMode k v r)
      (r : ℝ) (hr : 1 ≤ r) : v r ≤ M * exteriorWeight r := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let η := ε / r
    have hr₀ := zero_lt_one.trans_le hr
    have hη : 0 < η := div_pos hε hr₀
    obtain ⟨S,hS,hvS⟩ := ((eventually_ge_atTop r).and (hvInf.bound hη)).exists
    have hS₁ := hr.trans hS
    let B : ℝ → ℝ := fun s ↦ M * exteriorWeight s + η * s
    have hB : ContDiffOn ℝ 2 B (Ioi 0) :=
      (contDiffOn_const.mul (exteriorWeight_smooth.of_le (by simp : (2:ℕ∞ω) ≤ ∞))).add
        (contDiffOn_const.mul contDiffOn_id)
    have hsub : Icc (1:ℝ) S ⊆ Ioi 0 := fun _ h ↦ zero_lt_one.trans_le h.1
    have hL (s : ℝ) (hs : 0 < s) : eulerMode k B s =
        M * eulerMode k exteriorWeight s + η * eulerMode k id s := by
      have ha (t : ℝ) (ht : 0 < t) : deriv B t =
          M * ((2*modeLog t - modeLog t^2)/t^2) + η := by
        exact (((exteriorWeight_deriv ht).const_mul M).add
          ((hasDerivAt_id t).const_mul η)).deriv.trans (by simp)
      have hd : HasDerivAt (deriv B) (M*((2*modeLog s^2-6*modeLog s+2)/s^3)) s := by
        have h := ((exteriorWeight_deriv_deriv hs).const_mul M).add_const η
        apply h.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hs] with t ht
        rw [ha t ht,(exteriorWeight_deriv ht).deriv]
      unfold eulerMode
      rw [hd.deriv,ha s hs,(exteriorWeight_deriv hs).deriv,(exteriorWeight_deriv_deriv hs).deriv,
        deriv_id',deriv_const]
      unfold B
      simp only [id_eq]
      ring
    have hβ : ContinuousOn Inv.inv (Icc (1:ℝ) S) :=
      continuousOn_id.inv₀ (fun _ hs ↦ (hsub hs).ne')
    have hγ : ContinuousOn (fun s : ℝ ↦ -(k^2 / s^2)) (Icc (1:ℝ) S) :=
      (continuousOn_const.div (continuousOn_id.pow 2) (fun _ hs ↦ pow_ne_zero _ (hsub hs).ne')).neg
    have hneg (s : ℝ) (_ : s ∈ Icc (1:ℝ) S) : -(k^2/s^2) ≤ 0 :=
      neg_nonpos.mpr (by positivity)
    have hcomp (s : ℝ) (hs : s ∈ Ioo (1:ℝ) S) : eulerMode k B s ≤ eulerMode k v s := by
      have h := mul_le_mul_of_nonneg_left (eulerMode_weight (k := k) hs.1.le) hM
      have hh := mul_nonpos_of_nonneg_of_nonpos hη.le (eulerMode_linear hk (zero_lt_one.trans hs.1))
      rw [hL s (zero_lt_one.trans hs.1)]
      exact (add_le_add h hh).trans (by simpa only [add_zero,mul_neg,neg_mul,mul_assoc] using hLv s hs.1.le)
    have hl : v 1 ≤ B 1 := by
      have H := le_mul_of_one_le_right hM hw₁
      change v 1 ≤ M * exteriorWeight 1 + η * 1
      linarith
    have hR : v S ≤ B S := by
      have H : v S ≤ η*S := (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hS₁),id_eq] using hvS)
      exact H.trans (le_add_of_nonneg_left (mul_nonneg hM (hposw S (zero_lt_one.trans_le hS₁))))
    have hvc : ContinuousOn v (Ioi 0) := fun s hs ↦ (hv s hs).1.continuousAt.continuousWithinAt
    have H := le_of_secondOrder_comparison hβ hγ hneg (hvc.mono hsub)
      (fun s hs ↦ (hv s (zero_lt_one.trans hs.1)).1)
      (fun s hs ↦ (hv s (zero_lt_one.trans hs.1)).2)
      (hB.continuousOn.mono hsub)
      (fun s hs ↦ ((hB s (zero_lt_one.trans hs.1)).contDiffAt
        (Ioi_mem_nhds (zero_lt_one.trans hs.1))).differentiableAt (by norm_num))
      (fun s hs ↦ ((hB.deriv_of_isOpen isOpen_Ioi (by norm_num : (1:ℕ∞ω)+1 ≤ 2))
        s (zero_lt_one.trans hs.1)).contDiffAt (Ioi_mem_nhds (zero_lt_one.trans hs.1)) |>.differentiableAt (by norm_num))
      (fun s hs ↦ by simpa only [eulerMode,sub_eq_add_neg,neg_mul] using hcomp s hs) hl hR r ⟨hr,hS⟩
    change v r ≤ M * exteriorWeight r + (ε/r)*r at H
    simpa only [div_mul_cancel₀ _ hr₀.ne'] using H
  intro r hr
  have hupper := upper hu hInf ((le_abs_self _).trans h₁)
    (fun s hs ↦ neg_le_of_abs_le (he s hs)) r hr
  have hneg (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ (-u) s ∧
      DifferentiableAt ℝ (deriv (-u)) s := by
    refine ⟨(hu s hs).1.neg,?_⟩
    rw [deriv.neg']
    exact (hu s hs).2.neg
  have hlower := upper (v := -u) hneg hInf.neg_left ((neg_le_abs _).trans h₁) (fun s hs ↦ by
    have H : eulerMode k (-u) s = -eulerMode k u s := by
      unfold eulerMode
      rw [deriv.neg',← show -deriv u = (fun t ↦ -deriv u t) from rfl,deriv.neg]
      simp only [Pi.neg_apply]
      ring
    rw [H]
    exact neg_le_neg ((le_abs_self _).trans (he s hs))) r hr
  exact abs_le.mpr ⟨neg_le.mp hlower,hupper⟩

end GPFilament.Matching

end
