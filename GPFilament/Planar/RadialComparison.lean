/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.HighModeWeights
import GLSolvability.Proof.Profile.Monotone
import GLSolvability.Preliminaries.Analysis.ODE.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exterior comparison for the massive radial equation -/

@[expose] public section

open Set Filter Asymptotics MeasureTheory
open scoped Topology Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament

open HighMode

/-- The drift coefficient of the scalar radial equation. -/
def radialDrift (w : ℝ → ℝ) (r : ℝ) : ℝ := r⁻¹ + 2 * (deriv w r / w r)

/-- The massive radial operator. -/
def radialMassive (w u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + radialDrift w r * deriv u r - 2 * w r ^ 2 * u r

private theorem scale_radialMassive (w u : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * radialMassive w u r = diffusion w u r - 2 * w r ^ 2 * r ^ 2 * u r := by
  unfold radialMassive diffusion radialDrift drift
  field_simp [hr.ne']

private theorem radialMassive_add {w u v : ℝ → ℝ} (hu : Smooth u) (hv : Smooth v) {r : ℝ} (hr : 0 < r) :
    radialMassive w (u + v) r = radialMassive w u r + radialMassive w v r := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [mul_add, scale_radialMassive w _ hr, scale_radialMassive w u hr, scale_radialMassive w v hr,
    diffusion_add hu hv hr, Pi.add_apply]
  ring

private theorem radialMassive_const_mul {w u : ℝ → ℝ} (hu : Smooth u) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    radialMassive w (fun s => c * u s) r = c * radialMassive w u r := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [mul_left_comm (r ^ 2), scale_radialMassive w _ hr, scale_radialMassive w u hr,
    diffusion_const_mul c hu hr]
  ring

private theorem exists_massive_barrier_of_scaledBounds {w P : ℝ → ℝ} (hw : IsVortexProfile w)
    {a b : ℝ} (hP : ScaledBounds a b P) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r →
      radialMassive w P r ≤ -(w 1 ^ 2) * P r := by
  let ω := w 1 ^ 2
  let B := max 0 (b + 3 * a)
  have hω : 0 < ω := sq_pos_of_pos (hw.pos one_pos)
  let R := max 1 (Real.sqrt (B / ω))
  refine ⟨R, le_max_left .., fun r hr => ?_⟩
  have hr₁ := (le_max_left (1 : ℝ) _).trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hbw : B ≤ ω * r ^ 2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (B / ω)) ((le_max_right 1 _).trans hr) 2
    rw [Real.sq_sqrt (div_nonneg (le_max_left ..) hω.le)] at hh
    exact (div_le_iff₀ hω).mp hh |>.trans_eq (by ring)
  have hw₁ := hw.toGL.strictMonoOn.monotoneOn (show (1 : ℝ) ∈ Ici 0 by norm_num) hr₀.le hr₁
  have hw₂ : ω ≤ w r ^ 2 := pow_le_pow_left₀ (hw.pos one_pos).le hw₁ 2
  have hT := (hP.pos r hr₀).le
  have hD := (diffusion_le hw hP hr₀).trans (mul_le_mul_of_nonneg_right (le_max_right 0 (b + 3 * a)) hT)
  have hB := mul_le_mul_of_nonneg_right hbw hT
  have hw' := mul_le_mul_of_nonneg_right hw₂ (mul_nonneg (sq_nonneg r) hT)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr₀)
  rw [scale_radialMassive w _ hr₀]
  change diffusion w P r - 2 * w r ^ 2 * r ^ 2 * P r ≤ r ^ 2 * (-ω * P r)
  change diffusion w P r ≤ B * P r at hD
  linarith

private theorem radialMassive_compare {w u v : ℝ → ℝ} (hw : IsVortexProfile w)
    (hu : Smooth u) (hv : Smooth v) {a b : ℝ} (ha : 0 < a)
    (hL : ∀ r ∈ Ioo a b, radialMassive w v r ≤ radialMassive w u r)
    (hl : u a ≤ v a) (hr : u b ≤ v b) :
    ∀ r ∈ Icc a b, u r ≤ v r := by
  have hs : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  have hβ : ContinuousOn (radialDrift w) (Icc a b) := by
    unfold radialDrift
    have hc := hw.toGL.contDiffOn_logDeriv.continuousOn.mono hs
    exact (continuousOn_id.inv₀ (fun _ hx => (hs hx).ne')).add (continuousOn_const.mul hc)
  let γ := fun r => -2 * w r ^ 2
  have hγ : ContinuousOn γ (Icc a b) :=
    continuousOn_const.mul ((hw.contDiffOn.continuousOn.mono hs).pow 2)
  have hγ₀ : ∀ r ∈ Icc a b, γ r ≤ 0 := fun r _ =>
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg (w r))
  have hi {r : ℝ} (hr : r ∈ Ioo a b) : 0 < r := ha.trans hr.1
  refine le_of_secondOrder_comparison hβ hγ hγ₀ (hu.continuousOn.mono hs)
    (fun _ h => (hu.hasDeriv (hi h)).differentiableAt) (fun _ h => (hu.hasDerivDeriv (hi h)).differentiableAt)
    (hv.continuousOn.mono hs) (fun _ h => (hv.hasDeriv (hi h)).differentiableAt)
    (fun _ h => (hv.hasDerivDeriv (hi h)).differentiableAt) ?_ hl hr
  intro r hr
  unfold radialMassive at hL
  simpa only [γ, neg_mul, sub_eq_add_neg, mul_assoc] using hL r hr

private theorem exists_radial_massive_bound_of_scaledBounds {w P : ℝ → ℝ} (hw : IsVortexProfile w)
    {a b : ℝ} (hP : ScaledBounds a b P) (d : ℝ) :
    ∃ (R C : ℝ), 1 ≤ R ∧ 0 ≤ C ∧ ∀ {u : ℝ → ℝ} {A : ℝ}, Smooth u → 0 ≤ A →
      u =O[atTop] (fun r => r ^ d) → |u R| ≤ A →
      (∀ r, R ≤ r → |radialMassive w u r| ≤ A * P r) →
      ∀ r, R ≤ r → |u r| ≤ C * A * P r := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_massive_barrier_of_scaledBounds hw hP
  obtain ⟨R₂, hR₂, h₂⟩ := exists_massive_barrier_of_scaledBounds hw (power_bounds (d + 1))
  let R := max R₁ R₂
  let ω := w 1 ^ 2
  let C := max ω⁻¹ (P R)⁻¹
  have hω : 0 < ω := sq_pos_of_pos (hw.pos one_pos)
  have hR : 1 ≤ R := hR₁.trans (le_max_left ..)
  have hR₀ := zero_lt_one.trans_le hR
  have hC : 0 ≤ C := (inv_nonneg.mpr hω.le).trans (le_max_left ..)
  refine ⟨R, C, hR, hC, fun {u A} hu hA hgrowth hboundary hforcing r hr => ?_⟩
  let Q := fun t : ℝ => t ^ (d + 1)
  have hQ : Smooth Q := (power_bounds (d + 1)).smooth
  have hCB : 1 ≤ C * P R := by
    calc
      1 = (P R)⁻¹ * P R := (inv_mul_cancel₀ (hP.pos R hR₀).ne').symm
      _ ≤ C * P R := mul_le_mul_of_nonneg_right (le_max_right ..) (hP.pos R hR₀).le
  have hCω : 1 ≤ C * ω := by
    calc
      1 = ω⁻¹ * ω := (inv_mul_cancel₀ hω.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) hω.le
  have hmain t (ht : R ≤ t) : (C * A) * radialMassive w P t ≤ -(A * P t) := by
    have h := mul_le_mul_of_nonneg_left (h₁ t ((le_max_left ..).trans ht)) (mul_nonneg hC hA)
    have hpos : 0 ≤ A * P t := mul_nonneg hA (hP.pos t (hR₀.trans_le ht)).le
    have h' := mul_le_mul_of_nonneg_right hCω hpos
    change C * A * radialMassive w P t ≤ C * A * (-ω * P t) at h
    linarith
  have hpert (ε : ℝ) (hε : 0 < ε) : |u r| ≤ C * A * P r + ε * Q r := by
    let V := (fun t => (C * A) * P t) + fun t => ε * Q t
    have hV₁ : Smooth (fun t => (C * A) * P t) := ContDiffOn.const_smul (C * A) hP.smooth
    have hV₂ : Smooth (fun t => ε * Q t) := ContDiffOn.const_smul ε hQ
    have hV : Smooth V := ContDiffOn.add hV₁ hV₂
    have hVL t (ht : R ≤ t) : radialMassive w V t ≤ -|radialMassive w u t| := by
      have ht₀ := hR₀.trans_le ht
      dsimp only [V]
      rw [radialMassive_add hV₁ hV₂ ht₀, radialMassive_const_mul hP.smooth _ ht₀, radialMassive_const_mul hQ _ ht₀]
      have h := h₂ t ((le_max_right ..).trans ht)
      have h' : radialMassive w Q t ≤ 0 := h.trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (Real.rpow_nonneg ht₀.le _))
      linarith [hmain t ht, hforcing t ht, mul_nonpos_of_nonneg_of_nonpos hε.le h']
    obtain ⟨D, hD⟩ := hgrowth.bound
    have hE : ∀ᶠ t : ℝ in atTop, r < t ∧ |u t| ≤ ε * Q t := by
      filter_upwards [hD, eventually_gt_atTop (max r (|D| / ε))] with t hd ht
      have hrt := (le_max_left r _).trans_lt ht
      have ht₀ := hR₀.trans_le (hr.trans hrt.le)
      have hsmall := (div_le_iff₀ hε).mp ((le_max_right r (|D| / ε)).trans ht.le)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht₀.le _)] at hd
      refine ⟨hrt, hd.trans ?_⟩
      change D * t ^ d ≤ ε * t ^ (d + 1)
      rw [Real.rpow_add_one ht₀.ne']
      have hD' := (le_abs_self D).trans hsmall
      nlinarith [mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg ht₀.le d)]
    obtain ⟨b, hrb, hb⟩ := hE.exists
    have hVR : |u R| ≤ V R := by
      change |u R| ≤ C * A * P R + ε * Q R
      have h := le_mul_of_one_le_left hA hCB
      have hQ₀ : 0 ≤ Q R := Real.rpow_nonneg hR₀.le _
      linarith [mul_nonneg hε.le hQ₀]
    have hVb : |u b| ≤ V b := by
      change |u b| ≤ C * A * P b + ε * Q b
      exact hb.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC hA)
        (hP.pos b (hR₀.trans_le (hr.trans hrb.le))).le))
    have hplus := radialMassive_compare hw hu hV hR₀
      (fun t ht => (hVL t ht.1.le).trans (neg_abs_le _))
      ((le_abs_self _).trans hVR) ((le_abs_self _).trans hVb) r ⟨hr, hrb.le⟩
    have hneg : Smooth (fun t => (-1) * u t) := ContDiffOn.const_smul (-1 : ℝ) hu
    have hminus := radialMassive_compare hw hneg hV hR₀ (fun t ht => by
      rw [radialMassive_const_mul hu (-1) (hR₀.trans ht.1), neg_one_mul]
      exact (hVL t ht.1.le).trans (neg_le_neg (le_abs_self _)))
      (by simpa only [neg_one_mul] using (neg_le_abs (u R)).trans hVR)
      (by simpa only [neg_one_mul] using (neg_le_abs (u b)).trans hVb) r ⟨hr, hrb.le⟩
    change |u r| ≤ V r
    exact abs_le.mpr ⟨neg_le.mp (by simpa only [neg_one_mul] using hminus), hplus⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / (Q r + 1)
  have hQr : 0 ≤ Q r := Real.rpow_nonneg (hR₀.trans_le hr).le _
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hlim : ε * Q r ≤ δ := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact (hpert ε hε).trans (add_le_add_right hlim _)

/-- A massive radial solution with polynomial growth inherits the exterior power of its forcing. -/
theorem exists_radial_massive_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (s d : ℝ) :
    ∃ (R C : ℝ), 1 ≤ R ∧ 0 ≤ C ∧ ∀ {u : ℝ → ℝ} {A : ℝ}, Smooth u → 0 ≤ A →
      u =O[atTop] (fun r => r ^ d) → |u R| ≤ A →
      (∀ r, R ≤ r → |radialMassive w u r| ≤ A * r ^ s) →
      ∀ r, R ≤ r → |u r| ≤ C * A * r ^ s :=
  exists_radial_massive_bound_of_scaledBounds hw (power_bounds s) d

private theorem log_factor_scaledBounds : ScaledBounds 1 1 (fun r => 1 + Real.log (1 + r)) := by
  have hs : Smooth (fun r : ℝ => 1 + Real.log (1 + r)) := by
    refine contDiffOn_const.add ((contDiffOn_const.add contDiffOn_id).log (fun r hr => ?_))
    have h : 0 < r := hr
    exact (show 0 < (1 : ℝ) + r by positivity).ne'
  have hfirst r (hr : 0 < r) := (((hasDerivAt_id' r).const_add (1 : ℝ)).log (by positivity)).const_add (1 : ℝ)
  have hd r (hr : 0 < r) : deriv (fun s : ℝ => 1 + Real.log (1 + s)) r = (1 + r)⁻¹ := by
    simpa [one_div] using (hfirst r hr).deriv
  refine ⟨hs, fun r hr => by have := Real.log_nonneg (show 1 ≤ 1 + r by linarith); linarith, ?_, ?_⟩
  · intro r hr
    rw [hd r hr, one_mul, ← div_eq_mul_inv, abs_of_nonneg (by positivity)]
    have h := (div_le_one (show 0 < 1 + r by positivity)).mpr (show r ≤ 1 + r by linarith)
    linarith [Real.log_nonneg (show 1 ≤ 1 + r by linarith)]
  · intro r hr
    have he : deriv (fun s : ℝ => 1 + Real.log (1 + s)) =ᶠ[𝓝 r] fun s => (1 + s)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s h using hd s h
    have hh : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-1 / (1 + r) ^ 2) r :=
      ((hasDerivAt_id' r).const_add (1 : ℝ)).inv (show (1 : ℝ) + r ≠ 0 by positivity)
    rw [he.deriv_eq, hh.deriv, one_mul]
    simp only [neg_div, mul_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 * (1 / (1 + r) ^ 2))]
    rw [show r ^ 2 * (1 / (1 + r) ^ 2) = (r / (1 + r)) ^ 2 by rw [div_pow]; ring]
    have h := (div_le_one (show 0 < 1 + r by positivity)).mpr (show r ≤ 1 + r by linarith)
    exact (pow_le_one₀ (by positivity) h).trans (by linarith [Real.log_nonneg (show 1 ≤ 1 + r by linarith)])

/-- The massive comparison also preserves a squared logarithmic factor in the exterior weight. -/
theorem exists_radial_massive_log_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (s d : ℝ) :
    ∃ (R C : ℝ), 1 ≤ R ∧ 0 ≤ C ∧ ∀ {u : ℝ → ℝ} {A : ℝ}, Smooth u → 0 ≤ A →
      u =O[atTop] (fun r => r ^ d) → |u R| ≤ A →
      (∀ r, R ≤ r → |radialMassive w u r| ≤ A * (r ^ s * (1 + Real.log (1 + r)) ^ 2)) →
      ∀ r, R ≤ r → |u r| ≤ C * A * (r ^ s * (1 + Real.log (1 + r)) ^ 2) := by
  simpa only [Pi.mul_def, pow_two] using exists_radial_massive_bound_of_scaledBounds hw
    ((power_bounds s).mul (log_factor_scaledBounds.mul log_factor_scaledBounds)) d

/-- The phase derivative on an interval of length at most its inner radius, estimated by radial flux. -/
theorem radial_phase_deriv_le {w u : ℝ → ℝ} (hw : IsVortexProfile w) (hu : Smooth u)
    {r d U G : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hdr : d ≤ r)
    (hU : ∀ s ∈ Icc r (r + d), |u s| ≤ U)
    (hG : ∀ s ∈ Icc r (r + d), |deriv (deriv u) s + radialDrift w s * deriv u s| ≤ G) :
    |deriv u r| ≤ (4 * U / d + 2 * G * d) / w 1 ^ 2 := by
  have hr₀ := zero_lt_one.trans_le hr
  have hsub : Icc r (r + d) ⊆ Ioi 0 := fun _ h => hr₀.trans_le h.1
  have hfcont := hu.continuousOn.mono hsub
  obtain ⟨t, ht, hte⟩ := exists_deriv_eq_slope u (show r < r + d by linarith) hfcont
    (fun s hs => (hu.hasDeriv (hr₀.trans hs.1)).differentiableAt.differentiableWithinAt)
  have ht₀ := hr₀.trans ht.1
  have hderiv : |deriv u t| ≤ 2 * U / d := by
    rw [hte, show r + d - r = d by ring, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans ((add_le_add (hU _ ⟨by linarith, le_rfl⟩)
      (hU _ ⟨le_rfl, by linarith⟩)).trans_eq (by ring))) hd.le
  let F := fun s => s * w s ^ 2 * deriv u s
  have hF (s : ℝ) (hs : 0 < s) : HasDerivAt F
      (s * w s ^ 2 * (deriv (deriv u) s + radialDrift w s * deriv u s)) s := by
    have hw' := ((hw.contDiffOn.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    refine (((hasDerivAt_id' s).fun_mul (hw'.pow 2)).fun_mul (hu.hasDerivDeriv hs)).congr_deriv ?_
    simp only [Pi.pow_apply]
    unfold radialDrift
    field_simp [hs.ne', (hw.pos hs).ne']
    ring
  have hW (s : ℝ) (hs : 0 < s) : w s ^ 2 ≤ 1 :=
    pow_le_one₀ (hw.pos hs).le (hw.lt_one hs).le
  have hU₀ := (abs_nonneg _).trans (hU r ⟨le_rfl, by linarith⟩)
  have hG₀ := (abs_nonneg _).trans (hG r ⟨le_rfl, by linarith⟩)
  have hflux : |F t - F r| ≤ 2 * r * G * d :=
    calc
      _ ≤ (2 * r * G) * (t - r) := by
        have hdom (s : ℝ) (hs : s ∈ Icc r t) : ‖deriv F s‖ ≤ 2 * r * G := by
          have hs' : s ∈ Icc r (r + d) := ⟨hs.1, hs.2.trans ht.2.le⟩
          have hs₀ := hr₀.trans_le hs.1
          rw [Real.norm_eq_abs, (hF s hs₀).deriv, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul ((mul_le_of_le_one_right hs₀.le (hW s hs₀)).trans (by linarith [hs'.2]))
            (hG s hs') (abs_nonneg _) (by positivity)
        simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.1)] using
          (convex_Icc r t).norm_image_sub_le_of_norm_deriv_le (f := F)
            (fun s (hs : s ∈ Icc r t) => (hF s (hr₀.trans_le hs.1)).differentiableAt) hdom
            (show r ∈ Icc r t from ⟨le_rfl, ht.1.le⟩) (show t ∈ Icc r t from ⟨ht.1.le, le_rfl⟩)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
  have hFt : |F t| ≤ 4 * r * U / d := by
    unfold F
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul ((mul_le_of_le_one_right ht₀.le (hW t ht₀)).trans (show t ≤ 2 * r by linarith [ht.2]))
      hderiv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hFr : |F r| ≤ (4 * U / d + 2 * G * d) * r := by
    have h := abs_sub (F t) (F t - F r)
    rw [show F t - (F t - F r) = F r by ring] at h
    exact (h.trans (add_le_add hFt hflux)).trans_eq (by ring)
  have hw₁ : w 1 ^ 2 ≤ w r ^ 2 :=
    pow_le_pow_left₀ (hw.pos one_pos).le (hw.toGL.strictMonoOn.monotoneOn (by norm_num : (1 : ℝ) ∈ Ici 0)
      hr₀.le hr) 2
  rw [le_div_iff₀ (sq_pos_of_pos (hw.pos one_pos))]
  apply le_of_mul_le_mul_left _ hr₀
  unfold F at hFr
  rw [abs_mul, abs_of_nonneg (by positivity)] at hFr
  nlinarith [mul_le_mul_of_nonneg_right hw₁ (show 0 ≤ r * |deriv u r| by positivity)]

/-- On a unit radial interval, the solution and its massive forcing control its first derivative. -/
theorem radial_deriv_le {w u : ℝ → ℝ} (hw : IsVortexProfile w) (hu : Smooth u)
    {r U G : ℝ} (hr : 1 ≤ r)
    (hU : ∀ s ∈ Icc r (r + 1), |u s| ≤ U)
    (hG : ∀ s ∈ Icc r (r + 1), |radialMassive w u s| ≤ G) :
    |deriv u r| ≤ (8 * U + 2 * G) / w 1 ^ 2 := by
  have hbound s (hs : s ∈ Icc r (r + 1)) : |deriv (deriv u) s + radialDrift w s * deriv u s| ≤ G + 2 * U := by
    have hs₀ := (zero_lt_one.trans_le hr).trans_le hs.1
    rw [show deriv (deriv u) s + radialDrift w s * deriv u s = radialMassive w u s + 2 * w s ^ 2 * u s by
      unfold radialMassive; ring]
    refine (abs_add_le ..).trans (add_le_add (hG s hs) ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * w s ^ 2)]
    exact mul_le_mul (by nlinarith [pow_le_one₀ (hw.pos hs₀).le (hw.lt_one hs₀).le (n := 2)])
      (hU s hs) (abs_nonneg _) (by norm_num)
  exact (radial_phase_deriv_le hw hu hr one_pos hr hU hbound).trans_eq (by ring)

end GPFilament
