/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.ZeroPhase
import GLSolvability.Preliminaries.Analysis.ODE.MaximumPrinciple
import GLSolvability.Proof.ModeZero.Nondegeneracy

/-! # The amplitude in mode zero by comparison -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology

noncomputable section

namespace GPFilament

open PlanarIntegral

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def drift (w : ℝ → ℝ) (r : ℝ) : ℝ := r⁻¹ + 2 * (deriv w r / w r)

private def massive (w v : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv v) r + drift w r * deriv v r - 2 * w r ^ 2 * v r

private def Twice (v : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → DifferentiableAt ℝ v r ∧ DifferentiableAt ℝ (deriv v) r

private theorem Twice.add {u v : ℝ → ℝ} (hu : Twice u) (hv : Twice v) : Twice (u + v) := by
  intro r hr
  have he : deriv (u + v) =ᶠ[𝓝 r] deriv u + deriv v := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_add (hu s hs).1 (hv s hs).1
  exact ⟨(hu r hr).1.add (hv r hr).1, ((hu r hr).2.add (hv r hr).2).congr_of_eventuallyEq he⟩

private theorem Twice.const_mul (c : ℝ) {v : ℝ → ℝ} (hv : Twice v) : Twice (fun r => c * v r) := by
  intro r hr
  have he : deriv (fun s => c * v s) =ᶠ[𝓝 r] fun s => c * deriv v s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_const_mul c (hv s hs).1
  exact ⟨(hv r hr).1.const_mul c, ((hv r hr).2.const_mul c).congr_of_eventuallyEq he⟩

private theorem massive_add {w u v : ℝ → ℝ} (hu : Twice u) (hv : Twice v) {r : ℝ} (hr : 0 < r) :
    massive w (u + v) r = massive w u r + massive w v r := by
  have he : deriv (u + v) =ᶠ[𝓝 r] deriv u + deriv v := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_add (hu s hs).1 (hv s hs).1
  unfold massive
  rw [he.deriv_eq, deriv_add (hu r hr).2 (hv r hr).2, deriv_add (hu r hr).1 (hv r hr).1]
  simp only [Pi.add_apply]
  ring

private theorem massive_const_mul {w v : ℝ → ℝ} (c : ℝ) (hv : Twice v) {r : ℝ} (hr : 0 < r) :
    massive w (fun s => c * v s) r = c * massive w v r := by
  have he : deriv (fun s => c * v s) =ᶠ[𝓝 r] fun s => c * deriv v s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_const_mul c (hv s hs).1
  unfold massive
  rw [he.deriv_eq, deriv_const_mul _ (hv r hr).2, deriv_const_mul _ (hv r hr).1]
  ring

private theorem drift_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    r⁻¹ ≤ drift w r ∧ drift w r ≤ 3 * r⁻¹ := by
  have h₀ := hw.toGL.logDeriv_pos hr
  have h₁ := hw.toGL.logDeriv_lt_inv hr
  simp only [one_div] at h₁
  unfold drift
  constructor <;> linarith

private theorem massive_comparison {w u v : ℝ → ℝ} (hw : IsVortexProfile w)
    (hu : Twice u) (hv : Twice v) {a b : ℝ} (ha : 0 < a) (hle : ∀ s ∈ Ioo a b, massive w v s ≤ massive w u s)
    (h₁ : u a ≤ v a) (h₂ : u b ≤ v b) :
    ∀ r ∈ Icc a b, u r ≤ v r := by
  have hpos : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  have hcw := hw.continuousOn.mono (hpos.trans Ioi_subset_Ici_self)
  have hc' : ContinuousOn (deriv w) (Icc a b) :=
    ((hw.contDiffOn.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).continuousOn).mono hpos
  have hc : ContinuousOn (drift w) (Icc a b) :=
    (continuousOn_id.inv₀ (fun _ hx => (hpos hx).ne')).add
      ((hc'.div hcw fun _ hx => (hw.pos (hpos hx)).ne').const_mul 2)
  exact le_of_secondOrder_comparison hc ((hcw.pow 2).const_mul (-2))
    (fun s _ => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg (w s)))
    (fun s hs => (hu s (hpos hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (hu s (ha.trans hs.1)).1) (fun s hs => (hu s (ha.trans hs.1)).2)
    (fun s hs => (hv s (hpos hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (hv s (ha.trans hs.1)).1) (fun s hs => (hv s (ha.trans hs.1)).2)
    (fun s hs => by simpa [massive, sub_eq_add_neg, neg_mul, mul_assoc] using hle s hs) h₁ h₂

private theorem exists_massive_barriers {w : ℝ → ℝ} (hw : IsVortexProfile w) (q : ℝ) :
    ∃ S D : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ Twice S ∧ Twice D ∧
      (∀ r : ℝ, 0 < r → 0 ≤ S r ∧ r ^ 2 ≤ D r ∧ massive w D r ≤ 0 ∧ S r ≤ C * (1 + r) ^ q) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → massive w S r ≤ -r⁻¹) ∧
      (∀ r : ℝ, 1 ≤ r → massive w S r ≤ -(r ^ q)) := by
  let c := w 1
  have hc : 0 < c := hw.pos one_pos
  have hwc (r : ℝ) (hr : 1 ≤ r) : c ≤ w r :=
    hw.toGL.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hr)) hr
  let d₀ := min (1 / 2) c
  have hd₀ : 0 < d₀ := lt_min (by norm_num) hc
  have hd₀₁ : d₀ ≤ 1 / 2 := min_le_left _ _
  have hd₀c : d₀ ≤ c := min_le_right _ _
  let E := fun r : ℝ => Real.exp (-(d₀ * r))
  have hE (r : ℝ) : HasDerivAt E (-d₀ * E r) r := by
    simpa [E, mul_comm] using (((hasDerivAt_id' r).const_mul d₀).neg.exp)
  have hE₂ (r : ℝ) : HasDerivAt (deriv E) (d₀ ^ 2 * E r) r := by
    have he : deriv E = (fun s => -d₀ * E s) := funext fun s => (hE s).deriv
    rw [he]
    convert (hE r).const_mul (-d₀) using 1
    ring
  have hEt : Twice E := fun r _ => ⟨(hE r).differentiableAt, (hE₂ r).differentiableAt⟩
  have hEL (r : ℝ) : massive w E r = (d₀ ^ 2 - d₀ * drift w r - 2 * w r ^ 2) * E r := by
    rw [massive, (hE r).deriv, (hE₂ r).deriv]
    ring
  have hEinner (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      massive w E r ≤ -(d₀ * Real.exp (-d₀) / 2) * r⁻¹ := by
    have hb := (drift_bounds hw hr).1
    have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
    have h₀ : d₀ ^ 2 - d₀ * drift w r - 2 * w r ^ 2 ≤ -(d₀ / 2 * r⁻¹) := by
      nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr hb), mul_nonneg hd₀.le (sub_nonneg.mpr hi)]
    calc
      _ ≤ -(d₀ / 2 * r⁻¹) * E r := by rw [hEL]; exact mul_le_mul_of_nonneg_right h₀ (by dsimp [E]; positivity)
      _ ≤ -(d₀ / 2 * r⁻¹) * Real.exp (-d₀) := mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr hr1)]))
        (neg_nonpos.mpr (mul_nonneg (by positivity) (inv_nonneg.mpr hr.le)))
      _ = _ := by ring
  have hEouter (r : ℝ) (hr : 1 ≤ r) : massive w E r ≤ -c ^ 2 * E r := by
    have hr0 := zero_lt_one.trans_le hr
    have hb := (inv_nonneg.mpr hr0.le).trans (drift_bounds hw hr0).1
    have h₀ := pow_le_pow_left₀ hd₀.le hd₀c 2
    have h₁ := pow_le_pow_left₀ hc.le (hwc r hr) 2
    rw [hEL]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd₀.le hb]) (by dsimp [E]; positivity)
  have hEneg (r : ℝ) (hr : 0 < r) : massive w E r ≤ 0 := by
    rcases le_total r 1 with h | h
    · exact (hEinner r hr h).trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (inv_nonneg.mpr hr.le))
    · exact (hEouter r h).trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg c)) (Real.exp_pos _).le)
  let a := 1 + (|q * (q - 1)| + 3 * |q|) / c ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha0 := zero_lt_one.trans_le ha
  let P := fun r : ℝ => (a + r) ^ q
  have hP (r : ℝ) (hr : 0 < r) :
      HasDerivAt P (q * (a + r) ^ (q - 1)) r :=
    ((hasDerivAt_id' r).const_add a).rpow_const (Or.inl (by positivity))
      |>.congr_deriv (by simp [mul_comm])
  have hP₂ (r : ℝ) (hr : 0 < r) :
      HasDerivAt (deriv P) (q * (q - 1) * (a + r) ^ (q - 2)) r := by
    have he : deriv P =ᶠ[𝓝 r] fun s => q * (a + s) ^ (q - 1) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using (hP s hs).deriv
    refine ((((hasDerivAt_id' r).const_add a).rpow_const (Or.inl (by positivity))).const_mul q
      |>.congr_deriv ?_).congr_of_eventuallyEq he
    rw [show q - 1 - 1 = q - 2 by ring]
    ring
  have hPt : Twice P := fun r hr => ⟨(hP r hr).differentiableAt, (hP₂ r hr).differentiableAt⟩
  have hPL (r : ℝ) (hr : 0 < r) :
      massive w P r = (q * (q - 1) / (a + r) ^ 2 + drift w r * q / (a + r) - 2 * w r ^ 2) * P r := by
    unfold massive
    rw [(hP r hr).deriv, (hP₂ r hr).deriv]
    have ht : a + r ≠ 0 := by positivity
    dsimp [P]
    rw [show q - 2 = q - 1 - 1 by ring, Real.rpow_sub_one ht, Real.rpow_sub_one ht]
    field_simp
  let B := |q * (q - 1)| + 3 * |q|
  have hB : 0 ≤ B := by positivity
  have hBa : B / a ≤ c ^ 2 := by
    apply (div_le_iff₀ ha0).mpr
    dsimp [a]
    have he : c ^ 2 * (B / c ^ 2) = B := by field_simp [hc.ne']
    linarith [sq_nonneg c]
  have hPLbound (r : ℝ) (hr : 0 < r) :
      massive w P r ≤ (|q * (q - 1)| / a + 3 * |q| / (r * a) - 2 * w r ^ 2) * P r := by
    have hrA : a ≤ a + r := by linarith
    have hA2 : a ≤ (a + r) ^ 2 := hrA.trans (le_self_pow₀ (ha.trans hrA) (by decide : 2 ≠ 0))
    have hb := drift_bounds hw hr
    rw [hPL r hr]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right (add_le_add ?_ ?_) _) (by dsimp [P]; positivity)
    · exact (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) ha0 hA2)
    · have hbn := (inv_nonneg.mpr hr.le).trans hb.1
      calc
        _ ≤ (3 * r⁻¹ * |q|) / a := by
          apply (div_le_div_of_nonneg_right _ (by positivity : 0 ≤ a + r)).trans
          · exact div_le_div_of_nonneg_left (by positivity) ha0 hrA
          · exact (mul_le_mul_of_nonneg_left (le_abs_self q) hbn).trans
              (mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
        _ = _ := by field_simp
  have hPLlarge (r : ℝ) (hr : 1 ≤ r) : massive w P r ≤ -c ^ 2 * P r := by
    have hr0 := zero_lt_one.trans_le hr
    refine (hPLbound r hr0).trans (mul_le_mul_of_nonneg_right ?_ (by dsimp [P]; positivity))
    have h₂ : 3 * |q| / (r * a) ≤ 3 * |q| / a :=
      div_le_div_of_nonneg_left (by positivity) ha0 (le_mul_of_one_le_left ha0.le hr)
    have h₃ := pow_le_pow_left₀ hc.le (hwc r hr) 2
    dsimp [B] at hBa
    rw [add_div] at hBa
    linarith
  let M := max (a ^ q) ((a + 1) ^ q)
  have hM : 0 ≤ M := (Real.rpow_nonneg ha0.le q).trans (le_max_left _ _)
  have hPLsmall (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : massive w P r ≤ B * M * r⁻¹ := by
    have hPM : P r ≤ M := by
      rcases le_total 0 q with hq | hq
      · exact (Real.rpow_le_rpow (by positivity) (show a + r ≤ a + 1 by linarith) hq).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha0 (show a ≤ a + r by linarith) hq).trans (le_max_left _ _)
    have hcoef : |q * (q - 1)| / a + 3 * |q| / (r * a) - 2 * w r ^ 2 ≤ B * r⁻¹ := by
      have h₁ := div_le_self (abs_nonneg (q * (q - 1))) ha
      have h₂ : 3 * |q| / (r * a) ≤ 3 * |q| / r :=
        div_le_div_of_nonneg_left (by positivity) hr (le_mul_of_one_le_right hr.le ha)
      have h₃ := le_mul_of_one_le_right (abs_nonneg (q * (q - 1))) ((one_le_inv₀ hr).mpr hr1)
      dsimp [B]
      rw [add_mul]
      linarith [sq_nonneg (w r), show 3 * |q| / r = (3 * |q|) * r⁻¹ by ring]
    calc
      _ ≤ (B * r⁻¹) * P r := (hPLbound r hr).trans (mul_le_mul_of_nonneg_right hcoef (by dsimp [P]; positivity))
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPM (mul_nonneg hB (inv_nonneg.mpr hr.le))).trans_eq (by ring)
  let d := d₀ * Real.exp (-d₀) / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let U := fun r : ℝ => r ^ 2
  have hUt : Twice U := by
    have h : ContDiff ℝ 2 U := by dsimp [U]; fun_prop
    intro r _
    have hdU : ContDiff ℝ 1 (deriv U) := h.deriv'
    exact ⟨h.differentiable (by decide) r, hdU.differentiable (by decide) r⟩
  have hUL (r : ℝ) (hr : 0 < r) : massive w U r ≤ 8 - 2 * w r ^ 2 * r ^ 2 := by
    have he : deriv U = fun s : ℝ => 2 * s := by
      funext s
      simp [U]
    rw [massive, he]
    have h₂ := ((hasDerivAt_id' r).const_mul 2).deriv
    simp only [mul_one] at h₂
    rw [h₂]
    have h := mul_le_mul_of_nonneg_right (drift_bounds hw hr).2 (show 0 ≤ 2 * r by positivity)
    have heq : 3 * r⁻¹ * (2 * r) = 6 := by field_simp; norm_num
    rw [heq] at h
    dsimp [U]
    linarith
  let R := 1 + 2 / c
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hULneg (r : ℝ) (hr : R ≤ r) : massive w U r ≤ 0 := by
    have hr1 := hR.trans hr
    have hp : 2 ≤ w r * r := by
      have hr' : 2 / c ≤ r := by dsimp [R] at hr; linarith
      exact ((div_le_iff₀ hc).mp hr').trans (by nlinarith [mul_nonneg (sub_nonneg.mpr (hwc r hr1)) (zero_le_one.trans hr1)])
    exact (hUL r (zero_lt_one.trans_le hr1)).trans (by nlinarith [sq_nonneg (w r * r - 2)])
  let e := min d (c ^ 2 * E R)
  have he : 0 < e := lt_min hd (by dsimp [E]; positivity)
  have hE_R (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : massive w E r ≤ -e := by
    rcases le_total r 1 with h | h
    · have hi := (one_le_inv₀ hr).mpr h
      have h₀ := hEinner r hr h
      change massive w E r ≤ -d * r⁻¹ at h₀
      exact h₀.trans (by nlinarith [min_le_left d (c ^ 2 * E R)])
    · have hm : E R ≤ E r := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr hrR)])
      exact (hEouter r h).trans (by
        have hmin : e ≤ c ^ 2 * E R := min_le_right _ _
        simpa only [neg_mul] using neg_le_neg (hmin.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg c))))
  let pressure := (B * M + 1) / d
  let scale := (a + 1) ^ |q| / c ^ 2
  have hpressure : 0 ≤ pressure := by positivity
  have hscale : 1 / c ^ 2 ≤ scale := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact Real.one_le_rpow (by linarith) (abs_nonneg _)
  have hscale0 : 0 ≤ scale := (div_nonneg zero_le_one (sq_nonneg _)).trans hscale
  let S := fun r => scale * P r + (scale * pressure) * E r
  let D := fun r => U r + (8 / e) * E r
  have hSt : Twice S := (hPt.const_mul scale).add (hEt.const_mul (scale * pressure))
  have hDt : Twice D := hUt.add (hEt.const_mul (8 / e))
  have hSL r (hr : 0 < r) :
      massive w S r = scale * massive w P r + (scale * pressure) * massive w E r := by
    exact (massive_add (hPt.const_mul scale) (hEt.const_mul _) hr).trans
      (by rw [massive_const_mul _ hPt hr, massive_const_mul _ hEt hr])
  have hscale1 : 1 ≤ scale :=
    ((one_le_div (sq_pos_of_pos hc)).mpr (pow_le_one₀ hc.le (hw.lt_one one_pos).le)).trans hscale
  obtain ⟨Q, hQ, hrat⟩ := exists_power_ratio_bound (-q) hd₀
  let V := (a + 1) ^ |q|
  have hcomp (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (hxy : x ≤ (a + 1) * y) (hyx : y ≤ (a + 1) * x) : x ^ q ≤ V * y ^ q := by
    rcases le_total 0 q with hq | hq
    · refine (Real.rpow_le_rpow hx.le hxy hq).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hy.le]
      simp [V, abs_of_nonneg hq]
    · have h := Real.rpow_le_rpow hy.le hyx (neg_nonneg.mpr hq)
      rw [Real.mul_rpow (by positivity) hx.le, Real.rpow_neg hy.le, Real.rpow_neg hx.le] at h
      have hxq := Real.rpow_pos_of_pos hx q
      have hyq := Real.rpow_pos_of_pos hy q
      rw [← div_eq_mul_inv, le_div_iff₀ hxq, inv_mul_eq_div, div_le_iff₀ hyq] at h
      simpa only [V, abs_of_nonpos hq] using h
  refine ⟨S, D, scale * V + (scale * pressure) * Q * Real.exp d₀, by positivity, hSt, hDt,
    fun r hr => ⟨by dsimp [S, P, E]; positivity,
      le_add_of_nonneg_right (by dsimp [E]; positivity), ?_, ?_⟩, ?_, ?_⟩
  · have hDL : massive w D r = massive w U r + (8 / e) * massive w E r := by
      exact (massive_add hUt (hEt.const_mul _) hr).trans (by rw [massive_const_mul _ hEt hr])
    rw [hDL]
    rcases le_total r R with h | h
    · have htop : 8 - 2 * w r ^ 2 * r ^ 2 ≤ 8 :=
        sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg r))
      exact (add_le_add ((hUL r hr).trans htop)
        (mul_le_mul_of_nonneg_left (hE_R r hr h) (by positivity))).trans_eq (by field_simp; norm_num)
    · exact add_nonpos (hULneg r h) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hEneg r hr))
  · have hPbound : P r ≤ V * (1 + r) ^ q := hcomp _ _ (by positivity) (by positivity)
      (by nlinarith [mul_nonneg ha0.le hr.le])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hr.le, sq_nonneg a])
    have hEbound : E r ≤ Q * Real.exp d₀ * (1 + r) ^ q := by
      have h := hrat 1 (1 + r) le_rfl (by linarith)
      rw [Real.one_rpow, mul_one, add_sub_cancel_left, abs_of_pos hr] at h
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + r), ← one_div,
        div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + r) q)] at h
      dsimp [E]
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        1 ≤ Q * Real.exp (d₀ * r) * (1 + r) ^ q := h
        _ ≤ _ := by
          have hex := Real.one_le_exp hd₀.le
          calc
            _ ≤ Q * Real.exp (d₀ * r) * (1 + r) ^ q * Real.exp d₀ :=
              le_mul_of_one_le_right (by positivity) hex
            _ = _ := by ring
    calc
      _ ≤ scale * (V * (1 + r) ^ q) + (scale * pressure) * (Q * Real.exp d₀ * (1 + r) ^ q) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hPbound hscale0)
          (mul_le_mul_of_nonneg_left hEbound (by positivity))
      _ = _ := by ring
  · intro r hr hr1
    rw [hSL r hr]
    calc
      _ ≤ scale * (B * M * r⁻¹) + (scale * pressure) * (-d * r⁻¹) :=
        add_le_add (mul_le_mul_of_nonneg_left (hPLsmall r hr hr1) hscale0)
          (mul_le_mul_of_nonneg_left (hEinner r hr hr1) (by positivity))
      _ = -(scale * r⁻¹) := by dsimp [pressure]; field_simp; ring
      _ ≤ _ := neg_le_neg (le_mul_of_one_le_left (inv_nonneg.mpr hr.le) hscale1)
  · intro r hr
    have hr0 := zero_lt_one.trans_le hr
    have hp : r ^ q ≤ V * P r := hcomp _ _ hr0 (by positivity)
      (by nlinarith [mul_nonneg ha0.le (show 0 ≤ a + r by positivity)])
      (by nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hr)])
    rw [hSL r hr0]
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ scale * pressure by positivity) (hEneg r hr0)
    calc
      _ ≤ scale * (-c ^ 2 * P r) := by linarith [mul_le_mul_of_nonneg_left (hPLlarge r hr) hscale0]
      _ = -(V * P r) := by dsimp [scale, V]; field_simp [hc.ne']
      _ ≤ _ := neg_le_neg hp

/-- Scalar massive estimates for a regular zero mode. -/
theorem zero_massive_estimate {w : ℝ → ℝ} (hw : IsVortexProfile w) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ} {f u u' : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f →
      IsRegularMode w 0 1 f u u' → ∀ r, 0 < r → |u r 1| ≤ C * A * (1 + r) ^ q := by
  obtain ⟨S, D, C, hC, hSt, hDt, hS, hSin, hSout⟩ := exists_massive_barriers hw q
  obtain ⟨z, z', hz, hzpos, _, b, hb, hzb, _⟩ := hw.toGL.exists_modeZero_decaying_pos
  have hzd : ∀ r > 0, deriv z r = z' r := fun r hr => (hz r hr).1.deriv
  have hzd' (r : ℝ) (hr : 0 < r) : deriv (deriv z) r = deriv z' r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with s hs using hzd s hs
  have hzt : Twice z := fun r hr => ⟨(hz r hr).1.differentiableAt, by
    refine (hz r hr).2.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs using hzd s hs⟩
  have hzL r (hr : 0 < r) : massive w z r = 0 := by
    rw [massive, hzd r hr, hzd' r hr, (hz r hr).2.deriv, drift]
    ring
  refine ⟨C, hC, fun {p f u u' A} hf hu r hr => ?_⟩
  let U := fun r => u r 1
  have hA := hf.nonneg
  have hUd (s : ℝ) (hs : 0 < s) : HasDerivAt U (u' s 1) s :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hu.solution s hs).1
  have hUd' (s : ℝ) (hs : 0 < s) : HasDerivAt (deriv U)
      (f s 1 + 2 * w s ^ 2 * U s - drift w s * u' s 1) s := by
    have he := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hu.solution s hs).2
    refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [GLSolvability.modeCoupling_apply, U, drift]
      field_simp [hs.ne']
      ring
    · filter_upwards [Ioi_mem_nhds hs] with t ht using (hUd t ht).deriv
  have hUt : Twice U := fun s hs => ⟨(hUd s hs).differentiableAt, (hUd' s hs).differentiableAt⟩
  have hUL s (hs : 0 < s) : massive w U s = f s 1 := by rw [massive, (hUd s hs).deriv, (hUd' s hs).deriv]; ring
  have hproj {l : Filter ℝ} : U =O[l] u :=
    isBigO_of_le _ fun s => by rw [Real.norm_eq_abs]; exact EuclideanSpace.abs_apply_le_norm _ _
  obtain ⟨B, hB⟩ := (hproj.trans hu.infinity).bound
  obtain ⟨M, hM⟩ := (hproj.trans hu.origin).bound
  have hMass s (hs : 0 < s) : massive w (fun x => A * S x) s ≤ -|f s 1| := by
    rw [massive_const_mul _ hSt hs]
    rcases le_total s 1 with h | h
    · have hh := hf.abs_inner 1 ⟨hs, h⟩
      rw [div_eq_mul_inv] at hh
      exact (mul_le_mul_of_nonneg_left (hSin s hs h) hA).trans (by nlinarith)
    · exact (mul_le_mul_of_nonneg_left (hSout s h) hA).trans (by linarith [(hf.outer s h).2])
  have hcomp (η : ℝ) (hη : 0 < η) : |U r| ≤ A * S r + η * (D r + z r) := by
    let V := (fun x => A * S x) + (fun x => η * (D + z) x)
    have hVt : Twice V := (hSt.const_mul A).add ((hDt.add hzt).const_mul η)
    have hVL s (hs : 0 < s) : massive w V s ≤ -|f s 1| := by
      rw [show V = (fun x => A * S x) + (fun x => η * (D + z) x) from rfl,
        massive_add (hSt.const_mul A) ((hDt.add hzt).const_mul η) hs,
        massive_const_mul η (hDt.add hzt) hs, massive_add hDt hzt hs, hzL s hs, add_zero]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hη.le (hS s hs).2.2.1) |>.trans (hMass s hs)
    have hor : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < r ∧ |U s| ≤ V s := by
      have hl := hzb.eventually (lt_mem_nhds (half_lt_self hb))
      have ht : 0 < min r (η * (b / 2) / (|M| + 1)) := by positivity
      filter_upwards [hM, hl, Ioo_mem_nhdsGT ht] with s hm hzsmall hs
      have hs0 : 0 < s := hs.1
      have hsη := (hs.2.trans_le (min_le_right _ _)).le
      have hMz : M * s ≤ η * (s ^ 2 * z s) := by
        have h₁ := (le_div_iff₀ (show 0 < |M| + 1 by positivity)).mp hsη
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self M)) hs0.le,
          mul_le_mul_of_nonneg_left hzsmall.le hη.le]
      rw [Real.norm_eq_abs, norm_inv, Real.norm_of_nonneg hs0.le] at hm
      refine ⟨hs0, hs.2.trans_le (min_le_left _ _), hm.trans ?_⟩
      have hbnd : M * s⁻¹ ≤ η * z s := by
        rw [← div_eq_mul_inv]
        apply (div_le_iff₀ hs0).mpr
        apply le_of_mul_le_mul_left _ hs0
        nlinarith
      exact hbnd.trans (by
        dsimp [V]
        nlinarith [mul_nonneg hA (hS s hs0).1,
          mul_nonneg hη.le ((sq_nonneg s).trans (hS s hs0).2.1)])
    have hinf : ∀ᶠ s in atTop, r < s ∧ |U s| ≤ V s := by
      filter_upwards [hB, eventually_gt_atTop (max r (max 1 (B / η)))] with s hbs hs
      have hrs := (le_max_left r _).trans_lt hs
      have hs0 := hr.trans hrs
      have hBη : B / η ≤ s :=
        ((le_max_right 1 _).trans (le_max_right r _)).trans hs.le
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hs0.le] at hbs
      refine ⟨hrs, hbs.trans ?_⟩
      dsimp [V]
      have h₁ := (div_le_iff₀ hη).mp hBη
      have h₂ := mul_le_mul_of_nonneg_left (hS s hs0).2.1 hη.le
      nlinarith [mul_nonneg hA (hS s hs0).1, mul_nonneg hη.le (hzpos s hs0).le,
        mul_le_mul_of_nonneg_right h₁ hs0.le]
    obtain ⟨a, ha, har, haV⟩ := hor.exists
    obtain ⟨b, hrb, hbV⟩ := hinf.exists
    have hab₁ : U a ≤ V a := (le_abs_self _).trans haV
    have hab₂ : U b ≤ V b := (le_abs_self _).trans hbV
    refine abs_le.mpr ⟨?_, massive_comparison hw hUt hVt ha (fun s hs => by
      rw [hUL s (ha.trans hs.1)]
      exact (hVL s (ha.trans hs.1)).trans (neg_abs_le _)) hab₁ hab₂ r ⟨har.le, hrb.le⟩⟩
    have hneg : (fun s => -U s) = fun s => (-1) * U s := by funext s; ring
    have hnt : Twice (fun s => -U s) := hneg.symm ▸ hUt.const_mul (-1)
    have hcmp := massive_comparison hw hnt hVt ha (fun s hs => by
      rw [hneg, massive_const_mul _ hUt (ha.trans hs.1), hUL s (ha.trans hs.1), neg_one_mul]
      exact (hVL s (ha.trans hs.1)).trans (neg_le_neg (le_abs_self _))) ((neg_le_abs _).trans haV)
      ((neg_le_abs _).trans hbV) r ⟨har.le, hrb.le⟩
    exact neg_le.mp hcmp
  have hmain : |U r| ≤ A * S r := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hP : 0 ≤ D r + z r := add_nonneg ((sq_nonneg r).trans (hS r hr).2.1) (hzpos r hr).le
    let η := ε / (D r + z r + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    have hle : η * (D r + z r) ≤ ε := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    exact (hcomp η hη).trans (add_le_add_right hle _)
  exact hmain.trans ((mul_le_mul_of_nonneg_left (hS r hr).2.2.2 hA).trans_eq (by ring))

end GPFilament
