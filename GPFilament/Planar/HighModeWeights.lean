/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Source
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import GLSolvability.Proof.Profile.Estimates

/-! # Weights for the high modes and their logarithmic derivatives -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace GPFilament.HighMode

/-- Two continuous derivatives on the positive half-line. -/
def Smooth (f : ℝ → ℝ) : Prop := ContDiffOn ℝ 2 f (Ioi 0)

theorem Smooth.hasDeriv {f : ℝ → ℝ} (hf : Smooth f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt f (deriv f r) r :=
  ((hf.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by decide)).hasDerivAt

theorem Smooth.hasDerivDeriv {f : ℝ → ℝ} (hf : Smooth f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv f) (deriv (deriv f) r) r := by
  have h : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi le_rfl
  exact ((h.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by decide)).hasDerivAt

theorem Smooth.continuousOn {f : ℝ → ℝ} (hf : Smooth f) : ContinuousOn f (Ioi 0) :=
  ContDiffOn.continuousOn hf

private theorem secondDeriv_mul {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (f * g)) r =
      deriv (deriv f) r * g r + 2 * deriv f r * deriv g r + f r * deriv (deriv g) r := by
  have he : deriv (f * g) =ᶠ[𝓝 r] deriv f * g + f * deriv g := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using ((hf.hasDeriv hs).mul (hg.hasDeriv hs)).deriv
  rw [he.deriv_eq, (((hf.hasDerivDeriv hr).mul (hg.hasDeriv hr)).add
    ((hf.hasDeriv hr).mul (hg.hasDerivDeriv hr))).deriv]
  ring

/-- Bounds for the logarithmic derivatives, written without division by the weight. -/
structure ScaledBounds (a b : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : Smooth f
  pos : ∀ r > 0, 0 < f r
  first : ∀ r > 0, |r * deriv f r| ≤ a * f r
  second : ∀ r > 0, |r ^ 2 * deriv (deriv f) r| ≤ b * f r

theorem ScaledBounds.mul {a b c d : ℝ} {f g : ℝ → ℝ}
    (hf : ScaledBounds a b f) (hg : ScaledBounds c d g) :
    ScaledBounds (a + c) (b + 2 * a * c + d) (f * g) := by
  refine ⟨ContDiffOn.mul hf.smooth hg.smooth, fun r hr => mul_pos (hf.pos r hr) (hg.pos r hr),
    fun r hr => ?_, fun r hr => ?_⟩
  · rw [((hf.smooth.hasDeriv hr).mul (hg.smooth.hasDeriv hr)).deriv]
    simp only [Pi.mul_apply]
    rw [show r * (deriv f r * g r + f r * deriv g r) =
      (r * deriv f r) * g r + f r * (r * deriv g r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (r * deriv f r), abs_mul (f r), abs_of_pos (hf.pos r hr), abs_of_pos (hg.pos r hr)]
    exact (add_le_add (mul_le_mul_of_nonneg_right (hf.first r hr) (hg.pos r hr).le)
      (mul_le_mul_of_nonneg_left (hg.first r hr) (hf.pos r hr).le)).trans_eq (by ring)
  · rw [secondDeriv_mul hf.smooth hg.smooth hr]
    simp only [Pi.mul_apply]
    rw [show r ^ 2 * (deriv (deriv f) r * g r + 2 * deriv f r * deriv g r +
        f r * deriv (deriv g) r) =
      ((r ^ 2 * deriv (deriv f) r) * g r + 2 * ((r * deriv f r) * (r * deriv g r))) +
        f r * (r ^ 2 * deriv (deriv g) r) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul (r ^ 2 * deriv (deriv f) r) (g r), abs_mul (2 : ℝ),
      abs_mul (r * deriv f r) (r * deriv g r), abs_mul (f r),
      abs_of_pos (hf.pos r hr), abs_of_pos (hg.pos r hr),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hfa : 0 ≤ a * f r := (abs_nonneg _).trans (hf.first r hr)
    have hprod := mul_le_mul (hf.first r hr) (hg.first r hr) (abs_nonneg _) hfa
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hf.second r hr) (hg.pos r hr).le)
      (mul_le_mul_of_nonneg_left hprod (by norm_num)))
      (mul_le_mul_of_nonneg_left (hg.second r hr) (hf.pos r hr).le)).trans_eq (by ring)

private theorem shifted_power_bounds {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    ScaledBounds |s| |s * (s - 1)| (fun r => (a + r) ^ s) := by
  let f := fun r : ℝ => (a + r) ^ s
  have hd r (hr : 0 < r) : HasDerivAt f (s * (a + r) ^ (s - 1)) r :=
    (((hasDerivAt_id' r).const_add a).rpow_const (Or.inl (by positivity))).congr_deriv
      (by simp [mul_comm])
  have hd₂ r (hr : 0 < r) :
      HasDerivAt (deriv f) (s * (s - 1) * (a + r) ^ (s - 2)) r := by
    have he : deriv f =ᶠ[𝓝 r] fun y => s * (a + y) ^ (s - 1) := by
      filter_upwards [Ioi_mem_nhds hr] with y hy using (hd y hy).deriv
    refine ((((hasDerivAt_id' r).const_add a).rpow_const (Or.inl (by positivity))).const_mul s
      |>.congr_deriv ?_).congr_of_eventuallyEq he
    rw [show s - 1 - 1 = s - 2 by ring]
    ring
  have hsm : Smooth f := by
    apply ContDiffOn.rpow_const_of_ne (by fun_prop)
    intro r hr
    exact (add_pos_of_nonneg_of_pos ha hr).ne'
  refine ⟨hsm, fun r hr => Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩
  · intro r hr
    have h : 0 < a + r := by positivity
    have hratio : r / (a + r) ≤ 1 := (div_le_one h).mpr (by linarith)
    rw [(hd r hr).deriv, Real.rpow_sub_one h.ne']
    have he : r * (s * ((a + r) ^ s / (a + r))) = s * f r * (r / (a + r)) := by
      dsimp [f]
      ring
    have hfpos : 0 < f r := Real.rpow_pos_of_pos h _
    rw [he, abs_mul (s * f r), abs_mul s, abs_of_pos hfpos,
      abs_of_nonneg (div_nonneg hr.le h.le)]
    exact mul_le_of_le_one_right (by dsimp [f]; positivity) hratio
  · intro r hr
    have h : 0 < a + r := by positivity
    have hratio : r / (a + r) ≤ 1 := (div_le_one h).mpr (by linarith)
    rw [(hd₂ r hr).deriv, show s - 2 = s - 1 - 1 by ring,
      Real.rpow_sub_one h.ne', Real.rpow_sub_one h.ne']
    have he : r ^ 2 * (s * (s - 1) * ((a + r) ^ s / (a + r) / (a + r))) =
        (s * (s - 1)) * f r * (r / (a + r)) ^ 2 := by dsimp [f]; ring
    have hfpos : 0 < f r := Real.rpow_pos_of_pos h _
    rw [he, abs_mul ((s * (s - 1)) * f r), abs_mul (s * (s - 1)) (f r),
      abs_of_pos hfpos, abs_of_nonneg (sq_nonneg (r / (a + r)))]
    exact mul_le_of_le_one_right (by dsimp [f]; positivity) (pow_le_one₀ (by positivity) hratio)

/-- The powers used for the inner and outer endpoint barriers. -/
theorem power_bounds (s : ℝ) : ScaledBounds |s| |s * (s - 1)| (fun r => r ^ s) := by
  simpa only [zero_add] using shifted_power_bounds (a := 0) le_rfl s

/-- Unit order at zero, with the specified power at infinity. -/
def weight (s : ℝ) (r : ℝ) : ℝ := r * (1 + r) ^ (s - 1)

theorem weight_bounds (s : ℝ) :
    ScaledBounds (1 + |s - 1|) (2 * |s - 1| + |(s - 1) * (s - 2)|) (weight s) := by
  have h : ScaledBounds 1 0 (fun r : ℝ => r) := by
    simpa using power_bounds 1
  change ScaledBounds _ _ (fun r => r * (1 + r) ^ (s - 1))
  simpa [Pi.mul_def, show s - 1 - 1 = s - 2 by ring] using
    h.mul (shifted_power_bounds zero_le_one (s - 1))

/-- The factor which transitions from an order-zero to an order-minus-two weight. -/
def damping (a : ℝ) (r : ℝ) : ℝ := (1 + a * r ^ 2)⁻¹

theorem damping_bounds {a : ℝ} (ha : 0 ≤ a) : ScaledBounds 2 10 (damping a) := by
  let D := fun r : ℝ => 1 + a * r ^ 2
  have hD (r : ℝ) : 0 < D r := by dsimp [D]; linarith [mul_nonneg ha (sq_nonneg r)]
  have hd r : HasDerivAt D (2 * a * r) r := by
    convert (((hasDerivAt_id' r).pow 2).const_mul a).const_add 1 using 1
    ring
  have hd₁ r : HasDerivAt (damping a) (-(2 * a * r) / D r ^ 2) r := (hd r).inv (hD r).ne'
  have hd₂ r : HasDerivAt (deriv (damping a))
      (8 * a ^ 2 * r ^ 2 / D r ^ 3 - 2 * a / D r ^ 2) r := by
    rw [show deriv (damping a) = fun r => -(2 * a * r) / D r ^ 2 from funext fun r => (hd₁ r).deriv]
    have hn : HasDerivAt (fun s => -(2 * a * s)) (-(2 * a)) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (2 * a)).fun_neg
    have hds : HasDerivAt (fun s => D s ^ 2) (2 * D r * (2 * a * r)) r := (hd r).pow 2 |>.congr_deriv (by ring)
    convert hn.fun_div hds (pow_pos (hD r) 2).ne' using 1
    field_simp [(hD r).ne']
    ring
  have hs : Smooth (damping a) :=
    ((by fun_prop : ContDiff ℝ 2 D).contDiffOn.inv fun r _ => (hD r).ne')
  refine ⟨hs, fun r _ => inv_pos.mpr (hD r), ?_, ?_⟩
  · intro r _
    let t := a * r ^ 2 / D r
    have ht : 0 ≤ t := div_nonneg (by positivity) (hD r).le
    have ht₁ : t ≤ 1 := (div_le_one (hD r)).mpr (by dsimp [D]; linarith)
    rw [(hd₁ r).deriv]
    have he : r * (-(2 * a * r) / D r ^ 2) = -(2 * t * damping a r) := by
      change _ = -(2 * t * (D r)⁻¹)
      dsimp [t]
      field_simp [(hD r).ne']
    have hpos : 0 ≤ damping a r := (inv_pos.mpr (hD r)).le
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ = (2 * damping a r) * t := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht₁
  · intro r _
    let t := a * r ^ 2 / D r
    have ht : 0 ≤ t := div_nonneg (by positivity) (hD r).le
    have ht₁ : t ≤ 1 := (div_le_one (hD r)).mpr (by dsimp [D]; linarith)
    rw [(hd₂ r).deriv]
    have he : r ^ 2 * (8 * a ^ 2 * r ^ 2 / D r ^ 3 - 2 * a / D r ^ 2) =
        (8 * t ^ 2 - 2 * t) * damping a r := by
      change _ = (8 * t ^ 2 - 2 * t) * (D r)⁻¹
      dsimp [t]
      field_simp [(hD r).ne']
    have hpos : 0 ≤ damping a r := (inv_pos.mpr (hD r)).le
    rw [he, abs_mul, abs_of_nonneg hpos]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) hpos
    rw [abs_of_nonneg (by positivity : 0 ≤ 8 * t ^ 2), abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    nlinarith [pow_le_one₀ ht ht₁ (n := 2)]

/-- The radial drift after multiplying the equation by the squared radius. -/
def drift (w : ℝ → ℝ) (r : ℝ) : ℝ := 1 + 2 * r * (deriv w r / w r)

/-- The differential part of either row of the scaled radial system. -/
def diffusion (w f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * deriv (deriv f) r + drift w r * (r * deriv f r)

theorem drift_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    0 ≤ drift w r ∧ drift w r ≤ 3 := by
  have h₀ := hw.toGL.logDeriv_pos hr
  have h₁ := hw.toGL.logDeriv_lt_inv hr
  unfold drift
  refine ⟨by positivity, ?_⟩
  have h := mul_lt_mul_of_pos_left h₁ hr
  rw [one_div, mul_inv_cancel₀ hr.ne'] at h
  nlinarith

theorem diffusion_le {w f : ℝ → ℝ} (hw : IsVortexProfile w) {a b r : ℝ}
    (hf : ScaledBounds a b f) (hr : 0 < r) :
    diffusion w f r ≤ (b + 3 * a) * f r := by
  obtain ⟨h₀, h₁⟩ := drift_bounds hw hr
  have hfirst := (le_abs_self _).trans (hf.first r hr)
  have hsecond := (le_abs_self _).trans (hf.second r hr)
  unfold diffusion
  calc
    _ ≤ b * f r + 3 * (a * f r) :=
      add_le_add hsecond
        ((mul_le_mul_of_nonneg_left hfirst h₀).trans
          (mul_le_mul_of_nonneg_right h₁ ((abs_nonneg _).trans (hf.first r hr))))
    _ = _ := by ring

theorem diffusion_add {w f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g)
    {r : ℝ} (hr : 0 < r) : diffusion w (f + g) r = diffusion w f r + diffusion w g r := by
  have he : deriv (f + g) =ᶠ[𝓝 r] deriv f + deriv g := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using ((hf.hasDeriv hs).add (hg.hasDeriv hs)).deriv
  rw [diffusion, he.deriv_eq, ((hf.hasDerivDeriv hr).add (hg.hasDerivDeriv hr)).deriv,
    ((hf.hasDeriv hr).add (hg.hasDeriv hr)).deriv]
  unfold diffusion
  ring

theorem diffusion_const_mul {w f : ℝ → ℝ} (c : ℝ) (hf : Smooth f) {r : ℝ} (hr : 0 < r) :
    diffusion w (fun s => c * f s) r = c * diffusion w f r := by
  have he : deriv (fun s => c * f s) =ᶠ[𝓝 r] fun s => c * deriv f s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using ((hf.hasDeriv hs).const_mul c).deriv
  rw [diffusion, he.deriv_eq, ((hf.hasDerivDeriv hr).const_mul c).deriv, ((hf.hasDeriv hr).const_mul c).deriv]
  unfold diffusion
  ring

end GPFilament.HighMode
