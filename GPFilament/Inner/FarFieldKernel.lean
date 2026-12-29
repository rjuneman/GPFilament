/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngle
public import GPFilament.Curve.AreaBasic
public import GPFilament.Phase.Quantitative

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament

open _root_.GPFilament.Field SolidAngle

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The real phase at a point outside a ball that contains the curve: the ray goes from `x` to infinity in the direction of `x`. -/
def farPhase (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : ℝ := rayPhase L c (‖x‖⁻¹ • x) x

/-- The dipole `-½ A · x / |x|³` of the vector area `A` of the curve. -/
def phaseDipole (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : ℝ := -(1 / 2 : ℝ) * ⟪vectorArea L c, x⟫_ℝ / ‖x‖ ^ 3

namespace FarField

def direction (y : ℝ³) : ℝ³ := ‖y‖⁻¹ • y

theorem direction_smooth : ContDiffOn ℝ ∞ direction ({0}ᶜ : Set ℝ³) := by
  have hn : ContDiffOn ℝ ∞ (norm : ℝ³ → ℝ) ({0}ᶜ : Set ℝ³) :=
    fun y hy ↦ (contDiffAt_norm ℝ (show y ≠ 0 from hy)).contDiffWithinAt
  exact (hn.inv (fun y hy ↦ norm_ne_zero_iff.mpr hy)).smul contDiffOn_id

theorem direction_unit {y : ℝ³} (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  simp [direction, norm_smul, norm_ne_zero_iff.mpr hy]

theorem direction_dot (y : ℝ³) : ⟪y,direction y⟫_ℝ = ‖y‖ := by
  by_cases h : y = 0
  · simp [h]
  · rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr h]

theorem direction_scale {μ : ℝ} (hμ : 0 < μ) (y : ℝ³) :
    direction (μ • y) = direction y := by
  simp [direction, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, smul_smul, hμ.ne']

theorem dot_sub_pos {y a : ℝ³} (h : ‖a‖ < ‖y‖) : 0 < ⟪y-a,direction y⟫_ℝ := by
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg a).trans_lt h))
  have HB := real_inner_le_norm a (direction y)
  rw [direction_unit hy, mul_one] at HB
  rw [inner_sub_left, direction_dot]
  linarith

theorem direction_free {c : ℝ → ℝ³} {y : ℝ³} (h : ∀ s, ‖c s‖ < ‖y‖) :
    IsFreeRay c y (direction y) := by
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg _).trans_lt (h 0)))
  exact ⟨direction_unit hy, fun s ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) (dot_sub_pos (h s))⟩

abbrev Data := ℝ³ × ℝ × ℝ³ × ℝ³

def domain : Set Data := {u | ‖u.2.1 • u.2.2.1‖ < ‖u.1‖}

theorem domain_open : IsOpen domain :=
  isOpen_lt (continuous_snd.fst.smul continuous_snd.snd.fst).norm continuous_fst.norm

def disp (u : Data) : ℝ³ := u.1 - u.2.1 • u.2.2.1
def r (u : Data) : ℝ := ‖u.1‖
def d (u : Data) : ℝ := ‖disp u‖
def t (u : Data) : ℝ := ⟪disp u, direction u.1⟫_ℝ
def numerator (u : Data) : ℝ := (1/2:ℝ) * ⟪cross u.2.2.2 u.2.2.1, direction u.1⟫_ℝ

def model (u : Data) : ℝ := numerator u / (d u * (d u + t u))
def dipModel (u : Data) : ℝ := numerator u / (2 * r u ^ 2)
def remModel (u : Data) : ℝ :=
  -numerator u *
    ((-2 * ⟪u.1,u.2.2.1⟫_ℝ + u.2.1 * ‖u.2.2.1‖^2) *
      (1 + t u / (d u + r u)) - r u * ⟪u.2.2.1,direction u.1⟫_ℝ) /
    ((d u * (d u + t u)) * (2 * r u ^ 2))

theorem domain_pos {u : Data} (hu : u ∈ domain) : 0 < r u ∧ 0 < d u ∧ 0 < t u := by
  change ‖u.2.1 • u.2.2.1‖ < ‖u.1‖ at hu
  refine ⟨(norm_nonneg _).trans_lt hu, norm_pos_iff.mpr ?_, dot_sub_pos hu⟩
  intro h
  exact hu.ne (congrArg norm (sub_eq_zero.mp h)).symm

theorem disp_smooth : ContDiff ℝ ∞ disp := by
  unfold disp
  fun_prop

theorem r_smooth : ContDiffOn ℝ ∞ r domain :=
  fun u hu ↦ ((contDiffAt_norm ℝ (norm_pos_iff.mp (domain_pos hu).1)).comp u
    contDiff_fst.contDiffAt).contDiffWithinAt

theorem d_smooth : ContDiffOn ℝ ∞ d domain :=
  fun _u hu ↦ (disp_smooth.contDiffAt.norm ℝ (norm_pos_iff.mp (domain_pos hu).2.1)).contDiffWithinAt

theorem dir_smooth : ContDiffOn ℝ ∞ (fun u : Data ↦ direction u.1) domain :=
  direction_smooth.comp contDiff_fst.contDiffOn (fun _u hu ↦ norm_pos_iff.mp (domain_pos hu).1)

theorem t_smooth : ContDiffOn ℝ ∞ t domain :=
  disp_smooth.contDiffOn.inner ℝ dir_smooth

theorem cross_smooth : ContDiff ℝ ∞ (fun u : Data ↦ cross u.2.2.2 u.2.2.1) :=
  (cross.contDiff.comp contDiff_snd.snd.snd).clm_apply contDiff_snd.snd.fst

theorem numerator_smooth : ContDiffOn ℝ ∞ numerator domain :=
  contDiffOn_const.mul (cross_smooth.contDiffOn.inner ℝ dir_smooth)

theorem model_smooth : ContDiffOn ℝ ∞ model domain :=
  numerator_smooth.div (d_smooth.mul (d_smooth.add t_smooth))
    (fun _u hu ↦ mul_ne_zero (domain_pos hu).2.1.ne' (add_pos (domain_pos hu).2.1 (domain_pos hu).2.2).ne')

theorem dipModel_smooth : ContDiffOn ℝ ∞ dipModel domain :=
  numerator_smooth.div (contDiffOn_const.mul (r_smooth.pow 2)) (fun u hu ↦ by have := (domain_pos hu).1; positivity)

theorem remModel_smooth : ContDiffOn ℝ ∞ remModel domain := by
  have hsq : ContDiff ℝ ∞ (fun u : Data ↦ ‖u.2.2.1‖^2) :=
    contDiff_snd.snd.fst.norm_sq ℝ
  have hA : ContDiff ℝ ∞ (fun u : Data ↦
      -2 * ⟪u.1,u.2.2.1⟫_ℝ + u.2.1 * ‖u.2.2.1‖^2) :=
    (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd.snd.fst)).add (contDiff_snd.fst.mul hsq)
  have hB := (contDiffOn_const (c := (1:ℝ))).add (t_smooth.div (d_smooth.add r_smooth)
    (fun _u hu ↦ (add_pos (domain_pos hu).2.1 (domain_pos hu).1).ne'))
  exact (numerator_smooth.neg.mul ((hA.contDiffOn.mul hB).sub
    (r_smooth.mul (contDiff_snd.snd.fst.contDiffOn.inner ℝ dir_smooth)))).div
      ((d_smooth.mul (d_smooth.add t_smooth)).mul (contDiffOn_const.mul (r_smooth.pow 2)))
      (fun u hu ↦ by obtain ⟨hr,hd,ht⟩ := domain_pos hu; positivity)

theorem model_sub_eq {u : Data} (hu : u ∈ domain) :
    model u - dipModel u = u.2.1 * remModel u := by
  obtain ⟨hr,hd,ht⟩ := domain_pos hu
  have hT : t u = r u - u.2.1 * ⟪u.2.2.1,direction u.1⟫_ℝ := by
    rw [t,disp,inner_sub_left,real_inner_smul_left,direction_dot]
    rfl
  have hD : d u ^ 2 - r u ^ 2 = u.2.1 * (-2 * ⟪u.1,u.2.2.1⟫_ℝ + u.2.1 * ‖u.2.2.1‖^2) := by
    rw [d,disp,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    dsimp [r]
    ring
  have hpos : 0 < d u + r u := add_pos hd hr
  have hpos' : 0 < d u + t u := add_pos hd ht
  unfold model dipModel remModel
  field_simp [hr.ne', hd.ne', hpos.ne', hpos'.ne']
  linear_combination -numerator u * (d u + r u + t u) * hD -
    numerator u * r u * (d u + r u) * hT

theorem phase_scaled {μ : ℝ} (hμ : 0 < μ) (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) :
    farPhase L c x = μ^2 * ∫ s in (0:ℝ)..L, model (μ • x, μ, c s, deriv c s) := by
  unfold farPhase rayPhase
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change -(1/2:ℝ) * (⟪cross (deriv c s) (x - c s), direction x⟫_ℝ /
    (‖x - c s‖ * (‖x - c s‖ + ⟪x-c s,direction x⟫_ℝ))) = _
  have hx : ⟪cross (deriv c s) x, direction x⟫_ℝ = 0 := by
    rw [direction, real_inner_smul_right, inner_cross_self_right, mul_zero]
  have hD : disp (μ • x, μ, c s, deriv c s) = μ • (x-c s) := (smul_sub μ x (c s)).symm
  simp only [model, numerator, d, t, hD, norm_smul, Real.norm_eq_abs, abs_of_pos hμ,
    direction_scale hμ, real_inner_smul_left, map_sub, inner_sub_left, hx, zero_sub]
  rw [← mul_add, show μ * ‖x-c s‖ * (μ * (‖x-c s‖ + (⟪x,direction x⟫_ℝ - ⟪c s,direction x⟫_ℝ))) =
    μ^2 * (‖x-c s‖ * (‖x-c s‖ + (⟪x,direction x⟫_ℝ - ⟪c s,direction x⟫_ℝ))) by ring]
  simp only [← mul_div_assoc]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hμ.ne')]
  ring

theorem dip_scaled {μ : ℝ} (hμ : 0 < μ) (L : ℝ) (c : ℝ → ℝ³) (hc : ContDiff ℝ ∞ c) (x : ℝ³) :
    phaseDipole L c x = μ^2 * ∫ s in (0:ℝ)..L, dipModel (μ • x, μ, c s, deriv c s) := by
  let f (s : ℝ) := cross (c s) (deriv c s)
  let A : ℝ³ →L[ℝ] ℝ := innerSL ℝ x
  have hf : Continuous f :=
    (cross.continuous.comp hc.continuous).clm_apply (hc.continuous_deriv (by simp))
  have hi := A.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) (0:ℝ) L)
  have he : ⟪(∫ s in (0:ℝ)..L, f s),x⟫_ℝ = ∫ s in (0:ℝ)..L, ⟪f s,x⟫_ℝ := by
    simpa [A, real_inner_comm x] using hi.symm
  unfold phaseDipole vectorArea
  change -(1/2:ℝ) * ⟪(1/2:ℝ) • (∫ s in (0:ℝ)..L, f s),x⟫_ℝ / ‖x‖^3 = _
  rw [real_inner_smul_left, he]
  have hm (s : ℝ) : μ^2 * dipModel (μ • x, μ, c s, deriv c s) =
      (-(1/2:ℝ) * (1/2:ℝ) / ‖x‖^3) * ⟪f s,x⟫_ℝ := by
    dsimp only [dipModel, numerator, r, Prod.fst, Prod.snd]
    rw [direction_scale hμ, norm_smul, Real.norm_eq_abs, abs_of_pos hμ,
      Field.cross_flip (deriv c s) (c s), direction, real_inner_smul_right, inner_neg_left]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [hμ.ne', norm_ne_zero_iff.mpr hx]
      rfl
  calc
    _ = (-(1/2:ℝ) * (1/2:ℝ) / ‖x‖^3) * ∫ s in (0:ℝ)..L, ⟪f s,x⟫_ℝ := by ring
    _ = ∫ s in (0:ℝ)..L, (-(1/2:ℝ) * (1/2:ℝ) / ‖x‖^3) * ⟪f s,x⟫_ℝ :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ s in (0:ℝ)..L, μ^2 * dipModel (μ • x, μ, c s, deriv c s) :=
      intervalIntegral.integral_congr (fun s _ ↦ (hm s).symm)
    _ = _ := intervalIntegral.integral_const_mul _ _

end FarField
end GPFilament
