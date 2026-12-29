/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticLiftBounds
public import GPFilament.Linear.LiftStaticDiagonalIntegral
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftTube
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.RegionalLongitudinal

/-! # The diagonal block from the paired phase and amplitude bounds -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The regularized inverse radial power used in the paired integrals. -/
def pairedWeight (n : ℕ) (y : ℝ²) : ℝ := ((max 1 ‖y‖)⁻¹) ^ n

theorem pairedWeight_continuous (n : ℕ) : Continuous (pairedWeight n) :=
  ((continuous_const.max continuous_norm).inv₀ (fun _ ↦
    (zero_lt_one.trans_le (le_max_left _ _)).ne')).pow n

theorem pairedWeight_nonneg (n : ℕ) (y : ℝ²) : 0 ≤ pairedWeight n y := by unfold pairedWeight; positivity

theorem pairedWeight_core {K : ℝ} {y : ℝ²} (hy : ‖y‖ ≤ 2 * K) :
    1 ≤ (max 1 (2 * K)) ^ 3 * pairedWeight 3 y := by
  have hp := zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖y‖)
  have he : max 1 ‖y‖ ≤ max 1 (2 * K) := max_le_max le_rfl hy
  have h : (1 : ℝ) ≤ max 1 (2 * K) * (max 1 ‖y‖)⁻¹ :=
    (le_mul_inv_iff₀ hp).2 (by simpa only [one_mul] using he)
  have hh := pow_le_pow_left₀ zero_le_one h 3
  simpa only [mul_pow,one_pow,pairedWeight] using hh

theorem static_diagonal_from_envelopes {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ)
    (P : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 / 4 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      1 ≤ |Real.log B.ε| → B.c * |Real.log B.ε| ≤ B.ε →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        ∀ {G₀ G₁ : ℝ → ℝ² → ℂ},
          HasSourceEnvelope B t G₀ a (M * B.c)
            (fun r ↦ M * staticPhase B.ε r) (fun r ↦ M * staticAmplitude B.ε r) →
          HasSourceEnvelope B t G₁ (fun s ↦ B.ε • deriv a s) (M * B.ε)
            (fun r ↦ M * derivativePhase B.ε P r) (fun r ↦ M * derivativeAmplitude B.ε r) →
          |sourcePairing B t G₀ (B.lift t a) + sourcePairing B t G₁ (B.lift t a)| ≤
            C * (B.c * (√(B.coeffSq a)) ^ 2 +
              B.ε * √(B.coeffSq a) * √(B.coeffSq (fun s ↦ B.ε • deriv a s))) := by
  obtain ⟨A,hA,hLift⟩ := lift_diag_profiles hw K P
  obtain ⟨m,hm,hV⟩ := Regional.lower_V_off_core hw
  let J := 5 + 4 * (P.factorial : ℝ) * Real.exp 1
  let D := A * M * (1 + m⁻¹ ^ 2) * (max 1 (2 * K) ^ 3 + J + 3)
  let C := (6 * Real.pi + 3 * Real.pi) * D
  have hD : 0 ≤ D := by dsimp only [D,J]; positivity
  have h₀ : A * M * max 1 (2 * K) ^ 3 ≤ D := by
    have hl : max 1 (2 * K) ^ 3 ≤ max 1 (2 * K) ^ 3 + J + 3 :=
      (le_add_of_nonneg_right (by dsimp only [J]; positivity)).trans (le_add_of_nonneg_right (by norm_num))
    have hu : 1 ≤ 1 + m⁻¹ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hl (mul_nonneg hA hM)).trans
      ((le_mul_of_one_le_left (show 0 ≤ A * M * (max 1 (2 * K) ^ 3 + J + 3) by
        dsimp only [J]; positivity) hu).trans_eq (by unfold D; ring))
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [show 0 ≤ 4 * (P.factorial : ℝ) * Real.exp 1 by positivity]
  have h₁ : m⁻¹ ^ 2 * (M * A) * (J + 1) ≤ D := by
    have hl : J + 1 ≤ max 1 (2 * K) ^ 3 + J + 3 := by
      linarith only [show 0 ≤ max 1 (2 * K) ^ 3 by positivity]
    have hh := mul_le_mul (le_add_of_nonneg_left zero_le_one : m⁻¹ ^ 2 ≤ 1 + m⁻¹ ^ 2) hl
      (by positivity : 0 ≤ J + 1) (by positivity)
    calc
      _ = (m⁻¹ ^ 2 * (J + 1)) * (M * A) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hh (mul_nonneg hM hA)).trans_eq (by unfold D; ring)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he hm' hL hcL a ha haP G₀ G₁ hG₀ hG₁
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have hr₁ := H.scales.2.2.2.2.2.1
  have hrK := H.scales.2.2.2.2.2.2.1
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.2.2.1]
  have hlogR : Real.log B.R ≤ 2 * |Real.log B.ε| :=
    projection_log_radius hε he H.scales.2.2.2.2.1 hd
  have hεc : B.ε ^ 2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hL
  have hc : 0 ≤ B.c := (sq_nonneg _).trans hεc
  have hlog := abs_nonneg (Real.log B.ε)
  let b := fun s ↦ B.ε • deriv a s
  let Z := B.lift t a
  let W₂ := pairedWeight 2
  let W₃ := pairedWeight 3
  let W₀ (y : ℝ²) := D * (B.ε ^ 2 * W₂ y + B.c * W₃ y)
  let W₁ (y : ℝ²) := D * (B.c * W₂ y + B.ε * W₃ y)
  have hb : Continuous b :=
    ((ha.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous.const_smul B.ε)
  have hZ := (lift_contDiff_slice H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 ha haP).continuous
  have hpoint := (Regional.point_smooth Hs).continuous
  have hW₀ : Continuous W₀ :=
    (((pairedWeight_continuous 2).const_mul _).add ((pairedWeight_continuous 3).const_mul _)).const_mul _
  have hW₁ : Continuous W₁ :=
    (((pairedWeight_continuous 2).const_mul _).add ((pairedWeight_continuous 3).const_mul _)).const_mul _
  have hW₀' (y : ℝ²) : 0 ≤ W₀ y :=
    mul_nonneg hD (add_nonneg (mul_nonneg (sq_nonneg _) (pairedWeight_nonneg _ _))
      (mul_nonneg hc (pairedWeight_nonneg _ _)))
  have hW₁' (y : ℝ²) : 0 ≤ W₁ y :=
    mul_nonneg hD (add_nonneg (mul_nonneg hc (pairedWeight_nonneg _ _))
      (mul_nonneg hε.le (pairedWeight_nonneg _ _)))
  have hpair (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 B.R) :
      |⟪G₀ s y,Z (B.point t s y)⟫_ℝ| ≤ W₀ y * (‖a s‖ * ‖a s‖) ∧
        |⟪G₁ s y,Z (B.point t s y)⟫_ℝ| ≤ W₁ y * (‖b s‖ * ‖a s‖) := by
    let r := ‖y‖
    let V := B.V (B.point t s y) t
    let z := Z (B.point t s y)
    obtain ⟨hzn,hproj⟩ := hLift H hd (he.trans (by norm_num)) hm' haP s y hy
    have hy' := (mem_ball_zero_iff.mp hy).le
    by_cases hr : r ≤ 2 * B.r₁
    · have hweight := pairedWeight_core (K := K) (hr.trans (by linarith only [hrK]))
      have hzn' : ‖z‖ ≤ A * ‖a s‖ := by
        have h := (inv_le_one₀ (zero_lt_one.trans_le (le_max_left (1 : ℝ) r))).2 (le_max_left (1 : ℝ) r)
        exact hzn.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA h) (norm_nonneg _))
      have hh : A * M ≤ D * W₃ y :=
        (le_mul_of_one_le_right (mul_nonneg hA hM) hweight).trans
          ((by ring : A * M * (max 1 (2 * K) ^ 3 * W₃ y) =
            (A * M * max 1 (2 * K) ^ 3) * W₃ y).le.trans
            (mul_le_mul_of_nonneg_right h₀ (pairedWeight_nonneg _ _)))
      have hc₀ : A * M * B.c ≤ W₀ y := by
        have H := mul_le_mul_of_nonneg_right hh hc
        unfold W₀
        nlinarith only [H,mul_nonneg hD (mul_nonneg (sq_nonneg B.ε) (pairedWeight_nonneg 2 y))]
      have hc₁ : A * M * B.ε ≤ W₁ y := by
        have H := mul_le_mul_of_nonneg_right hh hε.le
        unfold W₁
        nlinarith only [H,mul_nonneg hD (mul_nonneg hc (pairedWeight_nonneg 2 y))]
      constructor
      · exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hG₀.core s y hr) hzn' (norm_nonneg _) (mul_nonneg (mul_nonneg hM hc) (norm_nonneg _)))).trans
          ((by ring : (M * B.c * ‖a s‖) * (A * ‖a s‖) = (A * M * B.c) * (‖a s‖ * ‖a s‖)).le.trans
            (mul_le_mul_of_nonneg_right hc₀ (by positivity)))
      · exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hG₁.core s y hr) hzn' (norm_nonneg _) (mul_nonneg (mul_nonneg hM hε.le) (norm_nonneg _)))).trans
          ((by ring : (M * B.ε * ‖b s‖) * (A * ‖a s‖) = (A * M * B.ε) * (‖b s‖ * ‖a s‖)).le.trans
            (mul_le_mul_of_nonneg_right hc₁ (by positivity)))
    · have hr' : 2 * B.r₁ ≤ r := le_of_lt (lt_of_not_ge hr)
      have hr1 : 1 ≤ r := by linarith only [hr₁,hr']
      have hV' : m ≤ ‖V‖ := by
        apply hV Hs hm'
        rw [Regional.dist_point Hs _ ((gram_scaled_radius H hd hy').2)]
        linarith only [hr₁,hr']
      have hw₂ : W₂ y = r⁻¹ ^ 2 := by change (max 1 r)⁻¹ ^ 2 = _; rw [max_eq_right hr1]
      have hw₃ : W₃ y = r⁻¹ ^ 3 := by change (max 1 r)⁻¹ ^ 3 = _; rw [max_eq_right hr1]
      obtain ⟨hza,hzp⟩ := hproj hr'
      have hri : r⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hr1)).2 hr1
      have hri' : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr1)
      have hr4 : r⁻¹ ^ 4 ≤ r⁻¹ ^ 3 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hri' _) hri
      have hprof : projectionPhase B.ε P r ≤ J * r⁻¹ ^ 2 :=
        projectionPhase_le_inverse_square P hε (he.trans (by norm_num)) hr1 (gram_scaled_radius H hd hy').1
      have hf {G : ℂ} {n p q : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q)
          (hgp : |⟪Complex.I * V,G⟫_ℝ| ≤ M * p * n)
          (hga : |⟪V,G⟫_ℝ| ≤ M * q * n) :
          |⟪G,z⟫_ℝ| ≤ (m⁻¹ ^ 2 * (M * A)) *
            (p * r⁻¹ + q * r⁻¹ ^ 2) * (n * ‖a s‖) := by
        refine (abs_inner_phase_amplitude hm hV').trans ?_
        have hq' := mul_le_mul hga hza (abs_nonneg _) (by positivity : 0 ≤ M * q * n)
        have hp' := mul_le_mul hgp hzp (abs_nonneg _) (by positivity : 0 ≤ M * p * n)
        exact (mul_le_mul_of_nonneg_left (add_le_add hq' hp') (sq_nonneg _)).trans_eq (by ring)
      obtain ⟨hg₀p,hg₀a⟩ := hG₀.exterior s y hr' hy'
      obtain ⟨hg₁p,hg₁a⟩ := hG₁.exterior s y hr' hy'
      have hS (i : ℕ) : 0 ≤ r⁻¹ ^ i := pow_nonneg hri' i
      have hG₀P := hf (norm_nonneg (a s)) (by unfold staticPhase; positivity)
        (by unfold staticAmplitude; positivity) hg₀p hg₀a
      have hG₁P := hf (norm_nonneg (b s)) (by unfold derivativePhase; positivity [projectionPhase_nonneg hε.le P hr1])
        (by unfold derivativeAmplitude; positivity) hg₁p hg₁a
      have h₀' : staticPhase B.ε r * r⁻¹ + staticAmplitude B.ε r * r⁻¹ ^ 2 ≤
          3 * (B.ε ^ 2 * W₂ y + B.c * W₃ y) := by
        rw [hw₂,hw₃]
        change (B.ε ^ 2 * r⁻¹ + B.c * r⁻¹ ^ 2) * r⁻¹ +
          (B.ε ^ 2 + B.c) * r⁻¹ * r⁻¹ ^ 2 ≤ _
        nlinarith only [mul_le_mul_of_nonneg_right hεc (hS 3),mul_nonneg (sq_nonneg B.ε) (hS 2)]
      have h₁' : derivativePhase B.ε P r * r⁻¹ + derivativeAmplitude B.ε r * r⁻¹ ^ 2 ≤
          (J + 1) * (B.c * W₂ y + B.ε * W₃ y) := by
        rw [hw₂,hw₃]
        change (B.ε * projectionPhase B.ε P r + B.c * r⁻¹) * r⁻¹ +
          (B.ε * r⁻¹ + B.c) * r⁻¹ ^ 2 ≤ _
        have ha := mul_le_mul_of_nonneg_right hprof (mul_nonneg hε.le hri')
        nlinarith only [ha,mul_nonneg (mul_nonneg hc (hS 2)) (sub_nonneg.mpr hJ)]
      have hD₀ : m⁻¹ ^ 2 * (M * A) * 3 ≤ D := by
        have hJ' : 3 ≤ max 1 (2 * K) ^ 3 + J + 3 := by
          exact le_add_of_nonneg_left (add_nonneg (by positivity) (zero_le_one.trans hJ))
        have hh := mul_le_mul (le_add_of_nonneg_left zero_le_one : m⁻¹ ^ 2 ≤ 1 + m⁻¹ ^ 2)
          hJ' (by norm_num) (by positivity)
        calc
          _ = (m⁻¹ ^ 2 * 3) * (M * A) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right hh (mul_nonneg hM hA)).trans_eq (by unfold D; ring)
      have goal₀ : (m⁻¹ ^ 2 * (M * A)) * (staticPhase B.ε r * r⁻¹ + staticAmplitude B.ε r * r⁻¹ ^ 2) ≤ W₀ y :=
        (mul_le_mul_of_nonneg_left h₀' (by positivity)).trans
          ((by ring : _ * (3 * (B.ε ^ 2 * W₂ y + B.c * W₃ y)) =
            _ * 3 * (B.ε ^ 2 * W₂ y + B.c * W₃ y)).le.trans
            (mul_le_mul_of_nonneg_right hD₀ (add_nonneg
              (mul_nonneg (sq_nonneg _) (pairedWeight_nonneg _ _)) (mul_nonneg hc (pairedWeight_nonneg _ _)))))
      have goal₁ : (m⁻¹ ^ 2 * (M * A)) * (derivativePhase B.ε P r * r⁻¹ +
          derivativeAmplitude B.ε r * r⁻¹ ^ 2) ≤ W₁ y :=
        (mul_le_mul_of_nonneg_left h₁' (by positivity)).trans
          ((by ring : _ * ((J + 1) * (B.c * W₂ y + B.ε * W₃ y)) =
            _ * (J + 1) * (B.c * W₂ y + B.ε * W₃ y)).le.trans
            (mul_le_mul_of_nonneg_right h₁ (add_nonneg
              (mul_nonneg hc (pairedWeight_nonneg _ _)) (mul_nonneg hε.le (pairedWeight_nonneg _ _)))))
      exact ⟨hG₀P.trans (mul_le_mul_of_nonneg_right goal₀ (by positivity)),
        hG₁P.trans (mul_le_mul_of_nonneg_right goal₁ (by positivity))⟩
  have hB₀ := paired_integral_bound hε H.scales.1.le ha.continuous ha.continuous
    hG₀.continuous hZ hpoint hW₀ hW₀' (fun s y hy ↦ (hpair s y hy).1)
  have hB₁ := paired_integral_bound hε H.scales.1.le hb ha.continuous
    hG₁.continuous hZ hpoint hW₁ hW₁' (fun s y hy ↦ (hpair s y hy).2)
  let V := ball (0 : ℝ²) B.R
  have hI₂ : IntegrableOn W₂ V := ((pairedWeight_continuous 2).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hI₃ : IntegrableOn W₃ V := ((pairedWeight_continuous 3).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hmass₂ : (∫ y in V, W₂ y) ≤ 6 * Real.pi * |Real.log B.ε| := by
    change (∫ y in ball (0 : ℝ²) B.R, (max 1 ‖y‖)⁻¹ ^ 2) ≤ _
    rw [inverse_radius_mass hR]
    exact (mul_le_mul_of_nonneg_left (show 1 / 2 + Real.log B.R ≤ 3 * |Real.log B.ε| by
      linarith only [hlogR,hL]) (show 0 ≤ 2 * Real.pi by positivity)).trans_eq (by ring)
  have hmass₃ : (∫ y in V, W₃ y) ≤ 3 * Real.pi := inverse_radius_cube_mass hR
  have hmass (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (∫ y in V, D * (u * W₂ y + v * W₃ y)) ≤
        D * (u * (6 * Real.pi * |Real.log B.ε|) + v * (3 * Real.pi)) := by
    rw [integral_const_mul,integral_add (hI₂.const_mul u) (hI₃.const_mul v),
      integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hmass₂ hu) (mul_le_mul_of_nonneg_left hmass₃ hv)) hD
  have hW₀M : (∫ y in V, W₀ y) ≤ C * B.c := (hmass _ _ (sq_nonneg _) hc).trans_eq (by
    unfold C FilamentData.c; ring)
  have hW₁M : (∫ y in V, W₁ y) ≤ C * B.ε := (hmass _ _ hc hε.le).trans (by
    have hh := mul_le_mul_of_nonneg_left hcL (show 0 ≤ 6 * Real.pi * D by positivity)
    unfold C
    nlinarith only [hh])
  have ha₀ := Real.sqrt_nonneg (B.coeffSq a)
  have hb₀ := Real.sqrt_nonneg (B.coeffSq b)
  exact ((abs_add_le _ _).trans (add_le_add
    (hB₀.trans (mul_le_mul_of_nonneg_right hW₀M (mul_nonneg ha₀ ha₀)))
    (hB₁.trans (mul_le_mul_of_nonneg_right hW₁M (mul_nonneg hb₀ ha₀))))).trans_eq (by ring)

end GPFilament.LiftStatic

end
