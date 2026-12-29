/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftEnergyRepresentations
public import GPFilament.Linear.LiftEnergyExteriorJets
import GPFilament.Linear.LiftEnergyTransversePointwise
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.RegionalGeometry

/-! # Phase and amplitude envelopes for the symplectic measurement source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Projections

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The phase envelope of the imaginary translations. -/
def projectionPhase (ε : ℝ) (P : ℕ) (r : ℝ) : ℝ :=
  r⁻¹ ^ 3 + ε * (r⁻¹ ^ 2 * (1 + Real.log r) ^ P) + ε ^ (15 / 8 : ℝ) * r⁻¹

/-- The tube source corresponding to a test coefficient. -/
def projectionSource (B : FilamentData) (t : ℝ) (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) : ℂ :=
  ∑ j : Fin 2, ((B.area t s y * a s j : ℝ) : ℂ) * (Complex.I * B.translation t j s y)

theorem projectionSource_continuous {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²} (ha : Continuous a) :
    Continuous (uncurry (projectionSource B t a)) := by
  let X (p : ℝ × ℝ²) := (p,t)
  have hc : Continuous X := continuous_id.prodMk continuous_const
  have hm : ∀ p : ℝ × ℝ², X p ∈ (univ : Set (ℝ × ℝ²)) ×ˢ Icc 0 B.T :=
    fun p ↦ ⟨mem_univ p,ht⟩
  have hA := (LiftGeometry.area_smooth H).continuousOn.comp_continuous hc hm
  have hT (j : Fin 2) := (LiftGeometry.translation_smooth H j).continuousOn.comp_continuous hc hm
  have hf (j : Fin 2) : Continuous (fun p : ℝ × ℝ² ↦
      ((B.area t p.1 p.2 * a p.1 j : ℝ) : ℂ) * (Complex.I * B.translation t j p.1 p.2)) :=
    (Complex.continuous_ofReal.comp (hA.mul ((EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).continuous.comp
      (ha.comp continuous_fst)))).mul (continuous_const.mul (hT j))
  show Continuous (fun p : ℝ × ℝ² ↦ ∑ j : Fin 2,
      ((B.area t p.1 p.2 * a p.1 j : ℝ) : ℂ) * (Complex.I * B.translation t j p.1 p.2))
  exact continuous_finsetSum Finset.univ (fun j _ ↦ hf j)

theorem liftExteriorFactor_phase_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1 →
      ∀ j s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
        |(liftExteriorFactor w B μ t j s y).re| ≤ C * projectionPhase B.ε P ‖y‖ := by
  obtain ⟨A,hA,hAw⟩ := gram_vortex_jet_bounds hw
  let C := A / w 1 + max K 0 + 1
  have hw₁ := hw.pos one_pos
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro P B μ t H hd j s y hr hy
  let r := ‖y‖
  let e := EuclideanSpace.single j (1 : ℝ)
  let m := fderiv ℝ (fun z ↦ μ s z t) y e
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hε := H.scales.2.2.2.1
  have hlog := Real.log_nonneg hr₁
  have hμ := H.modulusJets 1 0 0 (by decide) (by decide) s y hr (gram_scaled_radius H hd hy).2
  simp only [↓reduceIte,add_zero,Nat.cast_one,show (-1 - 1 : ℝ) = -2 by norm_num,
    Real.rpow_neg hr₀.le,Real.rpow_two,Real.rpow_one,← inv_pow,tubeJet,
    iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one] at hμ
  have hm : |m.re| ≤ K * B.ε * (1 + Real.log r) ^ P * r⁻¹ ^ 2 + B.ε ^ (15 / 8 : ℝ) * r⁻¹ := by
    refine (Complex.abs_re_le_norm m).trans ?_
    have h := (fderiv ℝ (fun z ↦ μ s z t) y).le_opNorm e
    rw [show ‖e‖ = 1 by simp [e],mul_one] at h
    exact h.trans hμ
  have hW : w 1 ≤ w r := by
    simpa only [← vortex_eq,hw.norm_vortex] using lift_vortex_lower hw hr₁
  have hrad : |(liftVortexLog w j y).re| ≤ (A / w 1) * r⁻¹ ^ 3 := by
    rw [lift_vortex_log_re hw j (norm_pos_iff.mp hr₀),abs_div,abs_of_pos (hw.pos hr₀)]
    exact ((div_le_div_of_nonneg_right (hAw j y hr₁).1 (hw.pos hr₀).le).trans
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ A / r ^ 3) hw₁ hW)).trans_eq (by rw [inv_pow]; ring)
  have hC₀ : A / w 1 ≤ C := by
    dsimp only [C]
    linarith only [le_max_right K 0]
  have hC₁ : K ≤ C := by
    dsimp only [C]
    linarith only [le_max_left K 0,div_nonneg hA hw₁.le]
  have hC₂ : 1 ≤ C := by
    dsimp only [C]
    linarith only [le_max_right K 0,div_nonneg hA hw₁.le]
  have he : (liftExteriorFactor w B μ t j s y).re = (liftVortexLog w j y).re + m.re := by
    simp [liftExteriorFactor,m,e,Complex.mul_re]
  rw [he]
  refine ((abs_add_le _ _).trans (add_le_add hrad hm)).trans ?_
  unfold projectionPhase
  change _ ≤ C * (r⁻¹ ^ 3 + B.ε * (r⁻¹ ^ 2 * (1 + Real.log r) ^ P) + B.ε ^ (15 / 8 : ℝ) * r⁻¹)
  have h₀ := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ r⁻¹ ^ 3 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hC₁ (show 0 ≤ B.ε * (r⁻¹ ^ 2 * (1 + Real.log r) ^ P) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hC₂ (show 0 ≤ B.ε ^ (15 / 8 : ℝ) * r⁻¹ by positivity)
  nlinarith only [h₀,h₁,h₂]

theorem projectionSource_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      ∀ (a : ℝ → ℝ²),
        (∀ s y, ‖y‖ ≤ 2 * B.r₁ → ‖projectionSource B t a s y‖ ≤ C * ‖a s‖) ∧
        ∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
          |⟪Complex.I * B.V (B.point t s y) t,projectionSource B t a s y⟫_ℝ| ≤
              C * projectionPhase B.ε P ‖y‖ * ‖a s‖ ∧
          |⟪B.V (B.point t s y) t,projectionSource B t a s y⟫_ℝ| ≤
              C * ‖y‖⁻¹ * ‖a s‖ := by
  obtain ⟨A,hA,hAw⟩ := lift_translation_le hw K P
  obtain ⟨D,hD,hDw⟩ := liftExteriorFactor_phase_bound hw K
  let M := (3 / 2 : ℝ) * max K 0
  let C := 2 * M * (3 * A + 4 * D)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he he' a
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have harea (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) : |B.area t s y| ≤ M := by
    obtain ⟨h₁,h₂⟩ := lift_area_bounds H.toIsMovingTube ht s hy
    have hs := gram_speed_pos H
    rw [abs_of_nonneg ((div_nonneg hs.le (by norm_num)).trans h₁)]
    exact h₂.trans (mul_le_mul_of_nonneg_left (H.speed_mem.2.trans (le_max_left _ _)) (by norm_num))
  have hsummand (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) (j : Fin 2) :
      ‖((B.area t s y * a s j : ℝ) : ℂ) * (Complex.I * B.translation t j s y)‖ ≤
        M * ‖a s‖ * (A * (max 1 ‖y‖)⁻¹) := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul]
    exact mul_le_mul
      (mul_le_mul (harea s y (mem_ball_zero_iff.mp hy).le) (EuclideanSpace.abs_apply_le_norm (a s) j)
        (abs_nonneg _) hM) (hAw H hd he s j y hy) (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
  have hnorm (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) :
      ‖projectionSource B t a s y‖ ≤ 2 * M * A * ‖a s‖ * (max 1 ‖y‖)⁻¹ := by
    unfold projectionSource
    simp only [Fin.sum_univ_two]
    exact ((norm_add_le _ _).trans (add_le_add (hsummand s hy 0) (hsummand s hy 1))).trans_eq (by ring)
  constructor
  · intro s y hy
    have hy' : y ∈ ball (0 : ℝ²) B.R :=
      mem_ball_zero_iff.mpr (hy.trans_lt (by linarith [H.scales.2.2.2.2.2.2.2.1,H.scales.2.2.2.2.2.1]))
    have hω : (max 1 ‖y‖)⁻¹ ≤ 1 :=
      (inv_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_left _ _)
    refine (hnorm s hy').trans ((mul_le_of_le_one_right (by positivity) hω).trans ?_)
    dsimp only [C]
    nlinarith only [mul_nonneg (show 0 ≤ 2 * M * (2 * A + 4 * D) by positivity) (norm_nonneg (a s))]
  · intro s y hcore hy
    have hr₁ := H.scales.2.2.2.2.2.1
    have hr : B.r₁ ≤ ‖y‖ := by linarith
    have hr' : 1 ≤ ‖y‖ := hr₁.trans hr
    have hP : 0 ≤ projectionPhase B.ε P ‖y‖ := by
      unfold projectionPhase
      positivity [Real.log_nonneg hr',H.scales.2.2.2.1]
    by_cases hball : ‖y‖ < B.R
    · have hyB := mem_ball_zero_iff.mpr hball
      have hyS := (gram_scaled_radius H hd hy).2
      let V := B.V (B.point t s y) t
      have hV : ‖V‖ ≤ 2 := by
        change ‖B.V (B.point t s y) t‖ ≤ 2
        rw [Regional.norm_V_point hstat s hyS]
        linarith [(Regional.modulus_bounds hstat hw he' s hyS hr).2,hw.lt_one (zero_lt_one.trans_le hr')]
      have hV' (j : Fin 2) :
          B.translation t j s y = V * ((matchingCutoff (B.R / 4) y : ℂ) * liftExteriorFactor w B μ t j s y) := by
        rw [translation_eq_core H s j hyB,lift_raw_annulus hw H s j hyB (by linarith)]
        unfold V
        rw [H.field s y (mem_ball_zero_iff.mpr hyS)]
        ring
      have hphase (j : Fin 2) :
          |⟪Complex.I * V, ((B.area t s y * a s j : ℝ) : ℂ) * (Complex.I * B.translation t j s y)⟫_ℝ| ≤
          M * ‖a s‖ * (4 * (D * projectionPhase B.ε P ‖y‖)) := by
        rw [← Complex.real_smul,real_inner_smul_right,abs_mul,abs_mul,hV' j]
        rw [show Complex.I * (V * ((matchingCutoff (B.R / 4) y : ℂ) * liftExteriorFactor w B μ t j s y)) =
            (Complex.I * V) * ((matchingCutoff (B.R / 4) y : ℂ) * liftExteriorFactor w B μ t j s y) by ring,
          lift_inner_mul_right]
        simp only [abs_mul, norm_mul,Complex.norm_I,one_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        rw [abs_of_nonneg (sq_nonneg ‖V‖)]
        have hh := mul_le_mul (pow_le_pow_left₀ (norm_nonneg V) hV 2)
          (mul_le_mul (gram_cutoff_abs_le B y) (hDw H hd j s y hr hy) (abs_nonneg _) zero_le_one)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : 0 ≤ (2 : ℝ) ^ 2)
        norm_num only [one_mul,show (2 : ℝ)^2=4 by norm_num] at hh
        exact mul_le_mul (mul_le_mul (harea s y hy) (EuclideanSpace.abs_apply_le_norm (a s) j)
          (abs_nonneg _) hM) hh (by positivity) (mul_nonneg hM (norm_nonneg _))
      constructor
      · unfold projectionSource
        simp only [Fin.sum_univ_two,inner_add_right]
        refine ((abs_add_le _ _).trans (add_le_add (hphase 0) (hphase 1))).trans ?_
        dsimp only [C]
        nlinarith only [mul_nonneg (show 0 ≤ 6 * M * A by positivity)
          (mul_nonneg hP (norm_nonneg (a s)))]
      · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hV (hnorm s hyB) (norm_nonneg _) (by norm_num) |>.trans ?_)
        rw [max_eq_right hr']
        dsimp only [C]
        nlinarith only [mul_nonneg (show 0 ≤ 2 * M * (A + 4 * D) by positivity)
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg y)) (norm_nonneg (a s)))]
    · have hc : matchingCutoff (B.R / 4) y = 0 :=
        Matching.cutoff_zero (by positivity) (by linarith [le_of_not_gt hball])
      simp only [projectionSource,FilamentData.translation,hc,Complex.ofReal_zero,zero_mul,mul_zero,
        Finset.sum_const_zero,inner_zero_right,abs_zero]
      exact ⟨by positivity,by positivity⟩

end GPFilament.Projections

end
