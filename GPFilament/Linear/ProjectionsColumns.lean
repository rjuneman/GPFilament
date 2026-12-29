/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsPlanar
public import GPFilament.Linear.LiftEnergyRepresentations
public import GPFilament.Linear.LiftGramCoordinates
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftEnergyExteriorComponents
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.RegionalGeometry

/-! # The lift columns on the fixed support of the core measurements -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.Projections

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The reduced lift of one constant coordinate vector. -/
def coreColumn (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (j : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  B.reduced t w (B.lift t fun _ ↦ EuclideanSpace.single j 1) s y

theorem coreColumn_eq_core {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (j : Fin 2) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) (hr : ‖y‖ ≤ B.r₁) :
    coreColumn B t w j s y = translationCore B t s j y := by
  unfold coreColumn
  rw [lift_reduced_eq_core H (fun _ ↦ rfl) s hy hr]
  fin_cases j <;> simp [Fin.sum_univ_two]

theorem coreColumn_eq_annulus {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (j : Fin 2) (s : ℝ) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) B.R) (hr : B.r₁ / 2 < ‖y‖) :
    coreColumn B t w j s y = liftExteriorReduced w B μ t j s y := by
  unfold coreColumn
  rw [lift_reduced_eq_exterior_sum hw H (fun _ ↦ rfl) s hy hr]
  fin_cases j <;> simp [Fin.sum_univ_two]

theorem coreColumn_deriv_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ j s (y : ℝ²), y ∈ ball 0 B.R →
        ‖deriv (fun u ↦ coreColumn B t w j u y) s‖ ≤ C := by
  obtain ⟨A,hA,hAw⟩ := lift_raw_core_jet hw K
  obtain ⟨D,hD,hDw⟩ := lift_exterior_component_jets hw K P
  refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
  intro B μ t H hd he hs j s y hy
  have hn := mem_ball_zero_iff.mp hy
  have hr₁ := H.scales.2.2.2.2.2.1
  by_cases hr : ‖y‖ ≤ B.r₁
  · rw [show (fun u ↦ coreColumn B t w j u y) = (fun u ↦ translationCore B t u j y) from
      funext (fun u ↦ coreColumn_eq_core H j u hy hr)]
    exact ((hAw H hs j s y (by linarith)).1.deriv_le).trans (le_max_left _ _)
  · have hr' := le_of_not_ge hr
    rw [show (fun u ↦ coreColumn B t w j u y) = (fun u ↦ liftExteriorReduced w B μ t j u y) from
      funext (fun u ↦ coreColumn_eq_annulus hw H j u hy (by linarith))]
    exact ((hDw H hd he j s y hr' hn.le).2.deriv_le).trans
      ((div_le_self hD (hr₁.trans hr')).trans (le_max_right _ _))

/-- The scale of the error from replacing each reduced lift by its planar translation on a fixed disc. -/
def coreColumnError (ε : ℝ) : ℝ := ε ^ (7 / 8 : ℝ) + ε * (1 + |Real.log ε|) + ε ^ (15 / 8 : ℝ)

theorem coreColumn_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.ε ≤ 1 → M ≤ 7 / 32 * B.R →
      coreColumnError B.ε * (max K 0 * (1 + Real.log M) ^ P + 1) ≤ 1 →
      ∀ j s (y : ℝ²), ‖y‖ ≤ M →
        ‖coreColumn B t w j s y - planarTranslation w j y‖ ≤ C * coreColumnError B.ε := by
  obtain ⟨A,hA,hAw⟩ := lift_vortex_fderiv_le hw
  let L := max K 0 * (1 + Real.log M) ^ P + 1
  let T := max K 0 * (1 + Real.log M)
  let C := 3 + 2 * L * A + 3 * (L + T)
  have hlog := Real.log_nonneg hM
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B μ t H he hR hs j s y hy
  let r := ‖y‖
  let e := EuclideanSpace.single j (1 : ℝ)
  let δ := coreColumnError B.ε
  have hδ : 0 ≤ δ := by unfold δ coreColumnError; positivity [H.scales.2.2.2.1]
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hR₀ := LiftGeometry.radius_pos H.toIsMovingTube
  have hyB : y ∈ ball (0 : ℝ²) B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by linarith))
  have hr₁ := H.scales.2.2.2.2.2.1
  by_cases hr : r ≤ B.r₁
  · rw [coreColumn_eq_core H j s hyB hr]
    refine (lift_translation_core_error hw H he s j hr).trans ?_
    have hε := H.scales.2.2.2.1
    have h₁ : B.ε ^ (7 / 8 : ℝ) ≤ δ := by
      unfold δ coreColumnError
      exact (le_add_of_nonneg_right (show 0 ≤ B.ε * (1 + |Real.log B.ε|) by positivity)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hε.le _))
    have hC : 3 ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ 2 * L * A by positivity, show 0 ≤ 3 * (L + T) by positivity]
    exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (mul_le_mul_of_nonneg_right hC hδ)
  · have hr' := le_of_not_ge hr
    have hr₀ := zero_lt_one.trans_le (hr₁.trans hr')
    have hyS : r < 8 * B.d / B.ε := by rw [LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hyB]
    have hcut := Matching.cutoff_one (R := B.R / 4) (by positivity)
      (by linarith : 7 / 8 * (B.R / 4) ≥ ‖y‖)
    have hε := H.scales.2.2.2.1
    have hrad : 0 ≤ Real.log r := Real.log_nonneg (hr₁.trans hr')
    have hlog' := Real.log_le_log hr₀ hy
    have hpow : (1 + Real.log r) ^ P ≤ (1 + Real.log M) ^ P :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hμ (i : ℕ) (hi : i ≤ 1) : ‖tubeJet B.T μ i 0 0 s y t‖ ≤ L * δ := by
      have hh := H.modulusJets i 0 0 (by omega) (by decide) s y hr' hyS
      simp only [↓reduceIte,add_zero] at hh
      have h₁ : r ^ (-1 - (i : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hr₁.trans hr') (by linarith [Nat.cast_nonneg (α := ℝ) i])
      have h₂ : r ^ (-(i : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hr₁.trans hr') (neg_nonpos.mpr (Nat.cast_nonneg i))
      refine hh.trans ((add_le_add (mul_le_of_le_one_right (by positivity) h₁)
        (mul_le_of_le_one_right (by positivity) h₂)).trans ?_)
      have hp := mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hε.le)
      have hε' : B.ε ≤ δ := by
        unfold δ coreColumnError
        nlinarith only [mul_nonneg hε.le (abs_nonneg (Real.log B.ε)),
          Real.rpow_nonneg hε.le (7 / 8 : ℝ), Real.rpow_nonneg hε.le (15 / 8 : ℝ)]
      have hδ' : B.ε ^ (15 / 8 : ℝ) ≤ δ := by
        unfold δ coreColumnError
        linarith [Real.rpow_nonneg hε.le (7 / 8 : ℝ),
          mul_nonneg hε.le (by positivity : 0 ≤ 1 + |Real.log B.ε|)]
      change _ ≤ (max K 0 * (1 + Real.log M) ^ P + 1) * δ
      rw [max_eq_left hK]
      nlinarith only [hp,hδ',mul_le_mul_of_nonneg_left hε'
        (show 0 ≤ K * (1 + Real.log M) ^ P by positivity)]
    have hμ₀ : ‖μ s y t‖ ≤ L * δ := by
      simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_zero] using hμ 0 (by decide)
    have hμ₁ : ‖fderiv ℝ (fun z ↦ μ s z t) y e‖ ≤ L * δ := by
      have h := (fderiv ℝ (fun z ↦ μ s z t) y).le_opNorm e
      rw [show ‖e‖ = 1 by simp [e],mul_one] at h
      exact h.trans (by simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one] using hμ 1 le_rfl)
    have hΘ : ‖fderiv ℝ (fun z ↦ B.Θ s z t) y e‖ ≤ T * δ := by
      have h := (fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm e
      rw [show ‖e‖ = 1 by simp [e],mul_one] at h
      have hj := H.phaseJets 1 0 0 le_rfl (by decide) (by decide) s y hr' hyS
      simp only [Nat.zero_le,ite_true,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,
        norm_iteratedFDeriv_one] at hj
      rw [Real.log_mul hε.ne' hr₀.ne'] at hj
      have hb : 1 + |Real.log B.ε + Real.log r| ≤
          (1 + Real.log M) * (1 + |Real.log B.ε|) := by
        have ha := abs_add_le (Real.log B.ε) (Real.log r)
        rw [abs_of_nonneg hrad] at ha
        nlinarith only [ha,hlog',mul_nonneg hlog (abs_nonneg (Real.log B.ε))]
      have hδ' : B.ε * (1 + |Real.log B.ε|) ≤ δ := by
        unfold δ coreColumnError
        linarith [Real.rpow_nonneg hε.le (7 / 8 : ℝ),Real.rpow_nonneg hε.le (15 / 8 : ℝ)]
      refine (h.trans hj).trans ?_
      calc
        _ ≤ (K * B.ε) * ((1 + Real.log M) * (1 + |Real.log B.ε|)) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg hK hε.le)
        _ = T * (B.ε * (1 + |Real.log B.ε|)) := by dsimp [T]; rw [max_eq_left hK]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hδ' hT
    let J := liftExteriorTransition B μ t s y
    have hJ : ‖J - 1‖ ≤ 2 * L * δ := by
      unfold J liftExteriorTransition
      rw [show (((1 - B.cut r : ℝ) : ℂ) * Complex.exp (μ s y t) + (B.cut r : ℂ)) - 1 =
        ((1 - B.cut r : ℝ) : ℂ) * (Complex.exp (μ s y t) - 1) by push_cast; ring]
      have hχ := Regional.cut_mem B r
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hχ.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ.1])).trans
        ((Complex.norm_exp_sub_one_le (hμ₀.trans (by simpa only [mul_comm] using hs))).trans
          (by linarith only [hμ₀]))
    have hJ' : ‖J‖ ≤ 3 := by
      calc
        _ = ‖(J - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_one]; nlinarith only [hJ,hs])
    let W := GLSolvability.vortex w y
    let Z := planarTranslation w j y
    have hZ : ‖Z‖ ≤ A := by
      have h := (fderiv ℝ (GLSolvability.vortex w) y).le_opNorm e
      rw [show ‖e‖ = 1 by simp [e],mul_one] at h
      exact h.trans ((hAw y).trans (mul_le_of_le_one_right hA
        ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 r))).2 (le_max_left _ _))))
    let Q := fderiv ℝ (fun z ↦ μ s z t) y e +
      Complex.I * ((fderiv ℝ (fun z ↦ B.Θ s z t) y e : ℝ) : ℂ)
    have hQ : ‖Q‖ ≤ (L + T) * δ := by
      unfold Q
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,add_mul]
      exact add_le_add hμ₁ hΘ
    have hW : ‖W‖ ≤ 1 := lift_vortex_norm_le hw y
    have hW₀ : W ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp hr₀)
    rw [coreColumn_eq_annulus hw H j s hyB (by linarith),liftExteriorReduced,hcut,Complex.ofReal_one,one_mul]
    change ‖J * (W * liftExteriorFactor w B μ t j s y) - Z‖ ≤ _
    have hEq : W * liftExteriorFactor w B μ t j s y = Z + W * Q := by
      unfold liftExteriorFactor liftVortexLog Z planarTranslation W Q e
      field_simp [show GLSolvability.vortex w y ≠ 0 from hW₀]
      ring
    rw [hEq,show J * (Z + W * Q) - Z = (J - 1) * Z + J * (W * Q) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have h₁ := mul_le_mul hJ hZ (norm_nonneg Z) (by positivity : 0 ≤ 2 * L * δ)
    have h₂ := mul_le_mul hJ' ((mul_le_of_le_one_left (norm_nonneg Q) hW).trans hQ)
      (mul_nonneg (norm_nonneg W) (norm_nonneg Q)) (by norm_num)
    exact (add_le_add h₁ h₂).trans (by dsimp only [C]; nlinarith only [hδ])

end GPFilament.Projections

end
