/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticMixedJets
public import GPFilament.Linear.LiftStaticPhaseVariation
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry

/-! # The uniform first axial derivative of the regular phase -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem axialPhase_first_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1 / 4) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    |deriv (fun u ↦ B.Θ u y t) s| ≤ 4 * K := by
  let f (p : Q) := B.Θ p.1 p.2 t
  let g (z : ℝ²) := deriv (fun u ↦ B.Θ u z t) s
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK : 0 ≤ K := (H.scales.1.trans_le H.scales.2.1).le
  have hε := H.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hsmooth (z : ℝ²) (hz : ‖z‖ ≤ B.R) : ContDiffAt ℝ ∞ f (s,z) :=
    Hs.smooth.1.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,mem_ball_zero_iff.mpr (hz.trans_lt hR')⟩)
  by_cases hr : ‖y‖ ≤ B.r₁
  · have hh := (H.corePhase s y (mem_closedBall_zero_iff.mpr (by linarith [H.scales.2.2.2.2.2.1]))).2
    exact hh.trans (by linarith only [hK])
  · let r := ‖y‖
    have hr₁ := H.scales.2.2.2.2.2.1
    have hra : 0 < B.r₁ := zero_lt_one.trans_le hr₁
    have har : B.r₁ ≤ r := le_of_lt (lt_of_not_ge hr)
    have hr₀ := hra.trans_le har
    let u : ℝ² := r⁻¹ • y
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact inv_mul_cancel₀ hr₀.ne'
    have hru : r • u = y := by unfold u; rw [smul_smul,mul_inv_cancel₀ hr₀.ne',one_smul]
    have hεr : B.ε * r ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hy hε.le).trans ?_
      unfold FilamentData.R
      rw [mul_div_cancel₀ _ hε.ne']
      linarith only [hd]
    have hg (q : ℝ) (hq : q ∈ Icc B.r₁ r) : ContDiffAt ℝ 1 g (q • u) := by
      have hyq : ‖q • u‖ ≤ B.R := by
        rw [norm_smul,Real.norm_of_nonneg (hra.le.trans hq.1),hu,mul_one]
        exact hq.2.trans hy
      have h := hsmooth (q • u) hyq
      let F (z : Q) := along axialDirection f z
      have hF := along_smooth (X := axialDirection) (contDiffAt_const) h
      have he : (fun z ↦ F (s,z)) =ᶠ[𝓝 (q • u)] g := by
        have hg := (h.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
        have hmap : Tendsto (Prod.mk s : ℝ² → Q) (𝓝 (q • u)) (𝓝 (s,q • u)) :=
          (continuous_const.prodMk continuous_id).continuousAt
        filter_upwards [hmap.eventually hg] with z hz
        exact along_axialDirection_eq (hz.differentiableAt (by norm_num))
      have hF' : ContDiffAt ℝ 1 (fun z ↦ F (s,z)) (q • u) :=
        (hF.comp (q • u) (contDiff_prodMk_right s).contDiffAt).of_le (by simp)
      exact hF'.congr_of_eventuallyEq he.symm
    have hgrad (q : ℝ) (hq : q ∈ Ioo B.r₁ r) :
        ‖fderiv ℝ g (q • u)‖ ≤ K * (B.ε * (1 + |Real.log (B.ε * q)|)) := by
      have hq₀ := hra.trans hq.1
      have hnorm : ‖q • u‖ = q := by rw [norm_smul,Real.norm_of_nonneg hq₀.le,hu,mul_one]
      have hqR : ‖q • u‖ ≤ B.R := hnorm.trans_le (hq.2.le.trans hy)
      have hjet := H.phaseJets 1 1 0 (by decide) (by decide) (by decide)
        s (q • u) (show B.r₁ ≤ ‖q • u‖ by rw [hnorm]; exact hq.1.le) (hqR.trans_lt hR')
      simp only [Nat.zero_le,ite_true,hnorm] at hjet
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [tubeJet_axial_normal_one (T := B.T) (F := B.Θ) (t := t) (hsmooth _ hqR)]
      exact ((tubeJet B.T B.Θ 1 1 0 s (q • u) t).le_opNorm (fun _ ↦ v)).trans
        (by simpa only [Fin.prod_univ_one,mul_assoc] using mul_le_mul_of_nonneg_right hjet (norm_nonneg v))
    have hvar := phase_variation_along_ray hε hra har hεr hK hu hg hgrad
    rw [hru] at hvar
    have hg₀ : |g (B.r₁ • u)| ≤ K :=
      (H.corePhase s (B.r₁ • u) (mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg hra.le,hu,mul_one]
        linarith only [hra]))).2
    change |g y| ≤ _
    have hh : |g y| ≤ |g y - g (B.r₁ • u)| + |g (B.r₁ • u)| := by
      calc
        |g y| = |(g y - g (B.r₁ • u)) + g (B.r₁ • u)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    exact (hh.trans (add_le_add hvar hg₀)).trans_eq (by ring)

theorem axialPhase_second_variation {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1 / 4) (s : ℝ) {u : ℝ²} (hu : ‖u‖ = 1)
    {r b : ℝ} (hr : B.r₁ ≤ r) (hrb : r ≤ b) (hb : b ≤ B.R) :
    |iteratedDeriv 2 (fun v ↦ B.Θ v (b • u) t) s -
      iteratedDeriv 2 (fun v ↦ B.Θ v (r • u) t) s| ≤ 3 * K := by
  let f (p : Q) := B.Θ p.1 p.2 t
  let g (z : ℝ²) := iteratedDeriv 2 (fun u ↦ B.Θ u z t) s
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK : 0 ≤ K := (H.scales.1.trans_le H.scales.2.1).le
  have hε := H.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hsmooth (z : ℝ²) (hz : ‖z‖ ≤ B.R) : ContDiffAt ℝ ∞ f (s,z) :=
    Hs.smooth.1.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,mem_ball_zero_iff.mpr (hz.trans_lt hR')⟩)
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (hr₁.trans hr)
  have hεr : B.ε * b ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb hε.le).trans ?_
    unfold FilamentData.R
    rw [mul_div_cancel₀ _ hε.ne']
    linarith only [hd]
  have hg (q : ℝ) (hq : q ∈ Icc r b) : ContDiffAt ℝ 1 g (q • u) := by
    have hyq : ‖q • u‖ ≤ B.R := by
      rw [norm_smul,Real.norm_of_nonneg (hr₀.le.trans hq.1),hu,mul_one]
      exact hq.2.trans hb
    have h := hsmooth (q • u) hyq
    let F (z : Q) := along axialDirection (along axialDirection f) z
    have hF := along_smooth (X := axialDirection) contDiffAt_const
      (along_smooth (X := axialDirection) contDiffAt_const h)
    have he : (fun z ↦ F (s,z)) =ᶠ[𝓝 (q • u)] g := by
      have hg := (h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)
      have hmap : Tendsto (Prod.mk s : ℝ² → Q) (𝓝 (q • u)) (𝓝 (s,q • u)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [hmap.eventually hg] with z hz
      exact along_axialDirection_two_eq hz
    have hF' : ContDiffAt ℝ 1 (fun z ↦ F (s,z)) (q • u) :=
      (hF.comp (q • u) (contDiff_prodMk_right s).contDiffAt).of_le (by simp)
    exact hF'.congr_of_eventuallyEq he.symm
  have hgrad (q : ℝ) (hq : q ∈ Ioo r b) :
      ‖fderiv ℝ g (q • u)‖ ≤ K * (B.ε * (1 + |Real.log (B.ε * q)|)) := by
    have hq₀ := hr₀.trans hq.1
    have hnorm : ‖q • u‖ = q := by rw [norm_smul,Real.norm_of_nonneg hq₀.le,hu,mul_one]
    have hqR : ‖q • u‖ ≤ B.R := hnorm.trans_le (hq.2.le.trans hb)
    have hjet := H.phaseJets 1 2 0 (by decide) (by decide) (by decide)
      s (q • u) (show B.r₁ ≤ ‖q • u‖ by rw [hnorm]; exact hr.trans hq.1.le) (hqR.trans_lt hR')
    simp only [Nat.zero_le,ite_true,hnorm] at hjet
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [tubeJet_axial_normal_two (T := B.T) (F := B.Θ) (t := t) (hsmooth _ hqR)]
    exact ((tubeJet B.T B.Θ 1 2 0 s (q • u) t).le_opNorm (fun _ ↦ v)).trans
      (by simpa only [Fin.prod_univ_one,mul_assoc] using mul_le_mul_of_nonneg_right hjet (norm_nonneg v))
  exact phase_variation_along_ray hε hr₀ hrb hεr hK hu hg hgrad

theorem axialPhase_second_from_circle {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1 / 4) (s : ℝ) {b : ℝ} (hb₁ : B.r₁ ≤ b) (hb : b ≤ B.R)
    {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R)
    {C : ℝ} (hC : ∀ z : ℝ², ‖z‖ = b → |iteratedDeriv 2 (fun u ↦ B.Θ u z t) s| ≤ C) :
    |iteratedDeriv 2 (fun u ↦ B.Θ u y t) s| ≤ C + 3 * K := by
  let r := ‖y‖
  let u := r⁻¹ • y
  let g (z : ℝ²) := iteratedDeriv 2 (fun v ↦ B.Θ v z t) s
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (hr₁.trans hr)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),inv_mul_cancel₀ hr₀.ne']
  have hru : r • u = y := by unfold u; rw [smul_smul,mul_inv_cancel₀ hr₀.ne',one_smul]
  have hbound : |g (b • u)| ≤ C := hC _ (by rw [norm_smul,Real.norm_of_nonneg
    (zero_le_one.trans (hr₁.trans hb₁)),hu,mul_one])
  have hdiff : |g y - g (b • u)| ≤ 3 * K := by
    rw [← hru]
    rcases le_total r b with h | h
    · rw [abs_sub_comm]
      exact axialPhase_second_variation H hd s hu hr h hb
    · exact axialPhase_second_variation H hd s hu hb₁ h hy
  change |g y| ≤ _
  calc
    |g y| = |(g y - g (b • u)) + g (b • u)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans ((add_le_add hdiff hbound).trans_eq (add_comm _ _))

theorem axialPhase_second_core {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hsmall : K * B.ε * |Real.log B.ε| ≤ 1) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.r₁)
    {C : ℝ} (hC : ∀ z : ℝ², ‖z‖ = B.r₁ → |iteratedDeriv 2 (fun u ↦ B.Θ u z t) s| ≤ C) :
    |iteratedDeriv 2 (fun u ↦ B.Θ u y t) s| ≤ C + K := by
  let f (p : Q) := B.Θ p.1 p.2 t
  let g (z : ℝ²) := iteratedDeriv 2 (fun u ↦ B.Θ u z t) s
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr₁K := H.scales.2.2.2.2.2.2.1
  have hr₀ := zero_lt_one.trans_le hr₁
  have hR : B.r₁ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [H.scales.2.2.2.2.2.2.2.1,hr₀]
  let r := ‖y‖
  let u := if y = 0 then (EuclideanSpace.single (0 : Fin 2) 1 : ℝ²) else r⁻¹ • y
  have hu : ‖u‖ = 1 := by
    unfold u
    split
    · simp
    · rename_i hn
      have hh := norm_pos_iff.mpr hn
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne']
  have hru : r • u = y := by
    unfold u
    split
    · rename_i h
      simp [r,h]
    · rename_i h
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
  have hnorm (q : ℝ) (hq : 0 ≤ q) : ‖q • u‖ = q := by
    rw [norm_smul,Real.norm_of_nonneg hq,hu,mul_one]
  have hsmooth (z : ℝ²) (hz : ‖z‖ ≤ B.r₁) : ContDiffAt ℝ ∞ f (s,z) :=
    Hs.smooth.1.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,mem_ball_zero_iff.mpr (hz.trans_lt hR)⟩)
  have hg (z : ℝ²) (hz : ‖z‖ ≤ B.r₁) : ContDiffAt ℝ 1 g z := by
    have h := hsmooth z hz
    let F (z : Q) := along axialDirection (along axialDirection f) z
    have hF := along_smooth (X := axialDirection) contDiffAt_const
      (along_smooth (X := axialDirection) contDiffAt_const h)
    have he : (fun v ↦ F (s,v)) =ᶠ[𝓝 z] g := by
      have hg := (h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)
      have hmap : Tendsto (Prod.mk s : ℝ² → Q) (𝓝 z) (𝓝 (s,z)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [hmap.eventually hg] with z hz
      exact along_axialDirection_two_eq hz
    have hF' : ContDiffAt ℝ 1 (fun z ↦ F (s,z)) z :=
      (hF.comp z (contDiff_prodMk_right s).contDiffAt).of_le (by simp)
    exact hF'.congr_of_eventuallyEq he.symm
  have hjet (z : ℝ²) (hz : ‖z‖ ≤ B.r₁) : ‖fderiv ℝ g z‖ ≤ 1 := by
    have hj := H.coreJets 1 2 0 (by decide) (by decide) s z
      (mem_closedBall_zero_iff.mpr (hz.trans (by linarith only [hr₀])))
    have hj' : ‖tubeJet B.T B.Θ 1 2 0 s z t‖ ≤ 1 := by
      simpa only [Nat.one_ne_zero,Nat.zero_le,ite_false,ite_true] using
        ((le_max_right _ _).trans hj).trans hsmall
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [tubeJet_axial_normal_two (T := B.T) (F := B.Θ) (t := t) (hsmooth z hz)]
    exact ((tubeJet B.T B.Θ 1 2 0 s z t).le_opNorm (fun _ ↦ v)).trans
      (by simpa only [Fin.prod_univ_one,mul_assoc] using mul_le_mul_of_nonneg_right hj' (norm_nonneg v))
  let G (q : ℝ) := g (q • u)
  have hD (q : ℝ) (hq : q ∈ Icc r B.r₁) : HasDerivAt G (fderiv ℝ g (q • u) u) q := by
    have hq₀ := (norm_nonneg y).trans hq.1
    have h := (hg _ ((hnorm q hq₀).trans_le hq.2)).differentiableAt (by norm_num)
    have hh := h.hasFDerivAt.comp_hasDerivAt q ((hasDerivAt_id q).smul_const u)
    change HasDerivAt G _ q at hh
    simpa only [one_smul] using hh
  have hb (q : ℝ) (hq : q ∈ Ico r B.r₁) : ‖fderiv ℝ g (q • u) u‖ ≤ 1 := by
    have hn := (hnorm q ((norm_nonneg y).trans hq.1)).trans_le hq.2.le
    exact ((fderiv ℝ g (q • u)).le_opNorm u).trans ((mul_le_mul_of_nonneg_right (hjet _ hn)
      (norm_nonneg _)).trans_eq (by rw [hu,one_mul]))
  have hvar : ‖G B.r₁ - G r‖ ≤ 1 * (B.r₁ - r) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun q hq ↦ (hD q hq).hasDerivWithinAt)
      hb B.r₁ ⟨hy,le_rfl⟩
  have hGr : G r = g y := congrArg g hru
  have hmax : |G B.r₁| ≤ C := hC _ (hnorm B.r₁ hr₀.le)
  change |g y| ≤ _
  rw [← hGr]
  have hh : |G r| ≤ |G B.r₁ - G r| + |G B.r₁| := by
    have he : G r = -(G B.r₁ - G r) + G B.r₁ := by ring
    exact (congrArg abs he).le.trans ((abs_add_le ..).trans_eq (by rw [abs_neg]))
  exact hh.trans (by
    rw [Real.norm_eq_abs,one_mul] at hvar
    linarith only [hvar,hmax,hr₁K,norm_nonneg y])

end GPFilament.LiftStatic

end
