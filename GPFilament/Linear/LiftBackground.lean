/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundRestrict
public import GPFilament.Linear.LiftBackgroundIntegralFields
public import GPFilament.Linear.LiftBackgroundCoreRate
public import GPFilament.Linear.LiftBackgroundStrainBounds
public import GPFilament.Linear.LiftBackgroundTubeStatic
public import GPFilament.Linear.LiftBackgroundOutside

/-! # The lift background from the tube, exterior and gauge hypotheses -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000 in
/-- L6: the properties of the background that §8 uses follow from those in the tube, those outside, and those of the velocity field and the gauge. The constant does not depend on the comparison radius `d'`. -/
theorem lift_background (w : ℝ → ℝ) (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {d : ℝ} (hd : 0 < d) : ∃ K' : ℝ, ∀ d' ∈ Ioc 0 d, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ}, B.d = d → B.ε < ε₀ →
    IsSlabBounded B.T B.V → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧ IsOuterBackground K B t ∧ IsGaugeBackground K B t ∧
      ∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n (uncurry (rescaledResidual B.c B.T B.V)) (univ ×ˢ Icc 0 B.T) (x, t)‖ ≤ B.ε ^ 10) →
      ∀ t ∈ Icc 0 B.T, IsLiftBackground w K' P {B with d := d'} μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K' := by
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1,fun d' hd' ↦ ⟨1,zero_lt_one,?_⟩⟩
    intro B μ hBd he hSlab h t ht
    have H := (h t ht).1
    have hK₀ := H.positive.1.trans_le H.scales.1
    have hInv := H.speed_mem.1.trans H.speed_mem.2
    have hSq : 1 ≤ K*K := (inv_le_iff_one_le_mul₀ hK₀).mp hInv
    exact (hK (by nlinarith only [hSq,mul_pos hK₀ (sub_pos.mpr (lt_of_not_ge hK))])).elim
  have hKn := zero_le_one.trans hK
  obtain ⟨A,hA,hAB⟩ := tube_slope_bounds hw hKn hd P
  obtain ⟨S,hS,hSB⟩ := global_slopes hw hKn hd P
  obtain ⟨D,hD,hDB⟩ := global_scalar hK hd P hw
  obtain ⟨C,hC,hCB⟩ := pointwise_bounds (P := P) hw hK hS hD hd
  obtain ⟨R₀,hR₀,hwR⟩ := profile_lower_tail hw
  let M := modulusConstant K P d
  let V := baseVolumeConstant K d
  let J := (3*Real.pi)*(K*K)*((1/2 : ℝ)^(-1/4:ℝ) / (1/4))
  let I₁ := C^3*V
  let I₂ := 2^(3/2:ℝ)*(C^(3/2:ℝ)*2^(3/2:ℝ)*V+C^(3/2:ℝ)*J)
  let L₁ := (16*d)⁻¹
  let L₂ := K^2/(8*d)
  let L₃ := 2*A+K^2+2*K
  let K' := 1+K+C+I₁+I₂+L₁+L₂+L₃
  have hM : 0 < M := modulus_constant_pos hKn hd P
  have hV : 0 ≤ V := by unfold V baseVolumeConstant; positivity [Real.pi_pos]
  have hJ : 0 ≤ J := by unfold J; positivity [Real.pi_pos]
  have hI₁ : 0 ≤ I₁ := by unfold I₁; positivity
  have hI₂ : 0 ≤ I₂ := by unfold I₂; positivity
  have hL₁ : 0 ≤ L₁ := by unfold L₁; positivity
  have hL₂ : 0 ≤ L₂ := by unfold L₂; positivity
  have hL₃ : 0 ≤ L₃ := by unfold L₃; positivity
  have hK' : K ≤ K' := by dsimp only [K']; linarith
  have hCK' : C ≤ K' := by dsimp only [K']; linarith
  have h1K' : 1 ≤ K' := hK.trans hK'
  refine ⟨K',?_⟩
  intro d' hd'
  obtain ⟨hd'₀,hd'd⟩ := hd'
  let L := 1+(3*K+1)+(2*A+K)+2*K^2+Real.exp 1*M+(3*K+4*K*A+96*K^2*S)+3*C+
    S*((4*d')⁻¹+1)
  have hL₀ : 0 ≤ S*((4*d')⁻¹+1) := by positivity
  have hL₄ : 0 ≤ 3*K+4*K*A+96*K^2*S := by positivity
  have hL₅ : 0 ≤ Real.exp 1*M := by positivity
  have hL₆ : 0 ≤ 2*A+K := by positivity
  have hL₇ : 0 ≤ 3*K+1 := by positivity
  have hL₈ : 0 ≤ 2*K^2 := by positivity
  obtain ⟨η,hη,hSmall⟩ := power_log_margin (show (7/8:ℝ)<1 by norm_num) L 1
  obtain ⟨δ,hδ,hDef⟩ := power_log_margin (show (1/8:ℝ)<3/2 by norm_num) (C^(3/2:ℝ)*V) 2
  obtain ⟨ζ,hζ,hPot⟩ := power_log_margin (show (0:ℝ)<3/16 by norm_num) 1 2
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  let α := min (Real.exp (-1)) (min (Real.log (3/2)) (Real.log (3/2)/M))
  let β := min (d'/(2*K)) (4*d'/R₀)
  let ε₀ := min (min η δ) (min ζ (min α β))
  have hα : 0 < α := by dsimp only [α]; positivity
  have hR₀pos := zero_lt_one.trans_le hR₀
  have hβ : 0 < β := by dsimp only [β]; positivity
  refine ⟨ε₀,by dsimp only [ε₀]; positivity,?_⟩
  intro B μ hBd hε hSlab h t ht
  obtain ⟨hb,ho,hg,hRes⟩ := h t ht
  have he := hb.positive.2.2.1
  have hT := hb.positive.2.1
  let r := 4*d'/B.ε
  let B' : FilamentData := {B with d := d'}
  have hBall : ball (0:ℝ²) (8*d'/B.ε) ⊆ ball 0 (8*B.d/B.ε) :=
    ball_subset_ball (radius_le he (by rwa [hBd]))
  have hbs : d' ∈ Ioc 0 B.d := ⟨hd'₀,by rwa [hBd]⟩
  have hεη := hε.trans_le ((min_le_left _ _).trans (min_le_left η δ))
  have hεδ := hε.trans_le ((min_le_left _ _).trans (min_le_right η δ))
  have hεζ := hε.trans_le ((min_le_right _ _).trans (min_le_left ζ _))
  have hεα : B.ε < α := hε.trans_le ((min_le_right _ _).trans ((min_le_right ζ _).trans (min_le_left α β)))
  have hεβ : B.ε < β := hε.trans_le ((min_le_right _ _).trans ((min_le_right ζ _).trans (min_le_right α β)))
  have hE := hεα.trans_le (min_le_left (Real.exp (-1)) _)
  have he₁ : B.ε ≤ 1 := hE.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hLog : 1 ≤ |Real.log B.ε| := by
    have H := Real.log_le_log he hE.le
    rw [Real.log_exp] at H
    linarith only [H,neg_le_abs (Real.log B.ε)]
  have heLog : B.ε ≤ Real.log (3/2) :=
    (hεα.trans_le ((min_le_right _ _).trans (min_le_left (Real.log (3/2)) _))).le
  have hML : M * B.ε ≤ Real.log (3/2) := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp
      (hεα.trans_le ((min_le_right _ _).trans (min_le_right (Real.log (3/2)) _))).le
  have hML' : M * B.ε ≤ 1 := hML.trans (by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)])
  have hEK : B.ε*K ≤ d'/2 := by
    have H := (lt_div_iff₀ (show 0 < 2*K by positivity)).mp
      (hεβ.trans_le (min_le_left (d'/(2*K)) _))
    linarith only [H]
  have hER : R₀ ≤ r := by
    apply (le_div_iff₀ he).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le hR₀)).mp
      (hεβ.trans_le (min_le_right _ (4*d'/R₀))).le
  have hr : 8*B.r₁ ≤ r := by
    apply (le_div_iff₀ he).mpr
    have H := mul_le_mul_of_nonneg_right hb.scales.2.2.1 he.le
    nlinarith only [hEK,H]
  have hr' : r ≤ 4*B.d/B.ε := by
    rw [hBd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd'd (by norm_num)) he.le
  have hR₅ : r < 5*B.d/B.ε := hr'.trans_lt (div_lt_div_of_pos_right (by linarith [hb.positive.2.2.2]) he)
  have hR₈ : r < 8*B.d/B.ε := hR₅.trans (div_lt_div_of_pos_right (by linarith [hb.positive.2.2.2]) he)
  have hrr : B.r₁ ≤ r := (by linarith only [hb.scales.2.1] : B.r₁ ≤ 8*B.r₁).trans hr
  have hR₄ : 4*B.r₁ < r := (by linarith only [hb.scales.2.1] : 4*B.r₁ < 8*B.r₁).trans_le hr
  have hR₂ : 2*B.r₁ < r := (by linarith only [hb.scales.2.1] : 2*B.r₁ < 8*B.r₁).trans_le hr
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have heLog₀ : 0 ≤ B.ε * |Real.log B.ε| := by positivity
  have hεle : B.ε ≤ B.ε*|Real.log B.ε| := le_mul_of_one_le_right he.le hLog
  have h7 : ∀ a ≤ L, a*(B.ε*|Real.log B.ε|) ≤ B.ε^(7/8:ℝ) := by
    intro a ha
    have H := hSmall B.ε ⟨he,hεη⟩
    rw [Real.rpow_one,pow_one,mul_assoc] at H
    exact (mul_le_mul_of_nonneg_right ha heLog₀).trans H
  have h7_one : B.ε^(7/8:ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
  have h7_3 : B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have h3 (a : ℝ) (ha : a ≤ L) := (h7 a ha).trans h7_3
  have hl1 : B.ε * |Real.log B.ε| ≤ 1 := (by simpa only [one_mul] using
    (h7 1 (by dsimp only [L]; linarith)).trans h7_one)
  have hce : B.c ≤ B.ε*|Real.log B.ε| := (epsilon_scales he he₁ hLog).2.1
  have hc₁ := hce.trans hl1
  have hc₂ : B.c^2 ≤ B.c := by nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]
  have hDef' : C^(3/2:ℝ) * baseVolumeConstant K B.d * B.ε^(3/2:ℝ) * |Real.log B.ε|^2 ≤
      B.ε^(1/8:ℝ) := by
    rw [hBd]
    exact hDef B.ε ⟨he,hεδ⟩
  have hPot' : B.ε^(3/16:ℝ)*|Real.log B.ε|^2 ≤ 1 := by
    simpa only [one_mul,Real.rpow_zero] using hPot B.ε ⟨he,hεζ⟩
  have hBase (x : ℝ³) (hx : B.r₁ ≤ B.dist t x) :=
    hSB hBd hb ho hg he₁ hLog x hx
  have hPW (x : ℝ³) (hx : B.r₁ ≤ B.dist t x) : Pointwise B t x C := by
    have he₄ : B.ε*K ≤ 4*d := by linarith only [hEK,hd'd,hd]
    exact hCB hBd hb hg he₁ hLog hl1 hx (norm_field_off_core hw hb ho he₁ (by rwa [hBd]) x hx)
      (fun i hi ↦ hRes i (hi.trans (by decide)) x)
      (hDB hBd he₁ he₄ hT (fun τ hτ ↦ ⟨(h τ hτ).1,(h τ hτ).2.1,(h τ hτ).2.2.1⟩) ht hx)
      (hBase x hx)
  obtain ⟨hOutsideD,hMixed,hPotential⟩ := integral_fields hb hC hCK' hPW he₁ hLog hrr
    ((by linarith only [hb.scales.2.1,hr] : (1/2:ℝ) < r).trans hR₈)
    (by rw [hBd]; change I₁ ≤ K'; dsimp only [K']; linarith)
    hDef' (by rw [hBd]; change I₂ ≤ K'; dsimp only [K']; linarith) hPot'
  have hTube (s : ℝ) (y : ℝ²) (hy₁ : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8*B.d/B.ε) :=
    hAB hBd hb he₁ hLog s y hy₁ hy
  have hStatic (s : ℝ) (y : ℝ²) (hy₁ : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8*B.d/B.ε) :=
    tube_static_bounds hw hb hg he₁ hLog (by rwa [hBd]) hy₁ hy hA (hTube s y hy₁ hy)
  have hLsmall : K*B.ε*|Real.log B.ε| ≤ B.ε^(7/8:ℝ) := by
    rw [mul_assoc]
    exact h7 K (by dsimp only [L]; linarith)
  have hP (s : ℝ) (y : ℝ²) (hy : y ∈ closedBall 0 (2*B.r₁)) :=
    core_profiles hb hLsmall h7_one (hR₂.trans hR₈) s y hy
  have hGauge (x : ℝ³) : B.c * |B.θ x t| ≤ B.ε^(7/8:ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul (hg.gauge x).1 hce hc hKn).trans (h7 K (by dsimp only [L]; linarith))
  have hStatic' : IsStaticBackground w K' B' t := by
    refine
      { scales := ⟨hb.positive.1,hb.scales.1.trans hK',hT,he,hd'₀,hb.scales.2.1,
          hb.scales.2.2.1.trans hK',hr,ht⟩
        data := ⟨hSlab,hg.smooth.1,hg.smooth.2⟩
        tube := (restrict_moving hb.toIsMovingTube hbs hK').tubes t ht
        speed_mem := speed_enlarge (B := B) hb hK'
        curvature := fun s ↦ (curvature_le hb s).trans
          (mul_le_mul_of_nonneg_right (by rw [hBd]; change L₁ ≤ K'; dsimp only [K']; linarith) he.le)
        connection := fun s ↦ (connection_le hb s).trans
          (by rw [hBd]; change L₂ ≤ K'; dsimp only [K']; linarith)
        smooth := ⟨(tube_space_smooth ht hb.tubeSmooth.1).mono (prod_mono_right hBall),
          (tube_space_smooth ht hb.tubeSmooth.2.1).mono (prod_mono_right hBall)⟩
        field := fun s y hy ↦ (hb.tubeField t ht s y (hBall hy)).1
        core := fun s y hy ↦ ⟨(hP s y hy).1,(hP s y hy).2.1,(hP s y hy).2.2.1.trans h1K'⟩
        corePhase := fun s y hy ↦ ⟨(hP s y hy).2.2.2.1,(hP s y hy).2.2.2.2.trans hK'⟩
        velocity := ?_
        gauge := fun x _ ↦ hGauge x
        modulus := ?_
        slope := ?_
        longDrift := ?_
        drift := ?_
        defects := ?_
        outside := ?_
        outsideDefect := hOutsideD }
    · intro x
      have H := mul_le_mul_of_nonneg_left (velocity_low hg he x).1 hc
      rw [mul_left_comm B.c K,c_velocity_scale he] at H
      exact H.trans (h7 K (by dsimp only [L]; linarith))
    · intro s y hy hY
      have H := (hStatic s y hY (mem_ball_zero_iff.mp (hBall hy))).1
      rw [hBd] at H
      exact H.trans ((mul_le_mul_of_nonneg_left hεle hL₅).trans
        (h3 (Real.exp 1*M) (by dsimp only [L]; linarith)))
    · intro s y hy hY u
      exact ((hTube s y hY (mem_ball_zero_iff.mp (hBall hy))).2.2 u).1.trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hεle hA).trans
          (h7 A (by dsimp only [L]; linarith))) (norm_nonneg _))
    · intro s y hy hY
      exact (hStatic s y hY (mem_ball_zero_iff.mp (hBall hy))).2.1.trans
        (by rw [mul_assoc]; exact h7 (2*A+K) (by dsimp only [L]; linarith))
    · intro s y hy hY u
      exact ((hStatic s y hY (mem_ball_zero_iff.mp (hBall hy))).2.2.1 u).trans
        (mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact h3 (2*A+K) (by dsimp only [L]; linarith))
          (norm_nonneg _))
    · intro x hx
      have H := hPW x hx
      exact ⟨H.sDefect.trans (mul_le_mul_of_nonneg_right hCK' hc),fun hx' ↦
        (H.eDefect (hx'.trans_le (radius_le he hbs.2))).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCK' hc)
            (zero_le_one.trans (hb.scales.2.1.trans hx)))⟩
    · intro x hx
      have hx' := hrr.trans hx
      refine ⟨norm_field_outside hw hb ho he₁ heLog (by rwa [hBd]) hwR x (hER.trans hx) hx',?_⟩
      intro u
      have hRpos : 0 < r := div_pos (by positivity) he
      have hInv : (B.dist t x)⁻¹ ≤ B.ε*(4*d')⁻¹ :=
        (inv_anti₀ hRpos hx).trans_eq (by dsimp only [r]; rw [inv_div,div_eq_mul_inv])
      have hBound : S*((B.dist t x)⁻¹+B.ε*|Real.log B.ε|) ≤ (S*((4*d')⁻¹+1))*(B.ε*|Real.log B.ε|) := by
        have H := mul_le_mul_of_nonneg_right hεle (inv_nonneg.mpr (by positivity : 0 ≤ 4*d'))
        exact (mul_le_mul_of_nonneg_left (add_le_add (hInv.trans H) le_rfl) hS).trans_eq (by ring)
      exact ((hBase x hx' u).2.1.trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (h3 _ (by dsimp only [L]; linarith)) (norm_nonneg _))
  have hRate : IsRateBackground w K' B' t := by
    refine
      { toIsStaticBackground := hStatic'
        strain := fun x u ↦ (strain_le hg he x u).trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
        coreStrain := ?_
        coreRate := core_rate (B := B) hb hg (hR₂.trans hR₅)
          (by rw [mul_assoc]; exact h7 (3*K+1) (by dsimp only [L]; linarith)) hLog
        annulus := ?_
        annulusSlope := ?_
        driftRate_le := fun x hx u ↦ ((hPW x hx).driftRate_le u).trans
          (mul_le_mul_of_nonneg_right hCK' (norm_nonneg _))
        density := fun x hx ↦ (hPW x hx).density.trans hCK'
        mixed := hMixed
        potential := hPotential }
    · intro s y hy u
      have hyK := (mem_closedBall_zero_iff.mp hy).trans (by linarith only [hb.scales.2.2.1] : 2*B.r₁ ≤ 2*K)
      have H : K*B.ε*‖y‖ ≤ (2*K^2)*B.ε := by
        exact (mul_le_mul_of_nonneg_left hyK (by positivity : 0 ≤ K*B.ε)).trans_eq (by ring)
      have H' := H.trans ((mul_le_mul_of_nonneg_left hεle hL₈).trans
        (h7 (2*K^2) (by dsimp only [L]; linarith)))
      exact (core_strain_bound (s := s) hb.toIsMovingTube hg ht y u).trans
        (add_le_add (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
          (mul_le_mul_of_nonneg_right H' (sq_nonneg _)))
    · intro x hx hx'
      change B.r₁ ≤ B.dist t x at hx
      change B.dist t x ≤ 4*B.r₁ at hx'
      have H := hPW x hx
      have hx₀ := hx'.trans_lt (hR₄.trans hR₈)
      obtain ⟨s,y,hPt,hDist⟩ := point_of_distance hb.toIsMovingTube ht hx₀
      have hy := hDist.trans_lt hx₀
      have hyK := hDist.le.trans (hx'.trans (by linarith only [hb.scales.2.2.1] : 4*B.r₁ ≤ 4*K))
      have hSA (i : Fin 3) : |phaseSlope (B.V · t) (B.point t s y) (EuclideanSpace.single i 1)| ≤ 2*S := by
        rw [← hPt]
        have HH := (hBase x hx (EuclideanSpace.single i 1)).1
        have hInv := (inv_le_one₀ (zero_lt_one.trans_le (hb.scales.2.1.trans hx))).mpr (hb.scales.2.1.trans hx)
        exact HH.trans (by simpa using
          (mul_le_mul_of_nonneg_left (add_le_add hInv hl1) hS).trans_eq (by ring))
      have hJsmall := h3 (3*C) (by dsimp only [L]; linarith)
      have hCeps : C*B.ε ≤ B.ε^(3/4:ℝ) := by
        exact (mul_le_mul_of_nonneg_left hεle hC).trans (h3 C (by dsimp only [L]; linarith))
      refine ⟨?_,?_,?_,H.densityGrad.trans hCeps⟩
      · intro u
        rw [hPt]
        refine (drift_rate_tube hb.toIsMovingTube hg ht y hSA
          (hTube s y (hx.trans_eq hDist.symm) hy).2.1 u).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have hAS := mul_le_mul_of_nonneg_left hεle (show 0 ≤ 4*K*A by positivity)
        have hSS := mul_le_mul_of_nonneg_left hεle (show 0 ≤ 96*K^2*S by positivity)
        have hYS := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyK
          (show 0 ≤ 12*K*B.ε by positivity)) (show 0 ≤ 2*S by positivity)
        exact (by nlinarith only [hAS,hSS,hYS] : _ ≤ (3*K+4*K*A+96*K^2*S)*(B.ε*|Real.log B.ε|)).trans
          (h3 _ (by dsimp only [L]; linarith))
      · exact H.mixed.trans (by nlinarith only
          [mul_le_mul_of_nonneg_left hce hC,mul_le_mul_of_nonneg_left hεle hC,hJsmall,mul_nonneg hC heLog₀])
      · have hεpow := Real.rpow_le_one he.le he₁ (show (0:ℝ) ≤ 1/8 by norm_num)
        exact H.potential.trans (by nlinarith only
          [mul_le_mul_of_nonneg_left (hc₂.trans hce) hC,mul_le_mul_of_nonneg_left hεle hC,
           mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hc hεpow).trans hce) hC,hJsmall])
    · intro s y hy hY
      have hY₀ := (mem_closedBall_zero_iff.mp hy).trans_lt (hR₂.trans hR₈)
      exact (hTube s y hY hY₀).1.trans <|
        (mul_le_mul_of_nonneg_left hεle hA).trans (h3 A (by dsimp only [L]; linarith))
  refine ⟨copied_fields hb hg hK' hbs hRate ?_ hRes,fun x ↦ (hGauge x).trans (h7_one.trans h1K')⟩
  intro s y hY hy
  exact ((hStatic s y hY (hy.trans hR₈)).2.2.2 (hy.trans hR₅)).trans <|
    mul_le_mul_of_nonneg_right (by change L₃ ≤ K'; dsimp only [K']; linarith) (by positivity)

end GPFilament
