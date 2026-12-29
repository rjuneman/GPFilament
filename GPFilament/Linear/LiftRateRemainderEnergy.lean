/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderTangential
public import GPFilament.Linear.LiftRateRemainderTransverse
import GPFilament.Linear.LiftRateRemainderRadial
public import GPFilament.Linear.LiftRateBudget
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.SymplecticDerivBounds

/-! # The auxiliary energy of the material remainder -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff Topology Interval

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Integrate a pointwise square-density bound against the common radial weight. -/
theorem remainderWeight_integrate {B : FilamentData} {d : ℝ} (hd : B.d = d)
    (he : 0 < B.ε) (hd₀ : 0 < d) (hd₁ : d ≤ 1) (hR : 1 ≤ B.R) {f : ℝ² → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ y ∈ ball (0:ℝ²) B.R, ‖f y‖ ≤ M*remainderWeight B y^2) :
    ∫ y in ball (0:ℝ²) B.R, f y ≤ M*(128*Real.pi*(1+|Real.log (4*d)|)^2) := by
  have hh : IntegrableOn (fun y ↦ M*remainderWeight B y^2) (ball (0:ℝ²) B.R) :=
    (((remainderWeight_continuous he).pow 2).const_mul M).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le hh
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall h))).trans ?_)
  rw [integral_const_mul]
  have hEq : B.R = 4*d/B.ε := by unfold FilamentData.R; rw [hd]
  have hR' : 1 ≤ 4*d/B.ε := hEq ▸ hR
  exact mul_le_mul_of_nonneg_left
    (by simpa only [remainderWeight,← hEq] using (remainder_log_mass he hd₀ hd₁ hR')) hM

set_option maxHeartbeats 850000 in
theorem materialRemainder_long_mass_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ}
      (_ht : t ∈ Icc 0 B.T), B.d = d → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        let ζ := materialRemainder B a t
        B.longForm t ζ ≤ C*(B.coeffSq (fun s ↦ B.ε • deriv a s)+B.ε^2*B.coeffSq a) ∧
          (∫ x, ‖ζ x‖^2) ≤ C*B.coeffSq a := by
  obtain ⟨A,hA,hpt⟩ := remainder_pointwise_tangential hw K P d hd₀ hd₁
  let k := max 1 K
  let D := 128*Real.pi*(1+|Real.log (4*d)|)^2
  let C := 15*k*A^2*D
  have hD : 0 ≤ D := by unfold D; positivity
  have hk : 1 ≤ k := le_max_left _ _
  refine ⟨C,by unfold C; positivity [zero_le_one.trans hk],?_⟩
  intro B μ H t ht hd he hlog hsmall hm a ha hp ζ
  have Ht := H t ht
  have hS := Ht.toIsRateBackground.toIsStaticBackground
  have hε := Ht.scales.2.2.2.1
  have hK := gram_background_K Ht
  have hKl := zero_le_one.trans hK
  have hkK : k = K := max_eq_right hK
  have hR := gram_radius_ge_one Ht
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hζ := (materialRemainder_sobolev Ht ha hp).1
  let f := Regional.longDensity B t ζ
  let E (s : ℝ) := ‖B.ε • deriv a s‖^2+B.ε^2*‖a s‖^2
  have hE (s : ℝ) : 0 ≤ E s := by unfold E; positivity
  have hEcont : Continuous E :=
    (((ha.of_le (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).deriv'.continuous.const_smul B.ε).norm.pow 2).add
      ((ha.continuous.norm.pow 2).const_mul _)
  have hpL (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 B.R) :
      ‖f (s,y)‖ ≤ (15*k*A^2*B.ε⁻¹*E s)*remainderWeight B y^2 := by
    let Z := remainderWeight B y
    let M := A*B.ε*Z*(‖a s‖+‖deriv a s‖)
    let χ := B.cut ‖y‖
    let V := B.V (B.point t s y) t
    let u := ‖fderiv ℝ ζ (B.point t s y) (B.tangent t s)‖
    let v := ‖fderiv ℝ (quotient (B.V · t) ζ) (B.point t s y) (B.tangent t s)‖
    have hχ := Regional.cut_mem B ‖y‖
    have hR₀ := (mem_ball_zero_iff.mp hy).le
    have ⟨_,hU,hV⟩ := hpt H ht hd he hlog hsmall hm ha hp s y hy
    have hp₁ : (1-χ)*u^2 ≤ M^2 := by
      by_cases hr : 2*B.r₁ ≤ ‖y‖
      · rw [show χ = 1 from Regional.cut_one hS hr,sub_self,zero_mul]
        exact sq_nonneg _
      · exact (mul_le_of_le_one_left (sq_nonneg u) (sub_le_self _ hχ.1)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hU (le_of_not_ge hr)) 2)
    have hp₂ : χ*(‖V‖^2*v^2) ≤ 4*M^2 := by
      by_cases hr : ‖y‖ ≤ B.r₁
      · rw [show χ = 0 from Regional.cut_zero hS (norm_nonneg _) hr,zero_mul]
        positivity
      · have hr' := lt_of_not_ge hr
        have hv := hV hr'
        have hV' := (remainder_outer_V hw Ht (hd.trans_le hd₁) hm s hr'.le hy).2
        exact (mul_le_of_le_one_left (by positivity) hχ.2).trans
          ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hV' 2)
            (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by norm_num)).trans_eq (by ring))
    have hJ : Regional.jac B t (s,y) ≤ B.ε⁻¹*(3/2*K) := by
      have heq : Regional.jac B t (s,y) = B.ε⁻¹*B.area t s y := by
        unfold Regional.jac Regional.lam Exterior.tubeJacobian FilamentData.area
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (gram_area_value Ht s hR₀).1) (inv_nonneg.mpr hε.le)
    have hf := Regional.longDensity_nonneg hS ζ (s,y) (hR₀.trans hR'.le)
    rw [Real.norm_of_nonneg hf]
    change Regional.jac B t (s,y)*((1-χ)*u^2+χ*(‖V‖^2*v^2)) ≤ _
    calc
      _ ≤ (B.ε⁻¹*(3/2*K))*(M^2+4*M^2) := mul_le_mul hJ (add_le_add hp₁ hp₂)
        (by positivity [sub_nonneg.mpr hχ.2,hχ.1]) (by positivity)
      _ = ((B.ε⁻¹*(3/2*K))*5*A^2*B.ε^2*Z^2)*(‖a s‖+‖deriv a s‖)^2 := by unfold M; ring
      _ ≤ ((B.ε⁻¹*(3/2*K))*5*A^2*B.ε^2*Z^2)*(2*(‖a s‖^2+‖deriv a s‖^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖a s‖-‖deriv a s‖)]) (by positivity)
      _ = _ := by unfold E; rw [hkK,norm_smul,Real.norm_of_nonneg hε.le]; unfold Z; ring
  refine ⟨?_,?_⟩
  · obtain ⟨δ,hδ,hδV⟩ := Regional.lower_V_off_core hw
    have hcont := Regional.longDensity_continuousOn hS hδ (hδV hS hm) hζ
    have hsub : Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R ⊆ univ ×ˢ ball 0 (Regional.radius B) := fun p hp ↦
      ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hR')⟩
    have hic : IntegrableOn f (Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R) :=
      (hcont.mono hsub).integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
    have hi : IntegrableOn f (uIoc 0 B.L ×ˢ ball 0 B.R) :=
      hic.mono_set (prod_mono (by rw [uIoc_of_le Ht.scales.1.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall)
    have hB (s : ℝ) : (∫ y in ball (0:ℝ²) B.R, f (s,y)) ≤ C*B.ε⁻¹*E s := by
      have h := remainderWeight_integrate hd hε hd₀ hd₁ hR
        (show 0 ≤ 15*k*A^2*B.ε⁻¹*E s by positivity [zero_le_one.trans hk,hE s]) (hpL s)
      exact h.trans_eq (by unfold C D; ring)
    rw [FilamentData.longForm,Regional.longFormOn_eq]
    calc
      _ ≤ ∫ s in (0:ℝ)..B.L, (C*B.ε⁻¹)*E s :=
        intervalIntegral.integral_mono_on Ht.scales.1.le (Regional.intervalIntegrable_nested measurableSet_ball hi)
          ((hEcont.const_mul _).intervalIntegrable _ _) (fun s _ ↦ hB s)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        unfold E FilamentData.coeffSq
        have hi₀ : IntervalIntegrable (fun s : ℝ ↦ ‖B.ε • deriv a s‖^2) volume 0 B.L :=
          (((ha.of_le (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).deriv'.continuous.const_smul B.ε).norm.pow 2).intervalIntegrable _ _
        have hi₁ : IntervalIntegrable (fun s : ℝ ↦ B.ε^2*‖a s‖^2) volume 0 B.L :=
          ((ha.continuous.norm.pow 2).const_mul (B.ε^2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi₀ hi₁,intervalIntegral.integral_const_mul]
        ring
  · have hcont : Continuous (fun x ↦ ‖ζ x‖^2) := hζ.continuous.norm.pow 2
    rw [LiftTime.tube_integral Ht.toIsMovingTube ht hcont (fun x hx ↦ by
      have hRpos := LiftGeometry.radius_pos Ht.toIsMovingTube
      simp [ζ,materialRemainder_zero_of_dist H ht hp (x := x) (by linarith)])]
    let g (s : ℝ) (y : ℝ²) := B.area t s y*‖ζ (B.point t s y)‖^2
    have hg : Continuous (uncurry g) := by
      have hTube := LiftGeometry.large_tube Ht.toIsMovingTube ht
      exact ((SymplecticDeriv.area_smooth_slice Ht.toIsMovingTube ht).continuous.mul
        (hcont.comp (Exterior.tubePoint_smooth hTube.framed).continuous))
    have hsub : uIoc 0 B.L ×ˢ ball (0:ℝ²) B.R ⊆ Icc 0 B.L ×ˢ closedBall 0 B.R :=
      prod_mono (by rw [uIoc_of_le Ht.scales.1.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall
    have hi : IntegrableOn (uncurry g) (uIoc 0 B.L ×ˢ ball (0:ℝ²) B.R) :=
      (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hsub
    have hB (s : ℝ) : (∫ y in ball (0:ℝ²) B.R, g s y) ≤ C*‖a s‖^2 := by
      have hpt' (y : ℝ²) (hy : y ∈ ball 0 B.R) :
          ‖g s y‖ ≤ (15*k*A^2*‖a s‖^2)*remainderWeight B y^2 := by
        have harea := gram_area_value Ht s (mem_ball_zero_iff.mp hy).le
        have hh := (hpt H ht hd he hlog hsmall hm ha hp s y hy).1
        unfold g
        have harea₀ := (lift_area_bounds Ht.toIsMovingTube ht s (mem_ball_zero_iff.mp hy).le).1
        have hpos : 0 ≤ B.area t s y := (by positivity [gram_speed_pos Ht] : 0 ≤ speed B.γ t/2).trans harea₀
        rw [Real.norm_of_nonneg (mul_nonneg hpos (sq_nonneg _))]
        refine (mul_le_mul ((le_abs_self _).trans harea.1) (pow_le_pow_left₀ (norm_nonneg _) hh 2)
          (sq_nonneg _) (by positivity)).trans ?_
        rw [hkK]
        nlinarith only [show 0 ≤ K*A^2*‖a s‖^2*remainderWeight B y^2 by positivity]
      exact (remainderWeight_integrate hd hε hd₀ hd₁ hR (by positivity [zero_le_one.trans hk]) hpt').trans_eq
        (by unfold C D; ring)
    change B.ε⁻¹*(∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) B.R, g s y) ≤ _
    calc
      _ ≤ B.ε⁻¹*(∫ s in (0:ℝ)..B.L, C*‖a s‖^2) := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on Ht.scales.1.le (Regional.intervalIntegrable_nested measurableSet_ball hi)
          (((ha.continuous.norm.pow 2).const_mul _).intervalIntegrable _ _) (fun s _ ↦ hB s)) (inv_nonneg.mpr hε.le)
      _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold FilamentData.coeffSq; ring

set_option maxHeartbeats 850000 in
theorem materialRemainder_aux_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∃ R₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
      B.d = d → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      B.ε^(3/4:ℝ) ≤ 1/2 → R₀ ≤ B.R →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        B.auxEnergy t w (materialRemainder B a t) ≤ C*energy B a := by
  obtain ⟨A,hA,R₀,hR₀,hT⟩ := materialRemainder_transverse_bound hw K P d hd₀ hd₁
  obtain ⟨C,hC,hLM⟩ := materialRemainder_long_mass_bound hw K P d hd₀ hd₁
  refine ⟨A+2*C,by positivity,R₀,hR₀,?_⟩
  intro B μ H t ht hd he hlog hsmall hm hR a ha hp
  have Ht := H t ht
  have he₀ := Ht.scales.2.2.2.1
  have hP (b : ℝ → ℝ²) : 0 ≤ B.coeffSq b := by
    unfold FilamentData.coeffSq
    exact mul_nonneg (inv_nonneg.mpr he₀.le) (intervalIntegral.integral_nonneg Ht.scales.1.le fun _ _ ↦ sq_nonneg _)
  let ell := |Real.log B.ε|
  have hε : B.ε^2 ≤ B.c := by unfold FilamentData.c; exact le_mul_of_one_le_right (sq_nonneg _) hlog
  have hc : 0 ≤ B.c := (sq_nonneg _).trans hε
  have hc' : B.c^2 ≤ B.c*ell := by
    change (B.ε^2*ell)^2 ≤ (B.ε^2*ell)*ell
    have hh := pow_le_one₀ he₀.le he (n := 2)
    have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ (B.ε^2*ell)*ell by unfold ell; positivity)
    nlinarith only [h]
  obtain ⟨hl,hm'⟩ := hLM H ht hd he hlog hsmall hm ha hp
  have ht' := hT H ht hd he hlog hsmall hm hR ha hp
  have hL : B.longForm t (materialRemainder B a t) ≤ C*energy B a := by
    refine hl.trans ?_
    have h := add_le_add_right (mul_le_mul_of_nonneg_right hε (hP a)) (B.coeffSq (fun s ↦ B.ε • deriv a s))
    have hnon := add_nonneg (hP (fun s ↦ B.ε • deriv a s)) (mul_nonneg hc (hP a))
    exact mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_left hnon hlog)) hC
  have hM : B.c^2*(∫ x, ‖materialRemainder B a t x‖^2) ≤ C*energy B a := by
    refine (mul_le_mul_of_nonneg_left hm' (sq_nonneg _)).trans ?_
    calc
      _ = C*(B.c^2*B.coeffSq a) := by ring
      _ ≤ C*((B.c*ell)*B.coeffSq a) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (hP a)) hC
      _ ≤ C*energy B a := by
        unfold energy
        have h := mul_nonneg (mul_nonneg hC (abs_nonneg (Real.log B.ε))) (hP (fun s ↦ B.ε • deriv a s))
        unfold ell
        linarith only [h]
  have hT' : B.transverseEnergy t w (materialRemainder B a t) ≤ A*energy B a := by
    refine ht'.trans ?_
    unfold energy
    have h := mul_nonneg (mul_nonneg hA (abs_nonneg (Real.log B.ε))) (hP (fun s ↦ B.ε • deriv a s))
    linarith only [h]
  unfold FilamentData.auxEnergy
  exact (add_le_add (add_le_add hT' hL) hM).trans_eq (by ring)

end GPFilament.LiftRate

end
