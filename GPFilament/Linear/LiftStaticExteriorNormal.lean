/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticExteriorField
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry

/-! # The exterior normal derivative and its first derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem normal_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ² →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i : Fin 2, ‖D (en i)‖ ≤ M) :
    ‖D‖ ≤ 2 * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : v = v 0 • en 0 + v 1 • en 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hb (i : Fin 2) : ‖v i • D (en i)‖ ≤ ‖v‖ * M := by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le _ _) (h i) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖D v‖ = ‖v 0 • D (en 0) + v 1 • D (en 1)‖ := congrArg norm (by
      conv_lhs => rw [he]
      rw [map_add,map_smul,map_smul])
    _ ≤ _ := ((norm_add_le ..).trans (add_le_add (hb 0) (hb 1))).trans_eq (by ring)

theorem exterior_field_upper {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) (he : B.ε ≤ 1)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖B.V (B.point t s y) t‖ ≤ Real.exp (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := (gram_scaled_radius H hd hy).2
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have Hf := H.tubeField t ht s y (mem_ball_zero_iff.mpr hR)
  have hμ := gram_modulus_zero_jet H hd he (k := 0) (q := 0) (by decide) (by decide) s hr hy
  simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_zero] at hμ
  rw [Hf.1,Hf.2 hr',norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
  have hphase : (Complex.I * (B.Θ s y t : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [hphase,Real.exp_zero,one_mul]
  have he' := (le_abs_self (μ s y t).re).trans ((Complex.abs_re_le_norm _).trans hμ)
  exact (mul_le_mul_of_nonneg_right (lift_vortex_norm_le hw y) (Real.exp_pos _).le).trans
    ((one_mul _).le.trans (Real.exp_le_exp.mpr he'))

theorem exterior_normal_first_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        ‖fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y‖ ≤ C / ‖y‖ := by
  obtain ⟨A,hA,hAB⟩ := lift_exterior_factor_jet hw K P
  let U := Real.exp (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)
  refine ⟨2 * U * A,by dsimp only [U]; positivity,?_⟩
  intro B μ t H hd he s y hr hy
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
  have hu := exterior_field_upper hw H hd he s hr (mem_ball_zero_iff.mp hy).le
  have hh (i : Fin 2) : ‖fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y (en i)‖ ≤ U * A / ‖y‖ := by
    rw [exterior_normal_factor hw H hr hy i,norm_mul]
    exact (mul_le_mul hu (hAB H hd he i s y hr (mem_ball_zero_iff.mp hy).le).1.normal.value
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  exact (normal_opNorm_le _ (by positivity) hh).trans_eq (by ring)

theorem exterior_normal_second_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ < ‖y‖ → y ∈ ball 0 B.R → ∀ i : Fin 2,
        ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ B.V (B.point t s z) t) v (en i)) y‖ ≤ C / ‖y‖ ^ 2 := by
  obtain ⟨A,hA,hAB⟩ := lift_exterior_factor_jet hw K P
  obtain ⟨D,hD,hDB⟩ := exterior_normal_first_bound hw K P
  let U := Real.exp (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)
  refine ⟨U * A + D * A,by dsimp only [U]; positivity,?_⟩
  intro B μ t H hd he s y hr hy i
  let V (v : ℝ²) := B.V (B.point t s v) t
  let L := liftExteriorFactor w B μ t i s
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr.le)
  have hV : ContDiff ℝ ∞ V :=
    ((Regional.slice_smooth H.toIsRateBackground.toIsStaticBackground).comp
      (Regional.point_smooth H.toIsRateBackground.toIsStaticBackground)).comp (contDiff_prodMk_right s)
  have hh : (fun v ↦ fderiv ℝ V v (en i)) =ᶠ[𝓝 y] fun v ↦ V v * L v := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr,isOpen_ball.mem_nhds hy]
      with v hv hv' using exterior_normal_factor hw H hv.le hv' i
  obtain ⟨hL,_⟩ := hAB H hd he i s y hr.le (mem_ball_zero_iff.mp hy).le
  have hu := exterior_field_upper hw H hd he s hr.le (mem_ball_zero_iff.mp hy).le
  have ha := hDB H hd he s y hr.le hy
  have hL' : DifferentiableAt ℝ L y := hL.normal.diff
  have hp := ((hV.differentiable (by simp) y).hasFDerivAt.mul hL'.hasFDerivAt).fderiv
  change fderiv ℝ (fun v ↦ V v * L v) y = _ at hp
  rw [hh.fderiv_eq,hp]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add
    (mul_le_mul hu hL.normal.gradient (norm_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul hL.normal.value ha (norm_nonneg _) (div_nonneg hA hr₀.le))).trans_eq (by ring)

end GPFilament.LiftStatic

end
