/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyChartJet
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftEnergyRadial

/-! # Pointwise differentiated exterior translation coefficients -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The normal logarithmic derivative of the planar vortex. -/
def liftVortexLog (w : ℝ → ℝ) (j : Fin 2) (y : ℝ²) : ℂ :=
  fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1) / GLSolvability.vortex w y

/-- The translation coefficient after removing the background and the matching cutoff. -/
def liftExteriorFactor (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (t : ℝ) (j : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  liftVortexLog w j y + fderiv ℝ (fun z ↦ μ s z t) y (EuclideanSpace.single j 1) +
    Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z t) y (EuclideanSpace.single j 1) : ℝ)

/-- The vortex stays separated from zero on every annulus starting at radius one. -/
theorem lift_vortex_lower {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : 1 ≤ ‖y‖) :
    w 1 ≤ ‖GLSolvability.vortex w y‖ := by
  rw [← vortex_eq,hw.norm_vortex]
  exact hw.toGL.strictMonoOn.monotoneOn (by norm_num) (zero_le_one.trans hy) hy

theorem lift_vortex_log_re {w : ℝ → ℝ} (hw : IsVortexProfile w) (j : Fin 2)
    {y : ℝ²} (hy : y ≠ 0) : (liftVortexLog w j y).re = gramRadial w j y / w ‖y‖ := by
  unfold liftVortexLog
  rw [← vortex_eq, residual_vortex_fderiv hw hy, residualAmplitude_fderiv hw hy,
    residual_vortex_value w hy, residualAmplitude, mul_div_mul_right _ _ (residual_unit_ne hy),
    add_div, mul_div_assoc Complex.I, ← Complex.ofReal_div, ← Complex.ofReal_div]
  simp only [gramRadial,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem lift_vortex_log_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ j (y : ℝ²), 1 ≤ ‖y‖ →
      EnergyJet (liftVortexLog w j) y (C / ‖y‖) (C / ‖y‖ ^ 2) ∧
        |(liftVortexLog w j y).re| ≤ C / ‖y‖ ^ 2 := by
  obtain ⟨A,hA,hAw⟩ := lift_vortex_jets_two hw
  obtain ⟨B,hB,hBw⟩ := gram_vortex_jet_bounds hw
  let δ := w 1
  let C := A * δ⁻¹ + A ^ 2 * δ⁻¹ ^ 2 + δ⁻¹ * A + B / δ
  have hδ : 0 < δ := hw.pos one_pos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : A * δ⁻¹ ≤ C := by
    dsimp [C]
    nlinarith only [show 0 ≤ A ^ 2 * δ⁻¹ ^ 2 by positivity,
      show 0 ≤ δ⁻¹ * A by positivity, show 0 ≤ B / δ by positivity]
  have hC₂ : A ^ 2 * δ⁻¹ ^ 2 + δ⁻¹ * A ≤ C := by
    dsimp [C]
    nlinarith only [show 0 ≤ A * δ⁻¹ by positivity, show 0 ≤ B / δ by positivity]
  have hC₃ : B / δ ≤ C := by
    dsimp [C]
    nlinarith only [show 0 ≤ A * δ⁻¹ by positivity,
      show 0 ≤ A ^ 2 * δ⁻¹ ^ 2 by positivity, show 0 ≤ δ⁻¹ * A by positivity]
  refine ⟨C,hC,?_⟩
  intro j y hy
  let r := ‖y‖
  let W := GLSolvability.vortex w
  let u := EuclideanSpace.single j (1 : ℝ)
  have hu : ‖u‖ ≤ 1 := by simp [u]
  have hr₀ := zero_lt_one.trans_le hy
  have h₁ : ‖fderiv ℝ W y‖ ≤ A / r := by
    simpa only [W,norm_iteratedFDeriv_one,max_eq_right hy,pow_one,div_eq_mul_inv] using
      hAw 1 (by decide) y
  have h₂ : ‖iteratedFDeriv ℝ 2 W y‖ ≤ A / r ^ 2 := by
    simpa only [W,max_eq_right hy,← inv_pow,div_eq_mul_inv] using hAw 2 (by decide) y
  have hW : EnergyJet W y 1 (A / r) := ⟨hw.toGL.contDiff_vortex.differentiable (by simp) y,
    lift_vortex_norm_le hw y,h₁⟩
  have hD := (normal_component_jet hw.toGL.contDiff_vortex.contDiffAt hu).mono h₁ h₂
  have h := hD.mul (hW.inv hδ (lift_vortex_lower hw hy))
  constructor
  · have hh : EnergyJet (liftVortexLog w j) y (A / r * δ⁻¹)
        (A / r * (δ⁻¹ ^ 2 * (A / r)) + δ⁻¹ * (A / r ^ 2)) := by
      rw [show liftVortexLog w j = (fun z ↦ fderiv ℝ W z u * (W z)⁻¹) from
        funext (fun z ↦ div_eq_mul_inv _ _)]
      exact h
    refine hh.mono ?_ ?_
    · rw [show A / r * δ⁻¹ = (A * δ⁻¹) / r by ring]
      exact div_le_div_of_nonneg_right hC₁ hr₀.le
    · rw [show A / r * (δ⁻¹ ^ 2 * (A / r)) + δ⁻¹ * (A / r ^ 2) =
        (A ^ 2 * δ⁻¹ ^ 2 + δ⁻¹ * A) / r ^ 2 by ring]
      exact div_le_div_of_nonneg_right hC₂ (sq_nonneg r)
  · rw [lift_vortex_log_re hw j (norm_pos_iff.mp hr₀),abs_div,abs_of_pos (hw.pos hr₀)]
    calc
      _ ≤ (B / r ^ 3) / δ :=
        div_le_div_of_nonneg_left (div_nonneg hB (by positivity)) hδ
          (by simpa only [← vortex_eq, hw.norm_vortex] using lift_vortex_lower hw hy) |>.trans'
          (div_le_div_of_nonneg_right (hBw j y hy).1 (hw.pos hr₀).le)
      _ = (B / δ) / r ^ 3 := by ring
      _ ≤ B / δ / r ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr₀)
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg r) hy
      _ ≤ _ := div_le_div_of_nonneg_right hC₃ (sq_nonneg r)

theorem lift_exterior_factor_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ j s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
        EnergyChartJet (liftExteriorFactor w B μ t j) s y (C / ‖y‖) (C / ‖y‖ ^ 2) (C / ‖y‖) ∧
          |(liftExteriorFactor w B μ t j s y).re| ≤ C / ‖y‖ ^ 2 := by
  obtain ⟨A,hA,hAw⟩ := lift_vortex_log_jet hw
  let L := max K 0 * (4 * (P.factorial : ℝ) * Real.exp 1) + 4
  let M := 16 * max K 0
  let C := A + L + M
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he j s y hr hy
  let r := ‖y‖
  let U := ball (0 : ℝ²) (8 * B.d / B.ε)
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  let u := EuclideanSpace.single j (1 : ℝ)
  have hu : ‖u‖ ≤ 1 := by simp [u]
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  have hyU : y ∈ U := mem_ball_zero_iff.mpr hy'
  have hyD : y ∈ D := ⟨by linarith [H.scales.2.2.2.2.2.1],hy'⟩
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hdiv (a : ℝ) (ha : 0 ≤ a) : a / r ^ 2 ≤ a / r :=
    div_le_div_of_nonneg_left ha hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le])
  have hμ₁ (k : ℕ) (hk : k ≤ 1) : ‖tubeJet B.T μ 1 k 0 s y t‖ ≤ L / r ^ 2 := by
    have hh := lift_modulus_jet_le H hd he (i := 1) (k := k) (by omega) s hr hy
    simpa only [L,max_eq_left hK, Nat.cast_one, show (-1 - 1 : ℝ) = -2 by norm_num,
      Real.rpow_neg hr₀.le,Real.rpow_two,div_eq_mul_inv] using hh
  have hμ₂ : ‖tubeJet B.T μ 2 0 0 s y t‖ ≤ L / r ^ 2 := by
    have hh := lift_modulus_jet_le H hd he (i := 2) (k := 0) (by decide) s hr hy
    have h₃ : ‖tubeJet B.T μ 2 0 0 s y t‖ ≤ L / r ^ 3 := by
      simpa only [L,max_eq_left hK,Nat.cast_ofNat,show (-1 - 2 : ℝ) = -3 by norm_num,
        Real.rpow_neg hr₀.le,show ‖y‖ ^ (3 : ℝ) = ‖y‖ ^ (3 : ℕ) from Real.rpow_natCast ‖y‖ 3,
        div_eq_mul_inv] using hh
    exact h₃.trans (div_le_div_of_nonneg_left hL (sq_pos_of_pos hr₀)
      (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg r) hr₁))
  have hΘ₁ (k : ℕ) (hk : k ≤ 1) : ‖tubeJet B.T B.Θ 1 k 0 s y t‖ ≤ M / r := by
    simpa only [M,max_eq_left hK] using gram_phase_jet H hd hk (by decide : 0 ≤ 1) s hr hy
  have hΘ₂ : ‖tubeJet B.T B.Θ 2 0 0 s y t‖ ≤ M / r ^ 2 := by
    have hh := H.phaseJets 2 0 0 (by decide) (by decide) (by decide) s y hr hy'
    norm_num only [Nat.zero_le,ite_true,show (2 : ℕ) ≠ 1 by decide,ite_false,Nat.cast_ofNat,
      show (1 - 2 : ℝ) = -1 by norm_num,Real.rpow_neg_one] at hh
    refine hh.trans ((le_div_iff₀ (sq_pos_of_pos hr₀)).2 ?_)
    calc
      _ = K * (B.ε * r) := by field_simp [hr₀.ne']; rfl
      _ ≤ K * 4 := mul_le_mul_of_nonneg_left hεr hK
      _ ≤ M := by simp only [M,max_eq_left hK]; linarith
  have hv := EnergyChartJet.normal_only (s := s) (hAw j y hr₁).1
  have hμ := tube_normal_energyJet hT hD ht s hyD H.tubeSmooth.2.2 hu
    (hμ₁ 0 (by decide)) hμ₂ ((hμ₁ 1 (by decide)).trans (hdiv L hL))
  have hθ := (tube_normal_energyJet hT isOpen_ball ht s hyU H.tubeSmooth.1 hu
    (hΘ₁ 0 (by decide)) hΘ₂ (hΘ₁ 1 (by decide))).ofReal.const_mul Complex.I
  constructor
  · have h := (hv.add hμ).add hθ
    unfold liftExteriorFactor
    refine h.mono ?_ ?_ ?_
    · simp only [Complex.norm_I,one_mul]
      change A / r + L / r ^ 2 + M / r ≤ (A + L + M) / r
      rw [add_div (A + L) M, add_div A L]
      exact add_le_add (add_le_add le_rfl (hdiv L hL)) le_rfl
    · simp only [Complex.norm_I,one_mul]
      change A / r ^ 2 + L / r ^ 2 + M / r ^ 2 ≤ (A + L + M) / r ^ 2
      rw [add_div (A + L) M, add_div A L]
    · simp only [Complex.norm_I,one_mul,zero_add]
      change L / r + M / r ≤ (A + L + M) / r
      rw [add_div (A + L) M, add_div A L]
      exact add_le_add (le_add_of_nonneg_left (div_nonneg hA hr₀.le)) le_rfl
  · have hh := (abs_add_le _ _).trans (add_le_add ((hAw j y hr₁).2)
      ((Complex.abs_re_le_norm _).trans hμ.normal.value))
    simp only [liftExteriorFactor,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    refine hh.trans ?_
    change A / r ^ 2 + L / r ^ 2 ≤ (A + L + M) / r ^ 2
    rw [add_div (A + L) M, add_div A L]
    exact le_add_of_nonneg_right (div_nonneg hM (sq_nonneg r))

end GPFilament.LiftSize

end
