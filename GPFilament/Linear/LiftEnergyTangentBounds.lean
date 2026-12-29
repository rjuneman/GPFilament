/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyTransversePointwise
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.PhaseFormJets

/-! # Bounds for the tangential derivatives of the lift and its quotient -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem lift_contDiff_slice {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    ContDiff ℝ ∞ (B.lift t a) := by
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hs := (lift_smooth H ha' (fun _ _ ↦ hp)).2.1.1
  exact contDiffOn_univ.mp (hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x hx ↦ ⟨hx,ht⟩))

/-- The tube formula bounds the physical tangential derivative by the two coordinate derivatives. -/
theorem lift_tangent_le {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ³ → ℂ} (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R)
    (hf : DifferentiableAt ℝ f (B.point t s y))
    {A D : ℝ}
    (hS : ‖deriv (fun u ↦ f (B.point t u y)) s‖ ≤ A)
    (hY : ‖fderiv ℝ (fun z ↦ f (B.point t s z)) y‖ ≤ D) :
    ‖fderiv ℝ f (B.point t s y) (B.tangent t s)‖ ≤
      2 * K * B.ε * (A + K * ‖y‖ * D) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.toIsMovingTube.positive.2.2.1
  have hp := LiftGeometry.large_tube H.toIsMovingTube ht
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  let lam := speed B.γ t / B.ε
  let F := tubeFactor lam (B.curve t) (B.e₁ · t) (B.e₂ · t) s y
  have hF : (1 / 2 : ℝ) ≤ F := (Exterior.tubeFactor_bounds hp s (hy.trans (by linarith : B.R ≤ 2 * B.R))).1
  have hlam : 0 < lam := div_pos (gram_speed_pos H) he
  have hh := tube_tangent_derivative hp.framed s y hf
  change (lam * F) • fderiv ℝ f (B.point t s y) (B.tangent t s) =
    deriv (fun u ↦ f (B.point t u y)) s -
      frameConnection (B.e₁ · t) (B.e₂ · t) s •
        fderiv ℝ (fun z ↦ f (B.point t s z)) y (Exterior.quarterTurn y) at hh
  have hcoord : (lam * F) * ‖fderiv ℝ f (B.point t s y) (B.tangent t s)‖ ≤ A + K * ‖y‖ * D := by
    rw [← Real.norm_of_nonneg (mul_nonneg hlam.le (by linarith)), ← norm_smul, hh]
    refine (norm_sub_le _ _).trans (add_le_add hS ?_)
    rw [norm_smul,Real.norm_eq_abs]
    have hN := ((fderiv ℝ (fun z ↦ f (B.point t s z)) y).le_opNorm (Exterior.quarterTurn y)).trans
      (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
    rw [Exterior.norm_quarterTurn] at hN
    exact (mul_le_mul (H.connection s) hN (norm_nonneg _) hK.le).trans_eq (by ring)
  have hlow : (2 * K * B.ε)⁻¹ ≤ lam * F := by
    calc
      _ = (K⁻¹ / B.ε) * (1 / 2) := by field_simp [hK.ne',he.ne']
      _ ≤ lam * F := mul_le_mul (div_le_div_of_nonneg_right H.speed_mem.1 he.le) hF (by norm_num) hlam.le
  have h := (mul_le_mul_of_nonneg_right hlow
    (norm_nonneg (fderiv ℝ f (B.point t s y) (B.tangent t s)))).trans hcoord
  have hpos : 0 < 2 * K * B.ε := by positivity
  have h' := (div_le_iff₀ hpos).1 (by simpa only [← div_eq_inv_mul] using h)
  simpa only [mul_comm] using h'

/-- The tangential derivative of the raw lift on the inner disc. -/
theorem lift_raw_tangent_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      K * B.ε * |Real.log B.ε| ≤ 1 → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      ∀ s (y : ℝ²), ‖y‖ ≤ 2 * B.r₁ → y ∈ ball 0 B.R →
        ‖fderiv ℝ (B.lift t a) (B.point t s y) (B.tangent t s)‖ ≤
          C * B.ε * (‖deriv a s‖ + ‖a s‖) * energyRadiusWeight y := by
  obtain ⟨A,hA,hAw⟩ := lift_raw_core_jet hw K
  let L := max 1 (2 * K)
  let C := 4 * max K 0 * A * (1 + max K 0 * L) * L
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P B μ t H hs a ha hp s y hy hy'
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hf := (lift_contDiff_slice H.toIsMovingTube ht ha hp).differentiable (by simp) (B.point t s y)
  let F (u : ℝ) (z : ℝ²) := ∑ j : Fin 2, (a u j : ℂ) *
    (Complex.exp (Complex.I * B.Θ u z t) * translationCore B t u j z)
  have hEq (u : ℝ) (z : ℝ²) (hz : z ∈ ball 0 B.R) : F u z = B.lift t a (B.point t u z) := by
    rw [lift_eq_raw_sum H hp u hz]
    unfold F
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    ring
  have hh := lift_sum_chart_jet ha (fun j ↦ (hAw H hs j s y hy).2)
  have hn := hh.normal.congr (show F s =ᶠ[𝓝 y] fun z ↦ B.lift t a (B.point t s z) by
    filter_upwards [isOpen_ball.mem_nhds hy'] with z hz using hEq s z hz)
  have hax := hh.axial.congr (Filter.Eventually.of_forall (fun u ↦ hEq u y hy'))
  have hS : ‖deriv (fun u ↦ B.lift t a (B.point t u y)) s‖ ≤ 2 * (‖a s‖ * A + A * ‖deriv a s‖) := by
    rw [norm_deriv_eq_norm_fderiv]
    exact hax.gradient
  have hY := hn.gradient
  have hrL : max 1 ‖y‖ ≤ L :=
    max_le_max_left _ (hy.trans ((mul_le_mul_of_nonneg_left H.scales.2.2.2.2.2.2.1 (by norm_num))))
  have hrL' : ‖y‖ ≤ L := (le_max_right _ _).trans hrL
  have h₀ : 0 < max 1 ‖y‖ := zero_lt_one.trans_le (le_max_left _ _)
  refine (lift_tangent_le H s (mem_ball_zero_iff.mp hy').le hf hS hY).trans ?_
  rw [energyRadiusWeight,← div_eq_mul_inv]
  apply (le_div_iff₀ h₀).2
  have he := H.toIsMovingTube.positive.2.2.1.le
  calc
    _ ≤ (2 * K * B.ε * (2 * (‖a s‖ * A + A * ‖deriv a s‖) +
        K * L * (2 * ‖a s‖ * A))) * L := by
      gcongr
    _ ≤ C * B.ε * (‖deriv a s‖ + ‖a s‖) := by
      simp only [C,max_eq_left hK]
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he hK) hA) hL)
        (mul_nonneg (mul_nonneg hK hL) (norm_nonneg (deriv a s)))]

/-- The tangential derivative of the quotient where its cutoff weight can be nonzero. -/
theorem lift_quotient_tangent_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        ‖fderiv ℝ (quotient (B.V · t) (B.lift t a)) (B.point t s y) (B.tangent t s)‖ ≤
          C * B.ε * (‖deriv a s‖ + ‖a s‖) * energyRadiusWeight y := by
  obtain ⟨A,hA,hAw⟩ := lift_exterior_component_jets hw K P
  let C := 4 * max K 0 * A * (1 + max K 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he a ha hp s y hr hy
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hε := H.toIsMovingTube.positive.2.2.1.le
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (hr₁.trans hr)
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith
  have hyS := mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hV : B.V (B.point t s y) t ≠ 0 := by
    rw [H.field s y hyS,(H.tubeField t ht s y hyS).2 hr']
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
      (hw.toGL.vortex_ne_zero (norm_pos_iff.mp hr₀)) (Complex.exp_ne_zero _))
  have hf := (PhaseForm.smoothAt_quotient
    (Regional.slice_smooth H.toIsRateBackground.toIsStaticBackground)
    (lift_contDiff_slice H.toIsMovingTube ht ha hp) hV).differentiableAt (by simp)
  let F (u : ℝ) (z : ℝ²) := ∑ j : Fin 2, (a u j : ℂ) * liftExteriorQuotient w B μ t j u z
  let f := quotient (B.V · t) (B.lift t a)
  have hEq (u : ℝ) (z : ℝ²) (hz : z ∈ ball 0 B.R) (hz' : B.r₁ / 2 < ‖z‖) :
      F u z = f (B.point t u z) := (lift_quotient_eq_sum hw H hp u hz hz').symm
  have hh := lift_sum_chart_jet ha (fun j ↦ (hAw H hd he j s y hr (mem_ball_zero_iff.mp hy).le).1)
  have hn := hh.normal.congr (show F s =ᶠ[𝓝 y] fun z ↦ f (B.point t s z) by
    filter_upwards [isOpen_ball.mem_nhds hy,(isOpen_lt continuous_const continuous_norm).mem_nhds hr']
      with z hz hz' using hEq s z hz hz')
  have hax := hh.axial.congr (Filter.Eventually.of_forall fun u ↦ hEq u y hy hr')
  have hS : ‖deriv (fun u ↦ f (B.point t u y)) s‖ ≤
      2 * (‖a s‖ * (A / ‖y‖) + (A / ‖y‖) * ‖deriv a s‖) := by
    rw [norm_deriv_eq_norm_fderiv]
    exact hax.gradient
  have hY := hn.gradient
  refine (lift_tangent_le H s (mem_ball_zero_iff.mp hy).le hf hS hY).trans ?_
  rw [energy_weight_eq_inv (hr₁.trans hr),← div_eq_mul_inv]
  apply (le_div_iff₀ hr₀).2
  have hEq₀ : 2 * K * B.ε *
      (2 * (‖a s‖ * (A / ‖y‖) + A / ‖y‖ * ‖deriv a s‖) + K * ‖y‖ * (2 * ‖a s‖ * (A / ‖y‖ ^ 2))) * ‖y‖ =
      4 * K * A * B.ε * (‖deriv a s‖ + (1 + K) * ‖a s‖) := by field_simp [hr₀.ne']; ring
  rw [hEq₀]
  simp only [C,max_eq_left hK]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hK hA) hε) (mul_nonneg hK (norm_nonneg (deriv a s)))]

end GPFilament.LiftSize

end
