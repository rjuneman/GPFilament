/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundSpatialLocal
public import GPFilament.Linear.LiftBackgroundScalar
public import GPFilament.Linear.LiftBackgroundGradient
public import GPFilament.Linear.LiftBackgroundPhaseEnvelope
import GPFilament.Linear.TerminalTubeTimeOps

/-! # Spatial bounds for the complex material logarithmic derivative -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def materialLog (B : FilamentData) (x : ℝ³) (t : ℝ) : ℂ :=
  backgroundDefect B.T B.V B.Y B.θ x t / B.V x t

theorem materialLog_smooth_at {B : FilamentData} {K t : ℝ} (hg : IsGaugeBackground K B t)
    (hT : 0 < B.T) (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T))
    (ht : t ∈ Icc 0 B.T) {x : ℝ³} (hx : B.V x t ≠ 0) :
    ContDiffWithinAt ℝ ∞ (uncurry (materialLog B)) (Slab B.T) (x,t) := by
  change ContDiffWithinAt ℝ ∞ (fun p ↦ uncurry (backgroundDefect B.T B.V B.Y B.θ) p /
    uncurry B.V p) _ _
  simp only [div_eq_mul_inv]
  exact (defect_smooth hg hT hV (x,t) ⟨mem_univ _,ht⟩).mul
    ((hV (x,t) ⟨mem_univ _,ht⟩).inv hx)

theorem materialLog_at {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t) (hg : IsGaugeBackground K B t)
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 5*B.d/B.ε) :
    materialLog B (B.point t s y) t = derivWithin (μ s y) (Icc 0 B.T) t := by
  unfold materialLog
  rw [material_log_defect h hg s hr hy,mul_comm,
    mul_div_cancel_right₀ _ (nonzero_at_point hw h s hr (hy.trans
      (div_lt_div_of_pos_right (by linarith [h.positive.2.2.2]) h.positive.2.2.1)))]

theorem materialLog_grad {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t) (hg : IsGaugeBackground K B t)
    (he₁ : B.ε ≤ 1) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 5 * B.d / B.ε) :
    let M := modulusConstant K P B.d
    let C := (2*K+2+2*K^3)
    let G := (K * radialLogConstant P + 3) * (1+8*B.d)
    ‖fderiv ℝ (materialLog B · t) (B.point t s y)‖ ≤ C*M*B.ε ∧
      ‖fderiv ℝ (materialLog B · t) (B.point t s y)‖ ≤ C*G*phaseRateWeight B.ε ‖y‖ := by
  intro M C G
  let I := Icc 0 B.T
  let f := (materialLog B · t)
  let e := B.ε
  let r := ‖y‖
  let D := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 5*B.d/e}
  let D' := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/e}
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hK := h.positive.1.le.trans h.scales.1
  have hT := h.positive.2.1
  have ht := h.scales.2.2.2
  have hR : 5*B.d/e < 8*B.d/e := div_lt_div_of_pos_right (by linarith) he
  have hr' : B.r₁/2 < r := by linarith only [hr,h.scales.2.1]
  have hy' : r < 8*B.d/e := hy.trans hR
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD' : IsOpen D' := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hf : ContDiffAt ℝ ∞ f (B.point t s y) := spatial_slice_at ht
    (materialLog_smooth_at hg hT h.fieldSmooth ht (nonzero_at_point hw h s hr' hy'))
  have hAx : deriv (fun u ↦ f (B.point t u y)) s =
      deriv (fun u ↦ derivWithin (μ u y) I t) s := congrArg (fun F ↦ deriv F s)
    (funext fun u ↦ materialLog_at (s := u) hw h hg hr' hy)
  have hNo : fderiv ℝ (fun z ↦ f (B.point t s z)) y =
      fderiv ℝ (fun z ↦ derivWithin (μ s z) I t) y := by
    have H : (fun z ↦ f (B.point t s z)) =ᶠ[𝓝 y] fun z ↦ derivWithin (μ s z) I t := by
      filter_upwards [hD.mem_nhds (show y ∈ D from ⟨hr',hy⟩)] with z hz
      exact materialLog_at (s := s) hw h hg hz.1 hz.2
    exact H.fderiv_eq
  have hTime (i k : ℕ) :
      tubeJet B.T μ i k 1 s y t = iteratedDeriv k
        (fun u ↦ iteratedFDeriv ℝ i (fun z ↦ derivWithin (μ u z) I t) y) s := by
    rw [tubeJet,iteratedDerivWithin_one]
    exact TerminalTube.time_spatial_jet (f := fun p z ↦ μ p.1 z p.2)
        (s := s) hT ht hD' (tube_reorder h.tubeSmooth.2.2) (show y ∈ D' from ⟨hr',hy'⟩) i k
  have h₀ : ‖tubeJet B.T μ 0 1 1 s y t‖ = ‖deriv (fun u ↦ derivWithin (μ u y) I t) s‖ := by
    rw [hTime]
    let m (u : ℝ) (z : ℝ²) (_ : ℝ) := derivWithin (μ u z) I t
    have H := norm_jet_zero (s := s) hT ht m y 1 0
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_one,m] using H
  have h₁ : ‖tubeJet B.T μ 1 0 1 s y t‖ = ‖fderiv ℝ (fun z ↦ derivWithin (μ s z) I t) y‖ := by
    rw [hTime,iteratedDeriv_zero,norm_iteratedFDeriv_one]
  have hA := modulus_simple h he₁ (i := 0) (k := 1) (q := 1) (by decide) (by decide) s y hr hy'
  have hN := modulus_simple h he₁ (i := 1) (k := 0) (q := 1) (by decide) (by decide) s y hr hy'
  rw [h₀,← hAx] at hA
  rw [h₁,← hNo] at hN
  simp only [Nat.le_refl,ite_true,pow_zero,div_one,pow_one] at hA hN
  have hM : 0 ≤ M := (modulus_constant_pos hK hd P).le
  have hA' : ‖deriv (fun u ↦ f (B.point t u y)) s‖ ≤ M*e := hA
  have hN' : ‖fderiv ℝ (fun z ↦ f (B.point t s z)) y‖ ≤ M*e :=
    hN.trans (div_le_self (by positivity) (h.scales.2.1.trans hr))
  have hg₁ := ambient_gradient_le h hy' (f := f) (hf.differentiableAt (by simp)) hA' hN'
  obtain ⟨hNd,hAd⟩ := modulus_rate_first_decay h he₁ s y hr hy'
  rw [h₀,← hAx] at hAd
  rw [h₁,← hNo] at hNd
  have hAd' : ‖deriv (fun u ↦ f (B.point t u y)) s‖ ≤ G * phaseRateWeight e r / e :=
    (le_div_iff₀ he).mpr (by rwa [mul_comm])
  have hg₂ := ambient_gradient_le h hy' (f := f) (hf.differentiableAt (by simp)) hAd' hNd
  refine ⟨hg₁.trans ?_,hg₂.trans_eq ?_⟩
  · have H : e*(M*e) ≤ M*e := mul_le_of_le_one_left (by positivity) he₁
    dsimp only [C,e] at H ⊢
    rw [mul_assoc (2*K) B.ε]
    exact (add_le_add (mul_le_mul_of_nonneg_left H (by positivity)) le_rfl).trans_eq (by ring)
  · change 2*K*e*(G*phaseRateWeight e r / e) + (2+2*K^3)*(G*phaseRateWeight e r) = _
    have H : e * (G*phaseRateWeight e r / e) = G*phaseRateWeight e r := mul_div_cancel₀ _ he.ne'
    rw [mul_assoc (2*K) e,H]
    unfold C
    ring

end GPFilament.LiftBackground
