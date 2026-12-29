/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorEnergy

/-! # The Sobolev and shell inequalities outside a filament core -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ContDiff Interval Topology Real

namespace GPFilament

open Exterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Sobolev inequality outside a tube, uniformly in the core radius and the length. -/
theorem sobolev_exterior (K : ℝ) : ∃ C : ℝ, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, IsControlledTube K L ρ lam c e₁ e₂ → ∀ {r : ℝ}, 0 < r → 2 * r < ρ →
    ∀ {F : ℝ³ → ℝ}, ContDiffOn ℝ 1 F {x | r / 2 < Metric.infDist x (range c)} → IntegrableOn (fun x ↦ F x ^ 2) {x | r < Metric.infDist x (range c)} →
      IntegrableOn (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) {x | r < Metric.infDist x (range c)} →
      IntegrableOn (fun x ↦ F x ^ 6) {x | 2 * r ≤ Metric.infDist x (range c)} ∧
        ∫ x in {x | 2 * r ≤ Metric.infDist x (range c)}, F x ^ 6 ≤ C * (∫ x in {x | r < Metric.infDist x (range c)}, ‖fderiv ℝ F x‖ ^ 2) ^ 3 := by
  obtain ⟨A,hA⟩ := sobolev_six
  obtain ⟨B,hB,hE⟩ := extension_energy K
  refine ⟨max A 0*B^3,fun {L ρ lam c e₁ e₂} h {r} hr hρ {F} hF hFi hGi ↦ ?_⟩
  let G := exteriorExtension h F r hρ
  let S := {x | 2*r ≤ axisDist c x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist c)).measurableSet
  have he : EqOn (fun x ↦ F x^6) (fun x ↦ G x^6) S := by
    intro x hx
    have hG : G x = F x := exteriorExtension_agree (F := F) h hr hρ
      ((by linarith : 7*r/4 ≤ 2*r).trans hx)
    exact congrArg (fun y : ℝ ↦ y^6) hG.symm
  obtain ⟨hi,hg,heB⟩ := hE h hr hρ hF hFi hGi
  obtain ⟨hGi',hAG⟩ := hA (exteriorExtension_smooth h hF hr hρ) hi hg
  refine ⟨hGi'.integrableOn.congr_fun he.symm hS,?_⟩
  change (∫ x in S, F x^6) ≤ _
  rw [setIntegral_congr_fun hS he]
  have hnon : 0 ≤ ∫ x, ‖fderiv ℝ G x‖^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  have he₀ := pow_le_pow_left₀ hnon heB 3
  calc
    _ ≤ ∫ x, G x^6 := setIntegral_le_integral hGi' (.of_forall fun _ ↦ by positivity)
    _ ≤ A*(∫ x, ‖fderiv ℝ G x‖^2)^3 := hAG
    _ ≤ max A 0 * (B*(∫ x in {x | r < axisDist c x}, ‖fderiv ℝ F x‖^2))^3 :=
      mul_le_mul (le_max_left _ _) he₀ (pow_nonneg hnon _) (le_max_right _ _)
    _ = _ := by simp only [axisDist,mul_pow,mul_assoc]

/-- The mean square of the phase on a radial shell, with its scale-invariant bound. -/
theorem exterior_shell (K : ℝ) : ∃ C : ℝ, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, IsControlledTube K L ρ lam c e₁ e₂ → ∀ {r R : ℝ}, 0 < r → 4 * r ≤ R → R < ρ →
    ∀ {F : ℝ³ → ℝ}, ContDiffOn ℝ 1 F {x | r / 2 < Metric.infDist x (range c)} → IntegrableOn (fun x ↦ F x ^ 2) {x | r < Metric.infDist x (range c)} →
      IntegrableOn (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) {x | r < Metric.infDist x (range c)} →
        ∫ x in {x | R / 2 < Metric.infDist x (range c) ∧ Metric.infDist x (range c) < R}, F x ^ 2 ≤
          C * (L * lam * R ^ 2) ^ (2 / 3 : ℝ) * ∫ x in {x | r < Metric.infDist x (range c)}, ‖fderiv ℝ F x‖ ^ 2 := by
  obtain ⟨A,hA⟩ := sobolev_exterior K
  refine ⟨(max A 0)^(1/3:ℝ)*(3*π/2)^(2/3:ℝ),?_⟩
  intro L ρ lam c e₁ e₂ h r R hr hR hρ F hF hFi hGi
  let S := {x | R/2 < axisDist c x ∧ axisDist c x < R}
  let T := {x | axisDist c x < R}
  let U := {x | r < axisDist c x}
  let μ : Measure ℝ³ := volume.restrict S
  let E := ∫ x in U, ‖fderiv ℝ F x‖^2
  let V := L*lam*R^2
  have hR₀ : 0 < R := by linarith
  have hrρ : 2*r < ρ := by linarith
  have hsub : S ⊆ {x | 2*r ≤ axisDist c x} := fun x hx ↦
    (by linarith : 2*r ≤ R/2).trans hx.1.le
  have hSU : S ⊆ U := fun x hx ↦ (by linarith : r ≤ R/2).trans_lt hx.1
  have hvolT : volume T < ⊤ := by
    obtain ⟨C₀,hC₀,hsub⟩ := tube_subset_compact h hρ.le
    exact (measure_mono hsub).trans_lt hC₀.measure_lt_top
  have hST : S ⊆ T := fun _ hx ↦ hx.2
  have hVol : μ.real univ ≤ (3*π/2)*V := by
    rw [Measure.real,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono hvolT.ne (measure_mono hST)).trans (tube_volume_bound h hR₀ hρ.le)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hST).trans_lt hvolT⟩
  obtain ⟨hi,hE⟩ := hA h hr hrρ hF hFi hGi
  have hi₀ : Integrable (fun x ↦ F x^2) μ := hFi.mono_set hSU
  have hi₁ : Integrable (fun x ↦ F x^6) μ := hi.mono_set hsub
  have hfs : (∫ x, F x^6 ∂μ) ≤ max A 0*E^3 :=
    ((setIntegral_mono_set hi (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset).trans hE).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
  have hpq : (3:ℝ).HolderConjugate (3/2) := by rw [Real.holderConjugate_iff]; norm_num
  have hpow (x : ℝ³) : ((F x)^2)^(3:ℝ) = F x^6 := by
    calc
      _ = ((F x)^2) ^ (3:ℕ) := Real.rpow_natCast _ 3
      _ = _ := by ring
  have hm : MemLp (fun x ↦ F x^2) (ENNReal.ofReal 3) μ := by
    apply (integrable_norm_rpow_iff hi₀.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).mp
    convert hi₁ using 1
    funext x
    rw [Real.norm_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal (by norm_num),hpow]
  have HH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun x ↦ F x^2) (g := fun _ ↦ (1:ℝ)) (.of_forall fun _ ↦ sq_nonneg _)
    (.of_forall fun _ ↦ zero_le_one) hm (memLp_const 1)
  simp only [mul_one,hpow,Real.one_rpow,integral_const,smul_eq_mul] at HH
  have hE₀ : 0 ≤ E := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hfs' : (∫ x, F x^6 ∂μ)^(1/3:ℝ) ≤ (max A 0)^(1/3:ℝ)*E := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hfs (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [Real.mul_rpow (le_max_right _ _) (pow_nonneg hE₀ _), ← Real.rpow_natCast_mul hE₀ 3 (1/3)]
    norm_num
  have hv : (μ.real univ)^(2/3:ℝ) ≤ (3*π/2)^(2/3:ℝ)*V^(2/3:ℝ) := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hVol (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
    exact Real.mul_rpow (by positivity) (by dsimp [V]; positivity [h.period,h.framed.pos])
  have HH' : (∫ x, F x^2 ∂μ) ≤ (∫ x, F x^6 ∂μ)^(1/3:ℝ) * (μ.real univ)^(2/3:ℝ) := by
    convert HH using 1
    norm_num
  change _ ≤ (max A 0)^(1/3:ℝ)*(3*π/2)^(2/3:ℝ)*V^(2/3:ℝ)*E
  exact (HH'.trans (mul_le_mul hfs' hv (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hE₀))).trans_eq (by ring)

end GPFilament
