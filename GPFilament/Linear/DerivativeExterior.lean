/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativePhaseEnergy
public import GPFilament.Linear.RegionalShell

/-! # Exterior Hölder estimates for the coefficient derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace GPFilament.Derivative

open Regional Exterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem exterior_weighted {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε ^ (3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      ∀ {g : ℝ³ → ℝ}, (∀ x, 0 ≤ g x) → Measurable g → Integrable (fun x ↦ g x ^ (3/2:ℝ)) →
      (∫ x, g x ^ (3/2:ℝ)) ≤ K →
      IntegrableOn (fun x ↦ g x*‖ψ B t h x‖^2) {x | 4*B.r₁ ≤ B.dist t x} ∧
      (∫ x in {x | 4*B.r₁ ≤ B.dist t x}, g x*‖ψ B t h x‖^2) ≤ C*(∫ x, phaseCar B t h x) := by
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨Cs,hSob⟩ := sobolev_exterior K
  let C := 2*(max K 0)^(2/3:ℝ)*(max Cs 0)^(1/3:ℝ)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H hε h hh g hg hgM hgI hge
  let S := {x | 4*B.r₁ ≤ B.dist t x}
  let μ : Measure ℝ³ := volume.restrict S
  let E := ∫ x, phaseCar B t h x
  let r := 2*B.r₁
  have hr : 0 < r := by dsimp [r]; positivity [(scales H).2.2.1]
  have hrρ : 2*r < radius B := by rw [(scales H).2.2.2.2.1]; dsimp [r];
                                  linarith [(scales H).2.2.1,(scales H).2.2.2.2.2]
  have hr₁ : B.r₁ ≤ r/2 := by dsimp [r]; linarith
  have hE : 0 ≤ E := integral_nonneg (phaseCar_nonneg h)
  have hV := hA H hε
  have hpq : (3/2:ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  let : ENNReal.HolderConjugate (ENNReal.ofReal (3/2)) (ENNReal.ofReal 3) := hpq.ennrealOfReal
  have hGp : MemLp g (ENNReal.ofReal (3/2)) μ := by
    apply (integrable_norm_rpow_iff (hgM.aestronglyMeasurable) (by norm_num) ENNReal.ofReal_ne_top).1
    have hf : (fun x ↦ ‖g x‖ ^ (ENNReal.ofReal (3/2)).toReal) = fun x ↦ g x ^ (3/2:ℝ) := by
      funext x
      rw [Real.norm_of_nonneg (hg x),ENNReal.toReal_ofReal (by norm_num)]
    rw [hf]
    exact hgI.integrableOn
  have hGL : (∫ x, g x^(3/2:ℝ) ∂μ)^(1/(3/2):ℝ) ≤ (max K 0)^(2/3:ℝ) := by
    have hb : (∫ x, g x^(3/2:ℝ) ∂μ) ≤ max K 0 := (setIntegral_le_integral hgI (.of_forall fun _ ↦ Real.rpow_nonneg (hg _) _)).trans
      (hge.trans (le_max_left K 0))
    exact (Real.rpow_le_rpow (integral_nonneg (fun x ↦ Real.rpow_nonneg (hg x) _)) hb
      (by norm_num : (0:ℝ) ≤ 1/(3/2))).trans_eq (by norm_num)
  have hcomponent (F : ℂ →L[ℝ] ℝ) (hF : ‖F‖ ≤ 1) :
      Integrable (fun x ↦ g x*(F (ψ B t h x))^2) μ ∧
        (∫ x, g x*(F (ψ B t h x))^2 ∂μ) ≤ (max K 0)^(2/3:ℝ) * ((max Cs 0)^(1/3:ℝ)*E) := by
    let u (x : ℝ³) := F (ψ B t h x)
    let T := {x | r < B.dist t x}
    have hsub : T ⊆ {x | B.r₁ ≤ B.dist t x} := fun x hx ↦ by
      exact hr₁.trans ((show r/2 ≤ r by linarith).trans (le_of_lt hx))
    obtain ⟨hu,huI,hudI,hud⟩ := component_L2 H ha hV hh F hF
    obtain ⟨h6,h6b⟩ := hSob H.tube hr hrρ
      ((hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).mono (fun x hx ↦ hr₁.trans (le_of_lt hx)))
      (huI.mono_set hsub) (hudI.mono_set hsub)
    have hS : S = {x | 2*r ≤ axisDist (B.curve t) x} := by
      have he : 2*r = 4*B.r₁ := by dsimp [r]; ring
      rw [he]
      rfl
    have h6I : IntegrableOn (fun x ↦ u x^6) S := by rw [hS]; exact h6
    have h6B : (∫ x in S, u x^6) ≤ Cs*(∫ x in T, ‖fderiv ℝ u x‖^2)^3 := by
      rw [hS]
      exact h6b
    have hT : MeasurableSet T := (isOpen_lt continuous_const (continuous_axisDist (B.curve t))).measurableSet
    obtain ⟨_,hgrad⟩ := quotientL2 H ha hV hh
    have hCar := phaseCar_integrable H ha hV hh
    have hdu : (∫ x in T, ‖fderiv ℝ u x‖^2) ≤ E := by
      refine (setIntegral_mono_on (hudI.mono_set hsub) hCar.integrableOn hT (fun x hx ↦ ?_)).trans
        (setIntegral_le_integral hCar (.of_forall (phaseCar_nonneg h)))
      have hx' : 2*B.r₁ ≤ B.dist t x := le_of_lt hx
      rw [phaseCar_eq H hx']
      exact (hud x (hsub hx)).trans (le_add_of_nonneg_right (sq_nonneg _))
    have h6' : (∫ x, u x^6 ∂μ) ≤ (max Cs 0)*E^3 := by
      have hdu₀ : 0 ≤ ∫ x in T, ‖fderiv ℝ u x‖^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
      exact h6B.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hdu₀ hdu 3)
        (pow_nonneg hdu₀ _) (le_max_right _ _))
    have hu₂ : IntegrableOn (fun x ↦ u x^2) S := huI.mono_set (fun x hx ↦ by
      have hx' : 4*B.r₁ ≤ B.dist t x := hx
      exact hr₁.trans ((by dsimp only [r]; linarith : r/2 ≤ 4*B.r₁).trans hx'))
    have hp (x : ℝ³) : (u x^2)^(3:ℝ) = u x^6 := by
      change (u x^2)^((3:ℕ):ℝ) = u x^6
      rw [Real.rpow_natCast]
      ring
    have huLp : MemLp (fun x ↦ u x^2) (ENNReal.ofReal 3) μ := by
      apply (integrable_norm_rpow_iff hu₂.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).1
      have hf : (fun x ↦ ‖u x^2‖ ^ (ENNReal.ofReal 3).toReal) = fun x ↦ u x^6 := by
        funext x
        rw [Real.norm_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal (by norm_num),hp]
      rw [hf]
      exact h6I
    have hLp := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
      (.of_forall hg) (.of_forall fun _ ↦ sq_nonneg _) hGp huLp
    have hpow : (∫ x, u x^6 ∂μ)^(1/3:ℝ) ≤ (max Cs 0)^(1/3:ℝ)*E := by
      refine (Real.rpow_le_rpow (integral_nonneg (fun _ ↦ by positivity)) h6' (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
      rw [Real.mul_rpow (le_max_right _ _) (pow_nonneg (hE) _),
        ← Real.rpow_natCast_mul (hE) 3 (1/3)]
      norm_num
    simp only [hp] at hLp
    refine ⟨hGp.integrable_mul huLp,hLp.trans ?_⟩
    exact (mul_le_mul hGL hpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
      (Real.rpow_nonneg (le_max_right K 0) _)).trans_eq (by ring)
  obtain ⟨hR,hrb⟩ := hcomponent Complex.reCLM reCLM_norm_le
  obtain ⟨hI,hib⟩ := hcomponent Complex.imCLM imCLM_norm_le
  have he (x : ℝ³) : g x*‖ψ B t h x‖^2 =
      g x*(ψ B t h x).re^2 + g x*(ψ B t h x).im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  change Integrable (fun x ↦ g x*‖ψ B t h x‖^2) μ ∧
    (∫ x, g x*‖ψ B t h x‖^2 ∂μ) ≤ _
  simp_rw [he]
  simp only [Complex.reCLM_apply] at hR hrb
  simp only [Complex.imCLM_apply] at hI hib
  refine ⟨hR.add hI,?_⟩
  rw [integral_add hR hI]
  exact (add_le_add hrb hib).trans_eq (by dsimp only [C,E]; ring)

end GPFilament.Derivative

end
