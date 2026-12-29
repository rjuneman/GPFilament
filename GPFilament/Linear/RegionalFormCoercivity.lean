/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalFormBounds
public import GPFilament.Linear.RegionalPolarization
public import GPFilament.Linear.RegionalAuxiliary

/-! # Continuity and fixed-core coercivity from the diagonal regional bounds -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric
open scoped Real ContDiff

namespace GPFilament.Regional

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem form_bounds_of_comparison {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0)
    (K : ℝ) (hComparison : TubeComparison w K) :
    ∃ κ > 0, ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      (∀ {h k : ℝ³ → ℂ}, IsSobolevSmooth h → IsSobolevSmooth k →
        |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤ C * √(B.auxEnergy t w h) * √(B.auxEnergy t w k)) ∧
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
        κ * (B.transverseEnergy t w h + B.longForm t h) - C * (B.ε⁻¹ * ∑ j, ∫ s in (0 : ℝ)..B.L, B.coreMoment t w χ h j s ^ 2) - C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤
          movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h := by
  obtain ⟨κ,hκ,C,d₀,hd₀,hRegional⟩ := regional_bounds_of_comparison hw hχ hχ₀ hχ₁ hχ₂ K hComparison
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨R₀,hR₀,hRi⟩ := splitEnergy_integrable hw
  obtain ⟨εa,hεa,hSmallA⟩ := eventually_small_rpow (show (0:ℝ) < 3/4 by norm_num) (C := 1)
    (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨εb,hεb,hSmallB⟩ := eventually_small_rpow (show (0:ℝ) < 1/16 by norm_num) (C := 1)
    (show (0:ℝ) < 1/2 by norm_num)
  let C₀ := max C 2
  let κ₀ := min κ (1/2:ℝ)
  have hC₀ : 0 ≤ C₀ := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_right _ _)
  have hCC : C ≤ 2*C₀ := (le_max_left _ _).trans (by linarith)
  refine ⟨κ₀,lt_min hκ (by norm_num),2*C₀,d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨εc,hεc,hRegional'⟩ := hRegional d hd
  let ε₀ := min εc (min εa (min εb (4*d/R₀)))
  refine ⟨ε₀,lt_min hεc (lt_min hεa (lt_min hεb (div_pos (by positivity [hd.1]) hR₀))),?_⟩
  intro B t H hdB hε
  have he := (scales H).2.1
  have hec := hε.trans (min_le_left _ _)
  have hea : B.ε^(3/4:ℝ) ≤ 1/2 := by
    simpa only [one_mul] using hSmallA he (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heb : B.ε^(1/16:ℝ) ≤ 1/2 := by
    simpa only [one_mul] using hSmallB he (hε.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hR : R₀ ≤ B.R := by
    have H := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ hR₀] at H
    unfold FilamentData.R
    rw [hdB,le_div_iff₀ he,mul_comm]
    exact H
  have hRi' : ∃ R₀ > 0, R₀ ≤ B.R ∧
      ∀ {Z : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ}, ContDiff ℝ ∞ Z →
        IntervalIntegrable (fun s ↦ splitEnergy w B.R (fun y ↦ Z (s,y))) volume 0 B.L :=
    ⟨R₀,hR₀,hR,fun hZ ↦ hRi hR hZ B.L H.scales.1.le⟩
  have hV := hA H hea
  let b := movingForm B.c (V B t) (B.Y · t) (B.θ · t)
  have hDiag {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
      |b h h| ≤ C₀*B.auxEnergy t w h := by
    let N := B.transverseEnergy t w h
    let T := B.longForm t h
    let M := B.c^2*(∫ x, ‖h x‖^2)
    have hN : 0 ≤ N := transverseEnergy_nonneg H h
    have hT : 0 ≤ T := longForm_nonneg H h
    have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hUpper := (hRegional' H hdB hec hh).2
    rw [mul_assoc C (B.c^2)] at hUpper
    change |b h h-T| ≤ C*N+B.ε^(1/16:ℝ)*T+C*M at hUpper
    change |b h h| ≤ C₀*(N+T+M)
    rw [show b h h = (b h h-T)+T by ring]
    refine ((abs_add_le _ _).trans (add_le_add hUpper (by rw [abs_of_nonneg hT]))).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left C 2) hN
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left C 2) hM
    have h₃ := mul_le_mul_of_nonneg_right heb hT
    have h₄ := mul_le_mul_of_nonneg_right (le_max_right C 2) hT
    nlinarith only [h₁,h₂,h₃,h₄,hT]
  constructor
  · intro h k hh hk
    let Q (u : admissible) := B.auxEnergy t w u
    let b' (u v : admissible) := b u v
    exact polarization_bound (Q := Q) (b := b') hC₀
      (fun u ↦ auxEnergy_nonneg H (u : ℝ³ → ℂ))
      (fun u v ↦ auxEnergy_pair H hw hea ha hV hRi' u.property v.property)
      (fun c u ↦ auxEnergy_smul H hw hea ha hV u.property.1 c)
      (fun u v ↦ movingForm_polar H u.property v.property)
      (fun c d u v ↦ movingForm_smul B t u.property v.property c d)
      (fun u ↦ hDiag u.property)
      (⟨h,hh⟩ : admissible) (⟨k,hk⟩ : admissible)
  · intro h hh
    let N := B.transverseEnergy t w h
    let T := B.longForm t h
    let M := B.c^2*(∫ x, ‖h x‖^2)
    let J := B.ε⁻¹*∑ j, ∫ s in (0:ℝ)..B.L, B.coreMoment t w χ h j s^2
    have hN : 0 ≤ N := transverseEnergy_nonneg H h
    have hT : 0 ≤ T := longForm_nonneg H h
    have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hJ : 0 ≤ J := mul_nonneg (inv_nonneg.mpr he.le)
      (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg H.scales.1.le fun _ _ ↦ sq_nonneg _)
    have hLower := (hRegional' H hdB hec hh).1
    rw [mul_assoc C (B.c^2)] at hLower
    change κ*N-B.ε^(1/16:ℝ)*T-C*J-C*M ≤ b h h-T at hLower
    change κ₀*(N+T)-(2*C₀)*J-(2*C₀)*B.c^2*(∫ x, ‖h x‖^2) ≤ b h h
    rw [mul_assoc (2*C₀) (B.c^2)]
    nlinarith only [hLower,mul_le_mul_of_nonneg_right heb hT,
      mul_le_mul_of_nonneg_right (min_le_left κ (1/2:ℝ)) hN,
      mul_le_mul_of_nonneg_right (min_le_right κ (1/2:ℝ)) hT,
      mul_le_mul_of_nonneg_right hCC hJ,mul_le_mul_of_nonneg_right hCC hM]

end GPFilament.Regional

end
