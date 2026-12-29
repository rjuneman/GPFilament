/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalDisc
public import GPFilament.Linear.RegionalDiscCutoff

/-! # The unperturbed form integrated along the filament -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Regional

open DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

/-- The reference disc form with the axial arclength density in rescaled variables. -/
def discPart (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ :=
  lam B t * ∫ s in (0:ℝ)..B.L, discForm w B.R (B.reduced t w h s)

theorem discPart_bounds {χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) :
    ∃ k > 0, ∃ C ≥ 0, ∃ R₀ > 0, ∀ {B : FilamentData} {t : ℝ},
      IsStaticBackground w K B t → R₀ ≤ B.R → B.ε^(3/4:ℝ) ≤ 1/2 →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      let N := B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, splitEnergy w B.R (B.reduced t w h s)
      let M := B.ε⁻¹ * ∑ j, ∫ s in (0:ℝ)..B.L, B.coreMoment t w χ h j s^2
      k*N-C*M ≤ discPart B t w h ∧ |discPart B t w h| ≤ C*N := by
  obtain ⟨kd,hkd,Cd,Rd,hRd,hD⟩ := disc_coercivity hw hχ hχ₀ hχ₁ hχ₂
  obtain ⟨Cu,hU⟩ := disc_continuity hw
  obtain ⟨Ri,hRi,hI⟩ := splitEnergy_integrable hw
  let k₀ := min (2*Real.pi) kd
  let C₀ := max 0 (max Cd Cu)
  let R₀ := max 1 (max Rd Ri)
  refine ⟨k₀*(max 1 |K|)⁻¹, by dsimp [k₀]; positivity, (max 1 |K|)*C₀,
    by dsimp [C₀]; positivity, R₀,by dsimp [R₀]; positivity,?_⟩
  intro B t H hR hε h hh
  have hL := H.scales.1.le
  have hp := (scales H).2.2.2.1
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hε hh.1
  let E (s : ℝ) := splitEnergy w B.R (B.reduced t w h s)
  let D (s : ℝ) := discForm w B.R (B.reduced t w h s)
  let M (j : Fin 2) (s : ℝ) := B.coreMoment t w χ h j s^2
  have hZi (s : ℝ) : ContDiff ℝ 1 (fun y ↦ Z (s,y)) :=
    (hZ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) by fun_prop)).of_le (by simp)
  have heq (s : ℝ) := forms_agree (w := w) (χ := χ) hp (hZZ s)
  have heqE (s : ℝ) : splitEnergy w B.R (fun y ↦ Z (s,y)) = E s :=
    splitEnergy_agree hp (hZZ s)
  have hD' : Continuous D := by
    have hc := continuous_discForm hw hZ B.R
    simp only [funext fun s ↦ (heq s).1] at hc
    exact hc
  have hM' (j : Fin 2) : Continuous (M j) := by
    have hc := continuous_coreMoment hw hχ hZ.continuous B.R j
    rw [funext fun s ↦ (heq s).2.1 j] at hc
    exact hc.pow 2
  have hEi : IntervalIntegrable E volume 0 B.L := by
    have hi := hI (le_trans ((le_max_right Rd Ri).trans (le_max_right 1 _)) hR) hZ B.L hL
    simpa only [heqE] using hi
  have hR₁ : 1 ≤ B.R := (le_max_left _ _).trans hR
  have hR₂ : Rd ≤ B.R := ((le_max_left _ Ri).trans (le_max_right 1 _)).trans hR
  have hE₀ (s : ℝ) : 0 ≤ E s := splitEnergy_nonneg _ _ hp.le
  have hC₀ : 0 ≤ C₀ := le_max_left _ _
  have hC₁ : Cd ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : Cu ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hDb (s : ℝ) : k₀*E s ≤ D s + C₀ * ∑ j, M j s := by
    let P := ∫ r in (0:ℝ)..B.R, (w r * deriv (zeroPhase w (B.reduced t w h s)) r)^2*r
    let Q := ∫ y in ball (0:ℝ²) B.R, planarEnergyDensity w (withoutZeroPhase w (B.reduced t w h s)) y
    have hP : 0 ≤ P := intervalIntegral.integral_nonneg hp.le fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1
    have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ by unfold planarEnergyDensity planarGradSq; positivity
    have H := hD B.R hR₂ isOpen_univ (subset_univ _) (hZi s).contDiffOn
    rw [(heq s).1,(heq s).2.2.1,(heq s).2.2.2] at H
    simp_rw [(heq s).2.1] at H
    change 2*Real.pi*P + kd*Q ≤ D s + Cd * ∑ j, M j s at H
    calc
      _ = k₀*P + k₀*Q := by change k₀*(P+Q) = _; ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hP)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ)).trans
        (H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
  have hDu (s : ℝ) : |D s| ≤ C₀*E s := by
    have H := hU B.R hR₁ isOpen_univ (subset_univ _) (hZi s).contDiffOn
    rw [(heq s).1,heqE] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC₂ (hE₀ s))
  have hiM : IntervalIntegrable (fun s ↦ ∑ j, M j s) volume 0 B.L :=
    (continuous_finsetSum _ (fun j _ ↦ hM' j)).intervalIntegrable _ _
  have hiD := hD'.intervalIntegrable (μ := volume) 0 B.L
  have hDm := intervalIntegral.integral_mono_on hL (hEi.const_mul k₀)
    (hiD.add (hiM.const_mul C₀)) (fun s _ ↦ hDb s)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hiD (hiM.const_mul C₀),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ ↦ (hM' j).intervalIntegrable (μ := volume) 0 B.L)] at hDm
  have hDu' := intervalIntegral.integral_mono_on hL (hD'.abs.intervalIntegrable (μ := volume) 0 B.L)
    (hEi.const_mul C₀) (fun s _ ↦ hDu s)
  rw [intervalIntegral.integral_const_mul] at hDu'
  have hLam := H.tube.framed.pos
  have hK := (scales H).1
  have hε₀ := (scales H).2.1
  let N := B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, E s
  let J := B.ε⁻¹ * ∑ j, ∫ s in (0:ℝ)..B.L, M j s
  have hN : 0 ≤ N := mul_nonneg (inv_nonneg.mpr hε₀.le) (intervalIntegral.integral_nonneg hL fun s _ ↦ hE₀ s)
  have hJ : 0 ≤ J := mul_nonneg (inv_nonneg.mpr hε₀.le) (Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)
  have hK₁ : (max 1 |K|)⁻¹ ≤ speed B.γ t :=
    (inv_anti₀ hK ((le_abs_self K).trans (le_max_right _ _))).trans H.speed_mem.1
  have hK₂ : speed B.γ t ≤ max 1 |K| := H.speed_mem.2.trans ((le_abs_self K).trans (le_max_right _ _))
  have hke : 0 ≤ k₀ := le_min (by positivity) hkd.le
  change k₀*(max 1 |K|)⁻¹*N-(max 1 |K|)*C₀*J ≤ discPart B t w h ∧
    |discPart B t w h| ≤ (max 1 |K|)*C₀*N
  constructor
  · have H := mul_le_mul_of_nonneg_left hDm hLam.le
    have hb : (speed B.γ t)*k₀*N ≤ discPart B t w h + (speed B.γ t)*C₀*J := by
      convert H using 1 <;> dsimp only [N,J,discPart,lam,D] <;> ring
    have H₁ := mul_le_mul_of_nonneg_right hK₁ (mul_nonneg hke hN)
    have H₂ := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg hC₀ hJ)
    nlinarith only [H₁,H₂,hb]
  · have H := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hL (f := D)
    simp only [Real.norm_eq_abs] at H
    unfold discPart
    rw [abs_mul,abs_of_pos hLam]
    refine (mul_le_mul_of_nonneg_left (H.trans hDu') hLam.le).trans ?_
    calc
      _ = (speed B.γ t)*(C₀*N) := by dsimp only [lam,N]; ring
      _ ≤ (max 1 |K|)*(C₀*N) := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg hC₀ hN)
      _ = _ := by ring

end GPFilament.Regional

end
