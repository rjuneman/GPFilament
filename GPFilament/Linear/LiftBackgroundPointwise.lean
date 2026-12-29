/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundGlobalScalar
public import GPFilament.Linear.LiftBackgroundGlobalSlopes
public import GPFilament.Linear.LiftBackgroundRateAlgebra
public import GPFilament.Linear.LiftBackgroundResidualBounds
public import GPFilament.Linear.LiftBackgroundModulus
import GPFilament.Linear.PhaseFormJets

/-! # Pointwise majorants for the rates and defects -/

@[expose] public noncomputable section

open Set Metric Function
open scoped Laplacian InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem epsilon_scales {B : FilamentData} (he : 0 < B.ε) (he₁ : B.ε ≤ 1)
    (hLog : 1 ≤ |Real.log B.ε|) :
    B.ε^2 ≤ B.c ∧ B.c ≤ B.ε * |Real.log B.ε| ∧
      B.ε^9 ≤ B.c ^ 2 ∧ B.ε^10 ≤ B.c ∧ B.ε^9 ≤ B.ε := by
  have hc : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hLog
  have hPow (n : ℕ) (hn : 4 ≤ n) : B.ε^n ≤ B.c^2 := by
    have H := (pow_le_pow_of_le_one he.le he₁ hn).trans
      (show B.ε^4 ≤ B.c^2 by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hc 2)
    exact H
  exact ⟨hc,mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)])
    (abs_nonneg _),hPow 9 (by decide),
    (pow_le_pow_of_le_one he.le he₁ (by decide : 2 ≤ 10)).trans hc,
    (pow_le_pow_of_le_one he.le he₁ (by decide : 1 ≤ 9)).trans_eq (pow_one _)⟩

theorem drift_rate_uniform {B : FilamentData} {K t : ℝ} {x : ℝ³}
    (hg : IsGaugeBackground K B t) (he : 0 < B.ε) {A : ℝ} (_hA : 0 ≤ A)
    (hS : ∀ i, |phaseSlope (B.V · t) x (e i)| ≤ A) (u : ℝ³) :
    |driftRate B.c B.T B.V B.Y B.θ x t u| ≤
      (3*K*(B.ε*|Real.log B.ε|)+12*K*A)*‖u‖ := by
  let D := fderiv ℝ (B.Y · t) x
  have hv := velocity_low hg he x
  have hK := (norm_nonneg _).trans hv.2.1
  have hS' (i : Fin 3) : |D u i + ⟪D (e i),u⟫_ℝ| ≤ 2*K*‖u‖ := by
    have h₁ : |D u i| ≤ K*‖u‖ := by
      rw [← PhaseForm.inner_basis]
      exact (abs_real_inner_le_norm _ _).trans (by
        simpa using (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right hv.2.1 (norm_nonneg _)))
    have h₂ : |⟪D (e i),u⟫_ℝ| ≤ K*‖u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((D.le_opNorm _).trans (by simpa [D] using hv.2.1)) (norm_nonneg _))
    exact ((abs_add_le ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hY : |B.c * ⟪derivWithin (B.Y x) (Icc 0 B.T) t,u⟫_ℝ| ≤
      (K*(B.ε*|Real.log B.ε|))*‖u‖ := by
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hv.2.2.2.1 (norm_nonneg _))) hc).trans_eq (by
        rw [← mul_assoc,mul_left_comm B.c K,c_velocity_scale he,mul_assoc])
  have hθ : |2 * fderiv ℝ (B.θ · t) x u| ≤ 2*(K*B.ε*|Real.log B.ε| * ‖u‖) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (B.θ · t) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hg.gauge x).2.1 (norm_nonneg _))) (by norm_num)
  have hSum := abs_three_products _ _ hS' hS
  have hSum' := mul_le_mul_of_nonneg_left hSum (by norm_num : (0:ℝ) ≤ 2)
  unfold driftRate
  exact ((abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans (add_le_add hY hθ))
    (by simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using hSum'))).trans_eq (by ring)

/-- Pointwise bounds with the tube contributions separated from uniform residual terms. -/
structure Pointwise (B : FilamentData) (t : ℝ) (x : ℝ³) (C : ℝ) : Prop where
  phaseSlope_le : ∀ u : ℝ³, |phaseSlope (B.V · t) x u| ≤ C * ‖u‖
  driftRate_le : ∀ u : ℝ³, |driftRate B.c B.T B.V B.Y B.θ x t u| ≤ C * ‖u‖
  density : |densityMotion B.T B.V B.Y B.θ x t - fieldDivergence (B.Y · t) x| ≤ C
  densityGrad : ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ C * B.ε
  mixed : |mixedRate B.c B.T B.V B.Y B.θ x t| ≤ C * (B.c + B.ε)
  potential : |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ C * (B.c^2 + B.ε + B.c * B.ε^(1/8:ℝ))
  potentialDecay : |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ C *
    (B.c^2 + B.c * B.ε^(1/8:ℝ) + phaseRateWeight B.ε (B.dist t x))
  sDefect : |B.sDefect t x| ≤ C * B.c
  eDefect : x ∈ baseTube B t → |B.eDefect t x| ≤ C * B.c / B.dist t x
  eDefectValue : |B.eDefect t x| ≤ C * (B.c^2 + B.c * B.ε)
  exterior : x ∉ baseTube B t →
    |mixedRate B.c B.T B.V B.Y B.θ x t| ≤ C * B.c ∧
    ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ C * B.c ∧
    |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ C * B.c^2 ∧
    |B.eDefect t x| ≤ C * B.c^2

theorem pointwise_bounds {w : ℝ → ℝ} {K d S A : ℝ} {P : ℕ} (hw : IsVortexProfile w)
    (hK : 1 ≤ K) (hS : 0 ≤ S) (hA : 2 ≤ A) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      B.d = d → IsTubeBackground w K P B μ t → IsGaugeBackground K B t →
      B.ε ≤ 1 → 1 ≤ |Real.log B.ε| → B.ε * |Real.log B.ε| ≤ 1 →
      ∀ {x : ℝ³}, B.r₁ ≤ B.dist t x →
      ‖B.V x t‖ ∈ Icc (min 1 (w 1) * Real.exp (-1)) (Real.exp 1) →
      (∀ i ≤ 1, ‖iteratedFDerivWithin ℝ i (uncurry (rescaledResidual B.c B.T B.V))
        (univ ×ˢ Icc 0 B.T) (x,t)‖ ≤ B.ε^10) →
      ScalarBounds B t x A →
      (∀ u : ℝ³, |phaseSlope (B.V · t) x u| ≤ S * ((B.dist t x)⁻¹ + B.ε*|Real.log B.ε|) * ‖u‖ ∧
        |phaseDrift B.c (B.V · t) (B.Y · t) x u| ≤ S * ((B.dist t x)⁻¹ + B.ε*|Real.log B.ε|) * ‖u‖ ∧
        |modulusSlope (B.V · t) x u| ≤ S * ‖u‖) →
      Pointwise B t x C := by
  let a := min 1 (w 1) * Real.exp (-1)
  let V := Real.exp 1
  let D := 2*S
  let F := (max K 1 + (2*A+K)) / a
  let R := a⁻¹
  let C := (D+3*K+12*K*D) + (2*A+3*K+2*R) +
    (A+3*D*A+2*F+2*A+12*S*A+4*V^2*A+6*D) +
    (F+A+3*D*A) + (8*d*(A+R)) + (A+R) + 2
  have ha : 0 < a := mul_pos (lt_min zero_lt_one (hw.pos zero_lt_one)) (Real.exp_pos _)
  have hKn := zero_le_one.trans hK
  have hAn : 0 ≤ A := by linarith
  have hFn : 0 ≤ F := by dsimp [F]; positivity
  have hRn : 0 ≤ R := inv_nonneg.mpr ha.le
  have hDn : 0 ≤ D := by dsimp [D]; positivity
  have hCn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hCn,?_⟩
  intro B μ t hBd hb hg he₁ hLog hSmall x hr hV hRes hB hSl
  have he := hb.positive.2.2.1
  have hT := hb.positive.2.1
  have ht := hb.scales.2.2.2
  have hv := velocity_low hg he x
  have hr₁ := hb.scales.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  obtain ⟨hc₀,hc₁,h9,h10,h9e⟩ := epsilon_scales he he₁ hLog
  have h10' : B.ε^10 ≤ B.c^2 := (pow_le_pow_of_le_one he.le he₁ (by decide : 9 ≤ 10)).trans h9
  have h10e : B.ε^10 ≤ B.ε * B.c := by
    calc
      _ = B.ε * B.ε^9 := by ring
      _ ≤ B.ε * B.ε^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one he.le he₁ (by decide)) he.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hc₀ he.le
  have hVₙ := norm_pos_iff.mp (ha.trans_le hV.1)
  have hSl₀ : S * ((B.dist t x)⁻¹ + B.ε*|Real.log B.ε|) ≤ D := by
    calc
      _ ≤ S * (1+1) := mul_le_mul_of_nonneg_left
        (add_le_add ((inv_le_one₀ hr₀).mpr hr₁) hSmall) hS
      _ = _ := by dsimp [D]; ring
  have hSA (u : ℝ³) := (hSl u).1.trans (mul_le_mul_of_nonneg_right hSl₀ (norm_nonneg _))
  have hDA (i : Fin 3) : |phaseDrift B.c (B.V · t) (B.Y · t) x (e i)| ≤ D :=
    (hSl (e i)).2.1.trans (by simpa using hSl₀)
  have hMA (i : Fin 3) : |modulusSlope (B.V · t) x (e i)| ≤ S := by simpa using (hSl (e i)).2.2
  have hM := material_field_direction_bound hT ht hb.fieldSmooth hVₙ hB.realMotion
    (hB.phase.trans (mul_le_of_le_one_right hAn he₁)) (hg.gauge x).1
  have hM' := hM.trans_eq (by ring : A+A+K = 2*A+K)
  have hR := residual_ratio_material_bound hT ht hb.fieldSmooth he he₁ ha hV.1 hv.1 hM' hRes
  have hR₀ := residual_ratio_value (B := B) ha hV.1 (hRes 0 (by decide))
  have hPr₀ := coeff_rate_bounds hc (Real.exp_pos 1).le hV.2 hDA hMA hB.densityRate
    hB.densityGrad hB.phase hB.phaseGrad hB.phaseLaplace hB.phaseRate hR.1 hR.2
  have hPr₁ := coeff_rate_bounds hc (Real.exp_pos 1).le hV.2 hDA hMA hB.densityRate
    hB.densityGrad hB.phase hB.phaseDecay hB.phaseLaplace hB.phaseRate hR.1 hR.2
  have hAbsK : |densityMotion B.T B.V B.Y B.θ x t -
      fieldDivergence (B.Y · t) x| ≤ 2*A := by
    rw [scalar_density_identity hT ht hb.fieldSmooth hVₙ,add_sub_cancel_right,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hB.realMotion (by norm_num)
  have hAbsK' : |densityMotion B.T B.V B.Y B.θ x t| ≤ 2*A+3*K := by
    have H := (abs_add_le ..).trans (add_le_add hAbsK (divergence_spatial hg ht he x).1)
    rwa [sub_add_cancel] at H
  have heRate : 0 ≤ B.ε^(1/8:ℝ) := by positivity
  have hW : 0 ≤ phaseRateWeight B.ε (B.dist t x) := by unfold phaseRateWeight; positivity
  have hDA₀ : 0 ≤ 3*D*A := by positivity
  have hKD₀ : 0 ≤ 12*K*D := by positivity
  have hMV₀ : 0 ≤ 4*V^2*A := by positivity
  have hSA₀ : 0 ≤ 12*S*A := by positivity
  have hED₀ : 0 ≤ 8*d*(A+R) := by positivity
  have hSC : D+3*K+12*K*D ≤ C := by
    dsimp only [C]
    linarith only [hAn,hFn,hRn,hDn,hKn,hDA₀,hMV₀,hSA₀,hED₀]
  have hKC : 2*A+3*K+2*R ≤ C := by
    dsimp only [C]
    linarith only [hAn,hFn,hRn,hDn,hKn,hDA₀,hKD₀,hMV₀,hSA₀,hED₀]
  have hLC : A+3*D*A+2*F+2*A+12*S*A+4*V^2*A+6*D ≤ C := by
    dsimp only [C]
    linarith only [hAn,hFn,hRn,hDn,hKn,hDA₀,hKD₀,hED₀]
  have hPC : F+A+3*D*A ≤ C := by
    dsimp only [C]
    linarith only [hAn,hFn,hRn,hDn,hKn,hDA₀,hKD₀,hMV₀,hSA₀,hED₀]
  have hEC : 8*d*(A+R) ≤ C := by
    dsimp only [C]
    linarith only [hAn,hFn,hRn,hDn,hKn,hDA₀,hKD₀,hMV₀,hSA₀]
  have hVC : A+R ≤ C := by
    dsimp only [C]
    linarith only [hAn,hFn,hRn,hDn,hKn,hDA₀,hKD₀,hMV₀,hSA₀,hED₀]
  have hAC : A ≤ C := by linarith
  have hFfloor : F * B.ε^9 ≤ F*B.c^2 := mul_le_mul_of_nonneg_left h9 hFn
  have hRfloor : B.ε^10 / a ≤ R * B.c^2 := by
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left h10' hRn
  have hECoeff : |B.eDefect t x| ≤ B.c*(A*B.ε) + B.ε^10/a := by
    rw [FilamentData.eDefect]
    refine (abs_sub _ _).trans (add_le_add ?_ hR₀.1)
    rw [abs_mul,abs_neg,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hB.phase hc
  refine ⟨?_,?_,hAbsK.trans (by linarith),hB.densityGrad.trans (mul_le_mul_of_nonneg_right hAC he.le),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro u
    exact (hSA u).trans (mul_le_mul_of_nonneg_right (by linarith : D ≤ C) (norm_nonneg _))
  · intro u
    exact (drift_rate_uniform hg he hDn (fun i ↦ by simpa using hSA (e i)) u).trans
      (mul_le_mul_of_nonneg_right (by
        have H := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ 3*K by positivity)
        linarith) (norm_nonneg _))
  · refine hPr₀.1.trans ?_
    have hFε := mul_le_mul_of_nonneg_left h9e hFn
    have h1 := mul_nonneg (show 0 ≤ 3*D*A+2*F+2*A+12*S*A+4*V^2*A+6*D by positivity) hc
    have h2 := mul_nonneg hAn he.le
    have h3 := mul_nonneg hDn he.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hLC (by positivity))
    nlinarith only [hFε,h1,h2,h3]
  · refine hPr₀.2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hPC (by positivity))
    nlinarith only [hFfloor,mul_nonneg hAn (sq_nonneg B.c),mul_nonneg hFn he.le,
      mul_nonneg hFn (mul_nonneg hc heRate),mul_nonneg hAn he.le,
      mul_nonneg (show 0 ≤ 3*D*A by positivity) (sq_nonneg B.c),
      mul_nonneg (show 0 ≤ 3*D*A by positivity) (mul_nonneg hc heRate)]
  · refine hPr₁.2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hPC (by positivity))
    nlinarith only [hFfloor,mul_nonneg hAn (sq_nonneg B.c),mul_nonneg hFn hW,
      mul_nonneg hFn (mul_nonneg hc heRate),mul_nonneg hAn hW,
      mul_nonneg (show 0 ≤ 3*D*A by positivity) (sq_nonneg B.c),
      mul_nonneg (show 0 ≤ 3*D*A by positivity) (mul_nonneg hc heRate)]
  · rw [FilamentData.sDefect]
    have h₁ : |2*residualImag B.c B.T B.V x t| ≤ 2*(B.ε^10/a) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hR₀.2 (by norm_num)
    have h₂ : |B.c*densityMotion B.T B.V B.Y B.θ x t| ≤ B.c*(2*A+3*K) := by
      rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hAbsK' hc
    refine ((abs_sub _ _).trans (add_le_add h₁ h₂)).trans ?_
    have H := mul_le_mul_of_nonneg_right hKC hc
    have H' := mul_le_mul_of_nonneg_right h10 hRn
    rw [div_eq_mul_inv]
    change 2 * (B.ε^10 * R) + B.c*(2*A+3*K) ≤ _
    nlinarith only [H,H']
  · intro hx
    refine hECoeff.trans ((le_div_iff₀ hr₀).mpr ?_)
    have hx' : B.ε * B.dist t x ≤ 8*d := by
      rw [mul_comm,← hBd]
      exact (le_div_iff₀ he).mp (show B.dist t x < 8*B.d/B.ε from hx).le
    have H : B.c*(A*B.ε)+B.ε^10/a ≤ (A+R)*B.c*B.ε := by
      rw [div_eq_mul_inv]
      nlinarith only [mul_le_mul_of_nonneg_right h10e hRn]
    refine (mul_le_mul_of_nonneg_right H hr₀.le).trans ?_
    calc
      _ = (A+R)*B.c*(B.ε*B.dist t x) := by ring
      _ ≤ (A+R)*B.c*(8*d) := mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = (8*d*(A+R))*B.c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hEC hc
  · refine hECoeff.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hVC (by positivity))
    nlinarith only [hRfloor,mul_nonneg hAn (sq_nonneg B.c),mul_nonneg hRn (mul_nonneg hc he.le)]
  · intro hx
    obtain ⟨z₀,z₁,z₂,z₃,hk⟩ := hB.exterior hx
    have H := coeff_rate_bounds hc (Real.exp_pos 1).le hV.2 hDA hMA hB.densityRate hk
      (by rw [z₀,abs_zero]) (by rw [z₁,norm_zero]) (by rw [z₂,abs_zero])
      (by rw [z₃,abs_zero]) hR.1 hR.2
    have h9c : B.ε^9 ≤ B.c := (pow_le_pow_of_le_one he.le he₁ (by decide : 2 ≤ 9)).trans hc₀
    refine ⟨H.1.trans ?_,hk.trans ?_,H.2.trans ?_,?_⟩
    · have HC : A+6*D+2*F ≤ C := by
        linarith only [hLC,hDA₀,hSA₀,hMV₀,hAn]
      nlinarith only [mul_le_mul_of_nonneg_right HC hc,
        mul_le_mul_of_nonneg_left h9c (show 0 ≤ 2*F by positivity),
        mul_le_mul_of_nonneg_left hc₀ (show 0 ≤ 6*D by positivity)]
    · exact (mul_le_mul_of_nonneg_left hc₀ (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ C) hc)
    · simpa only [mul_zero,add_zero] using hFfloor.trans
        (mul_le_mul_of_nonneg_right (by linarith : F ≤ C) (sq_nonneg _))
    · rw [FilamentData.eDefect,z₀,mul_zero,zero_sub,abs_neg]
      exact hR₀.1.trans (hRfloor.trans (mul_le_mul_of_nonneg_right (by linarith : R ≤ C) (sq_nonneg _)))

end GPFilament.LiftBackground
