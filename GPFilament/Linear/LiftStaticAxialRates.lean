/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticExteriorNormal
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.RegionalGeometry

/-! # Axial rates of the exterior background field -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem modulus_axial_le {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedDeriv k (fun v ↦ μ v y t) s‖ ≤
      (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 4) / ‖y‖ := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  let r := ‖y‖
  let ε := B.ε
  have he := H.scales.2.2.2.1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have h := H.modulusJets 0 k 0 (by omega) (by decide) s y hr hy'
  norm_num only [Nat.cast_zero,sub_zero,neg_zero,Real.rpow_zero,mul_one,ite_true,
    add_zero,Real.rpow_neg_one] at h
  let L : (ℝ² [×0]→L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ _ _ (fun _ ↦ 0)
  have heq : iteratedDeriv k (fun v ↦ μ v y t) s = tubeJet B.T μ 0 k 0 s y t (fun _ ↦ 0) := by
    have hc : ContDiff ℝ ∞ (fun v ↦ iteratedFDeriv ℝ 0 (fun z ↦ μ v z t) y) := by
      have ht := H.scales.2.2.2.2.2.2.2.2
      let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
      have hyD : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],hy'⟩
      have hμ : ContDiff ℝ ∞ (fun v ↦ μ v y t) :=
        contDiffOn_univ.mp <| H.tubeSmooth.2.2.comp
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
          (fun v _ ↦ ⟨⟨mem_univ v,hyD⟩,ht⟩)
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def] using
        (continuousMultilinearCurryFin0 ℝ ℝ² ℂ).symm.contDiff.comp hμ
    have hL : (fun v ↦ μ v y t) = L ∘ fun v ↦ iteratedFDeriv ℝ 0 (fun z ↦ μ v z t) y := by
      funext v
      exact (gramJetValue_zero (F := μ) (fun _ ↦ 0) v y t).symm
    rw [hL]
    simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_eq_iteratedFDeriv]
    rw [L.iteratedFDeriv_comp_left hc.contDiffAt (by simp)]
    rfl
  rw [heq]
  refine (gram_jet_eval_le (fun _ ↦ 0) (fun i ↦ Fin.elim0 i) k 0 s y t).trans (h.trans ?_)
  have hp := mul_le_mul_of_nonneg_left (modulus_log_le P he.le hr₁ hεr) hK
  have hp' := mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hr₀.le)
  have heA := Real.rpow_le_self_of_le_one he.le he₁ (by norm_num : (1 : ℝ) ≤ 15 / 8)
  have heA' := heA.trans ((le_div_iff₀ hr₀).2 hεr)
  dsimp only [r,ε] at hp' heA'
  have hh : B.ε ^ (15 / 8 : ℝ) ≤ 4 * ‖y‖⁻¹ := by simpa only [div_eq_mul_inv] using heA'
  simp only [div_eq_mul_inv]
  nlinarith only [hp',hh]

theorem exterior_exponent_axial_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1 / 4) (he : B.ε ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖deriv (fun u ↦ exteriorExponent B μ t (u,y)) s‖ ≤
      K * (4 * (P.factorial : ℝ) * Real.exp 1) + 4 + 4 * K := by
  let M := K * (4 * (P.factorial : ℝ) * Real.exp 1) + 4
  have hd' : B.d ≤ 1 := hd.trans (by norm_num)
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hy' := (gram_scaled_radius H hd' hy).2
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hμ := modulus_axial_le H hd' he s hr hy (k := 1) (by decide)
  rw [iteratedDeriv_one] at hμ
  have hΘ := axialPhase_first_bound H hd s hy
  have hμD : DifferentiableAt ℝ (fun u ↦ μ u y t) s := by
    have ht := H.scales.2.2.2.2.2.2.2.2
    have hh := H.tubeSmooth.2.2.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun u (_ : u ∈ univ) ↦ ⟨⟨mem_univ u,hr',hy'⟩,ht⟩)
    exact (contDiffOn_univ.mp hh).differentiable (by simp) s
  have hΘD : DifferentiableAt ℝ (fun u ↦ B.Θ u y t) s := by
    have ht := H.scales.2.2.2.2.2.2.2.2
    have hh := H.tubeSmooth.1.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun u (_ : u ∈ univ) ↦ ⟨⟨mem_univ u,mem_ball_zero_iff.mpr hy'⟩,ht⟩)
    exact (contDiffOn_univ.mp hh).differentiable (by simp) s
  have hΘC : HasDerivAt (fun u ↦ (B.Θ u y t : ℂ))
      ((deriv (fun u ↦ B.Θ u y t) s : ℝ) : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hΘD.hasDerivAt
  have h' := (hμD.hasDerivAt.add (hΘC.const_mul Complex.I)).deriv
  change deriv (fun u ↦ exteriorExponent B μ t (u,y)) s = _ at h'
  rw [h']
  refine (norm_add_le ..).trans (add_le_add (hμ.trans (div_le_self hM hr₁)) ?_)
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact hΘ

theorem exterior_axial_first_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 / 4 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
        ‖deriv (fun u ↦ B.V (B.point t u y) t) s‖ ≤ C := by
  let M := K * (4 * (P.factorial : ℝ) * Real.exp 1) + 4
  let C := Real.exp M * (max 0 M + 4 * max 0 K)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he s y hr hy
  have hd' : B.d ≤ 1 := hd.trans (by norm_num)
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hy' := (gram_scaled_radius H hd' hy).2
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hV := exterior_field_upper hw H hd' he s hr hy
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have heq := (exterior_axial_derivatives H (s := s) hr' hy').1
  rw [heq,norm_mul]
  have hF := exterior_exponent_axial_bound H hd he s hr hy
  exact mul_le_mul (hV.trans (Real.exp_le_exp.mpr (by dsimp only [M]; linarith)))
    (by simpa only [C,max_eq_right hM,max_eq_right hK] using hF) (norm_nonneg _) (Real.exp_pos _).le

theorem exterior_axial_normal_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 / 4 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R → ∀ i : Fin 2,
        ‖deriv (fun u ↦ fderiv ℝ (fun z ↦ B.V (B.point t u z) t) y (en i)) s‖ ≤ C / ‖y‖ := by
  obtain ⟨A,hA,hAB⟩ := lift_exterior_factor_jet hw K P
  obtain ⟨D,hD,hDB⟩ := exterior_axial_first_bound hw K P
  let U := Real.exp (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)
  refine ⟨U * A + D * A,by dsimp only [U]; positivity,?_⟩
  intro B μ t H hd he s y hr hy i
  let V (v : ℝ) := B.V (B.point t v y) t
  let L (v : ℝ) := liftExteriorFactor w B μ t i v y
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hd' : B.d ≤ 1 := hd.trans (by norm_num)
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
  have hV : ContDiff ℝ ∞ V :=
    ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).comp (contDiff_id.prodMk contDiff_const)
  have hh : (fun v ↦ fderiv ℝ (fun z ↦ B.V (B.point t v z) t) y (en i)) = fun v ↦ V v * L v :=
    funext fun v ↦ exterior_normal_factor hw H hr hy i
  obtain ⟨hL,_⟩ := hAB H hd' he i s y hr (mem_ball_zero_iff.mp hy).le
  have hu := exterior_field_upper hw H hd' he s hr (mem_ball_zero_iff.mp hy).le
  have ha := hDB H hd he s y hr (mem_ball_zero_iff.mp hy).le
  have hl : DifferentiableAt ℝ L s := hL.axial.diff
  have hLd : ‖deriv L s‖ ≤ A / ‖y‖ := by
    rw [norm_deriv_eq_norm_fderiv]
    exact hL.axial.gradient
  have hp := ((hV.differentiable (by simp) s).hasDerivAt.mul hl.hasDerivAt).deriv
  change deriv (fun v ↦ V v * L v) s = _ at hp
  rw [hh,hp]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul ha hL.axial.value (norm_nonneg _) hD)
    (mul_le_mul hu hLd (norm_nonneg _) (Real.exp_pos _).le)).trans_eq (by ring)

end GPFilament.LiftStatic

end
