/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeightedSplit
public import GPFilament.Linear.LiftRateWeightedSource
import GPFilament.Linear.LiftRateGeometryBounds
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftStaticTimeJet

/-! # The rates of the three centered coefficients in the weighted commutator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

set_option maxHeartbeats 850000 in
theorem centered_weighted_time_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        let p : Q := (s,y)
        TimeBound (Icc 0 B.T) t (centeredWeightedBasis B i p) (C*B.c/(1+‖y‖)) ∧
          TimeBound (Icc 0 B.T) t (centeredAxialFirst B i p) (C*B.ε/(1+‖y‖)) ∧
          TimeBound (Icc 0 B.T) t (centeredAxialSecond B i p) (C*B.ε/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_raw_basis_time_bound hw K P d hd
  obtain ⟨N,hN,hNB⟩ := centered_directions_time_bounds hw K P d hd
  obtain ⟨J,hJ,hJB⟩ := centered_tangent_jets hw K P d hd
  let k := max 0 K
  let M := 32*k^8
  let F := k+2*k^2
  let G := 2*k+4*k^2*(k+8*k^5+16*k^3)
  let I := max 2 (4*(1+8*M))
  let W := 4*G*I*(16*M+16*F*M)
  let C₀ := 2*(2*k+6*k^2)*A
  let C₁ := 2*J+2*W*N
  let C₂ := 2*G*N
  let C := C₀+C₁+C₂
  have hI : 0 ≤ I := zero_le_two.trans (le_max_left _ _)
  have hG : 0 ≤ G := by dsimp only [G,k]; positivity
  have hW : 0 ≤ W := by dsimp only [W,M,F,k]; positivity
  have h₀ : 0 ≤ C₀ := by dsimp only [C₀,k]; positivity
  have h₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have h₂ : 0 ≤ C₂ := by unfold C₂; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i p
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let F₀ (r : ℝ) := (centeredField B p · r)
  let L (r : ℝ) := along (vertical (e i)) (F₀ r)
  let g (r : ℝ) := inverseMetric B r p
  let xg (r : ℝ) := along (horizontal (B.e₁ · r) (B.e₂ · r)) (inverseMetric B r) p
  let n (r : ℝ) := centeredTranslation B i p r
  let χ := liftCutoff B p
  have Ht := H t ht
  have hε := Ht.scales.2.2.2.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hc' : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hχ : |χ| ≤ 1 := gram_cutoff_abs_le B y
  have hχ' : ‖(χ:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hχ
  have hArea : TimeBound S t (fun r ↦ B.area r s y) (2*k+6*k^2) := by rw [hk]; exact area_time_bound H ht s hy
  have hBasis := (hArea.ofReal.mul (hAB H ht hBd he hc hl hs hm hpow s y hy i)).congr ht (fun _ _ ↦ rfl)
  have hn : TimeBound S t n (N/δ) := by
    have h := (hNB H ht hBd he hc hl hs hm hpow s y hy).2.2 i
    exact (h.const_smul χ).mono (mul_le_of_le_one_left (by positivity) hχ)
  have hTN := (hJB H ht hBd he hc hl hs hm hpow s y (e i) hy (by simp)).2
  have hg : TimeBound S t g (G*B.ε) := by unfold G; rw [hk]; exact inverseMetric_time_bound H ht hd' s hy
  have hxg : TimeBound S t xg (W*B.ε) := by
    unfold W G I M F
    rw [hk]
    exact horizontal_inverseMetric_time_bound H ht hd' s hy
  have hTan := hTN.const_mul (-(2:ℂ)*(χ:ℂ))
  have hTan' : ‖-(2:ℂ)*(χ:ℂ)‖ ≤ 2 := by
    rw [norm_mul,norm_neg,Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by norm_num) hχ'
  have hTan₀ := hTan.mono (mul_le_mul_of_nonneg_right hTan' (show 0 ≤ J*B.ε/δ by positivity))
  have hFirst := (hTan₀.sub (hxg.smul hn)).congr ht (fun _ _ ↦ rfl)
  have hSecond := (hg.ofReal.mul hn).congr ht (fun _ _ ↦ rfl)
  have hmain (q : ℝ) (hq : 0 ≤ q) {c : ℝ} (h : c ≤ C) : c*q/δ ≤ C*q/δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hq) hδ.le
  have hC₀ : C₀ ≤ C := (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
  have hC₁ : C₁ ≤ C := (le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂)
  have hC₂ : C₂ ≤ C := le_add_of_nonneg_left (add_nonneg h₀ h₁)
  refine ⟨hBasis.mono (?_ : _ ≤ C*B.c/δ),hFirst.mono (?_ : _ ≤ C*B.ε/δ),hSecond.mono (?_ : _ ≤ C*B.ε/δ)⟩
  · exact (show _ = C₀*B.c/δ by unfold C₀; simp only [div_eq_mul_inv]; ring).le.trans (hmain _ hc' hC₀)
  · exact (show _ = C₁*B.ε/δ by unfold C₁; simp only [div_eq_mul_inv]; ring).le.trans (hmain _ hε.le hC₁)
  · exact (show _ = C₂*B.ε/δ by unfold C₂; simp only [div_eq_mul_inv]; ring).le.trans (hmain _ hε.le hC₂)

end GPFilament.LiftRate

end
