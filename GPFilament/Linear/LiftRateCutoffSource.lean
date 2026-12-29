/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCurvatureSource
public import GPFilament.Linear.LiftRateCutoffJets
public import GPFilament.Linear.LiftRateNormalSquare
import GPFilament.Linear.LiftRateGeometryBounds

/-! # The differentiated cutoff commutator on the centered profile -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

set_option maxHeartbeats 550000 in
theorem centered_cutoff_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        let p : Q := (s,y)
        TimeBound (Icc 0 B.T) t (fun r ↦ StaticLift.liftCutoffError B r
          (along (vertical (e i)) (centeredField B p · r)) p) (C*B.ε^2/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  obtain ⟨D,hD,hDB⟩ := centered_second_normal_time_bound hw K P d hd
  obtain ⟨Q₀,hQ₀,hQ⟩ := cutoff_vertical_jets d hd.1
  let M := 32*K^8
  let I := max 2 (4*(1+8*M))
  let G := 2*I*M
  let C := 2*(Q₀*A+2*Q₀*D*(8/(7*d))+4*G*Q₀*A)
  have hd₀ := hd.1
  have hI : 0 ≤ I := zero_le_two.trans (le_max_left _ _)
  have hG : 0 ≤ G := by dsimp only [G,M]; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i p
  let δ := 1+‖y‖
  let S := Icc 0 B.T
  let χ (p : Q) := (StaticLift.liftCutoff B p : ℂ)
  let N (j : Fin 2) := vertical (e j)
  let F (r : ℝ) := along (N i) (centeredField B p · r)
  let g (j : Fin 2) (r : ℝ) := ((curvatureDirection B r p).2 : ℝ²) j
  let U (j : Fin 2) := along (N j) χ p
  let W (j : Fin 2) := along (N j) (along (N j) χ) p
  have Ht := H t ht
  have he₀ := Ht.scales.2.2.2.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hF : TimeBound S t (fun r ↦ F r p) (A/δ) := (hAB H ht hBd he hc hl hs hm hpow s y hy).2.2 i
  have hN (j : Fin 2) : TimeBound S t (fun r ↦ along (N j) (F r) p) (D/δ^2) :=
    hDB H ht hBd he hc hl hs hm hpow s y (e i) (e j) hy (by simp) (by simp)
  have hg (j : Fin 2) : TimeBound S t (g j) (G*B.ε) := curvature_coeff_time_bound H ht hd' s hy j
  obtain ⟨hjets,hzero⟩ := hQ Ht hBd p
  have hU (j : Fin 2) : ‖U j‖ ≤ Q₀*B.ε := (hjets j).1
  have hW (j : Fin 2) : ‖W j‖ ≤ Q₀*B.ε^2 := (hjets j).2
  have h₀ (j : Fin 2) := ((hF.const_mul (W j)).mono (mul_le_mul_of_nonneg_right (hW j) (by positivity)))
  have h₁ (j : Fin 2) : TimeBound S t (fun r ↦ (2*U j)*along (N j) (F r) p)
      ((2*Q₀*D*(8/(7*d)))*B.ε^2/δ) := by
    by_cases hnear : ‖y‖ < 7/8*(B.R/4)
    · have h := hzero hnear j
      change U j = 0 at h
      rw [h, mul_zero]
      simp only [zero_mul]
      exact TimeBound.of_const 0 (by rw [norm_zero]; positivity)
    · have hr : B.R/4 = d/B.ε := by rw [FilamentData.R,hBd]; ring
      have hscale : δ⁻¹ ≤ (8/(7*d))*B.ε := by
        have hh : 7/8*(d/B.ε) ≤ δ := by rw [← hr]; dsimp only [δ]; linarith [le_of_not_gt hnear]
        refine (inv_anti₀ (by positivity) hh).trans_eq ?_
        field_simp [hd.1.ne',he₀.ne']
      have hn : ‖2*U j‖ ≤ 2*(Q₀*B.ε) := by rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (hU j) (by norm_num)
      refine ((hN j).const_mul (2*U j)).mono ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
      calc
        _ = (2*Q₀*B.ε*(D/δ))*δ⁻¹ := by rw [div_eq_mul_inv D,← inv_pow]; ring
        _ ≤ (2*Q₀*B.ε*(D/δ))*((8/(7*d))*B.ε) := mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = _ := by simp only [div_eq_mul_inv]; ring
  have h₂ (j : Fin 2) : TimeBound S t (fun r ↦ (g j r • U j)*F r p)
      (4*G*Q₀*A*B.ε^2/δ) := by
    have h := ((hg j).smul (TimeBound.of_const (U j) (hU j))).mul hF
    refine h.mono ?_
    simp only [div_eq_mul_inv]
    ring_nf
    exact le_rfl
  have hEq (r : ℝ) (_hr : r ∈ S) : StaticLift.liftCutoffError B r (F r) p =
      ((W 0*F r p+(2*U 0)*along (N 0) (F r) p)+(g 0 r • U 0)*F r p)+
        ((W 1*F r p+(2*U 1)*along (N 1) (F r) p)+(g 1 r • U 1)*F r p) := by
    unfold StaticLift.liftCutoffError
    dsimp only
    rw [Fin.sum_univ_two]
    have he : curvatureDirection B r p = vertical ((curvatureDirection B r p).2) p := by
      simp [curvatureDirection,vertical]
    have he' : along (curvatureDirection B r) χ p = along (vertical ((curvatureDirection B r p).2)) χ p := by
      unfold along
      rw [← he]
    change ((W 0*F r p+2*U 0*along (N 0) (F r) p)+(W 1*F r p+2*U 1*along (N 1) (F r) p))+
      along (curvatureDirection B r) χ p*F r p = _
    rw [he',along_vertical_coordinates ((curvatureDirection B r p).2) χ p]
    change _ + (g 0 r • U 0 + g 1 r • U 1)*F r p = _
    ring
  have h := (((h₀ 0).add (h₁ 0)).add (h₂ 0)).add (((h₀ 1).add (h₁ 1)).add (h₂ 1))
  refine (h.congr ht hEq).mono ?_
  simp only [C,← show δ = 1+‖y‖ from rfl,div_eq_mul_inv]
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
