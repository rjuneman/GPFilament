/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateExteriorLogTime
public import GPFilament.Linear.LiftRateMixedJets
public import GPFilament.Linear.LiftRateFrameBounds
import GPFilament.Linear.LiftRateMetricJets
import GPFilament.Linear.LiftRateRemainderDecay
import GPFilament.Linear.LiftStaticAxialRates
import GPFilament.Linear.LiftTube

/-! # Real logarithmic coefficients in the differentiated phase equation -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem exterior_modulus_axial_time_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R)
    (k : ℕ) (hk : k ≤ 2) :
    TimeBound (Icc 0 B.T) t (fun r ↦ iteratedDeriv k (fun v ↦ μ v y r) s)
      ((K*(4*(P.factorial:ℝ)*Real.exp 1)+6)*(‖y‖⁻¹+B.ε)) := by
  let M := K*(4*(P.factorial:ℝ)*Real.exp 1)+6
  let D := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyR := (mem_ball_zero_iff.mp hy).le
  have hyD : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],(gram_scaled_radius H hd hyR).2⟩
  have hT := H.toIsMovingTube.positive.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.scales.2.2.2.1
  have hK := zero_le_one.trans (gram_background_K H)
  have hM : 0 ≤ M := by unfold M; positivity
  have hG := mixed_jet_time hT hD hyD H.tubeSmooth.2.2 ht s 0 k (fun _ ↦ 0)
  have hEq (r : ℝ) (hr : r ∈ Icc 0 B.T) :=
    mixed_jet_axial_eq hT hD hyD H.tubeSmooth.2.2 hr s k (fun _ ↦ 0)
  refine ⟨?_,_,hG.congr (fun r hr ↦ (hEq r hr).symm) (hEq t ht).symm,?_⟩
  · have hb := modulus_axial_le H hd he₁ s hr hyR (k := k) (by omega)
    have h₀ : (K*(4*(P.factorial:ℝ)*Real.exp 1)+4)/‖y‖ ≤ M/‖y‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      unfold M
      linarith
    refine (hb.trans h₀).trans ?_
    unfold M at *
    rw [div_eq_mul_inv,mul_add]
    exact le_add_of_nonneg_right (by positivity)
  · have hb := exterior_modulus_rate_jet H hd he₁ (i := 0) (k := k) (by omega) s hr hyR
    simp only [pow_zero,mul_one] at hb
    refine ((gram_jet_eval_le (fun _ : Fin 0 ↦ (0:ℝ²)) (fun j ↦ Fin.elim0 j) k 1 s y t).trans hb).trans ?_
    change M*B.ε ≤ M*(‖y‖⁻¹+B.ε)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM

theorem frameConnection_time_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) :
    TimeBound (Icc 0 B.T) t (fun r ↦ frameConnection (B.e₁ · r) (B.e₂ · r) s) (K+2*K^2) := by
  have hK := zero_le_one.trans (gram_background_K H)
  refine ⟨?_,?_⟩
  · rw [Real.norm_eq_abs]
    exact (H.connection s).trans (le_add_of_nonneg_right (by positivity))
  · exact (frameConnection_time_le H s).imp fun z hz ↦ ⟨hz.1,by
      rw [Real.norm_eq_abs]
      exact hz.2.trans (le_add_of_nonneg_left hK)⟩

theorem exterior_tangent_log_real_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    let V := (B.V · t) ∘ uncurry (B.point t)
    let g := inverseMetric B t p
    let α := frameConnection (B.e₁ · t) (B.e₂ · t) s
    (along (tangentDirection B t) V p/V p).re =
      g*((deriv (fun u ↦ μ u y t) s).re-α*(StaticLift.fieldNormalLog B t s y (normalRotation y)).re) := by
  intro p V g α
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hv := ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).differentiable (by simp) p
  have hN := along_vertical_eq (g := fun s y ↦ V (s,y)) (p := p) (normalRotation y) hv
  change along angularDirection V p = _ at hN
  change (along (fun z ↦ inverseMetric B t z • horizontal (B.e₁ · t) (B.e₂ · t) z) V p/V p).re = _
  rw [along_smul_dir,horizontal_eq_axial_angular,along_sub_dir,along_smul_dir]
  simp only [Complex.real_smul,mul_div_assoc,sub_div,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hN,along_axialDirection_eq hv,StaticLift.fieldNormalLog_apply]
  exact congrArg (fun a : ℝ ↦ g*(a-α*(fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y (normalRotation y)/V p).re))
    (exterior_axial_log_real_eq H hw hd hm s hr hy)

theorem exterior_normal_log_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d ≤ 1 → B.ε ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → ∀ s (y : ℝ²),
      B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R → ∀ v : ℝ²,
        TimeBound (Icc 0 B.T) t (fun r ↦ (StaticLift.fieldNormalLog B r s y v).re) (C*‖v‖/‖y‖^2) := by
  obtain ⟨A,hA,hAB⟩ := StaticLift.exterior_normal_log_bound hw K P
  let M := max 0 K*(4*(P.factorial:ℝ)*Real.exp 1)+6
  let C := 2*(A+4*M)
  refine ⟨C,by dsimp only [C,M]; positivity,?_⟩
  intro B μ H t ht hd he₁ hm s y hr hy v
  let S := Icc 0 B.T
  let r := ‖y‖
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hεr := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).1
  have hM : 0 ≤ M := by unfold M; positivity
  have hB (i : Fin 2) : TimeBound S t (fun τ ↦ (StaticLift.fieldNormalLog B τ s y (e i)).re) ((A+4*M)/r^2) := by
    have hval := (hAB Ht hd he₁ s y hr hy).1
    refine ⟨?_,?_⟩
    · have h := (Complex.reCLM.comp (StaticLift.fieldNormalLog B t s y)).le_opNorm (e i)
      change ‖(StaticLift.fieldNormalLog B t s y (e i)).re‖ ≤ _ at h
      rw [show ‖e i‖ = 1 by simp,mul_one] at h
      exact h.trans (hval.trans (div_le_div_of_nonneg_right (by linarith only [hM]) (sq_nonneg _)))
    · obtain ⟨z,hz,hZ⟩ := exterior_normal_log_time H ht hw hd he₁ hm s hr hy i
      refine ⟨z,hz,?_⟩
      rw [Real.norm_eq_abs]
      refine (hZ.trans (show _ ≤ M*B.ε/r by unfold M; rw [max_eq_right hK])).trans ?_
      apply (le_div_iff₀ (sq_pos_of_pos hr₀)).mpr
      calc
        _ = M*(B.ε*r) := by dsimp only [r]; field_simp [hr₀.ne']
        _ ≤ M*4 := mul_le_mul_of_nonneg_left hεr hM
        _ ≤ _ := by linarith only [hA]
  have hv : v = v 0 • e 0+v 1 • e 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,Fin.sum_univ_two]
  have hEq (τ : ℝ) (_hτ : τ ∈ S) : (StaticLift.fieldNormalLog B τ s y v).re =
      v 0 • (StaticLift.fieldNormalLog B τ s y (e 0)).re+v 1 • (StaticLift.fieldNormalLog B τ s y (e 1)).re := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,Complex.add_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]
  refine (((hB 0).const_smul (v 0)).add ((hB 1).const_smul (v 1))).congr ht hEq |>.mono ?_
  have h (i : Fin 2) := mul_le_mul_of_nonneg_right (EuclideanSpace.abs_apply_le_norm v i)
    (show 0 ≤ (A+4*M)/r^2 by positivity)
  exact (add_le_add (h 0) (h 1)).trans_eq (by unfold C; ring)

end GPFilament.LiftRate

end
