/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRealLogBounds
public import GPFilament.Linear.LiftRateAxialLaplacian
import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.LiftRateRemainderDecay
import GPFilament.Linear.LiftTube

/-! # The differentiated residual forces the axial equation at the macroscopic circle -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem macroscopic_circle_bounds {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {d : ℝ} (hd : 0 < d) (hBd : B.d = d) {y : ℝ²} (hy : ‖y‖ = B.R/2) :
    B.r₁ ≤ ‖y‖ ∧ y ∈ ball 0 B.R ∧ ‖y‖⁻¹ = B.ε/(2*d) := by
  have hr := LiftGeometry.radius_pos H.toIsMovingTube
  have hε := H.scales.2.2.2.1
  refine ⟨?_,mem_ball_zero_iff.mpr (hy.trans_lt (by linarith)),?_⟩
  · rw [hy]
    linarith only [H.scales.2.2.2.2.2.2.2.1,H.scales.2.2.2.2.2.1]
  · rw [hy,FilamentData.R,hBd]
    field_simp [hd.ne',hε.ne']
    ring

theorem exterior_eulerian_log_time_macroscopic {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → ∀ s (y : ℝ²),
      ‖y‖ = B.R/2 → ∃ q, HasDerivWithinAt (fun r ↦ (derivWithin (B.V (B.point r s y)) (Icc 0 B.T) r /
        B.V (B.point r s y) r).re) q (Icc 0 B.T) t ∧ |q| ≤ C*B.ε^(1/8:ℝ) := by
  obtain ⟨A,hA,hAB⟩ := exterior_normal_log_time_bound hw K P
  let k := max 0 K
  let l := (2*d)⁻¹
  let M := k*(4*(P.factorial:ℝ)*Real.exp 1)+6
  let F := k+2*k^2
  let G := 2*k+4*k^2*(k+8*k^5+16*k^3)
  let U := (1+k^2+k^4)*(9*k)
  let W := M*(l+1)+2*F*A*l
  let C := (M*l+1)+4*U*G*W+4*U*A*l^2
  have hd₀ := hd.1
  refine ⟨C,by dsimp only [C,U,G,W,F,M,l,k]; positivity,?_⟩
  intro B μ H t ht hBd he₁ hm s y hy
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let V (r : ℝ) := (B.V · r) ∘ uncurry (B.point r)
  let g (r : ℝ) := inverseMetric B r p
  let α (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) s
  let Z (v : ℝ²) (r : ℝ) := (StaticLift.fieldNormalLog B r s y v).re
  let τ (r : ℝ) := (along (tangentDirection B r) (V r) p/V r p).re
  let L (r : ℝ) := (deriv (fun u ↦ μ u y r) s).re
  let m (r : ℝ) := derivWithin (μ s y) S r
  let B₀ (r : ℝ) := ⟪B.Y (B.point r s y) r,B.tangent r s⟫_ℝ
  let B₁ (i : Fin 2) (r : ℝ) := ⟪B.Y (B.point r s y) r,StaticLift.liftFrame B i s r⟫_ℝ
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hD := hBd.trans_le hd.2
  obtain ⟨hr,hyR,hi⟩ := macroscopic_circle_bounds Ht hd.1 hBd hy
  have hRI : ‖y‖⁻¹ = B.ε*l := hi.trans (div_eq_mul_inv ..)
  have J := hAB H ht hD he₁ hm s y hr hyR
  have hg : TimeBound S t g (G*B.ε) := by
    unfold G; rw [hk]
    exact inverseMetric_time_bound H ht hD s hyR
  have hα : TimeBound S t α F := by unfold F; rw [hk]; exact frameConnection_time_bound Ht s
  have hL : TimeBound S t L (M*(l+1)*B.ε) := by
    have h := (exterior_modulus_axial_time_bound Ht hD he₁ s hr hyR 1 (by decide)).re
    simp only [iteratedDeriv_one] at h
    convert h using 1
    unfold M; rw [hk,hRI]; ring
  have hyp : 0 < ‖y‖ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hZ : TimeBound S t (Z (normalRotation y)) (A*l*B.ε) := by
    convert J (normalRotation y) using 1
    rw [normalRotation_eq,Exterior.norm_quarterTurn,show A*‖y‖/‖y‖^2 = A*‖y‖⁻¹ by field_simp [hyp.ne'],hRI]
    ring
  have hN (i : Fin 2) : TimeBound S t (Z (e i)) (A*l^2*B.ε^2) := by
    convert J (e i) using 1
    rw [show ‖e i‖ = 1 by simp,mul_one,div_eq_mul_inv,← inv_pow,hRI]
    ring
  have hτ : TimeBound S t τ (2*G*W*B.ε^2) := by
    have h := (hg.mul (hL.sub (hα.mul hZ))).congr ht (fun r hr' ↦
      exterior_tangent_log_real_eq (H r hr') hw hD hm s hr hyR)
    convert h using 1
    unfold W
    ring
  have hᵥ := velocity_frame_time_bound H ht hD s hyR
  have hB₀ : TimeBound S t B₀ (U/B.ε) := by
    convert hᵥ.1 using 1
    unfold U; rw [hk,mul_div_assoc]
  have hB₁ (i : Fin 2) : TimeBound S t (B₁ i) (U/B.ε) := by
    convert hᵥ.2 i using 1
    unfold U; rw [hk,mul_div_assoc]
  have hE (r : ℝ) (hr' : r ∈ S) :
      (derivWithin (B.V (B.point r s y)) S r / B.V (B.point r s y) r).re = (m r).re-
      (B₀ r*τ r+(B₁ 0 r*Z (e 0) r+B₁ 1 r*Z (e 1) r)) := by
    simpa only [m,B₀,τ,B₁,Z,Fin.sum_univ_two,StaticLift.liftFrame,ite_true,
      show (0 : Fin 2) = 0 ↔ True by simp,show (1 : Fin 2) ≠ 0 by decide,ite_false,
      Matrix.cons_val_zero,Matrix.cons_val_one] using
      exterior_eulerian_rate_real_eq (H r hr') hw s hr hyR
  let D := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],
    (gram_scaled_radius Ht hD (mem_ball_zero_iff.mp hyR).le).2⟩
  have hT := Ht.toIsMovingTube.positive.2.1
  have hM := hasDerivWithin_tubeJet_time hT hDo hyD Ht.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hEq (r : ℝ) (hr : r ∈ S) : m r = tubeJet B.T μ 0 0 1 s y r (fun _ ↦ 0) :=
    (valueTimeJet_first hT hr hDo hyD Ht.tubeSmooth.2.2 (s := s)).symm
  have hM' := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hM.congr hEq (hEq t ht))
  have hb := (modulus_time₂_bounds Ht hD he₁ s hr (mem_ball_zero_iff.mp hyR).le).1
  have hb' : |(tubeJet B.T μ 0 0 2 s y t (fun _ ↦ 0)).re| ≤ (M*l+1)*B.ε^(1/8:ℝ) := by
    refine ((Complex.abs_re_le_norm _).trans ((gram_jet_eval_le (fun _ : Fin 0 ↦ (0:ℝ²))
      (fun j ↦ Fin.elim0 j) 0 2 s y t).trans hb)).trans ?_
    have hεp : B.ε ≤ B.ε^(1/8:ℝ) := by
      nth_rw 1 [← Real.rpow_one B.ε]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    have hnon : 0 ≤ M*l := by dsimp only [M,k,l]; positivity
    change (K*(4*(P.factorial:ℝ)*Real.exp 1)+5)/‖y‖ + B.ε^(1/8:ℝ) ≤ _
    rw [div_eq_mul_inv,hRI]
    have hh := mul_le_mul_of_nonneg_right (show K*(4*(P.factorial:ℝ)*Real.exp 1)+5 ≤ M by
      unfold M; rw [hk]; linarith) (by positivity : 0 ≤ B.ε*l)
    have hh' := mul_le_mul_of_nonneg_left hεp hnon
    nlinarith only [hh,hh']
  obtain ⟨v,hv,hvB⟩ := (((hB₀.mul hτ).add (((hB₁ 0).mul (hN 0)).add ((hB₁ 1).mul (hN 1))))).rate
  refine ⟨_,(hM'.sub hv).congr hE (hE t ht),?_⟩
  have hεp : B.ε ≤ B.ε^(1/8:ℝ) := by
    nth_rw 1 [← Real.rpow_one B.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hu : 0 ≤ 4*U*G*W+4*U*A*l^2 := by dsimp only [U,G,W,M,F,k,l]; positivity
  rw [Real.norm_eq_abs, show 2*(U/B.ε)*(2*G*W*B.ε^2)+(2*(U/B.ε)*(A*l^2*B.ε^2)+2*(U/B.ε)*(A*l^2*B.ε^2)) =
    (4*U*G*W+4*U*A*l^2)*B.ε by field_simp [he.ne']; ring] at hvB
  change |(tubeJet B.T μ 0 0 2 s y t (fun _ ↦ 0)).re-v| ≤ _
  exact ((abs_sub _ _).trans (add_le_add hb' (hvB.trans (mul_le_mul_of_nonneg_left hεp hu)))).trans_eq
    (by unfold C; ring)

/-- The first material derivative of the imaginary normalized Laplacian is quadratic in `ε`. -/
theorem macroscopic_laplacian_imag_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 → ∀ s (y : ℝ²),
      ‖y‖ = B.R/2 → ∃ q, HasDerivWithinAt (fun r ↦ ((Δ (B.V · r)) (B.point r s y)/B.V (B.point r s y) r).im)
        q (Icc 0 B.T) t ∧ |q| ≤ C*B.ε^2 := by
  obtain ⟨A,hA,hAB⟩ := exterior_eulerian_log_time_macroscopic hw K P d hd
  let k := max 0 K
  let M := k*(4*(P.factorial:ℝ)*Real.exp 1)+6
  let b := w 1 / 2
  let D := 9*k/b+2*(M+5+64*k)/b^2
  let C := D+A
  have hb : 0 < b := half_pos (hw.pos one_pos)
  have hD : 0 ≤ D := by dsimp only [D,M,k]; positivity
  refine ⟨C,add_nonneg hD hA,?_⟩
  intro B μ H t ht hBd he₁ hlog hsmall hm hpow s y hy
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  obtain ⟨hr,hyR,_⟩ := macroscopic_circle_bounds Ht hd.1 hBd hy
  have hd' := hBd.trans_le hd.2
  obtain ⟨a,ha,haB⟩ := exterior_normalizedResidual_rate_le H ht hw hd' he₁ hlog hsmall hm s hr hyR
  obtain ⟨v,hv,hvB⟩ := hAB H ht hBd he₁ hm s y hy
  refine ⟨_,laplacian_log_imag_material_deriv H ht hw hd' hm s hyR hr ha hv,?_⟩
  have hA' : |a| ≤ D*B.ε^2 := by
    have h : |a| ≤ D*B.ε^8 := by simpa only [D,M,hk,b] using haB
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he₁ (by decide)) hD)
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hV : B.c*|v| ≤ A*B.ε^2 := by
    refine (mul_le_mul_of_nonneg_left hvB hc).trans ?_
    unfold FilamentData.c
    calc
      _ = (A*B.ε^2)*(B.ε^(1/8:ℝ)*|Real.log B.ε|) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hpow
  have hV' : |B.c*v| ≤ A*B.ε^2 := by rw [abs_mul,abs_of_nonneg hc]; exact hV
  exact ((abs_sub a (B.c*v)).trans (add_le_add hA' hV')).trans_eq (by unfold C; ring)

end GPFilament.LiftRate

end
