/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateFrameComm
public import GPFilament.Linear.LiftRateTimeBound
import GPFilament.Linear.LiftRateMetricJets
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftEnergyCutoff
import GPFilament.Linear.LiftTube

/-! # Material bounds for the Eulerian motion of the lift direction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem velocity_frame_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let M := (1+K^2+K^4)*(9*K/B.ε)
    let V (r : ℝ) := B.Y (B.point r s y) r
    TimeBound (Icc 0 B.T) t (fun r ↦ ⟪V r,B.tangent r s⟫_ℝ) M ∧
      ∀ i : Fin 2, TimeBound (Icc 0 B.T) t (fun r ↦ ⟪V r,StaticLift.liftFrame B i s r⟫_ℝ) M := by
  intro M V
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have h := material_velocity_bound Ht hd s hy
  obtain ⟨z,hz,hb⟩ := materialVelocity_time_le H ht hd s hy
  have hV := moving_vector_frame_components H ht hz h hb s
  have hBM : 9*K/B.ε ≤ M := by
    have hε := Ht.scales.2.2.2.1
    unfold M
    exact le_mul_of_one_le_left (by positivity) (by nlinarith only [sq_nonneg K,pow_nonneg hK 4])
  constructor
  · refine ⟨?_,?_⟩
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm ..).trans (by
        rw [show ‖B.tangent t s‖ = 1 from Ht.tube.framed.norm_tangent s,mul_one]
        exact h.trans hBM)
    · exact hV.1.imp fun z hz ↦ ⟨hz.1,by simpa only [Real.norm_eq_abs] using hz.2⟩
  · intro i
    refine ⟨?_,?_⟩
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm ..).trans (by rw [StaticLift.frame_norm Ht i s,mul_one]; exact h.trans hBM)
    · exact (hV.2 i).imp fun z hz ↦ ⟨hz.1,by simpa only [Real.norm_eq_abs] using hz.2⟩

theorem inverseMetric_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    TimeBound (Icc 0 B.T) t (fun r ↦ inverseMetric B r (s,y))
      ((2*K+4*K^2*(K+8*K^5+16*K^3))*B.ε) := by
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hv := inverseMetric_bound Ht (p := (s,y)) ((mem_ball_zero_iff.mp hy).le.trans hR.le)
  have hy' := (mem_ball_zero_iff.mp hy).le
  refine ⟨?_,?_⟩
  · rw [Real.norm_eq_abs,abs_of_pos hv.1]
    exact hv.2.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le)
  · exact (inverseMetric_time_le H ht hd s hy').imp fun z hz ↦ ⟨hz.1,by
      rw [Real.norm_eq_abs]
      exact hz.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le)⟩

private theorem matchingCutoff_angular_zero (R : ℝ) (y : ℝ²) :
    fderiv ℝ (matchingCutoff R) y (normalRotation y) = 0 := by
  let f (z : ℝ) := Real.smoothTransition ((225-256*(z/R^2))/29)
  have hχ : matchingCutoff R = fun p ↦ f (‖p‖^2) := by
    funext p
    unfold matchingCutoff f
    rw [div_pow]
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _))).div_const _)
  have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
  change fderiv ℝ (fun p ↦ f (‖p‖^2)) y = _ at hd
  rw [hχ,hd]
  have horth : ⟪y,normalRotation y⟫_ℝ = 0 := by
    rw [normalRotation_eq,Exterior.quarterTurn]
    simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  change (fderiv ℝ f (‖y‖^2)) ((2 • innerSL ℝ y) (normalRotation y)) = 0
  rw [two_nsmul]
  change (fderiv ℝ f (‖y‖^2)) (⟪y,normalRotation y⟫_ℝ+⟪y,normalRotation y⟫_ℝ) = 0
  rw [horth,add_zero,map_zero]

theorem cutoff_pullback_time_bound (K d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {w P B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
      {t : ℝ}, t ∈ Icc 0 B.T → B.d = d → ∀ s (y : ℝ²), y ∈ ball 0 B.R →
      let u (r : ℝ) := pullbackDirection B r (s,y) (B.Y (B.point r s y) r)
      TimeBound (Icc 0 B.T) t (fun r ↦ (u r).1) C ∧
        TimeBound (Icc 0 B.T) t (fun r ↦ fderiv ℝ (matchingCutoff (B.R/4)) y (u r).2) C := by
  obtain ⟨A,hA,hAB⟩ := lift_matching_cutoff_jet
  let k := max 0 K
  let L := (1+k^2+k^4)*(9*k)
  let G := 2*k+4*k^2*(k+8*k^5+16*k^3)
  let C := 2*L*G+2*A*L/d
  refine ⟨C,by dsimp only [C,G,L,k]; positivity,?_⟩
  intro w P B μ H t ht hBd s y hy u
  let S := Icc 0 B.T
  let χ := matchingCutoff (B.R/4)
  let V (r : ℝ) := B.Y (B.point r s y) r
  let N (i : Fin 2) (r : ℝ) := ⟪V r,StaticLift.liftFrame B i s r⟫_ℝ
  let D (r : ℝ) := ⟪V r,B.tangent r s⟫_ℝ
  let g (r : ℝ) := inverseMetric B r (s,y)
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hDh : TimeBound S t D (L/B.ε) := by
    convert (velocity_frame_time_bound H ht (hBd.trans_le hd₁) s hy).1 using 1
    unfold L; rw [hk,mul_div_assoc]
  have hNh (i : Fin 2) : TimeBound S t (N i) (L/B.ε) := by
    convert (velocity_frame_time_bound H ht (hBd.trans_le hd₁) s hy).2 i using 1
    unfold L; rw [hk,mul_div_assoc]
  have hg : TimeBound S t g (G*B.ε) := by
    unfold G; rw [hk]
    exact inverseMetric_time_bound H ht (hBd.trans_le hd₁) s hy
  have hL : 0 ≤ L := by unfold L k; positivity
  constructor
  · refine ((hDh.mul hg).congr ht (fun r _ ↦ ?_)).mono ?_
    · change D r*(g r*1)+0 = D r*g r
      ring
    · have h : 0 ≤ 2*A*L/d := by positivity
      unfold C
      calc
        _ = 2*L*G := by field_simp [he.ne']
        _ ≤ _ := le_add_of_nonneg_right h
  · let f := fderiv ℝ χ y
    have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
    have hχg : ‖f‖ ≤ A*B.ε/d := by
      have hχR : B.R/4 = d/B.ε := by rw [FilamentData.R,hBd]; ring
      calc
        _ ≤ A/(B.R/4) := (hAB hR y).gradient.trans (div_le_div_of_nonneg_left hA (by positivity) (by linarith))
        _ = _ := by rw [hχR,div_div_eq_mul_div]
    have heq (r : ℝ) (_hr : r ∈ S) : f (u r).2 = f (e 0)*N 0 r+f (e 1)*N 1 r := by
      let n : ℝ² := !₂[N 0 r,N 1 r]
      let α := frameConnection (B.e₁ · r) (B.e₂ · r) s
      have hs : n = N 0 r • e 0+N 1 r • e 1 := by
        ext i
        fin_cases i <;> simp [n,EuclideanSpace.single]
      have hEq : (u r).2 = D r • (g r • (-α • Exterior.quarterTurn y))+n := rfl
      have hAng : f (normalRotation y) = 0 := matchingCutoff_angular_zero _ _
      rw [hEq,map_add,map_smul,map_smul,map_smul,← normalRotation_eq,hAng,smul_zero,smul_zero,smul_zero,
        zero_add,hs,map_add,map_smul,map_smul]
      simp only [smul_eq_mul,mul_comm]
    have hPart (i : Fin 2) : TimeBound S t (fun r ↦ f (e i)*N i r) (A*L/d) := by
      refine ((hNh i).const_smul (f (e i))).mono ?_
      have hf : |f (e i)| ≤ A*B.ε/d := by
        simpa only [Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one] using ((f.le_opNorm (e i)).trans
          (mul_le_mul_of_nonneg_right hχg (norm_nonneg _)))
      calc
        _ ≤ (A*B.ε/d)*(L/B.ε) := mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := by field_simp [he.ne']
    refine (((hPart 0).add (hPart 1)).congr ht heq).mono ?_
    unfold C
    have hG : 0 ≤ G := by unfold G k; positivity
    calc
      _ = 2*A*L/d := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The Eulerian variation of the lift direction and its material derivative. -/
theorem normalField_eulerian_time_bound (K d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {w P B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
      {t : ℝ}, t ∈ Icc 0 B.T → B.d = d → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R →
        TimeBound (Icc 0 B.T) t (fun r ↦ derivWithin (fun u ↦ B.normalField u a (B.point r s y)) (Icc 0 B.T) r)
          (C*(‖a s‖+‖deriv a s‖)) := by
  obtain ⟨A,hA,hAB⟩ := cutoff_pullback_time_bound K d hd hd₁
  let k := max 0 K
  let C := 2*k+4*A*k+4*A*k
  refine ⟨C,by dsimp only [C,k]; positivity,?_⟩
  intro w P B μ H t ht hBd a ha hp s y hy
  let S := Icc 0 B.T
  let χ := matchingCutoff (B.R/4)
  let u (r : ℝ) := pullbackDirection B r (s,y) (B.Y (B.point r s y) r)
  let f := movingNormal B a s
  let p (r : ℝ) := deriv (movingNormal B a · r) s
  let M := ‖a s‖+‖deriv a s‖
  have Ht := H t ht
  have hK := gram_background_K Ht
  have hk : k = K := max_eq_right (zero_le_one.trans hK)
  have hk₀ := le_max_left 0 K
  have hf := movingNormal_time_jets Ht a s
  have hfM : ‖a s‖ ≤ 2*k*M := by
    have hK' : 1 ≤ 2*k := hK.trans ((le_max_right _ _).trans (by linarith))
    exact (le_mul_of_one_le_left (norm_nonneg _) hK').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  have hRateM : 2*K*‖a s‖ ≤ 2*k*M := by
    rw [hk]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have hf₀ : TimeBound S t f (2*k*M) :=
    ⟨(by unfold f movingNormal FilamentData.normalVector; rw [Ht.tube.framed.normal_norm]; exact hfM),_,
      hf.1,hf.2.2.1.trans hRateM⟩
  have hf₁ : TimeBound S t (derivWithin f S) (2*k*M) :=
    ⟨hf.2.2.1.trans hRateM,_,hf.2.1,hf.2.2.2.trans hRateM⟩
  have hP : TimeBound S t p (2*k*M) := by
    obtain ⟨z,hz,h₀,h₁⟩ := movingNormal_axial_time H ht ha s
    simpa only [hk] using (show TimeBound S t p (2*K*M) from ⟨h₀,z,hz,h₁⟩)
  have hχ : |χ y| ≤ 1 := gram_cutoff_abs_le B y
  have hu := hAB H ht hBd s y hy
  have hU₀ := (hu.1.const_smul (χ y)).mono (mul_le_of_le_one_left hA hχ)
  have hU : TimeBound S t (fun r ↦ (u r).1*χ y) A := by simpa [smul_eq_mul,mul_comm] using hU₀
  have hF := (hf₁.const_smul (χ y)).mono (mul_le_of_le_one_left (by positivity : 0 ≤ 2*k*M) hχ)
  refine ((hF.sub ((hU.smul hP).add (hu.2.smul hf₀))).congr ht (fun r hr ↦ ?_)).mono ?_
  · exact normalField_eulerian_rate_eq (H r hr) ha hp s hy
  · unfold C
    exact le_of_eq (by ring)

theorem movingFrame_components_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) {v : ℝ → ℝ³} {A : ℝ} (hv : TimeBound (Icc 0 B.T) t v A) :
    let M := (1+K^2+K^4)*A
    TimeBound (Icc 0 B.T) t (fun r ↦ ⟪v r,B.tangent r s⟫_ℝ) M ∧
      ∀ i : Fin 2, TimeBound (Icc 0 B.T) t (fun r ↦ ⟪v r,StaticLift.liftFrame B i s r⟫_ℝ) M := by
  intro M
  obtain ⟨z,hz,hzB⟩ := hv.rate
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hA := (norm_nonneg _).trans hv.value
  have hM : A ≤ M := by
    unfold M
    exact le_mul_of_one_le_left hA (by nlinarith only [sq_nonneg K,pow_nonneg hK 4])
  have h := moving_vector_frame_components H ht hz hv.value hzB s
  constructor
  · refine ⟨?_,?_⟩
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm ..).trans (by
        rw [show ‖B.tangent t s‖ = 1 from Ht.tube.framed.norm_tangent s,mul_one]
        exact hv.value.trans hM)
    · exact h.1.imp fun z hz ↦ ⟨hz.1,by simpa only [Real.norm_eq_abs] using hz.2⟩
  · intro i
    refine ⟨?_,?_⟩
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm ..).trans (by rw [StaticLift.frame_norm Ht i s,mul_one]; exact hv.value.trans hM)
    · exact (h.2 i).imp fun z hz ↦ ⟨hz.1,by simpa only [Real.norm_eq_abs] using hz.2⟩

end GPFilament.LiftRate

end
