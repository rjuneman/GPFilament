/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterialHessian
public import GPFilament.Linear.LiftBackgroundMaterialRate
public import GPFilament.Linear.LiftBackgroundDivergenceTime
public import GPFilament.Linear.LiftBackgroundLogModulus
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Phase and density bounds up to the edge of the material chart -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem material_coefficients {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (P : ℕ) :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      IsVortexProfile w → B.d = d → B.ε ≤ 1 → 0 < B.T →
      (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧ IsGaugeBackground K B t) →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T → ∀ {x : ℝ³}, B.r₁ ≤ B.dist t x → B.dist t x < 5*d/B.ε →
        let q := phaseMotion B.T B.V B.Y B.θ
        let k := densityMotion B.T B.V B.Y B.θ
        |q x t| ≤ C * B.ε ∧
        ‖fderiv ℝ (q · t) x‖ ≤ C * B.ε ∧
        ‖fderiv ℝ (q · t) x‖ ≤ C * phaseRateWeight B.ε (B.dist t x) ∧
        |(Δ (q · t)) x| ≤ C * B.ε ∧
        |scalarMotion B.T B.Y q x t| ≤ C*B.ε^(1/8 : ℝ) ∧
        |scalarMotion B.T B.Y (logModulus B) x t| ≤ C ∧
        ‖fderiv ℝ (k · t) x‖ ≤ C*B.ε ∧
        |scalarMotion B.T B.Y k x t| ≤ C := by
  obtain ⟨J,hJ,hHess⟩ := materialLog_hessian hK hd P
  let M := modulusConstant K P d
  let A := (2*K+2+2*K^3)*M
  let G := (2*K+2+2*K^3)*((K*radialLogConstant P+3)*(1+8*d))
  let C := (M+1)+A+G+3*J+(2*A+3*K)+(2*M+3*K+3*K^2)
  have hKn := zero_le_one.trans hK
  have hM : 0 ≤ M := (modulus_constant_pos hKn hd P).le
  have hA : 0 ≤ A := by unfold A; positivity
  have hG : 0 ≤ G := by unfold G radialLogConstant; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro w B μ hw hBd he₁ hT h t ht x hr hx q k
  obtain ⟨hb,hg⟩ := h t ht
  have he := hb.positive.2.2.1
  have hx' : B.dist t x < 8*B.d/B.ε := by
    rw [hBd]
    exact hx.trans (div_lt_div_of_pos_right (by linarith) he)
  obtain ⟨s,y,rfl,hr'⟩ := point_of_distance hb.toIsMovingTube ht hx'
  have hy : ‖y‖ < 5*B.d/B.ε := by rw [hBd]; exact hr'.trans_lt hx
  have hyr : B.r₁ ≤ ‖y‖ := hr.trans_eq hr'.symm
  have hR : B.r₁/2 < ‖y‖ := by linarith only [hb.scales.2.1,hyr]
  let x := B.point t s y
  let m := derivWithin (μ s y) (Icc 0 B.T) t
  let m₂ := iteratedDerivWithin 2 (μ s y) (Icc 0 B.T) t
  have h₈ : ‖y‖ < 8*B.d/B.ε := hr'.trans_lt hx'
  have hV := nonzero_at_point hw hb s hR h₈
  have hm : ‖m‖ ≤ M*B.ε := by
    simpa only [norm_jet_zero hT ht,iteratedDerivWithin_one,iteratedDeriv_zero,Nat.le_refl,ite_true,
      pow_zero,div_one,hBd,M,m] using
      modulus_simple hb he₁ (i := 0) (k := 0) (q := 1) (by decide) (by decide) s y hyr h₈
  have hm₂ : ‖m₂‖ ≤ M*B.ε^(1/8:ℝ) := by
    simpa only [norm_jet_zero hT ht,iteratedDeriv_zero,show ¬(2:ℕ) ≤ 1 by decide,ite_false,pow_zero,
      div_one,hBd,M,m₂] using
      modulus_simple hb he₁ (i := 0) (k := 0) (q := 2) (by decide) (by decide) s y hyr h₈
  have hm₂' := hm₂.trans (mul_le_of_le_one_right hM (Real.rpow_le_one he.le he₁ (by norm_num)))
  obtain ⟨hQ,hK₀⟩ := material_scalar hw hb hg s hR hy
  obtain ⟨hQₜ,hKₜ⟩ := material_scalar_rate hw h ht (s := s) hR hy
  have ⟨hG₁,hG₂⟩ := materialLog_grad (s := s) hw hb hg he₁ hyr hy
  have hG₁ : ‖fderiv ℝ (materialLog B · t) x‖ ≤ A*B.ε := by
    simpa only [hBd,A,M] using hG₁
  have hG₂ : ‖fderiv ℝ (materialLog B · t) x‖ ≤ G*phaseRateWeight B.ε (B.dist t x) := by
    simpa only [hBd,G,hr'] using hG₂
  have hJ' := hHess hw hBd he₁ hT (fun τ hτ ↦ (h τ hτ).1) ht hg s y hyr hy
  have hSmooth : ContDiffAt ℝ ∞ (materialLog B · t) x :=
    spatial_slice_at ht (materialLog_smooth_at hg hT hb.fieldSmooth ht hV)
  have hD₁ : fderiv ℝ (q · t) x = Complex.imCLM.comp (fderiv ℝ (materialLog B · t) x) := by
    have H := Complex.imCLM.hasFDerivAt.comp x (hSmooth.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (fun x ↦ (materialLog B x t).im) _ x at H
    rw [show (fun x ↦ (materialLog B x t).im) = (q · t) from funext (fun _ ↦ PhaseForm.imag_div _ _)] at H
    exact H.fderiv
  have hD₂ : ‖iteratedFDeriv ℝ 2 (q · t) x‖ ≤ J*B.ε := by
    rw [show (q · t) = Complex.imCLM ∘ (materialLog B · t) from funext (fun _ ↦ (PhaseForm.imag_div _ _).symm)]
    refine (Complex.imCLM.norm_iteratedFDeriv_comp_left hSmooth (by simp)).trans ?_
    exact ((mul_le_mul_of_nonneg_right Complex.imCLM_norm.le (norm_nonneg _)).trans_eq
      (one_mul _)).trans hJ'
  have hLap : |(Δ (q · t)) x| ≤ 3*J*B.ε := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    change |∑ i, iteratedFDeriv ℝ 2 (q · t) x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i,EuclideanSpace.basisFun (Fin 3) ℝ i]| ≤ _
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    have H (i : Fin 3) :
        ‖iteratedFDeriv ℝ 2 (q · t) x
          ![EuclideanSpace.basisFun (Fin 3) ℝ i,EuclideanSpace.basisFun (Fin 3) ℝ i]‖ ≤ J*B.ε := by
      simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one,one_mul,mul_one]
        using ContinuousMultilinearMap.le_of_opNorm_le hD₂
          ![EuclideanSpace.basisFun (Fin 3) ℝ i,EuclideanSpace.basisFun (Fin 3) ℝ i]
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ H i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring)
  have hDk : ‖fderiv ℝ (k · t) x‖ ≤ (2*A+3*K)*B.ε := by
    let divY := fieldDivergence (B.Y · t)
    have hEq : (k · t) = fun z ↦ 2*(materialLog B z t).re+divY z := by
      funext z
      unfold k densityMotion materialLog divY
      rw [mul_div_assoc, ← PhaseForm.real_div]
    have hLog := Complex.reCLM.hasFDerivAt.comp x (hSmooth.differentiableAt (by simp)).hasFDerivAt
    have hDiv := ((spatial_slice_at (g := fun z τ ↦ fieldDivergence (B.Y · τ) z) ht
      (divergence_smooth hg hT (x,t) ⟨mem_univ _,ht⟩)).differentiableAt
      (by simp)).hasFDerivAt
    have H := ((hLog.const_smul (2:ℝ)).add hDiv).fderiv
    rw [hEq]
    change fderiv ℝ (fun z ↦ 2*(materialLog B z t).re+divY z) x = _ at H
    rw [H]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_ofNat]
    have hN := Complex.reCLM.opNorm_comp_le (fderiv ℝ (materialLog B · t) x)
    have hN' : ‖Complex.reCLM.comp (fderiv ℝ (materialLog B · t) x)‖ ≤ A*B.ε :=
      (hN.trans (by rw [Complex.reCLM_norm,one_mul])).trans hG₁
    exact (add_le_add (mul_le_mul_of_nonneg_left hN' (by norm_num))
      (divergence_spatial hg ht he x).2).trans_eq (by ring)
  have hMat : scalarMotion B.T B.Y (logModulus B) x t = m.re := by
    have H := scalar_density_identity hT ht hb.fieldSmooth hV
    change densityMotion B.T B.V B.Y B.θ (B.point t s y) t = 2 * scalarMotion B.T B.Y (logModulus B) x t + _ at H
    rw [hK₀] at H
    linarith
  have hMat' : |scalarMotion B.T B.Y (logModulus B) x t| ≤ M := by
    rw [hMat]
    exact ((Complex.abs_re_le_norm _).trans hm).trans (mul_le_of_le_one_right hM he₁)
  have hDkₜ : |scalarMotion B.T B.Y k x t| ≤ 2*M+3*K+3*K^2 := by
    change |scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) (B.point t s y) t| ≤ _
    rw [hKₜ]
    have H : |2*m₂.re| ≤ 2*M := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hm₂') (by norm_num)
    exact ((abs_add_le ..).trans (add_le_add H (divergence_material_bound hg hT ht he x))).trans_eq (by ring)
  have hDc : ‖fderiv ℝ (q · t) x‖ ≤ ‖fderiv ℝ (materialLog B · t) x‖ := by
    rw [hD₁]
    exact (Complex.imCLM.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_right Complex.imCLM_norm.le (norm_nonneg _)).trans_eq (one_mul _))
  have hCM : M ≤ C := by unfold C; nlinarith only [hA,hG,hJ,hM,hKn,sq_nonneg K]
  refine ⟨?_,?_,?_,?_,?_,hMat'.trans hCM,?_,?_⟩
  · change |phaseMotion B.T B.V B.Y B.θ (B.point t s y) t| ≤ _
    rw [hQ]
    exact ((Complex.abs_im_le_norm _).trans hm).trans (mul_le_mul_of_nonneg_right hCM he.le)
  · exact (hDc.trans hG₁).trans (mul_le_mul_of_nonneg_right
      (by unfold C; nlinarith only [hG,hJ,hM,hKn,hA,sq_nonneg K]) he.le)
  · exact (hDc.trans hG₂).trans (mul_le_mul_of_nonneg_right
      (by unfold C; nlinarith only [hJ,hM,hKn,hA,sq_nonneg K]) (by rw [← hr']; unfold phaseRateWeight; positivity))
  · exact hLap.trans (mul_le_mul_of_nonneg_right (by unfold C; nlinarith only [hG,hM,hKn,hA,sq_nonneg K]) he.le)
  · change |scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) (B.point t s y) t| ≤ _
    rw [hQₜ]
    exact ((Complex.abs_im_le_norm _).trans hm₂).trans
      (mul_le_mul_of_nonneg_right hCM (by positivity))
  · exact hDk.trans (mul_le_mul_of_nonneg_right (by unfold C; nlinarith only [hG,hJ,hM,hKn,hA,sq_nonneg K]) he.le)
  · exact hDkₜ.trans (by unfold C; nlinarith only [hG,hJ,hM,hKn,hA,sq_nonneg K])

end GPFilament.LiftBackground
