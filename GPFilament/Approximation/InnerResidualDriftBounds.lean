/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Approximation.TubeOperatorSmall
public import GPFilament.Approximation.UpdateBounds

/-! # The second-order remainder of the normal drift coefficients -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def driftRemainder (ε : ℝ) (u : Data) (y : ℝ²) (j : Fin 2) : ℂ :=
  (ε*driftReal u (ε • y) j : ℝ) + Complex.I * (ε*|Real.log ε| *driftImag u (ε • y) j : ℝ) +
    (ε*TubeOperator.curvature u j : ℝ) + Complex.I * (ε*|Real.log ε| *⟪velocity u, ![firstFrame u,secondFrame u] j⟫_ℝ : ℝ)

def driftRemainderModel (j : Fin 2) (p : Inputs) : ℂ :=
  let u := p.1
  let z := p.2.1
  let y := p.2.2.1
  let H := invMetric u z
  let r := p.2.2.2.1
  let l := p.2.2.2.2.1
  (r * (-(∑ i : Fin 2, TubeOperator.curvature u i * y i) * (factor u z)⁻¹ * TubeOperator.curvature u j -
    H * invMetricHorizontal u z * omega u * rotate y j +
    H^2 * (-omegaSlope u * rotate y j - omega u^2 * y j)) : ℝ) +
    Complex.I * (l * ((axialVelocity u z * omega u - omegaTime u) * rotate y j) : ℝ)

theorem driftRemainderModel_smooth (j : Fin 2) :
    ContDiffOn ℝ ∞ (driftRemainderModel j) modelDomain := by
  let V := modelDomain
  have hY (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.1 i) V := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (by fun_prop)
  have hJ : ContDiffOn ℝ ∞ (fun p : Inputs ↦ rotate p.2.2.1 j) V :=
    (model_rotate_smooth j).comp_contDiffOn (by fun_prop)
  have hF := model_factor_smooth.inv (fun p hp ↦ hp.2.ne')
  have hSum : ContDiffOn ℝ ∞
      (fun p : Inputs ↦ ∑ i : Fin 2, TubeOperator.curvature p.1 i * p.2.2.1 i) V := by
    simp only [Fin.sum_univ_two]
    exact ((model_curvature_smooth 0).mul (hY 0)).add ((model_curvature_smooth 1).mul (hY 1))
  have smoothInner (f g : Data → ℝ³) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiffOn ℝ ∞ (fun p : Inputs ↦ ⟪f p.1,g p.1⟫_ℝ) V :=
    ((hf.comp contDiff_fst).inner ℝ (hg.comp contDiff_fst)).contDiffOn
  have hO : ContDiffOn ℝ ∞ (fun p : Inputs ↦ omegaSlope p.1) V :=
    (smoothInner firstAccel secondFrame (by unfold firstAccel; fun_prop) (by unfold secondFrame; fun_prop)).add
      (smoothInner firstSlope secondSlope (by unfold firstSlope; fun_prop) (by unfold secondSlope; fun_prop))
  have hOt : ContDiffOn ℝ ∞ (fun p : Inputs ↦ omegaTime p.1) V :=
    smoothInner firstVelocity secondFrame (by unfold firstVelocity; fun_prop) (by unfold secondFrame; fun_prop)
  have hr : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.1) V := by fun_prop
  have hl : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.2.1) V := by fun_prop
  have h₁ := ((hSum.neg.mul hF).mul (model_curvature_smooth j)).sub
    (((model_invMetric_smooth.mul model_invMetricHorizontal_smooth).mul model_omega_smooth).mul hJ)
  have h₂ := (model_invMetric_smooth.pow 2).mul
    ((hO.neg.mul hJ).sub ((model_omega_smooth.pow 2).mul (hY j)))
  have h₃ := ((model_axialVelocity_smooth.mul model_omega_smooth).sub hOt).mul hJ
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hr.mul (h₁.add h₂))).add
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hl.mul h₃)))

theorem driftRemainderModel_homogeneous (j : Fin 2) (p : Inputs) (t : ℝ) :
    driftRemainderModel j (p.1,p.2.1,t • p.2.2.1,p.2.2.2) = t^1 • driftRemainderModel j p := by
  simp only [driftRemainderModel,rotate_smul_apply,PiLp.smul_apply,smul_eq_mul,pow_one,
    Complex.real_smul,Fin.sum_univ_two]
  push_cast
  ring

theorem driftRemainder_eq (ε G : ℝ) (u : Data) (y : ℝ²) (j : Fin 2)
    (hG : 0 < G) (ht : 0 < ‖tangent u‖) (hF : 0 < factor u (ε • y)) :
    driftRemainder ε u y j =
      (ε^2*G) • driftRemainderModel j (u,ε • y,y,G⁻¹,|Real.log ε|/G,0) := by
  let z := ε • y
  let F := factor u z
  let H := invMetric u z
  have h₁ : ‖tangent u‖*H = F⁻¹ := by
    unfold H invMetric F
    field_simp [ht.ne',hF.ne']
  have h₂ : (1 - ‖tangent u‖*H) = -ε*(∑ i : Fin 2, TubeOperator.curvature u i*y i)*F⁻¹ := by
    rw [h₁]
    have h₃ : F = 1 - ε*(∑ i : Fin 2, TubeOperator.curvature u i*y i) := by
      unfold F z factor
      simp only [Fin.sum_univ_two,PiLp.smul_apply,smul_eq_mul]
      ring
    field_simp [show F ≠ 0 from hF.ne']
    linarith
  have h₃ : driftReal u z j + TubeOperator.curvature u j =
      ε * (-(∑ i : Fin 2, TubeOperator.curvature u i*y i)*F⁻¹*TubeOperator.curvature u j -
        H*invMetricHorizontal u z*omega u*rotate y j +
        H^2*(-omegaSlope u*rotate y j - omega u^2*y j)) := by
    unfold driftReal
    change -‖tangent u‖*H*TubeOperator.curvature u j - H*invMetricHorizontal u z*omega u*rotate z j +
      H^2*(-omegaSlope u*rotate z j - omega u^2*z j) + TubeOperator.curvature u j = _
    rw [show -‖tangent u‖*H*TubeOperator.curvature u j - H*invMetricHorizontal u z*omega u*rotate z j +
      H^2*(-omegaSlope u*rotate z j - omega u^2*z j) + TubeOperator.curvature u j =
      (1-‖tangent u‖*H)*TubeOperator.curvature u j - H*invMetricHorizontal u z*omega u*rotate z j +
      H^2*(-omegaSlope u*rotate z j - omega u^2*z j) by ring,h₂]
    simp only [z,rotate_smul_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have h₄ : driftImag u z j + ⟪velocity u, ![firstFrame u,secondFrame u] j⟫_ℝ =
      ε * ((axialVelocity u z*omega u-omegaTime u)*rotate y j) := by
    unfold driftImag
    simp only [z,rotate_smul_apply]
    ring
  apply Complex.ext
  · simp only [driftRemainder,driftRemainderModel,Complex.add_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,
      Complex.real_smul]
    change ε*driftReal u z j + ε*TubeOperator.curvature u j = _
    have h := congrArg (fun t : ℝ ↦ ε*t) h₃
    rw [show ∀ x : ℝ, ε^2*G*(G⁻¹*x) = ε^2*x by intro x; field_simp]
    linear_combination h
  · simp only [driftRemainder,driftRemainderModel,Complex.add_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_add,one_mul,add_zero,
      Complex.real_smul]
    change ε*|Real.log ε| *driftImag u z j + ε*|Real.log ε| *⟪velocity u, ![firstFrame u,secondFrame u] j⟫_ℝ = _
    have h := congrArg (fun t : ℝ ↦ ε*|Real.log ε| *t) h₄
    rw [show ∀ x : ℝ, ε^2*G*(|Real.log ε|/G*x) = ε^2*|Real.log ε| *x by intro x; field_simp]
    linear_combination h

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem driftRemainder_symbol {m A : ℝ} (hm : 0 < m) (n : ℕ) (j : Fin 2) :
    ∃ B ≥ 0, ∀ {K : Set Q} {ε R G : ℝ} {u : Q → Data},
      UniqueDiffOn ℝ K → JetBound n K u A → 0 < ε → ε ≤ 1/2 → ε*R ≤ 1 →
      1 ≤ G → |Real.log ε| ≤ G →
      (∀ v ∈ K, m ≤ ‖tangent (u v)‖) →
      (∀ v ∈ K, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u v) (ε • y)) →
      IsSymbol n (B*ε^2*G) 1 K (ball 0 R) (fun v y ↦ driftRemainder ε (u v) y j) := by
  let B₀ := max 2 A
  obtain ⟨B,hB,h⟩ := modelSymbol (Q := Q) (driftRemainderModel_smooth j) n 1 hm (le_max_left 2 A)
  refine ⟨B,hB,?_⟩
  intro K ε R G u hK hu hε hε' hεR hG hLog ht hF
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hr : |G⁻¹| ≤ B₀ := by
    rw [abs_of_nonneg (inv_nonneg.mpr hG₀.le)]
    exact ((inv_le_one₀ hG₀).mpr hG).trans ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  have hl : |(|Real.log ε|)/G| ≤ B₀ := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hG₀.le)]
    exact ((div_le_one hG₀).mpr hLog).trans ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  have ha : |(0:ℝ)| ≤ B₀ := by simp [B₀]
  have H := h hK (hu.mono (le_max_right _ _)) hε hε' hεR le_rfl hr hl ha ht hF
    (driftRemainderModel_homogeneous j)
  have H' := symbol_scale hK isOpen_ball H (show 0 ≤ ε^2*G by positivity)
  have H'' : IsSymbol n (B*ε^2*G) 1 K (ball 0 R)
      (fun v y ↦ (ε^2*G) • driftRemainderModel j (u v,ε • y,y,G⁻¹,|Real.log ε|/G,0)) := by
    simpa only [Nat.cast_one,mul_comm,mul_left_comm,mul_assoc] using H'
  exact ProfileUpdate.symbol_congr H'' (fun z hz ↦ (driftRemainder_eq ε G (u z.1) z.2 j hG₀
    (hm.trans_le (ht z.1 hz.1)) ((by norm_num : (0:ℝ) < 1/2).trans_le (hF z.1 hz.1 z.2 hz.2))).symm)

end GPFilament.InnerField
