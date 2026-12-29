/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualBase
public import GPFilament.Phase.ResidualRadial
public import GPFilament.Approximation.InnerFieldMatchingTrade
public import GPFilament.Approximation.InnerFieldModulus

/-! # The real modulus change in the uncorrected residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.InnerField

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {K : Set P} {V : Set ℝ²}

theorem residual_modulus_change {𝒯 : TubeCoefficients P} (hw : IsVortexProfile w)
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {κ μ : Family P}
    (hκ : Smooth K V κ) (hμ : Smooth K V μ) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) :
    let W := vortexFamily (P := P) w
    stageResidual w 𝒯 K (κ+μ) 0 v y - stageResidual w 𝒯 K κ 0 v y =
      symGamma 𝒯 K μ W v y +
      (op 𝒯 K μ v y + symGamma 𝒯 K κ μ v y + gamma 𝒯 K μ μ v y) * W v y -
      ((Real.exp (2*(κ v y+μ v y).re) - Real.exp (2*(κ v y).re) : ℝ) : ℂ) * (‖W v y‖^2 : ℝ) * W v y := by
  dsimp only
  have hκμ : Smooth K V (κ+μ) := hκ.add hμ
  rw [residual_base hw hK hV hκμ hv hy,residual_base hw hK hV hκ hv hy, op_add hK hV hκ hμ hv hy]
  unfold symGamma
  rw [gamma_add_left hK hV hκ hμ hv hy,gamma_add_right hK hV hκ hμ hv hy,
    gamma_add_left hK hV hκ hμ hv hy,gamma_add_right hK hV hκ hμ hv hy,
    gamma_add_right hK hV hκ hμ hv hy]
  simp only [Pi.add_apply,Complex.ofReal_sub]
  ring

theorem radial_modulus_flat_phase (hw : IsVortexProfile w) {h : ℝ → ℝ} {y : ℝ²}
    (hy : y ≠ 0) (hh : DifferentiableAt ℝ h ‖y‖) (v : ℝ × P) :
    let μ : Family P := fun _ z ↦ (h ‖z‖ : ℂ)
    let W := vortexFamily (P := P) w
    (symGamma flat K μ W v y / (Complex.I * vortex w y)).re = 0 := by
  dsimp only
  let μ : Family P := fun _ z ↦ (h ‖z‖ : ℂ)
  let W := vortexFamily (P := P) w
  have hnorm := (hasFDerivAt_id y).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have hN : (fun z : ℝ² ↦ Real.sqrt (‖z‖^2)) = norm := funext (fun z ↦ Real.sqrt_sq (norm_nonneg z))
  simp only [id_eq,hN,Real.sqrt_sq (norm_nonneg y)] at hnorm
  have hD (j : Fin 2) :
      normalDeriv j μ v y = (deriv h ‖y‖ * ⟪y,EuclideanSpace.single j 1⟫_ℝ / ‖y‖ : ℝ) := by
    have H := Complex.ofRealCLM.hasFDerivAt.comp y (hh.hasDerivAt.comp_hasFDerivAt y hnorm)
    unfold normalDeriv μ
    rw [show fderiv ℝ (fun z : ℝ² ↦ (h ‖z‖ : ℂ)) y = _ from H.fderiv]
    simp [ContinuousLinearMap.comp_apply,div_eq_mul_inv]
    ring
  have hW (j : Fin 2) :
      normalDeriv j W v y =
        ((deriv w ‖y‖ * ⟪y,EuclideanSpace.single j 1⟫_ℝ / ‖y‖ : ℝ) +
          Complex.I * ((w ‖y‖ * ⟪rotPlane y,EuclideanSpace.single j 1⟫_ℝ / ‖y‖^2 : ℝ) : ℂ)) *
          residualUnit y := by
    change fderiv ℝ (vortex w) y _ = _
    rw [residual_vortex_fderiv hw hy,residualAmplitude_fderiv hw hy]
  have hYX (j : Fin 2) (z : ℝ²) : ⟪z,EuclideanSpace.single j 1⟫_ℝ = z j := by
    rw [residual_inner_plane]
    fin_cases j <;> simp [EuclideanSpace.single]
  have h0 := hw.pos (norm_pos_iff.mpr hy)
  have he := residual_unit_ne hy
  have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
  have hw₀ : (w ‖y‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hX : (rotPlane y) 0 = -y 1 := rfl
  have hY : (rotPlane y) 1 = y 0 := rfl
  have H' : (Complex.I * ((w ‖y‖:ℂ) * residualUnit y)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (mul_ne_zero hw₀ he)
  have Hval : (symGamma flat K μ W v y / (Complex.I * vortex w y)) =
      Complex.I * ((-2 * deriv h ‖y‖ * deriv w ‖y‖ / w ‖y‖ : ℝ) : ℂ) := by
    unfold symGamma gamma secondSum flat
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero,Finset.sum_const_zero,D]
    rw [residual_vortex_value w hy]
    simp only [hD,hW,hYX,Fin.sum_univ_two,residualAmplitude,hX,hY]
    push_cast
    apply (div_eq_iff H').mpr
    field_simp [hw₀,hn]
    ring_nf
    rw [Complex.I_sq]
    have hSq : (‖y‖ : ℂ)^2 = (y 0 : ℂ)^2 + (y 1 : ℂ)^2 := by exact_mod_cast residual_norm_plane y
    linear_combination -(2 * ((deriv h ‖y‖ : ℝ) : ℂ) * (‖y‖ : ℂ) * ((deriv w ‖y‖ : ℝ) : ℂ)) * hSq
  have Hz := congrArg Complex.re Hval
  simpa using Hz

theorem matching_modulus_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {R ε G : ℝ} {S : Set P}, UniqueDiffOn ℝ S →
      20 ≤ R → 0 < ε → 1 ≤ G → 1 ≤ G*ε*R →
      IsSymbol n (B*ε^2*G^2) 0 S (ball 0 R)
        (fun _ y ↦ -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)) := by
  obtain ⟨C,hC,h⟩ := modulus_envelope (Q := P) hw n
  refine ⟨16*C,by positivity,?_⟩
  intro R ε G S hS hR hε hG hAnn
  have H := (h hR hS).2 hε hAnn
  have hR₀ : 0 < R := by linarith
  have H' := matching_trade_plain isOpen_ball hε hR₀ hG hAnn
    (show 0 ≤ 4*C*ε*G by positivity)
    (show IsSymbol n (4*C*ε*G) ((0:ℝ)-1) S (ball 0 R) _ from by simpa only [zero_sub] using H)
    (by intro v hv y hy hyr
        rw [Matching.cutoff_one (show 0 < R/2 by positivity)
          (show ‖y‖ ≤ 7/8*(R/2) by linarith),sub_self,neg_zero,zero_mul])
  exact H'.mono le_rfl (by ring_nf; rfl)

end GPFilament.InnerField
