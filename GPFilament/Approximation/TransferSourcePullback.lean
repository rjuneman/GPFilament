/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSourceSymbols

/-! # Identification of the symbol with the Cartesian phase-gradient product -/

@[expose] public noncomputable section

open Set Function Metric Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff InnerProductSpace Gradient Matrix Topology

namespace GPFilament.TransferSource

open ProfileUpdate TubeOperator SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ}

abbrev normalJet (f : ℝ → ℝ² → ℂ) (s : ℝ) (y : ℝ²) (j : Fin 2) : ℂ :=
  fderiv ℝ (f s) y (EuclideanSpace.single j 1)
abbrev alongJet (f : ℝ → ℝ² → ℂ) (s : ℝ) (y : ℝ²) : ℂ := deriv (fun s ↦ f s y) s

def asComplex (f : ℝ³ → ℝ) : ℝ³ → ℂ := fun x ↦ f x

theorem ofReal_fderiv (g : ℝ³ → ℝ) (x v : ℝ³) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (asComplex g) x v = (fderiv ℝ g x v : ℂ) := by
  have H := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L v) H

set_option maxHeartbeats 1000000 in
theorem first_pair {lam ε : ℝ} {γ e₁ e₂ : ℝ → ℝ³}
    (hFr : IsFramedCurve lam γ e₁ e₂) (s : ℝ) (y : ℝ²)
    {f : ℝ³ → ℂ} {g : ℝ³ → ℝ} {p q : ℝ → ℝ² → ℂ}
    (hf : DifferentiableAt ℝ f (tubePoint γ e₁ e₂ s (ε • y)))
    (hg : DifferentiableAt ℝ g (tubePoint γ e₁ e₂ s (ε • y)))
    (hp : (fun a : ℝ × ℝ² ↦ f (tubePoint γ e₁ e₂ a.1 (ε • a.2))) =ᶠ[𝓝 (s,y)] uncurry p)
    (hq : (fun a : ℝ × ℝ² ↦ asComplex g (tubePoint γ e₁ e₂ a.1 (ε • a.2))) =ᶠ[𝓝 (s,y)] uncurry q)
    (hf₀ : f (tubePoint γ e₁ e₂ s (ε • y)) ≠ 0)
    (hH : lam*tubeFactor lam γ e₁ e₂ s (ε • y) ≠ 0) :
    let x := tubePoint γ e₁ e₂ s (ε • y)
    let H := lam*tubeFactor lam γ e₁ e₂ s (ε • y)
    let twist := frameConnection e₁ e₂ s
    ε^2 * ⟪phaseGradient f x,gradient g x⟫_ℝ =
      ((∑ j, (normalJet p s y j/f x)*normalJet q s y j) +
        (ε^2*(H⁻¹)^2 : ℝ)*
          ((alongJet p s y/f x)-twist*(∑ j, (rotate y j : ℂ)*(normalJet p s y j/f x)))*
          (alongJet q s y-twist*(∑ j, (rotate y j : ℂ)*normalJet q s y j))).im := by
  intro x H twist
  let A := fderiv ℝ f x
  let B := fderiv ℝ g x
  let τ := framedTangent lam γ s
  let u (j : Fin 2) := (![e₁ s,e₂ s] : Fin 2 → ℝ³) j
  have hg' : DifferentiableAt ℝ (asComplex g) x := Complex.ofRealCLM.differentiableAt.comp x hg
  obtain ⟨hpN,hpS⟩ := pullback_first hFr s y hf hp
  obtain ⟨hqN,hqS⟩ := pullback_first hFr s y hg' hq
  have hpN' (j : Fin 2) : normalJet p s y j / f x = ε • (A (u j)/f x) := by
    have h := hpN j
    change normalJet p s y j = ε • A (u j) at h
    rw [h,Complex.real_smul,mul_div_assoc,Complex.real_smul]
  have hqN' (j : Fin 2) : normalJet q s y j = (ε*B (u j):ℝ) := by
    have h := hqN j
    change normalJet q s y j = ε • fderiv ℝ (asComplex g) x (u j) at h
    rw [h,ofReal_fderiv g x _ hg,Complex.real_smul,Complex.ofReal_mul]
  have hpH : alongJet p s y/f x-twist*(∑ j, (rotate y j : ℂ)*(normalJet p s y j/f x)) =
      H • (A τ/f x) := by
    have H₀ := congrArg (· / f x) hpS
    change (alongJet p s y-twist • (∑ j : Fin 2, rotate y j • normalJet p s y j))/f x = (H • A τ)/f x at H₀
    simpa only [Complex.real_smul,sub_div,mul_div_assoc,Finset.sum_div] using H₀
  have hqH : alongJet q s y-twist*(∑ j, (rotate y j : ℂ)*normalJet q s y j) = (H*B τ:ℝ) := by
    change alongJet q s y-twist • (∑ j : Fin 2, rotate y j • normalJet q s y j) =
      H • fderiv ℝ (asComplex g) x τ at hqS
    simpa only [Complex.real_smul,ofReal_fderiv g x τ hg,Complex.ofReal_mul] using hqS
  rw [phase_pair_coordinates f g x (hFr.basis s),hpH,hqH]
  simp_rw [hpN',hqN']
  have hH' : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  have hM : ((ε^2*(H⁻¹)^2 : ℝ) : ℂ)*(H • (A τ/f x))*(H*B τ:ℝ) =
      ((ε^2 : ℝ) : ℂ)*(A τ/f x)*(B τ : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    field_simp [hH',show f x ≠ 0 from hf₀]
  rw [hM]
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,hFr.basis_coe,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Complex.real_smul,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add,imagLog_apply,A,B,τ,u]
  ring

def backgroundField (w : ℝ → ℝ) (d : Input) : Family d.P :=
  vortexFamily w * (fun v y ↦ Complex.exp (exponent w d v y))

theorem background_eq (w : ℝ → ℝ) (d : Input) {v : ℝ × d.P} {y : ℝ²} (hy : y ∈ shell d) :
    Complex.exp (d.κ v y)*innerFactor w (d.Ξ v) y = backgroundField w d v y := by
  have h₂ : 2 ≤ ‖y‖ := (by norm_num : (2:ℝ) ≤ 5).trans hy.1.le
  simp only [innerFactor,coreCut_zero h₂,Complex.ofReal_zero,zero_mul,add_zero,backgroundField,
    exponent,logBackground,logFamily,vortexFamily,Pi.mul_apply,Pi.add_apply,Complex.exp_add]
  ring

theorem background_ne (hw : IsVortexProfile w) (d : Input) {v : ℝ × d.P} {y : ℝ²}
    (hy : y ∈ shell d) : backgroundField w d v y ≠ 0 :=
  mul_ne_zero (hw.toGL.vortex_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 5).trans hy.1))) (Complex.exp_ne_zero _)

set_option maxHeartbeats 800000 in
theorem background_jet (hw : IsVortexProfile w) {N : ℕ} {C b : ℝ} (d : Input)
    (hd : SourceData w N C b d) {v : ℝ × d.P} (hv : v ∈ uSet d.K) {y : ℝ²} (hy : y ∈ shell d)
    (j : Direction) : D d.K d.T.τ j (backgroundField w d) v y / backgroundField w d v y =
      J j (exponent w) d v y + D d.K d.T.τ j (vortexFamily w) v y / vortexFamily w v y := by
    have hW : Smooth d.K (shell d) (vortexFamily w) := hw.toGL.contDiff_vortex.contDiffOn.comp
      contDiff_snd.contDiffOn (fun _ _ ↦ mem_univ _)
    have hE := source_exponent_smooth d hd
    have hExp : Smooth d.K (shell d) (fun v y ↦ Complex.exp (exponent w d v y)) :=
      Complex.contDiff_exp.comp_contDiffOn hE
    change D d.K d.T.τ j (vortexFamily w * fun v y ↦ Complex.exp (exponent w d v y)) v y /
      backgroundField w d v y = _
    rw [D_mul d.scale.unique (shell_open d) hW hExp hv hy,
      D_exp d.scale.unique (shell_open d) hE hv hy]
    change (vortexFamily w v y*(Complex.exp (exponent w d v y)*J j (exponent w) d v y)+
      Complex.exp (exponent w d v y)*D d.K d.T.τ j (vortexFamily w) v y) /
      (vortexFamily w v y*Complex.exp (exponent w d v y)) = _
    have hn : vortexFamily w v y ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 5).trans hy.1))
    field_simp [hn,Complex.exp_ne_zero]

theorem background_smooth (hw : IsVortexProfile w) {N : ℕ} {C b : ℝ} (d : Input)
    (hd : SourceData w N C b d) : Smooth d.K (shell d) (backgroundField w d) := by
  have hW : Smooth d.K (shell d) (vortexFamily w) := hw.toGL.contDiff_vortex.contDiffOn.comp
    contDiff_snd.contDiffOn (fun _ _ ↦ mem_univ _)
  exact hW.mul (Complex.contDiff_exp.comp_contDiffOn (source_exponent_smooth d hd))

theorem background_value_bound (hw : IsVortexProfile w) {N : ℕ} {C b : ℝ} (d : Input)
    (hd : SourceData w N C b d) : IsSymbol 0 (Real.exp 2) 0 (uSet d.K) (shell d) (backgroundField w d) := by
  refine ⟨background_smooth hw d hd,fun v hv y hy n hn ↦ ?_⟩
  have hn₀ : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  have hk := symbol_bound hd.bg.modulus hv ((shell_full d) hy) (Nat.zero_le N)
  have hΨ := symbol_bound hd.bg.correction.amplitude hv
    (show y ∈ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < d.R} from ⟨(by norm_num : (1:ℝ) < 5).trans hy.1,hy.2⟩)
    (Nat.zero_le N)
  have hk' : |(d.κ v y).re| ≤ 1 := by
    have H : |(d.κ v y).re| ≤ d.ε*d.G*scale y^(-1:ℝ) := by
      simpa only [norm_iteratedFDerivWithin_zero,Function.comp_apply,rescale_zero,uncurry,Real.norm_eq_abs] using hk
    exact H.trans ((mul_le_mul d.scale.scales.2.2.1
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_scale y) (by norm_num))
      (Real.rpow_nonneg (scale_pos y).le _) zero_le_one).trans_eq (one_mul _))
  have hΨ' : |(psiFamily w d.Ξ v y).im| ≤ 1 := by
    have H : |(psiFamily w d.Ξ v y).im| ≤ d.ε*d.G*scale y^(-1:ℝ) := by
      simpa only [norm_iteratedFDerivWithin_zero,Function.comp_apply,rescale_zero,uncurry,Real.norm_eq_abs,psiFamily] using hΨ
    exact H.trans ((mul_le_mul d.scale.scales.2.2.1
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_scale y) (by norm_num))
      (Real.rpow_nonneg (scale_pos y).le _) zero_le_one).trans_eq (one_mul _))
  have hμ : (exponent w d v y).re ≤ 2 := by
    have he := logFamily_outer (V := shell d) (fun _ hz ↦ (by norm_num : (2:ℝ) ≤ 5).trans hz.1.le) d.K w d.Ξ
      (show (v,y) ∈ uSet d.K ×ˢ shell d from ⟨hv,hy⟩)
    change logBackground w d v y = Complex.I*psiFamily w d.Ξ v y at he
    simp only [exponent,Pi.add_apply,he,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_sub]
    linarith only [(le_abs_self _).trans hk',(neg_le_abs _).trans hΨ']
  rw [norm_iteratedFDerivWithin_zero]
  change ‖backgroundField w d v (y+(1+‖y‖) • (0:ℝ²))‖ ≤ _
  simp only [smul_zero,add_zero,Real.rpow_zero,mul_one,backgroundField,Pi.mul_apply,norm_mul,Complex.norm_exp]
  exact (mul_le_mul (vortex_norm_le_one hw y) (Real.exp_le_exp.mpr hμ) (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)

set_option maxHeartbeats 1500000 in
theorem pairing_chart (hw : IsVortexProfile w) {N : ℕ} {C b : ℝ} (d : Input)
    (hd : SourceData w N C b d) {v : ℝ × d.P} (hv : v ∈ uSet d.K) {y : ℝ²} (hy : y ∈ shell d)
    {lam : ℝ} {γ e₁ e₂ : ℝ → ℝ³} (hFr : IsFramedCurve lam γ e₁ e₂)
    {f : ℝ³ → ℂ} {g : ℝ³ → ℝ}
    (hf : DifferentiableAt ℝ f (tubePoint γ e₁ e₂ v.1 (d.ε • y)))
    (hg : DifferentiableAt ℝ g (tubePoint γ e₁ e₂ v.1 (d.ε • y)))
    (hp : (fun a : ℝ × ℝ² ↦ f (tubePoint γ e₁ e₂ a.1 (d.ε • a.2))) =ᶠ[𝓝 (v.1,y)]
      fun a ↦ backgroundField w d (a.1,v.2) a.2)
    (hq : (fun a : ℝ × ℝ² ↦ asComplex g (tubePoint γ e₁ e₂ a.1 (d.ε • a.2))) =ᶠ[𝓝 (v.1,y)]
      fun a ↦ d.φ (a.1,v.2) a.2)
    (hH : lam*tubeFactor lam γ e₁ e₂ v.1 (d.ε • y) ≠ 0)
    {a : ℝ} (ha : d.T.a v y = a) (ha₁ : ∀ j, d.T.a₁ j v y = -2*a*frameConnection e₁ e₂ v.1*rotate y j)
    (ha₂ : ∀ j l, d.T.a₂ j l v y = a*frameConnection e₁ e₂ v.1 ^ 2*rotate y j*rotate y l)
    (haH : a = d.ε^2*((lam*tubeFactor lam γ e₁ e₂ v.1 (d.ε • y))⁻¹)^2) :
    d.ε^2 * ⟪phaseGradient f (tubePoint γ e₁ e₂ v.1 (d.ε • y)),
      gradient g (tubePoint γ e₁ e₂ v.1 (d.ε • y))⟫_ℝ = pairing w d v y := by
  let x := tubePoint γ e₁ e₂ v.1 (d.ε • y)
  let p (s : ℝ) (y : ℝ²) := backgroundField w d (s,v.2) y
  let q (s : ℝ) (y : ℝ²) := d.φ (s,v.2) y
  have hf₀ : f x = backgroundField w d v y := by
    have H := hp.self_of_nhds
    simpa only [x,Prod.eta] using H
  have h := first_pair hFr v.1 y (p := p) (q := q) hf hg hp hq
    (hf₀.symm ▸ background_ne hw d (v := v) hy) hH
  have hs : alongJet p v.1 y/f x = J .along (exponent w) d v y := by
    rw [hf₀]
    have he := background_jet hw d hd hv hy .along
    have hW : D d.K d.T.τ .along (vortexFamily w) v y = 0 := deriv_const _ _
    rw [hW,zero_div,add_zero] at he
    exact he
  have hn (j : Fin 2) : normalJet p v.1 y j/f x = totalNormal w j d v y := by
    rw [hf₀]
    exact background_jet hw d hd hv hy (.normal j)
  have hqS : alongJet q v.1 y = J .along (fun d ↦ d.φ) d v y := rfl
  have hqN (j : Fin 2) : normalJet q v.1 y j = J (.normal j) (fun d ↦ d.φ) d v y := rfl
  change _ = _ at h
  simp only [Fin.sum_univ_two] at h
  rw [hs,hqS,hn 0,hn 1,hqN 0,hqN 1,← haH] at h
  refine h.trans ?_
  unfold pairing metricTail
  simp only [ha,ha₁,ha₂,Fin.sum_univ_two,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_neg]
  congr 1
  ring

end GPFilament.TransferSource

end
