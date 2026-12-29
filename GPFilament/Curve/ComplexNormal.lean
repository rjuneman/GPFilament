/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolMultipliers
public import GPFilament.Curve.NormalOperators

/-! # Complexification and the Fourier action of the normal operators -/

@[expose] public section

open Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

/-- Include the real components of a normal field in the complex normal plane. -/
def complexComponents : ℝ² →L[ℝ] ℂ² :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm : (Fin 2 → ℂ) →L[ℝ] ℂ²).comp
    (ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ))

theorem complexComponents_apply (x : ℝ²) (j : Fin 2) : complexComponents x j = (x j : ℂ) := rfl

def complexComponentsLI : ℝ² →ₗᵢ[ℝ] ℂ² where
  toLinearMap := complexComponents.toLinearMap
  norm_map' x := by
    change ‖complexComponents x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [complexComponents_apply, Complex.norm_real]

theorem complexComponents_intervalIntegral (f : ℝ → ℝ²) (a b : ℝ) :
    complexComponents (∫ r in a..b, f r) = ∫ r in a..b, complexComponents (f r) :=
  (complexComponentsLI.intervalIntegral_comp_comm f (a := a) (b := b)).symm

theorem frameComponents_eq_complexComponents (e₁ e₂ V : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    frameComponents e₁ e₂ V s =
      complexComponents (NormalKernel.readComponents (e₁ s) (e₂ s) (V s)) := by
  ext i
  fin_cases i <;> rfl

theorem frameComponents_frameField {lam : ℝ} {Γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (F : IsFramedCurve lam Γ e₁ e₂) (y : ℝ → ℝ²) :
    frameComponents e₁ e₂ (frameField e₁ e₂ y) = complexComponents ∘ y := by
  funext s
  rw [frameComponents_eq_complexComponents]
  change complexComponents (NormalKernel.readComponents (e₁ s) (e₂ s) (NormalKernel.columns (e₁ s) (e₂ s) (y s))) = _
  rw [NormalKernel.readComponents_columns F]
  rfl

/-- The two complex-linear circular coordinate functionals. -/
def circularC (ε : ℂ) : ℂ² →L[ℂ] ℂ :=
  EuclideanSpace.proj 0 + (ε * Complex.I) • EuclideanSpace.proj 1

theorem circularC_apply (ε : ℂ) (z : ℂ²) : circularC ε z = z 0 + ε * Complex.I * z 1 := rfl

theorem circularC_ext {z w : ℂ²} (hp : circularC 1 z = circularC 1 w)
    (hm : circularC (-1) z = circularC (-1) w) : z = w := by
  simp only [circularC_apply, one_mul, neg_mul] at hp hm
  ext i
  fin_cases i
  · change z 0 = w 0
    linear_combination (hp + hm) / 2
  · change z 1 = w 1
    linear_combination (-Complex.I / 2) * (hp - hm) + (z 1 - w 1) * Complex.I_sq

theorem circularC_complexComponents (ε : ℝ) (x : ℝ²) :
    circularC ε (complexComponents x) = NormalKernel.circularComponent ε x := by
  rw [circularC_apply, complexComponents_apply, complexComponents_apply]
  rfl

theorem circularC_rotC (ε : ℂ) (hε : ε ^ 2 = 1) (x : ℂ²) :
    circularC ε (rotC x) = ε * Complex.I * circularC ε x := by
  rw [circularC_apply, rotC_apply_zero, rotC_apply_one, circularC_apply]
  linear_combination (-(ε^2 * x 1)) * Complex.I_sq + (x 1) * hε

theorem rotC_complexComponents (x : ℝ²) : rotC (complexComponents x) = complexComponents (NormalKernel.rotR x) := by
  ext j
  fin_cases j
  · change rotC (complexComponents x) 0 = _
    rw [rotC_apply_zero, complexComponents_apply, complexComponents_apply, NormalKernel.rotR_apply]
    exact (Complex.ofReal_neg (x 1)).symm
  · change rotC (complexComponents x) 1 = _
    rw [rotC_apply_one, complexComponents_apply, complexComponents_apply, NormalKernel.rotR_apply]
    rfl

theorem toCircle_of_pointwise {L : ℝ} {E : Type*} [NormedAddCommGroup E] (u : C(AddCircle L, E))
    {f : ℝ → E} (he : ∀ s : ℝ, u (s : AddCircle L) = f s) :
    toCircle L f = u := by
  have hf : f = fun s : ℝ => u (s : AddCircle L) := (funext he).symm
  have hc : Continuous f := hf ▸ ChartPrimitive.coe_continuous u
  have hp : Periodic f L := hf ▸ ChartPrimitive.coe_periodic u
  ext x
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  rw [toCircle_apply hc hp, he]

variable {L : ℝ} [Fact (0 < L)]

theorem circularC_fourierCoeff (ε : ℂ) {f : ℝ → ℂ²} (hf : Continuous f) (hp : Periodic f L) (n : ℤ) :
    circularC ε (AddCircle.fourierCoeff (toCircle L f) n) =
      AddCircle.fourierCoeff (toCircle L (fun s => circularC ε (f s))) n := by
  have hmap := KernelFourier.coefficient_map (circularC ε) (toCircle L f) n
  have hto : toCircle L (fun s => circularC ε (f s)) =
      ContinuousLinearMap.compLeftContinuous ℂ _ (circularC ε) (toCircle L f) :=
    toCircle_of_pointwise _ fun s => by
      change circularC ε (toCircle L f (s : AddCircle L)) = _
      rw [toCircle_apply hf hp]
  rw [hto, ← KernelFourier.coefficient_apply, ← KernelFourier.coefficient_apply]
  exact hmap.symm

private theorem continuous_of_circular {f : ℝ → ℂ²} (hp : Continuous (circularC 1 ∘ f))
    (hm : Continuous (circularC (-1) ∘ f)) : Continuous f := by
  let A := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)
  have hA : Continuous (A ∘ f) := by
    apply continuous_pi
    intro j
    fin_cases j
    · have h (s : ℝ) : f s 0 = (circularC 1 (f s) + circularC (-1) (f s)) / 2 := by
        simp only [circularC_apply]
        ring
      change Continuous (fun s => f s 0)
      simp_rw [h]
      exact (hp.add hm).div_const _
    · have h (s : ℝ) : f s 1 = (-Complex.I / 2) * (circularC 1 (f s) - circularC (-1) (f s)) := by
        simp only [circularC_apply]
        linear_combination f s 1 * Complex.I_sq
      change Continuous (fun s => f s 1)
      simp_rw [h]
      exact (hp.sub hm).const_mul _
  have hx : (fun s => A.symm (A (f s))) = f := funext fun s => A.symm_apply_apply (f s)
  rw [← hx]
  exact A.symm.continuous.comp hA

omit [Fact (0 < L)] in
private theorem periodic_of_circular {f : ℝ → ℂ²} (hp : Periodic (circularC 1 ∘ f) L)
    (hm : Periodic (circularC (-1) ∘ f) L) : Periodic f L :=
  fun s => circularC_ext (hp s) (hm s)

theorem flatNormal_complex_continuous_periodic (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) :
    Continuous (complexComponents ∘ NormalKernel.flatNormalOperator L a y) ∧
      Periodic (complexComponents ∘ NormalKernel.flatNormalOperator L a y) L := by
  have hz (ε : ℝ) : IsSmoothPeriodic L (fun t => NormalKernel.circularComponent ε (y t)) :=
    ⟨(NormalKernel.circularComponent ε).contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have he (ε : ℝ) (hε : ε ^ 2 = 1) :
      circularC ε ∘ (complexComponents ∘ NormalKernel.flatNormalOperator L a y) =
        flatOperator L (ε * a) (fun t => NormalKernel.circularComponent ε (y t)) :=
    funext fun s => (circularC_complexComponents ε _).trans
      (NormalKernel.circularComponent_flatNormalOperator ε hε a hy.smooth s)
  have h₁ := flatOperator_continuous_periodic (1 * a) (hz 1)
  have h₂ := flatOperator_continuous_periodic (-1 * a) (hz (-1))
  rw [← he 1 (by norm_num)] at h₁
  rw [← he (-1) (by norm_num)] at h₂
  have h₁' : Continuous (circularC 1 ∘ (complexComponents ∘ NormalKernel.flatNormalOperator L a y)) ∧
      Periodic (circularC 1 ∘ (complexComponents ∘ NormalKernel.flatNormalOperator L a y)) L := by simpa using h₁
  have h₂' : Continuous (circularC (-1) ∘ (complexComponents ∘ NormalKernel.flatNormalOperator L a y)) ∧
      Periodic (circularC (-1) ∘ (complexComponents ∘ NormalKernel.flatNormalOperator L a y)) L := by simpa using h₂
  exact ⟨continuous_of_circular h₁'.1 h₂'.1, periodic_of_circular h₁'.2 h₂'.2⟩

theorem logNormal_complex_continuous_periodic (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) :
    Continuous (complexComponents ∘ NormalKernel.logNormalOperator L a y) ∧
      Periodic (complexComponents ∘ NormalKernel.logNormalOperator L a y) L := by
  have hz (ε : ℝ) : IsSmoothPeriodic L (fun t => NormalKernel.circularComponent ε (y t)) :=
    ⟨(NormalKernel.circularComponent ε).contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have he (ε : ℝ) (hε : ε ^ 2 = 1) :
      circularC ε ∘ (complexComponents ∘ NormalKernel.logNormalOperator L a y) =
        -logOperator L (ε * a) (fun t => NormalKernel.circularComponent ε (y t)) :=
    funext fun s => (circularC_complexComponents ε _).trans
      (NormalKernel.circularComponent_logNormalOperator ε hε a hy.smooth s)
  have h₁ := logOperator_continuous_periodic (1 * a) (hz 1)
  have h₂ := logOperator_continuous_periodic (-1 * a) (hz (-1))
  have hp (ε : ℝ) (hε : ε ^ 2 = 1) (h : Continuous (logOperator L (ε * a) (fun t => NormalKernel.circularComponent ε (y t))) ∧
      Periodic (logOperator L (ε * a) (fun t => NormalKernel.circularComponent ε (y t))) L) :
      Continuous (circularC ε ∘ (complexComponents ∘ NormalKernel.logNormalOperator L a y)) ∧
        Periodic (circularC ε ∘ (complexComponents ∘ NormalKernel.logNormalOperator L a y)) L := by
    rw [he ε hε]
    exact ⟨h.1.neg, h.2.comp Neg.neg⟩
  obtain ⟨hc₁, hp₁⟩ := hp 1 (by norm_num) h₁
  obtain ⟨hc₂, hp₂⟩ := hp (-1) (by norm_num) h₂
  simp only [Complex.ofReal_one, Complex.ofReal_neg] at hc₁ hp₁ hc₂ hp₂
  exact ⟨continuous_of_circular hc₁ hc₂, periodic_of_circular hp₁ hp₂⟩

theorem flatNormal_circular_fourier (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (ε : ℝ) (hε : ε ^ 2 = 1)
    {lam : ℝ} (hlam : 0 < lam) (n : ℤ) :
    circularC ε (AddCircle.fourierCoeff (toCircle L fun s =>
      (lam⁻¹ ^ 2 : ℝ) • rotC (complexComponents (NormalKernel.flatNormalOperator L a y s))) n) =
      ((ε : ℂ) * Complex.I * (flatSymbol (L * lam) (L * (ε * a)) n : ℝ)) *
        circularC ε (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n) := by
  let w := NormalKernel.flatNormalOperator L a y
  let z := NormalKernel.circularComponent ε ∘ y
  let ζ := 2 * Real.pi * n / L + ε * a
  have hz : IsSmoothPeriodic L z := ⟨(NormalKernel.circularComponent ε).contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hy' : IsSmoothPeriodic L (complexComponents ∘ y) :=
    ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hw := flatNormal_complex_continuous_periodic a hy
  have hε' : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hleft (s : ℝ) : circularC ε (lam⁻¹ ^ 2 • rotC (complexComponents (w s))) =
      ((lam⁻¹ ^ 2 : ℝ) : ℂ) * ((ε : ℂ) * Complex.I * flatOperator L (ε * a) z s) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_eq_mul, circularC_rotC ε hε',
      circularC_complexComponents, NormalKernel.circularComponent_flatNormalOperator ε hε a hy.smooth]
    rfl
  have hf : Continuous (fun s => lam⁻¹ ^ 2 • rotC (complexComponents (w s))) :=
    (rotC.continuous.comp hw.1).const_smul (lam⁻¹ ^ 2)
  have hp : Periodic (fun s => lam⁻¹ ^ 2 • rotC (complexComponents (w s))) L :=
    hw.2.comp (fun z => lam⁻¹ ^ 2 • rotC z)
  rw [circularC_fourierCoeff ε hf hp, circularC_fourierCoeff ε hy'.smooth.continuous hy'.periodic]
  simp_rw [hleft, show (fun t => circularC ε ((complexComponents ∘ y) t)) = z from
    funext fun s => circularC_complexComponents ε (y s)]
  have hF := flatOperator_continuous_periodic (ε * a) hz
  have hc : toCircle L (fun s => ((lam⁻¹ ^ 2 : ℝ) : ℂ) * ((ε : ℂ) * Complex.I * flatOperator L (ε * a) z s)) =
      (((lam⁻¹ ^ 2 : ℝ) : ℂ) * ((ε : ℂ) * Complex.I)) • toCircle L (flatOperator L (ε * a) z) := by
    apply toCircle_of_pointwise
    intro s
    rw [smul_apply, toCircle_apply hF.1 hF.2, smul_eq_mul, mul_assoc]
  rw [hc, ← KernelFourier.coefficient_apply, map_smul, flatOperator_fourierCoeff (ε * a) hz]
  have hL : 0 < L := Fact.out
  have harg : L * |ζ| / 2 = |2 * Real.pi * n + L * (ε * a)| / 2 := by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 2
    dsimp [ζ]
    field_simp [hL.ne']
  have hphase : (2 * Real.pi * n + L * (ε * a)) / (L * lam) = lam⁻¹ * ζ := by
    dsimp [ζ]
    field_simp [hL.ne', hlam.ne']
  change _ • ((((ζ^2 * (cosIntegral (L * |ζ| / 2) + flatRho (L * |ζ| / 2))) : ℝ) : ℂ) *
    KernelFourier.coefficient n (toCircle L z)) = _
  rw [harg, flatSymbol, hphase, mul_pow, ← KernelFourier.coefficient_apply]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem flatNormal_fourier (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) {lam : ℝ} (hlam : 0 < lam) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s =>
      (lam⁻¹ ^ 2 : ℝ) • rotC (complexComponents (NormalKernel.flatNormalOperator L a y s))) n =
      rotSymbol (flatSymbol (L * lam) (L * a) n) (flatSymbol (L * lam) (-(L * a)) n)
        (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n) := by
  refine circularC_ext ?_ ?_
  · have h := flatNormal_circular_fourier a hy 1 (by norm_num) hlam n
    have hp := (rotSymbol_circularComponents (flatSymbol (L * lam) (L * a) n)
      (flatSymbol (L * lam) (-(L * a)) n) (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n)).1
    simp only [Complex.ofReal_one, one_mul, circularC_apply] at h ⊢
    exact h.trans hp.symm
  · have h := flatNormal_circular_fourier a hy (-1) (by norm_num) hlam n
    have hm := (rotSymbol_circularComponents (flatSymbol (L * lam) (L * a) n)
      (flatSymbol (L * lam) (-(L * a)) n) (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n)).2
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg,
      circularC_apply, ← sub_eq_add_neg] at h ⊢
    exact h.trans (by simpa only [neg_mul] using hm.symm)

theorem logNormal_circular_fourier (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (ε : ℝ) (hε : ε ^ 2 = 1)
    (n : ℤ) :
    circularC ε (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ NormalKernel.logNormalOperator L a y)) n) =
      ((2 * cosIntegral (|2 * Real.pi * n + L * (ε * a)| / 2) : ℝ) : ℂ) *
        circularC ε (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n) := by
  let z := NormalKernel.circularComponent ε ∘ y
  have hz : IsSmoothPeriodic L z := ⟨(NormalKernel.circularComponent ε).contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hy' : IsSmoothPeriodic L (complexComponents ∘ y) :=
    ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hw := logNormal_complex_continuous_periodic a hy
  rw [circularC_fourierCoeff ε hw.1 hw.2, circularC_fourierCoeff ε hy'.smooth.continuous hy'.periodic]
  have he : (fun s => circularC ε ((complexComponents ∘ NormalKernel.logNormalOperator L a y) s)) =
      -logOperator L (ε * a) z := funext fun s =>
    (circularC_complexComponents ε _).trans (NormalKernel.circularComponent_logNormalOperator ε hε a hy.smooth s)
  have hyC : (fun s => circularC ε ((complexComponents ∘ y) s)) = z :=
    funext fun s => circularC_complexComponents ε (y s)
  have hC := logOperator_continuous_periodic (ε * a) hz
  have hneg : toCircle L (-logOperator L (ε * a) z) = -toCircle L (logOperator L (ε * a) z) := by
    apply toCircle_of_pointwise
    intro s
    rw [neg_apply, toCircle_apply hC.1 hC.2]
    rfl
  rw [he, hyC, hneg, ← KernelFourier.coefficient_apply, map_neg, logOperator_fourierCoeff (ε * a) hz,
    KernelFourier.coefficient_apply]
  push_cast
  ring

theorem circularC_circularProj (ε δ : ℂ) (hε : ε ^ 2 = 1) (x : ℂ²) :
    circularC ε (circularProj δ x) = ((1 + ε * δ) / 2) * circularC ε x := by
  obtain ⟨h₀, h₁⟩ := circularProj_components δ x
  rw [circularC_apply, h₀, h₁, circularC_apply]
  linear_combination (-ε * δ * x 0 / 2) * Complex.I_sq - (δ * Complex.I * x 1 / 2) * hε

theorem logNormal_fourier (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (n : ℤ) :
    let b (θ : ℝ) := cosIntegral (|2 * Real.pi * n + θ| / 2)
    let w := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n
    AddCircle.fourierCoeff (toCircle L (complexComponents ∘ NormalKernel.logNormalOperator L a y)) n =
      ((2 * b (L * a) : ℝ) : ℂ) • circularProj 1 w + ((2 * b (-(L * a)) : ℝ) : ℂ) • circularProj (-1) w := by
  dsimp only
  refine circularC_ext ?_ ?_
  · rw [map_add, map_smul, map_smul, circularC_circularProj 1 1 (by norm_num),
      circularC_circularProj 1 (-1) (by norm_num)]
    norm_num
    have h := logNormal_circular_fourier a hy 1 (by norm_num) n
    simpa only [Complex.ofReal_one, one_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  · rw [map_add, map_smul, map_smul, circularC_circularProj (-1) 1 (by norm_num),
      circularC_circularProj (-1) (-1) (by norm_num)]
    norm_num
    have h := logNormal_circular_fourier a hy (-1) (by norm_num) n
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat] using h

end GPFilament
