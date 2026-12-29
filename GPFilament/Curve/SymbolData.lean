/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Loop
public import GPFilament.Curve.FlatSymbol
public import GPFilament.Curve.NormalIntegrand
public import GPFilament.Curve.NormalLogSymbol
public import GPFilament.Curve.NormalFourier
public import GPFilament.Curve.FinitePart

/-! # The flat and curvature-dependent terms of the normal field -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The components of a field in the frame, as a complex vector. -/
def frameComponents (e₁ e₂ V : ℝ → ℝ³) (s : ℝ) : ℂ² := !₂[(⟪V s, e₁ s⟫_ℝ : ℂ), (⟪V s, e₂ s⟫_ℝ : ℂ)]

/-- The rotation `J` on `ℂ²`. -/
def rotC : ℂ² →L[ℂ] ℂ² := (Matrix.toEuclideanLin !![0, -1; 1, 0]).toContinuousLinearMap

/-- The operator on complexified real components that is `i p` on `y₁ + i y₂` and `-i q` on `y₁ - i y₂`. -/
def rotSymbol (p q : ℝ) : ℂ² →L[ℂ] ℂ² :=
  (((p + q) / 2 : ℝ) : ℂ) • rotC + ((((p - q) / 2 : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ²

/-- The matrix `M = J (½ k kᵀ - ¾ |k|²)` of the logarithmic term. -/
def curvatureLog (k : ℝ²) : ℂ² →L[ℂ] ℂ² :=
  (Matrix.toEuclideanLin ((!![0, -1; 1, 0] * ((1 / 2 : ℝ) • Matrix.vecMulVec k k - (3 / 4 * ‖k‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
    (fun x : ℝ ↦ (x : ℂ)))).toContinuousLinearMap

/-- The multiplier `b_n` of the flat operator, for the length `ℓ` and the total connection `ϑ` over one period. -/
def flatSymbol (ℓ ϑ : ℝ) (n : ℤ) : ℝ :=
  ((2 * Real.pi * n + ϑ) / ℓ) ^ 2 * (cosIntegral (|2 * Real.pi * n + ϑ| / 2) + flatRho (|2 * Real.pi * n + ϑ| / 2))

/-- The values of `Γ', …, Γ⁽⁶⁾`, of the first frame vector and of the connection. -/
abbrev SymbolJet := EuclideanSpace ℝ (Fin 7 × Fin 3) × ℝ

def symbolJet (𝔞 : ℝ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) : SymbolJet :=
  (WithLp.toLp 2 fun p ↦ if _h : (p.1 : ℕ) < 6 then iteratedDeriv (p.1 + 1) Γ s p.2 else e₁ s p.2, 𝔞)

/-- The jets whose divided differences do not vanish on half a period: an open condition in `C⁰`. -/
def symbolDomain (L : ℝ) : Set C(AddCircle L, SymbolJet) :=
  {u | ∀ (x : AddCircle L), ∀ h ∈ Icc (-(L / 2)) (L / 2),
    ∫ r in (0 : ℝ)..1, (WithLp.toLp 2 fun i ↦ (u (x + ((r * h : ℝ) : AddCircle L))).1 (0, i) : ℝ³) ≠ 0}

/-- The first three derivative rows of the symbol jet. -/
def symbolFieldProjection : SymbolJet →L[ℝ] FieldJet :=
  (show SymbolJet →ₗ[ℝ] FieldJet from
    { toFun := fun v => WithLp.toLp 2 fun i => v.1 (Fin.castLE (by decide : 3 ≤ 7) i.1, i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

theorem symbolFieldProjection_jet (𝔞 : ℝ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) :
    symbolFieldProjection (symbolJet 𝔞 Γ e₁ s) = fieldJet Γ s := by
  apply WithLp.ofLp_injective
  funext i
  change (if (i.1 : ℕ) < 6 then iteratedDeriv (i.1 + 1) Γ s i.2 else e₁ s i.2) = _
  rw [ite_eq_left (i.1.isLt.trans (by decide : 3 < 6))]
  rfl

theorem symbolJet_smooth_periodic {L lam 𝔞 : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam 𝔞 Γ e₁ e₂) : IsSmoothPeriodic L (symbolJet 𝔞 Γ e₁) := by
  have hg : IsSmoothPeriodic L Γ := ⟨F.framed.smooth, F.periodic⟩
  have he : IsSmoothPeriodic L e₁ := ⟨F.framed.smooth_fst, F.periodic_fst⟩
  constructor
  · have hs (p : Fin 7 × Fin 3) : ContDiff ℝ ∞
        (fun s => if (p.1 : ℕ) < 6 then iteratedDeriv (p.1 + 1) Γ s p.2 else e₁ s p.2) := by
      let P := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) p.2
      split
      · exact P.contDiff.comp (hg.iteratedDeriv _).smooth
      · exact P.contDiff.comp he.smooth
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 × Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hs)).prodMk contDiff_const
  · intro s
    refine Prod.ext ?_ rfl
    apply WithLp.ofLp_injective
    funext p
    change (if (p.1 : ℕ) < 6 then iteratedDeriv (p.1 + 1) Γ (s + L) p.2 else e₁ (s + L) p.2) =
      (if (p.1 : ℕ) < 6 then iteratedDeriv (p.1 + 1) Γ s p.2 else e₁ s p.2)
    rw [(hg.iteratedDeriv _).periodic s, he.periodic s]

theorem symbolJet_mem_symbolDomain {L lam 𝔞 : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam 𝔞 Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Icc (-(L / 2)) (L / 2) → dividedDiff Γ s h ≠ 0) :
    toCircle L (symbolJet 𝔞 Γ e₁) ∈ symbolDomain L := by
  have hs := symbolJet_smooth_periodic F
  intro x h hh
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    have he (r : ℝ) : (WithLp.toLp 2 fun i =>
        (toCircle L (symbolJet 𝔞 Γ e₁) ((s : AddCircle L) + ((r * h : ℝ) : AddCircle L))).1 (0, i) : ℝ³) =
        deriv Γ (s + r * h) := by
      rw [← AddCircle.coe_add, toCircle_apply hs.smooth.continuous hs.periodic]
      apply WithLp.ofLp_injective
      funext i
      change (if (0 : ℕ) < 6 then iteratedDeriv 1 Γ (s + r * h) i else e₁ (s + r * h) i) = _
      rw [ite_eq_left (by decide : (0 : ℕ) < 6), iteratedDeriv_one]
    simpa only [he, dividedDiff] using hne s h hh

theorem symbolDomain_preimage (L : ℝ) :
    symbolDomain L = (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) symbolFieldProjection) ⁻¹' fieldDomain L := by
  rfl

theorem isOpen_symbolDomain {L : ℝ} [Fact (0 < L)] : IsOpen (symbolDomain L) := by
  obtain ⟨_, h, _⟩ := finite_part_variation (L := L)
  rw [symbolDomain_preimage]
  exact h.preimage (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) symbolFieldProjection).continuous

theorem translate_mem_symbolDomain {L : ℝ} [Fact (0 < L)] (a : ℝ) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) : translateCircle a u ∈ symbolDomain L := by
  intro x h hh
  simpa only [translateCircle_apply, add_right_comm] using hu (x + (a : AddCircle L)) h hh

/-- Read any one of the ambient vector rows of the symbol jet. -/
def symbolRow (j : Fin 7) : SymbolJet →L[ℝ] ℝ³ :=
  (show SymbolJet →ₗ[ℝ] ℝ³ from
    { toFun := fun v => WithLp.toLp 2 fun i => v.1 (j, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

theorem symbolRow_zero_jet (𝔞 : ℝ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) :
    symbolRow 0 (symbolJet 𝔞 Γ e₁ s) = deriv Γ s := by
  apply WithLp.ofLp_injective
  funext i
  change (if (0 : ℕ) < 6 then iteratedDeriv 1 Γ s i else e₁ s i) = _
  rw [ite_eq_left (by decide : (0 : ℕ) < 6), iteratedDeriv_one]

theorem symbolRow_zero_ne_zero {L : ℝ} [Fact (0 < L)] {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (x : AddCircle L) : symbolRow 0 (u x) ≠ 0 := by
  have hL : 0 < L := Fact.out
  have h0 := hu x 0 ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  change (WithLp.toLp 2 fun i => (u x).1 (0, i) : ℝ³) ≠ 0
  simpa only [mul_zero, AddCircle.coe_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul] using h0

/-- The mean speed read from the first derivative row. -/
def symbolSpeed {L : ℝ} [Fact (0 < L)] (u : C(AddCircle L, SymbolJet)) : ℝ :=
  ChartPrimitive.mean (superposition {x : ℝ³ | x ≠ 0} (norm : ℝ³ → ℝ)
    (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (symbolRow 0) u))

/-- The mean of the connection row. -/
def symbolConnection {L : ℝ} [Fact (0 < L)] : C(AddCircle L, SymbolJet) →L[ℝ] ℝ :=
  ChartPrimitive.mean.comp
    (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (ContinuousLinearMap.snd ℝ _ _))

theorem symbolSpeed_smooth {L : ℝ} [Fact (0 < L)] :
    ContDiffOn ℝ ∞ (symbolSpeed (L := L)) (symbolDomain L) := by
  have ho : IsOpen {v : ℝ³ | v ≠ 0} := isOpen_ne
  have hn : ContDiffOn ℝ ∞ (norm : ℝ³ → ℝ) {v | v ≠ 0} := fun v hv =>
    (contDiffAt_norm ℝ hv).contDiffWithinAt
  have hs := contDiffOn_superposition (K := AddCircle L) ho hn
    (fun u hu x => superposition_apply hn.continuousOn hu x)
  let A := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (symbolRow 0)
  exact ChartPrimitive.mean.contDiff.comp_contDiffOn
    (hs.comp A.contDiff.contDiffOn (fun u hu x => symbolRow_zero_ne_zero hu x))

theorem symbolSpeed_jet {L lam 𝔞 : ℝ} [Fact (0 < L)] {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam 𝔞 Γ e₁ e₂) (hne : ∀ s h, h ∈ Icc (-(L / 2)) (L / 2) → dividedDiff Γ s h ≠ 0) :
    symbolSpeed (toCircle L (symbolJet 𝔞 Γ e₁)) = lam := by
  have hu := symbolJet_mem_symbolDomain F hne
  have hs := symbolJet_smooth_periodic F
  rw [symbolSpeed]
  have he : superposition {x : ℝ³ | x ≠ 0} (norm : ℝ³ → ℝ)
      (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (symbolRow 0) (toCircle L (symbolJet 𝔞 Γ e₁))) =
      ContinuousMap.const (AddCircle L) lam := by
    apply ContinuousMap.ext
    intro x
    rw [superposition_apply continuous_norm.continuousOn (fun x => symbolRow_zero_ne_zero hu x)]
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      change ‖symbolRow 0 (toCircle L (symbolJet 𝔞 Γ e₁) (s : AddCircle L))‖ = lam
      rw [toCircle_apply hs.smooth.continuous hs.periodic, symbolRow_zero_jet, F.framed.speed]
  rw [he]
  exact ChartPrimitive.mean_const lam

theorem symbolConnection_jet {L lam 𝔞 : ℝ} [Fact (0 < L)] {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam 𝔞 Γ e₁ e₂) : symbolConnection (toCircle L (symbolJet 𝔞 Γ e₁)) = 𝔞 := by
  have hs := symbolJet_smooth_periodic F
  let A := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 7 × Fin 3)) ℝ)
  have he : A (toCircle L (symbolJet 𝔞 Γ e₁)) = ContinuousMap.const (AddCircle L) 𝔞 := by
    apply ContinuousMap.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      change (toCircle L (symbolJet 𝔞 Γ e₁) (s : AddCircle L)).2 = 𝔞
      rw [toCircle_apply hs.smooth.continuous hs.periodic]
      rfl
  change ChartPrimitive.mean (A (toCircle L (symbolJet 𝔞 Γ e₁))) = 𝔞
  rw [he]
  exact ChartPrimitive.mean_const 𝔞

theorem rotC_apply_zero (x : ℂ²) : rotC x 0 = -x 1 := by
  change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x.ofLp) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rotC_apply_one (x : ℂ²) : rotC x 1 = x 0 := by
  change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x.ofLp) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two circular components of the complexified normal plane see the two connection shifts. -/
theorem rotSymbol_circularComponents (p q : ℝ) (x : ℂ²) :
    let z := rotSymbol p q x
    z 0 + Complex.I * z 1 = (Complex.I * p) * (x 0 + Complex.I * x 1) ∧
      z 0 - Complex.I * z 1 = (-Complex.I * q) * (x 0 - Complex.I * x 1) := by
  have h (i : Fin 2) : rotSymbol p q x i =
      (↑((p + q) / 2) : ℂ) * rotC x i + ((↑((p - q) / 2) : ℂ) * Complex.I) * x i := rfl
  dsimp only
  rw [h 0, h 1, rotC_apply_zero, rotC_apply_one]
  push_cast
  constructor <;> linear_combination (-((p : ℂ) + q) / 2 * x 1) * Complex.I_sq

/-- The full flat operator on a Fourier wave, including the logarithmic part of its symbol. -/
theorem flatOperator_fourierMode {ℓ : ℝ} (hℓ : 0 < ℓ) (ϑ : ℝ) (n : ℤ) (s : ℝ) :
    let ξ := 2 * Real.pi * n / ℓ
    let z := fun x : ℝ => Complex.exp (Complex.I * ξ * x)
    flatOperator ℓ (ϑ / ℓ) z s = (flatSymbol ℓ ϑ n : ℂ) * z s := by
  dsimp only
  let a := ϑ / ℓ
  let ξ := 2 * Real.pi * n / ℓ
  let z (x : ℝ) := Complex.exp (Complex.I * ξ * x)
  let c : ℂ := Complex.I * (ξ + a : ℝ)
  have hd (x : ℝ) : HasDerivAt z ((Complex.I * (ξ : ℂ)) * z x) x := by
    rw [mul_comm]
    unfold z
    simpa only [Function.comp_def, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((((Complex.ofRealCLM).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
        (Complex.I * ↑ξ)).cexp)
  have hc : covDeriv a z = fun x => c * z x := by
    funext x
    rw [covDeriv, (hd x).deriv]
    dsimp [c]
    push_cast
    ring
  have hcc : covDeriv a (covDeriv a z) = fun x => (-(↑(ξ + a) : ℂ) ^ 2) * z x := by
    funext x
    rw [hc, covDeriv, ((hd x).const_mul c).deriv]
    dsimp [c]
    push_cast
    linear_combination (((ξ : ℂ) + a) ^ 2 * z x) * Complex.I_sq
  have hlog (d : ℂ) : logOperator ℓ a (fun x => d * z x) s = d * logOperator ℓ a z s := by
    rw [logOperator, logOperator, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  have hr := flat_multiplier hℓ a ξ s
  change flatRemainder ℓ a z s = _ at hr
  rw [flatRemainder, hcc, hlog, logOperator_exp hℓ a ξ s] at hr
  have hfreq : ξ + a = (2 * Real.pi * n + ϑ) / ℓ := by rw [add_div]
  have harg : ℓ * |ξ + a| / 2 = |2 * Real.pi * n + ϑ| / 2 := by
    rw [hfreq, abs_div, abs_of_pos hℓ]
    field_simp
  change flatOperator ℓ a z s = (flatSymbol ℓ ϑ n : ℂ) * z s
  rw [flatSymbol, ← hfreq, ← harg]
  apply (sub_eq_iff_eq_add.mp hr).trans
  dsimp only [z]
  push_cast
  ring

private theorem curvatureLog_entries (k : ℝ²) (x : ℂ²) :
    curvatureLog k x 0 =
      ((-(k 0 * k 1) / 2 : ℝ) : ℂ) * x 0 + ((3 / 4 * ‖k‖ ^ 2 - k 1 ^ 2 / 2 : ℝ) : ℂ) * x 1 ∧
    curvatureLog k x 1 =
      ((k 0 ^ 2 / 2 - 3 / 4 * ‖k‖ ^ 2 : ℝ) : ℂ) * x 0 + ((k 0 * k 1 / 2 : ℝ) : ℂ) * x 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, -1; 1, 0] * ((1 / 2 : ℝ) • Matrix.vecMulVec k k -
      (3 / 4 * ‖k‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  change (A.map (fun x : ℝ => (x : ℂ)) *ᵥ x.ofLp) 0 = _ ∧
    (A.map (fun x : ℝ => (x : ℂ)) *ᵥ x.ofLp) 1 = _
  constructor <;> simp [A, Matrix.mulVec, Matrix.vecMul, Matrix.vecMulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The symmetric part of the logarithmic matrix is bounded by one quarter of the squared curvature. -/
theorem curvatureLog_symm (k : ℝ²) (x : ℂ²) :
    |(⟪x, curvatureLog k x⟫_ℂ).re| ≤ ‖k‖ ^ 2 / 4 * ‖x‖ ^ 2 := by
  let z : ℂ := (↑(k 0) : ℂ) * x 0 + (↑(k 1) : ℂ) * x 1
  let w : ℂ := -(↑(k 1) : ℂ) * x 0 + (↑(k 0) : ℂ) * x 1
  have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 = ‖k‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z, w, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
    ring
  obtain ⟨h₀, h₁⟩ := curvatureLog_entries k x
  have he : (⟪x, curvatureLog k x⟫_ℂ).re = (z * star w).re / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change (curvatureLog k x 0 * star (x 0) + curvatureLog k x 1 * star (x 1)).re = _
    rw [h₀, h₁]
    have hre (z : ℂ) : (star z).re = z.re := rfl
    have him (z : ℂ) : (star z).im = -z.im := rfl
    simp only [z, w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, hre, him]
    ring
  rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply ((div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by norm_num : (0 : ℝ) ≤ 2))).trans
  rw [norm_mul, norm_star]
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖), hsum]

end GPFilament
