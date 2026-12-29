/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Derivative
public import GPFilament.Inner.MatchingCutoff
public import GPFilament.Linear.JacobiIdentity

/-! # Translation lifts and symplectic measurements -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace FilamentData

variable (B : FilamentData) (t : ℝ)

/-- The normal vector with the components `a` in the frame at the parameter `s`. -/
def normalVector (a : ℝ²) (s : ℝ) : ℝ³ := a 0 • B.e₁ s t + a 1 • B.e₂ s t

open Classical in
/-- The vector field `χ_R Σ a_j e_j` in the tube, `0` outside. The cutoff is `1` for `r ≤ 7R/32` and `0` for `r ≥ 15R/64`. -/
def normalField (a : ℝ → ℝ²) (x : ℝ³) : ℝ³ :=
  if h : ∃ p : ℝ × ℝ², p.2 ∈ Metric.ball 0 (B.R / 4) ∧ B.point t p.1 p.2 = x then matchingCutoff (B.R / 4) h.choose.2 • B.normalVector t (a h.choose.1) h.choose.1 else 0

/-- The lift `𝒯a` of a translation of the filament: the derivative of `V` along `χ_R Σ a_j e_j`. -/
def lift (a : ℝ → ℝ²) (x : ℝ³) : ℂ := fderiv ℝ (B.V · t) x (B.normalField t a x)

/-- The volume in the tube is `ε⁻¹ area dy ds`. -/
def area (s : ℝ) (y : ℝ²) : ℝ := speed B.γ t * tubeFactor (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y

/-- The translation field `T_j = χ_R ∂_j V` in the normal disc. -/
def translation (j : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  (matchingCutoff (B.R / 4) y : ℂ) * fderiv ℝ (B.V · t) (B.point t s y) (B.normalVector t (EuclideanSpace.single j 1) s)

/-- The symplectic measurements `p_i` (`linear-eq-sympprojection`). -/
def symplecticMoment (h : ℝ³ → ℂ) (s : ℝ) : ℝ² :=
  WithLp.toLp 2 fun i ↦ ∫ y in Metric.ball (0 : ℝ²) B.R, B.area t s y * ⟪Complex.I * B.translation t i s y, h (B.point t s y)⟫_ℝ

/-- The Gram matrix `N` of the lifts, `N_ij = p_i(T_j)`. -/
def liftGram (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ y in Metric.ball (0 : ℝ²) B.R, B.area t s y * ⟪Complex.I * B.translation t i s y, B.translation t j s y⟫_ℝ

/-- The symplectic coefficients `b = N⁻¹ p`. -/
def symplecticCoeff (h : ℝ³ → ℂ) (s : ℝ) : ℝ² := WithLp.toLp 2 ((B.liftGram t s)⁻¹ *ᵥ (B.symplecticMoment t h s).ofLp)

/-- The matrix `M_*` of the fixed-core measurements of the lifts. -/
def coreGram (w χ : ℝ → ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ B.coreMoment t w χ (B.lift t fun _ ↦ EuclideanSpace.single j 1) i s

/-- The auxiliary coefficients `β` (`linear-eq-auxprojection`). -/
def coreCoeff (w χ : ℝ → ℝ) (h : ℝ³ → ℂ) (s : ℝ) : ℝ² := WithLp.toLp 2 ((B.coreGram t w χ s)⁻¹ *ᵥ fun j ↦ B.coreMoment t w χ h j s)

/-- The square of the norm of a coefficient on the filament. -/
def coeffSq (a : ℝ → ℝ²) : ℝ := B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ‖a s‖ ^ 2

end FilamentData

/-- The mixed derivative of a function of `(s, y, t)`: of order `i` in `y`, `k` in `s` and `q` in `t`. -/
def tubeJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (F : ℝ → ℝ² → ℝ → E) (i k q : ℕ) (s : ℝ) (y : ℝ²) (t : ℝ) : ℝ² [×i]→L[ℝ] E :=
  iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (fun y ↦ F s y t) y) s) (Icc 0 T) t

/-- A moving tube around a closed curve, with all data smooth in space and time. -/
structure IsMovingTube (K : ℝ) (B : FilamentData) : Prop where
  positive : 0 < B.L ∧ 0 < B.T ∧ 0 < B.ε ∧ 0 < B.d
  frameSmooth : ∀ f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)), ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 B.T)
  fieldSmooth : ContDiffOn ℝ ∞ (uncurry B.V) (univ ×ˢ Icc 0 B.T)
  tubes : ∀ t ∈ Icc 0 B.T, IsControlledTube K B.L (8 * B.d / B.ε) (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)

/-- The properties of the background that the estimates for the lifts use, beyond those of Lemma 8.6: the sizes of the phase `Θ` and of `μ = log (v/W)` in the tube, with derivatives in
all variables. The number `P` is the power of `log r` in the first profile. -/
structure IsLiftBackground (w : ℝ → ℝ) (K : ℝ) (P : ℕ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t : ℝ) : Prop extends IsRateBackground w K B t, IsMovingTube K B where
  curveJets : ∀ f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ 4, ∀ q ≤ 2, ∀ s, ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 B.T) t‖ ≤ K
  tubeSmooth : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.Θ p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.v p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ μ p.1.1 p.1.2 p.2) ((univ ×ˢ {y | B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε}) ×ˢ Icc 0 B.T)
  tubeField : ∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.V (B.point τ s y) τ = Complex.exp (Complex.I * B.Θ s y τ) * B.v s y τ ∧
    (B.r₁ / 2 < ‖y‖ → B.v s y τ = GLSolvability.vortex w y * Complex.exp (μ s y τ))
  phasePeriodic : ∀ τ ∈ Icc 0 B.T, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), Periodic (fun s ↦ B.Θ s y τ) B.L
  coreJets : ∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁),
    max ‖tubeJet B.T (fun s y t ↦ B.v s y t - GLSolvability.vortex w y) i k q s y t‖ (if i = 0 then 0 else ‖tubeJet B.T B.Θ i k q s y t‖) ≤
      if q ≤ 1 then K * B.ε * |Real.log B.ε| else B.ε ^ (1 / 8 : ℝ)
  phaseJets : ∀ i k q, 1 ≤ i → i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖tubeJet B.T B.Θ i k q s y t‖ ≤
    if q ≤ 1 then K * B.ε * (if i = 1 then 1 + |Real.log (B.ε * ‖y‖)| else ‖y‖ ^ (1 - i : ℝ)) else B.ε ^ (1 / 8 : ℝ)
  modulusJets : ∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖tubeJet B.T μ i k q s y t‖ ≤
    K * B.ε * (1 + Real.log ‖y‖) ^ P * ‖y‖ ^ (-1 - i : ℝ) + B.ε ^ (15 / 8 : ℝ) * ‖y‖ ^ (-i : ℝ)
      + if q = 0 then 0 else B.ε ^ (17 / 8 - q : ℝ) * (‖y‖ ^ (-2 - i : ℝ) + if i = 0 then 1 else B.ε * ‖y‖ ^ (1 - i : ℝ))
  material : ∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) B.R, HasDerivWithinAt (fun τ ↦ B.point τ s y) (B.Y (B.point τ s y) τ) (Icc 0 B.T) τ ∧
    B.θ (B.point τ s y) τ = derivWithin (B.Θ s y) (Icc 0 B.T) τ
  alongDrift : ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < B.R → |phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (B.tangent t s)| ≤ K * (B.ε + B.c * ‖y‖)
  residual : ∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n (uncurry (rescaledResidual B.c B.T B.V)) (univ ×ˢ Icc 0 B.T) (x, t)‖ ≤ B.ε ^ 10

end GPFilament

end
