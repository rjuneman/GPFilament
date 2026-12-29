/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Modulation
public import GPFilament.Approximation.InnerField
public import GPFilament.Approximation.OuterWave
public import GPFilament.Approximation.CutSource

/-! # Fixed data and inductive bounds for a stage of the approximation -/

@[expose] public section

open Set Filter Function GLSolvability
open scoped ContDiff Topology

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A7: the data of the iteration that stay fixed: the parameter `ε`, the length `T` of the fast time interval, the radius `ϱ` of the tube, the matching radius `δ`, the slow state `u` with its
tangential component and speed, the slow forcing `r`, and the number `n` of turns of the frame. The time of `u` and `r` is `t = c τ`. -/
structure StageSetting where
  (ε T ϱ δ : ℝ)
  (u r : ℝ → ℝ → ℝ² × ℝ)
  (gᵤ : ℝ → ℝ → ℝ)
  (lamᵤ : ℝ → ℝ)
  (n : ℤ)

/-- The quotient of the slow and the fast time. -/
def StageSetting.c (S : StageSetting) : ℝ := S.ε * |Real.log S.ε| / √2
/-- The radius of the tube in the variables of the core. -/
def StageSetting.R (S : StageSetting) : ℝ := 5 * S.ϱ / (4 * S.ε)

/-- A7: the data of one stage: the state `z` of the curve with its tangential component and speed, the outer factor `exp (iα - β)`, the wave `a`, `b` that is computed but not yet inserted, the sum `Θ` of
the inner corrections, the rest `D` of the chart defect, the field `U` and the cutoff `χ` at the core. The time of `U` and `χ` is `t = c τ`, that of the other data is `τ`. -/
structure StageData where
  (z D : ℝ → ℝ → ℝ² × ℝ)
  (g : ℝ → ℝ → ℝ)
  (lam : ℝ → ℝ)
  (α β a b : ℝ³ → ℝ → ℝ)
  (Θ : ℝ × ℝ → ℝ² → ℂ)
  (U : ℝ³ → ℝ → ℂ)
  (χ : ℝ³ → ℝ → ℝ)

/-- The curve and the turned frame of a family of states over the background `b`. -/
def turnedGeometry {P : Type} (L : ℝ) (n : ℤ) (b : P → Background) [NormedAddCommGroup P] [NormedSpace ℝ P] (z : ℝ → P → ℝ² × ℝ) (g : ℝ → P → ℝ) (lam : P → ℝ) (s : ℝ) (v : P) : ℝ³ × ℝ³ × ℝ³ :=
  let G := chartGeometry L b z g lam
  let f := turnFrame L n (fun s ↦ (G s v).2.1.1) (fun s ↦ (G s v).2.1.2)
  ((G s v).1, f.1 s, f.2 s)

/-- A7: the properties of the fixed data. The numbers `N k` bound the slow state, `G` bounds the logarithms. The bounds hold for derivatives up to the order `m`. -/
structure IsStageSetting (L T₀ r₀ ρ₁ : ℝ) (N : ℕ → ℝ) (b : ℝ → Background) (m : ℕ) (G : ℝ) (S : StageSetting) : Prop where
  scale : 0 < S.ε ∧ S.ε ≤ 1 / 3 ∧ 0 < S.T ∧ S.c * S.T = T₀ ∧ 0 < S.ϱ ∧ 5 * S.ϱ / 4 ≤ S.δ
  logs : 1 ≤ G ∧ |Real.log S.ε| ≤ G ∧ S.ε * (1 + S.T) ≤ G ∧ Real.log (2 + S.T) ≤ G ∧ Real.log S.R ≤ G ∧ 1 ≤ G * S.ϱ ∧ S.ε * G ≤ 1
  graph : IsGraphFamily L r₀ (Icc 0 T₀) S.u ∧ IsChartFamily L ρ₁ (Icc 0 T₀) b S.u S.gᵤ S.lamᵤ
  small : IsBoundedFamily 60 (fun _ ↦ r₀ / 2) (Icc 0 T₀) S.u
  slow : IsBoundedFamily m N (Icc 0 T₀) S.u
  forcing : IsBoundedFamily m (fun _ ↦ S.ε * G) (Icc 0 T₀) S.r ∧ ∀ t ∈ Icc 0 T₀, Periodic (S.r · t) L ∧ ∀ s, (S.r s t).2 = (S.r 0 t).2

/-- The curve and the turned frame of a stage. -/
def stageGeometry (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) : ℝ → ℝ → ℝ³ × ℝ³ × ℝ³ := turnedGeometry L S.n (fun τ ↦ b (S.c * τ)) X.z X.g X.lam

/-- The point of the tube of a stage with the coordinates `v = (s, τ)` and `y`, in the variables of the core. -/
def stagePoint (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (v : ℝ × ℝ) (y : ℝ²) : ℝ³ :=
  let 𝒢 := stageGeometry L b S X
  tubePoint (fun s ↦ (𝒢 s v.2).1) (fun s ↦ (𝒢 s v.2).2.1) (fun s ↦ (𝒢 s v.2).2.2) v.1 (S.ε • y)

/-- The exponent of the field of a stage in the tube: that of the inner field and the outer factor. -/
def stageExponent (w : ℝ → ℝ) (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (v : ℝ × ℝ) (y : ℝ²) : ℂ :=
  innerExponent w S.ε S.R Φ βₐ v y + (Complex.I * X.α (stagePoint L b S X v y) v.2 - X.β (stagePoint L b S X v y) v.2)

/-- The correction of the profile of a stage: the first correction and the sum of the later ones. -/
def stageCorrection {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (v : ℝ × ℝ) (y : ℝ²) : ℂ :=
  let 𝒢 := stageGeometry L b S X
  cutProfile S.R (innerCorrection hw L S.ε (S.δ / S.ε) X.lam (fun s τ ↦ (𝒢 s τ).1) (fun s τ ↦ (𝒢 s τ).2.1) (fun s τ ↦ (𝒢 s τ).2.2)) v y + X.Θ v y

/-- A7: `Φ`, `βₐ` is the relative phase of the curve of a stage, with bounds of all orders up to `m`, so that the order may be lowered. -/
def IsStagePhase (L ρ₀ : ℝ) (b : ℝ → Background) (C₀ : ℕ → ℝ) (S : StageSetting) (m : ℕ) (X : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) : Prop :=
  let 𝒢 := stageGeometry L b S X
  IsRelativePhase L ρ₀ (Icc 0 S.T) (fun s τ ↦ (𝒢 s τ).1) (fun s τ ↦ (𝒢 s τ).2.1) (fun s τ ↦ (𝒢 s τ).2.2) Φ βₐ ∧
    ∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) (Icc 0 S.T) X.lam (fun s τ ↦ (𝒢 s τ).1) (fun s τ ↦ (𝒢 s τ).2.1) (fun s τ ↦ (𝒢 s τ).2.2) Φ βₐ

/-- A7: `U` is the field of a stage in its tube. The time of `U` is `t = c τ`. -/
def IsStageField {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) : Prop :=
  ∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T, ∀ y ∈ Metric.ball 0 S.R,
    U (stagePoint L b S X v y) (S.c * v.2) = Complex.exp (stageExponent w L b S X Φ βₐ v y) * innerFactor w (stageCorrection hw L b S X v) y

/-- The residual of the field `U` in the tube of a stage, divided by the exponential factors. -/
def fieldResidual {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) (v : ℝ × ℝ) (y : ℝ²) : ℂ :=
  gpResidual S.ε (S.c * S.T) U (stagePoint L b S X v y) (S.c * v.2) / Complex.exp (stageExponent w L b S X Φ βₐ v y + logPart w (stageCorrection hw L b S X v) y)

/-- A7: the properties of the curve, the outer factor and the corrections of a stage. The wave has the size `A`. All bounds hold for derivatives up to the order `m` in the point and the fast time. -/
structure IsStageBase (w : ℝ → ℝ) (L r₀ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → Background)
    (S : StageSetting) (m : ℕ) (G A : ℝ) (X : StageData) : Prop where
  chart : IsGraphFamily L r₀ (Icc 0 S.T) X.z ∧ IsChartFamily L ρ₁ (Icc 0 S.T) (fun τ ↦ b (S.c * τ)) X.z X.g X.lam
  start : ∀ s, X.z s 0 = S.u s 0
  near : let h : ℝ → ℝ → ℝ² × ℝ := fun s τ ↦ X.z s τ - S.u s (S.c * τ)
    IsBoundedFamily m (fun _ ↦ S.ε ^ (5 / 4 : ℝ) * G) (Icc 0 S.T) h ∧ IsBoundedFamily m (fun _ ↦ S.c * S.ε ^ (5 / 4 : ℝ) * G) (Icc 0 S.T) (fun s ↦ derivWithin (h s) (Icc 0 S.T))
  rest : IsBoundedFamily m (fun _ ↦ S.ε * A * G) (Icc 0 S.T) X.D ∧ ∀ τ ∈ Icc 0 S.T, Periodic (X.D · τ) L ∧ (∀ s, (X.D s τ).2 = (X.D 0 τ).2) ∧ ∀ s,
    chartDefect L S.c |Real.log S.ε|⁻¹ (coreConstant w (S.δ / S.ε)) S.T 𝔾 b X.z X.g X.lam X.α s τ = S.r s (S.c * τ) + X.D s τ
  outer : (ContDiffOn ℝ ∞ (uncurry X.α) (univ ×ˢ Icc 0 S.T) ∧ ContDiffOn ℝ ∞ (uncurry X.β) (univ ×ˢ Icc 0 S.T)) ∧
    ∀ k, 1 ≤ k → k ≤ m → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 S.T, ‖iteratedFDerivWithin ℝ k (uncurry X.α) (univ ×ˢ Icc 0 S.T) p‖ ≤ S.ε ^ (5 / 4 : ℝ) * G
  correction : (∀ v, X.Θ v 0 = 0) ∧ (∀ s τ y, X.Θ (s + L, τ) y = X.Θ (s, τ) y) ∧ (∀ v y, 15 / 32 * S.R ≤ ‖y‖ → X.Θ v y = 0) ∧ IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 S.T) S.R X.Θ

/-- A7: the properties of a stage, in the form in which the next step uses them. -/
structure IsStage {w : ℝ → ℝ} (hw : IsVortexProfile w) (L r₀ ρ₀ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → Background) (C₀ : ℕ → ℝ)
    (S : StageSetting) (m : ℕ) (G A : ℝ) (X : StageData) : Prop extends IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X where
  field : (ContDiffOn ℝ ∞ (uncurry X.U) (univ ×ˢ Icc 0 (S.c * S.T)) ∧ ContDiffOn ℝ ∞ (uncurry X.χ) (univ ×ˢ Icc 0 (S.c * S.T))) ∧
    ∀ x, ∀ t ∈ Icc 0 (S.c * S.T), X.U x t = 0 → ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (S.c * S.T)] (x, t), uncurry X.χ q = 1
  wave : let Γ : ℝ → ℝ → ℝ³ := fun s t ↦ (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
    let γ : ℝ → ℝ → ℝ³ := fun s τ ↦ (chartGeometry L (fun τ ↦ b (S.c * τ)) X.z X.g X.lam s τ).1
    let H₁ : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual S.ε (S.c * S.T) X.χ X.U x (S.c * τ)).re
    let H₂ : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual S.ε (S.c * S.T) X.χ X.U x (S.c * τ)).im
    let F : ℝ³ → ℝ → ℝ := fun x τ ↦ cutSource S.ε (S.c * S.T) X.χ X.U x (S.c * τ)
    IsExteriorField L S.T S.c (2 / 3 * S.ϱ) Γ γ X.α X.β X.χ X.U ∧ IsExteriorWave L S.T S.ε (3 / 4 * S.ϱ) Γ γ X.α X.β H₁ H₂ X.a ∧
      ∃ B β₀ : ℝ, 0 ≤ B ∧ B ≤ S.ε ^ 2 * G ∧ B ≤ A * G ∧ 0 ≤ β₀ ∧ β₀ ≤ S.ε ^ 2 * G ∧ β₀ * B ≤ S.ε ^ 3 * A * G ∧ HasSlabBound S.T m β₀ X.β ∧ IsOuterWave S.ε S.T m A B (S.ε * A * G) F H₂ X.a X.b
  tube : ∃ (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ), IsStagePhase L ρ₀ b C₀ S m X Φ βₐ ∧ IsStageField hw L b S X Φ βₐ X.U ∧
    (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T, ∀ y ∈ Metric.ball 0 S.R, X.χ (stagePoint L b S X v y) (S.c * v.2) = matchingCutoff 8 y) ∧
    IsFieldSymbol w m (S.ε ^ 2 * A * G) (-1) 0 (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ matchingCutoff 8 y * fieldResidual hw L b S X Φ βₐ X.U v y) ∧
    ∃ A' : ℝ, 0 ≤ A' ∧ A' ≤ 1 ∧ S.ε ^ 2 * A' ≤ A ∧
      IsSymbol m (S.ε ^ 4 * A' * G) 2 (univ ×ˢ Icc 0 S.T) (Metric.ball 0 S.R) (fun v y ↦ (cutResidual S.ε (S.c * S.T) X.χ X.U (stagePoint L b S X v y) (S.c * v.2)).im)

end GPFilament

end
