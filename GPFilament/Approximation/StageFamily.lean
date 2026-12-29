/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.ParamJet
public import GPFilament.Approximation.EllipticSplit

/-! # Families of stages: the data of the iteration for a family of initial curves (A11)

The parameter `p` lies in an open convex set `V`. The curves and the fields in the tube are families over `[0, T] × V`, so the estimates for a general convex set of parameters apply. For the fields in space
the derivatives in the parameter are bounded in the norms of a single stage. The member of a family at one parameter is a stage in the sense of `StageData.lean`. -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A11: the fixed data of the iteration for a family of initial curves. The scales and the number of turns do not depend on the parameter; the slow state, its chart and the forcing do. -/
structure SettingFamily (P : Type) where
  (ε T ϱ δ : ℝ)
  (u r : ℝ → ℝ × P → ℝ² × ℝ)
  (gᵤ : ℝ → ℝ × P → ℝ)
  (lamᵤ : ℝ × P → ℝ)
  (n : ℤ)

/-- The fixed data for one parameter. -/
def SettingFamily.member {P : Type} (S : SettingFamily P) (p : P) : StageSetting :=
  ⟨S.ε, S.T, S.ϱ, S.δ, fun s t ↦ S.u s (t, p), fun s t ↦ S.r s (t, p), fun s t ↦ S.gᵤ s (t, p), fun t ↦ S.lamᵤ (t, p), S.n⟩

/-- The quotient of the slow and the fast time. -/
def SettingFamily.c {P : Type} (S : SettingFamily P) : ℝ := S.ε * |Real.log S.ε| / √2
/-- The radius of the tube in the variables of the core. -/
def SettingFamily.R {P : Type} (S : SettingFamily P) : ℝ := 5 * S.ϱ / (4 * S.ε)

/-- A11: the data of one stage for a family of initial curves. -/
structure StageFamily (P : Type) where
  (z D : ℝ → ℝ × P → ℝ² × ℝ)
  (g : ℝ → ℝ × P → ℝ)
  (lam : ℝ × P → ℝ)
  (α β a b : P → ℝ³ → ℝ → ℝ)
  (Θ : ℝ × (ℝ × P) → ℝ² → ℂ)
  (U : P → ℝ³ → ℝ → ℂ)
  (χ : P → ℝ³ → ℝ → ℝ)

/-- The stage for one parameter. -/
def StageFamily.member {P : Type} (X : StageFamily P) (p : P) : StageData :=
  ⟨fun s t ↦ X.z s (t, p), fun s t ↦ X.D s (t, p), fun s t ↦ X.g s (t, p), fun t ↦ X.lam (t, p), X.α p, X.β p, X.a p, X.b p, fun v y ↦ X.Θ (v.1, (v.2, p)) y, X.U p, X.χ p⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A11: the properties of the fixed data of a family: those of `IsStageSetting` for each parameter, and the bounds for the derivatives in all variables, also in the parameter. -/
structure IsSettingFamily (V : Set P) (L T₀ r₀ ρ₁ : ℝ) (N : ℕ → ℝ) (b : ℝ → Background) (m : ℕ) (G : ℝ) (S : SettingFamily P) : Prop where
  member : ∀ p ∈ V, IsStageSetting L T₀ r₀ ρ₁ N b m G (S.member p)
  small : IsBoundedFamily 60 (fun _ ↦ r₀ / 2) (Icc 0 T₀ ×ˢ V) S.u
  slow : IsBoundedFamily m N (Icc 0 T₀ ×ˢ V) S.u
  forcing : IsBoundedFamily m (fun _ ↦ S.ε * G) (Icc 0 T₀ ×ˢ V) S.r

/-- The curves and the turned frames of a family of stages. -/
def familyGeometry (L : ℝ) (b : ℝ → Background) (S : SettingFamily P) (X : StageFamily P) : ℝ → ℝ × P → ℝ³ × ℝ³ × ℝ³ := turnedGeometry L S.n (fun v ↦ b (S.c * v.1)) X.z X.g X.lam

/-- A11: `Φ`, `βₐ` is the relative phase of the curves of a family of stages, one choice for all parameters, with bounds of all orders up to `m` in all variables. -/
def IsFamilyPhase (V : Set P) (L ρ₀ : ℝ) (b : ℝ → Background) (C₀ : ℕ → ℝ) (S : SettingFamily P) (m : ℕ) (X : StageFamily P) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (βₐ : ℝ → ℝ × P → ℝ) : Prop :=
  let 𝒢 := familyGeometry L b S X
  IsRelativePhase L ρ₀ (Icc 0 S.T ×ˢ V) (fun s v ↦ (𝒢 s v).1) (fun s v ↦ (𝒢 s v).2.1) (fun s v ↦ (𝒢 s v).2.2) Φ βₐ ∧
    ∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) (Icc 0 S.T ×ˢ V) X.lam (fun s v ↦ (𝒢 s v).1) (fun s v ↦ (𝒢 s v).2.1) (fun s v ↦ (𝒢 s v).2.2) Φ βₐ

/-- A11: the bounds of the curves, the outer factors and the corrections of a family of stages, for derivatives up to the order `m` in all variables. -/
structure IsFamilyBase (w : ℝ → ℝ) (V : Set P) (L r₀ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → Background)
    (S : SettingFamily P) (m : ℕ) (G A : ℝ) (X : StageFamily P) : Prop where
  base : ∀ p ∈ V, IsStageBase w L r₀ ρ₁ 𝔾 b (S.member p) m G A (X.member p)
  near : let h : ℝ → ℝ × P → ℝ² × ℝ := fun s v ↦ X.z s v - S.u s (S.c * v.1, v.2)
    IsBoundedFamily m (fun _ ↦ S.ε ^ (5 / 4 : ℝ) * G) (Icc 0 S.T ×ˢ V) h ∧ IsBoundedFamily m (fun _ ↦ S.c * S.ε ^ (5 / 4 : ℝ) * G) (Icc 0 S.T ×ˢ V) (fun s v ↦ derivWithin (fun τ ↦ h s (τ, v.2)) (Icc 0 S.T) v.1)
  rest : IsBoundedFamily m (fun _ ↦ S.ε * A * G) (Icc 0 S.T ×ˢ V) X.D
  outer : (IsSmoothSlabFamily V S.T X.α ∧ IsSmoothSlabFamily V S.T X.β) ∧ ∀ k, 1 ≤ k → k ≤ m → ∀ z ∈ V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
    ‖iteratedFDerivWithin ℝ k (fun z : P × ℝ³ × ℝ ↦ X.α z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 S.T) z‖ ≤ S.ε ^ (5 / 4 : ℝ) * G
  correction : IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R X.Θ

/-- A11: a family of stages. Every member is a stage in the sense of `IsStage`; the fields are smooth in all variables; the wave, the residual in the tube and its imaginary part have the bounds of a stage for the
derivatives in the parameter too, with one phase and one set of constants for the family. -/
structure IsStageFamily {w : ℝ → ℝ} (hw : IsVortexProfile w) (V : Set P) (L r₀ ρ₀ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → Background) (C₀ : ℕ → ℝ)
    (S : SettingFamily P) (m : ℕ) (G A : ℝ) (X : StageFamily P) : Prop extends IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X where
  member : ∀ p ∈ V, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ (S.member p) m G A (X.member p)
  field : (ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ X.U z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 (S.c * S.T)) ∧ IsSmoothSlabFamily V (S.c * S.T) X.χ) ∧
    ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (S.c * S.T), X.U p x t = 0 → ∀ᶠ z in 𝓝[V ×ˢ univ ×ˢ Icc 0 (S.c * S.T)] (p, x, t), X.χ z.1 z.2.1 z.2.2 = 1
  wave : let H₂ : P → ℝ³ → ℝ → ℝ := fun p x τ ↦ (cutResidual S.ε (S.c * S.T) (X.χ p) (X.U p) x (S.c * τ)).im
    let F : P → ℝ³ → ℝ → ℝ := fun p x τ ↦ cutSource S.ε (S.c * S.T) (X.χ p) (X.U p) x (S.c * τ)
    ∃ B β₀ : ℝ, 0 ≤ B ∧ B ≤ S.ε ^ 2 * G ∧ B ≤ A * G ∧ 0 ≤ β₀ ∧ β₀ ≤ S.ε ^ 2 * G ∧ β₀ * B ≤ S.ε ^ 3 * A * G ∧ OnJets V m X.β (HasSlabBound S.T m β₀) ∧
      (∀ f ∈ ({F, H₂, X.a, X.b} : Set (P → ℝ³ → ℝ → ℝ)), IsSmoothSlabFamily V S.T f) ∧ IsOuterWaveFamily V m S.ε S.T m A B (S.ε * A * G) F H₂ X.a X.b
  tube : ∃ (Φ : ℝ → ℝ × P → ℝ² → ℝ) (βₐ : ℝ → ℝ × P → ℝ), IsFamilyPhase V L ρ₀ b C₀ S m X Φ βₐ ∧
    (∀ p ∈ V, IsStageField hw L b (S.member p) (X.member p) (fun s τ ↦ Φ s (τ, p)) (fun s τ ↦ βₐ s (τ, p)) (X.U p)) ∧
    IsFieldSymbol w m (S.ε ^ 2 * A * G) (-1) 0 (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ matchingCutoff 8 y *
      fieldResidual hw L b (S.member v.2.2) (X.member v.2.2) (fun s τ ↦ Φ s (τ, v.2.2)) (fun s τ ↦ βₐ s (τ, v.2.2)) (X.U v.2.2) (v.1, v.2.1) y) ∧
    ∃ A' : ℝ, 0 ≤ A' ∧ A' ≤ 1 ∧ S.ε ^ 2 * A' ≤ A ∧ IsSymbol m (S.ε ^ 4 * A' * G) 2 (univ ×ˢ (Icc 0 S.T ×ˢ V)) (Metric.ball 0 S.R)
      (fun v y ↦ (cutResidual S.ε (S.c * S.T) (X.χ v.2.2) (X.U v.2.2) (stagePoint L b (S.member v.2.2) (X.member v.2.2) (v.1, v.2.1) y) (S.c * v.2.1)).im)

theorem member_geometry (L : ℝ) (b : ℝ → Background) (S : SettingFamily P) (X : StageFamily P) (p : P) (s τ : ℝ) :
    stageGeometry L b (S.member p) (X.member p) s τ = familyGeometry L b S X s (τ, p) := rfl

end GPFilament

end
