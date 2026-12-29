/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyRotation
import GPFilament.Inner.RelativePhaseTurn

/-! # A common envelope for the turned geometry and its rates -/

@[expose] public noncomputable section

open Set Function

namespace GPFilament.FirstStageFamily

open PhaseKernel CurveStep RelativePhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The orderwise envelope depends on the raw and turned geometry bounds. -/
def turnedEnvelope (M M' : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (M' j) (max (M j) (rotationBound j (max 1 (M 1 + M' 1)) ℝ³ * orderBound M j))

/-- The relative rotation is controlled at order one, uniformly in its winding number. -/
theorem turned_rates {L a m₀ m₁ : ℝ} {M M' : ℕ → ℝ}
    {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³} {n : ℤ} {k : ℕ}
    (hK : UniqueDiffOn ℝ K) (hne : K.Nonempty)
    (hraw : IsTubeFamily L (max 1 k) M m₀ K lam γ e₁ e₂) :
    let E₁ (s : ℝ) (v : Q) := (turnFrame L n (e₁ · v) (e₂ · v)).1 s
    let E₂ (s : ℝ) (v : Q) := (turnFrame L n (e₁ · v) (e₂ · v)).2 s
    IsTubeFamily L (k+2) M' m₁ K lam γ E₁ E₂ →
    (∀ e : Q, ‖e‖ ≤ 1 →
      IsBoundedFamily k M K (familyDirectionalRate K a e γ) ∧
      IsBoundedFamily k M K (familyDirectionalRate K a e e₁) ∧
      IsBoundedFamily k M K (familyDirectionalRate K a e e₂)) →
    IsTubeFamily L (k+2) (turnedEnvelope M M') m₁ K lam γ E₁ E₂ ∧
    ∀ e : Q, ‖e‖ ≤ 1 →
      IsBoundedFamily k (turnedEnvelope M M') K (familyDirectionalRate K a e γ) ∧
      IsBoundedFamily k (turnedEnvelope M M') K (familyDirectionalRate K a e E₁) ∧
      IsBoundedFamily k (turnedEnvelope M M') K (familyDirectionalRate K a e E₂) := by
  intro E₁ E₂ hturn hr
  let D := max 1 (M 1 + M' 1)
  have hc₀ : IsTubeFamily L 1 M (min m₀ m₁) K lam γ e₁ e₂ := by
    have H := IsTubeFamily.of_le hraw (le_max_left 1 k)
    exact ⟨H.framed,H.periodic,fun v hv s l hl ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg l)).trans
        (H.chord v hv s l hl),H.curve,H.fst,H.snd⟩
  have hc₁ : IsTubeFamily L 1 M' (min m₀ m₁) K lam γ E₁ E₂ := by
    have H := IsTubeFamily.of_le hturn (by omega : 1 ≤ k+2)
    exact ⟨H.framed,H.periodic,fun v hv s l hl ↦
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg l)).trans
        (H.chord v hv s l hl),H.curve,H.fst,H.snd⟩
  have hn : |turnFrequency L n| ≤ D :=
    (turn_bound_of_families hK hne hc₀ hc₁).trans (le_max_right _ _)
  have mono {F : ℝ → Q → ℝ³} {j : ℕ} {B : ℕ → ℝ} (h : IsBoundedFamily j B K F)
      (hB : ∀ i, B i ≤ turnedEnvelope M M' i) : IsBoundedFamily j (turnedEnvelope M M') K F :=
    ⟨h.smooth,fun i hi x hx ↦ (h.bound i hi x hx).trans (hB i)⟩
  have hM' (i : ℕ) : M' i ≤ turnedEnvelope M M' i := le_max_left _ _
  refine ⟨⟨hturn.framed,hturn.periodic,hturn.chord,mono hturn.curve hM',
    mono hturn.fst hM',mono hturn.snd hM'⟩,?_⟩
  intro e he
  obtain ⟨hγ,h₁,h₂⟩ := hr e he
  obtain ⟨H₁,H₂⟩ := family_turned_rate_bounds hK (le_max_left 1 (M 1+M' 1)) hn
    hraw.fst.smooth hraw.snd.smooth h₁ h₂
  exact ⟨mono hγ (fun _ ↦ (le_max_left _ _).trans (le_max_right _ _)),
    mono H₁ (fun _ ↦ (le_max_right _ _).trans (le_max_right _ _)),
    mono H₂ (fun _ ↦ (le_max_right _ _).trans (le_max_right _ _))⟩

end GPFilament.FirstStageFamily

end
