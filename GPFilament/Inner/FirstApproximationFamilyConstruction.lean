/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationFamilyAssembly
public import GPFilament.Approximation.SeedCurveFamilyForcing

/-! # Defect, area, and cutoff of the chosen family -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve
open ProfileUpdate FarSource CurveStep TubeComparison FirstApproximationFamily FarPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_defect_area {w : ℝ → ℝ} {L ε δ T m₀ : ℝ} [Fact (0 < L)]
    {V : Set P} {M : ℕ → ℝ} {b : ℝ → Background} {u : ℝ → ℝ × P → ℝ² × ℝ}
    {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ} {n : ℤ}
    (ho : IsOpen V) (hT : 0 < T) (hε : 0 < ε) (hε₁ : ε < 1)
    (hSlice : ∀ p ∈ V,
      IsConstantSpeedFamily L T (fun s t ↦
        (chartGeometry L b (fun s t ↦ u s (t,p)) (fun s t ↦ g s (t,p)) (fun t ↦ lam (t,p)) s t).1) ∧
      EqOn (physicalDefect w L ε (δ/ε) T n b (fun s t ↦ u s (t,p))
        (fun s t ↦ g s (t,p)) (fun t ↦ lam (t,p))) 0 (univ ×ˢ Icc 0 T)) :
    let Γ := turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u g lam
    let γ := fun s v ↦ (Γ s v).1
    let e₁ := fun s v ↦ (Γ s v).2.1
    let e₂ := fun s v ↦ (Γ s v).2.2
    IsTubeFamily L 0 M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂ →
    (∀ v ∈ uSet (Icc 0 T ×ˢ V), tubeDefect w L ε (δ/ε) T V lam γ e₁ e₂ v = 0) ∧
    (∀ p ∈ V, ∃ A, ∀ t ∈ Icc 0 T, vectorArea L (γ · (t,p)) = A) := by
  intro Γ γ e₁ e₂ hTube
  constructor
  · intro v hv
    have h := tubeDefect_family_slice (w := w) (L := L) (ε := ε) (R₁ := δ/ε)
      hT ho.uniqueDiffOn (b := b) (u := u) (g := g) (lam := lam) (n := n) hTube.curve.smooth v hv
    exact h.trans ((hSlice v.2.2 hv.2.2).2 ⟨mem_univ _,hv.2.1⟩)
  · intro p hp
    refine ⟨vectorArea L (γ · (0,p)),?_⟩
    have hs : IsConstantSpeedFamily L T (fun s t ↦ γ s (t,p)) := (hSlice p hp).1
    have he (t : ℝ) (ht : t ∈ Icc 0 T) : speed (fun s t ↦ γ s (t,p)) t = lam (t,p) :=
      (hTube.framed (t,p) ⟨ht,hp⟩).speed 0
    exact area_of_zero_defect (L := L) (δ := δ) (w := w) (ε := ε)
      (γ := fun s t ↦ γ s (t,p)) (e₁ := fun s t ↦ e₁ s (t,p)) (e₂ := fun s t ↦ e₂ s (t,p))
      hT hε hε₁ hs
      (fun t ht ↦ by rw [he t ht]; exact hTube.framed (t,p) ⟨ht,hp⟩)
      (fun t ht s ↦ by
        rw [he t ht]
        change physicalDefect w L ε (δ/ε) T n b (fun s t ↦ u s (t,p))
          (fun s t ↦ g s (t,p)) (fun t ↦ lam (t,p)) (s,t) = 0
        exact (hSlice p hp).2 ⟨mem_univ s,ht⟩)

theorem one_family_cutoff {L T ϱ m₀ : ℝ} {V : Set P} {M : ℕ → ℝ}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {lam : ℝ × P → ℝ} {Z : ℕ → ℝ}
    (hL : 0 < L) (hTube : IsTubeFamily L 0 M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂)
    (hZ : ∀ j, ∃ ζ : P → Field,
      (∀ p ∈ V, IsWaveCutoff L T ϱ (fun s t ↦ γ s (t,p))
        (fun s t ↦ e₁ s (t,p)) (fun s t ↦ e₂ s (t,p)) (ζ p)) ∧
      Bounds j (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase ζ)) (fun _ ↦ Z j) ∧
      ∀ v ∈ Icc 0 T ×ˢ V, IsTubeRadius L (γ · v) ϱ) :
    ∃ ζ : P → Field,
      (∀ p ∈ V, IsWaveCutoff L T ϱ (fun s t ↦ γ s (t,p))
        (fun s t ↦ e₁ s (t,p)) (fun s t ↦ e₂ s (t,p)) (ζ p)) ∧
      ∀ j, Bounds j (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase ζ)) (fun _ ↦ Z j) := by
  obtain ⟨ζ,hζ,_,hRad⟩ := hZ 0
  refine ⟨ζ,hζ,fun j ↦ ?_⟩
  obtain ⟨ζ',hζ',hb',_⟩ := hZ j
  exact hb'.congr (fun z hz ↦ (hζ z.2.2 hz.2.2).eqOn hL (hζ' z.2.2 hz.2.2)
    (fun t ht ↦ hTube.framed (t,z.2.2) ⟨ht,hz.2.2⟩)
    (fun t ht ↦ (hTube.periodic (t,z.2.2) ⟨ht,hz.2.2⟩).1)
    (fun t ht ↦ hRad (t,z.2.2) ⟨ht,hz.2.2⟩)
    (show (z.1,z.2.1) ∈ FarSource.slab T from ⟨mem_univ _,hz.2.1⟩))

end GPFilament.FirstApproximationFamily
