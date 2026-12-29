/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCurve
public import GPFilament.Inner.RelativePhase
public import GPFilament.Approximation.CycleGeometry
import GPFilament.Approximation.CycleChart

/-! # Uniform charts and a single relative phase for all derivative orders -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel CurveStep ChartForcing ModulationTime RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem phase_geometry {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ a ∈ Icc (0:ℝ) 1, ∀ q, |q| ≤ c₀ → IsBackgroundPath L T R 𝔞 a q b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ,
      ∃ (M C : ℕ → ℝ) (ρₘ : ℝ), 0 < ρₘ ∧ ∀ ρ₀ ∈ Ioc 0 ρₘ,
      ∀ {a q : ℝ} {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ},
        a ∈ Icc 0 1 → |q| ≤ c₀ → IsGraphFamily L r (Icc 0 T) u →
        IsChartFamily L ρ₁ (Icc 0 T) b u g lam → (∀ j, IsBoundedFamily j N (Icc 0 T) u) →
        ∃ (n : ℤ) (Φ : ℝ → ℝ → ℝ² → ℝ) (β : ℝ → ℝ → ℝ),
          let G := turnedGeometry L n b u g lam
          let γ := fun s t ↦ (G s t).1
          let e₁ := fun s t ↦ (G s t).2.1
          let e₂ := fun s t ↦ (G s t).2.2
          IsRelativePhase L ρ₀ (Icc 0 T) γ e₁ e₂ Φ β ∧
          (∀ j, IsTubeFamily L j M m₀ (Icc 0 T) lam γ e₁ e₂) ∧
          ∀ j, IsPhaseBounded L ρ₀ j (C j) (Icc 0 T) lam γ e₁ e₂ Φ β := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ :=
    GPFilament.Cycle.unturned_chart_controls (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose D hD hBg using fun i ↦ GPFilament.Cycle.fast_background hT hb hc₀ (i+1)
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  let N' (j : ℕ) := max (D j) (orderBound N (j+9))
  obtain ⟨M,_,hGeometry⟩ := hChart N'
  have hL : 0 < L := Fact.out
  obtain ⟨ρₘ,hρₘ,M',C,hPhase⟩ := relative_phase (P := ℝ) hL hm₀ M
  refine ⟨M',C,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀ a q u g lam ha hq hu hg hN
  let K := Icc 0 T
  have hK := uniqueDiffOn_Icc hT
  have hConv := convex_Icc (𝕜 := ℝ) (0:ℝ) T
  let G := chartGeometry L b u g lam
  let γ := fun s t ↦ (G s t).1
  let e₁ := fun s t ↦ (G s t).2.1.1
  let e₂ := fun s t ↦ (G s t).2.1.2
  have hBack (j : ℕ) : IsBackgroundFamily L R 𝔞 a q (j+1) (N' j) K b := by
    obtain ⟨hS,hJ,hC⟩ := (hBg j zero_lt_one le_rfl (one_mul T) ha hq).1
    refine ⟨?_,?_,?_⟩
    · simpa only [one_mul] using hS
    · simpa only [one_mul] using finite_family_mono hJ le_rfl (fun _ _ ↦ le_max_left _ _)
    · simpa only [one_mul] using finite_family_mono hC le_rfl (fun _ _ ↦ le_max_left _ _)
  have hUt (j : ℕ) : IsBoundedFamily (j+9) (fun _ ↦ N' j) K u :=
    family_of_jet ((family_orderBound (hN (j+9))).mono (le_max_right _ _))
  have hGeom (j : ℕ) : IsTubeFamily L j M m₀ K lam γ e₁ e₂ :=
    (hGeometry (c := 1) hT ha hq hu hg (fun i _ ↦ hBack i) (fun i _ ↦ hUt i)).1
  obtain ⟨n,Φ,β,hΦ,hΦb⟩ := hPhase (show K.Nonempty from ⟨0,⟨le_rfl,hT.le⟩⟩) hConv hK (hGeom 7)
  refine ⟨n,Φ,β,?_⟩
  let f₁ (s t : ℝ) := (turnFrame L n (e₁ · t) (e₂ · t)).1 s
  let f₂ (s t : ℝ) := (turnFrame L n (e₁ · t) (e₂ · t)).2 s
  change IsRelativePhase L ρ₀ K γ f₁ f₂ Φ β ∧
    (∀ j, IsTubeFamily L j M' m₀ K lam γ f₁ f₂) ∧
    ∀ j, IsPhaseBounded L ρ₀ j (C j) K lam γ f₁ f₂ Φ β
  refine ⟨⟨fun t ht s z hz hr ↦ hΦ.phase t ht s z hz (hr.trans_le hρ₀.2),
    fun t ht s ↦ ⟨(hΦ.periodic t ht s).1,fun z hz hr ↦
      (hΦ.periodic t ht s).2 z hz (hr.trans_le hρ₀.2)⟩,hΦ.smooth_axis⟩,?_ ,?_⟩
  · intro j
    exact PhaseKernel.IsTubeFamily.of_le (hΦb j (hGeom (j+7))).1 (by omega)
  · intro j
    have H := (hΦb j (hGeom (j+7))).2
    exact ⟨H.axis,H.rest.shrink hρ₀.2⟩

end GPFilament.FirstApproximation
