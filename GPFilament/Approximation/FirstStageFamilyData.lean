/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
public import GPFilament.Approximation.StageFamily
public import GPFilament.Approximation.StageResidualFamilyJets
public import GPFilament.Conclusion.StageTerminal
import GPFilament.Approximation.StageResidualFamilyGlue
import GPFilament.Approximation.InnerResidualFamily

/-! # Physical smoothness and orientation of the first-stage family -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.FirstStageFamily

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Put the axis phase of the first field into the terminal coordinates. -/
def terminalData (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (βₐ : ℝ → ℝ × P → ℝ)
    (W : P → ℝ³ → ℝ → ℂ) (α : P → ℝ³ → ℝ → ℝ) (p : P) : TerminalStage where
  U := W p
  Γ s t := γ s (t,p)
  e₁ s t := e₁ s (t,p)
  e₂ s t := e₂ s (t,p)
  β s t := βₐ s (t,p) + α p (γ s (t,p)) t

set_option maxHeartbeats 1500000 in
/-- The first field and its axis phase determine smooth, oriented terminal data. -/
theorem physical_data {L T₀ m₀ ρ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀)
    {V : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ}
    {W : P → ℝ³ → ℝ → ℂ} {α : P → ℝ³ → ℝ → ℝ} {M : ℕ → ℝ} {n : ℕ}
    (hu : StageResidualFamily.Smooth V T₀ W) (hα : IsSmoothSlabFamily V T₀ α) :
    let K := Icc 0 T₀ ×ˢ V
    IsTubeFamily L n M m₀ K lam γ e₁ e₂ → IsRelativePhase L ρ K γ e₁ e₂ Φ βₐ →
    let D (p : P) := terminalData γ e₁ e₂ βₐ W α p
    IsSmoothStageFamily V T₀ D ∧
      ∀ p ∈ V, IsConstantSpeedFamily L T₀ (D p).Γ ∧
        IsOrientedNormalFrame L T₀ (D p).Γ (D p).e₁ (D p).e₂ ∧
        ∀ t ∈ Icc 0 T₀, Periodic ((D p).β · t) L := by
  intro K hTube hPhase D
  let A (z : P × ℝ × ℝ) : ℝ × (ℝ × P) := (z.2.1,(z.2.2,z.1))
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hAm : MapsTo A (V ×ˢ (univ : Set ℝ) ×ˢ Icc 0 T₀) (univ ×ˢ K) :=
    fun z hz ↦ ⟨mem_univ _,hz.2.2,hz.1⟩
  let B (z : ℝ × (ℝ × P)) : ℝ³ × (ℝ × P) := (γ z.1 z.2,z.2)
  have hB : ContDiffOn ℝ ∞ B (univ ×ˢ K) :=
    hTube.curve.smooth.prodMk contDiff_snd.contDiffOn
  have hBm : MapsTo B (univ ×ˢ K) (univ ×ˢ K) := fun _ hz ↦ ⟨mem_univ _,hz.2⟩
  have hα' : StageResidualFamily.Smooth V T₀ α := hα
  have hβs := hPhase.smooth_axis.add ((StageResidualFamily.smooth_ambient hα').comp hB hBm)
  let G (z : ℝ × (ℝ × P)) := (γ z.1 z.2,e₁ z.1 z.2,e₂ z.1 z.2,
    βₐ z.1 z.2 + α z.2.2 (γ z.1 z.2) z.2.1)
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ K) :=
    hTube.curve.smooth.prodMk (hTube.fst.smooth.prodMk (hTube.snd.smooth.prodMk hβs))
  refine ⟨⟨hu,?_⟩,?_⟩
  · change ContDiffOn ℝ ∞ (G ∘ A) (V ×ˢ univ ×ˢ Icc 0 T₀)
    exact hG.comp hA.contDiffOn hAm
  intro p hp
  have hF (t : ℝ) (ht₀ : t ∈ Icc 0 T₀) := hTube.framed (t,p) ⟨ht₀,hp⟩
  have hP (t : ℝ) (ht₀ : t ∈ Icc 0 T₀) := hTube.periodic (t,p) ⟨ht₀,hp⟩
  have hSlice {f : ℝ → ℝ × P → ℝ³}
      (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) :
      ContDiffOn ℝ ∞ (uncurry fun s t ↦ f s (t,p)) (univ ×ˢ Icc 0 T₀) := by
    let F (z : ℝ × ℝ) := (z.1,(z.2,p))
    have hF' : ContDiff ℝ ∞ F := by unfold F; fun_prop
    exact hf.comp hF'.contDiffOn (fun z hz ↦ ⟨hz.1,hz.2,hp⟩)
  have hSpeed (t : ℝ) (ht₀ : t ∈ Icc 0 T₀) (s : ℝ) :
      ‖deriv ((D p).Γ · t) s‖ = lam (t,p) := (hF t ht₀).speed s
  refine ⟨⟨⟨hSlice hTube.curve.smooth,fun t ht₀ ↦ (hP t ht₀).1,?_,?_⟩,?_⟩,
    ⟨⟨hSlice hTube.fst.smooth,hSlice hTube.snd.smooth⟩,fun t ht₀ ↦ (hP t ht₀).2,
      fun t ht₀ ↦ (hF t ht₀).orthonormal,?_⟩,?_⟩
  · intro t ht₀
    change InjOn (γ · (t,p)) (Ico 0 L)
    exact InnerField.chord_injective hL hm₀ (c := fun a ↦ γ a (t,p))
      (hP t ht₀).1 (hTube.chord (t,p) ⟨ht₀,hp⟩)
  · intro t ht₀ s
    exact norm_ne_zero_iff.mp ((hSpeed t ht₀ s).trans_ne (hF t ht₀).pos.ne')
  · intro t ht₀ s
    exact (hSpeed t ht₀ s).trans (hSpeed t ht₀ 0).symm
  · intro t ht₀ s
    rw [hSpeed t ht₀ s]
    exact (hF t ht₀).cross_eq s
  · intro t ht₀ s
    change βₐ (s+L) (t,p) + α p (γ (s+L) (t,p)) (t) =
      βₐ s (t,p) + α p (γ s (t,p)) (t)
    have hγ : γ (s+L) (t,p) = γ s (t,p) := (hP t ht₀).1 s
    rw [(hPhase.periodic (t,p) ⟨ht₀,hp⟩ s).1,hγ]

end GPFilament.FirstStageFamily

end
