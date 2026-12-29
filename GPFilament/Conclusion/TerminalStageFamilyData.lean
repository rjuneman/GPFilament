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

/-! # Physical smoothness and orientation of the terminal family -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1500000 in
theorem physical_stage_data {L T₀ m₀ ρ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀)
    {V : Set P} {S : SettingFamily P} {X : StageFamily P} {b : ℝ → Background}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ} {M : ℕ → ℝ} {n : ℕ}
    (hc : 0 < S.c) (hcT : S.c*S.T = T₀)
    (hu : StageResidualFamily.Smooth V (S.c*S.T) X.U)
    (hα : IsSmoothSlabFamily V S.T X.α) :
    let K := Icc 0 S.T ×ˢ V
    let γ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).1
    let e₁ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).2.1
    let e₂ (s : ℝ) (q : ℝ × P) := (familyGeometry L b S X s q).2.2
    IsTubeFamily L n M m₀ K X.lam γ e₁ e₂ → IsRelativePhase L ρ K γ e₁ e₂ Φ βₐ →
    let D (p : P) := stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ βₐ s (τ,p))
    IsSmoothStageFamily V T₀ D ∧
      ∀ p ∈ V, IsConstantSpeedFamily L T₀ (D p).Γ ∧
        IsOrientedNormalFrame L T₀ (D p).Γ (D p).e₁ (D p).e₂ ∧
        (∀ t ∈ Icc 0 T₀, Periodic ((D p).β · t) L) ∧
        ∀ t ∈ Icc 0 T₀, IsFramedCurve (X.lam (t/S.c,p)) ((D p).Γ · t) ((D p).e₁ · t) ((D p).e₂ · t) := by
  intro K γ e₁ e₂ hTube hPhase D
  have ht (t : ℝ) (ht : t ∈ Icc 0 T₀) : t/S.c ∈ Icc 0 S.T :=
    FarResidual.div_mem hc (hcT.symm ▸ ht)
  let A (z : P × ℝ × ℝ) : ℝ × (ℝ × P) := (z.2.1,(z.2.2/S.c,z.1))
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hAm : MapsTo A (V ×ˢ (univ : Set ℝ) ×ˢ Icc 0 T₀) (univ ×ˢ K) :=
    fun z hz ↦ ⟨mem_univ _,ht _ hz.2.2,hz.1⟩
  let B (z : ℝ × (ℝ × P)) : ℝ³ × (ℝ × P) := (γ z.1 z.2,z.2)
  have hB : ContDiffOn ℝ ∞ B (univ ×ˢ K) :=
    hTube.curve.smooth.prodMk contDiff_snd.contDiffOn
  have hBm : MapsTo B (univ ×ˢ K) (univ ×ˢ K) := fun _ hz ↦ ⟨mem_univ _,hz.2⟩
  have hα' : StageResidualFamily.Smooth V S.T X.α := hα
  have hβs := hPhase.smooth_axis.add ((StageResidualFamily.smooth_ambient hα').comp hB hBm)
  have hU : ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (D z.1).U z.2.1 z.2.2)
      (V ×ˢ univ ×ˢ Icc 0 T₀) := by
    change ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ X.U z.1 z.2.1 z.2.2) _
    rw [← hcT]
    exact hu
  let G (z : ℝ × (ℝ × P)) := (γ z.1 z.2,e₁ z.1 z.2,e₂ z.1 z.2,
    βₐ z.1 z.2 + X.α z.2.2 (γ z.1 z.2) z.2.1)
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ K) :=
    hTube.curve.smooth.prodMk (hTube.fst.smooth.prodMk (hTube.snd.smooth.prodMk hβs))
  refine ⟨⟨hU,?_⟩,?_⟩
  · change ContDiffOn ℝ ∞ (G ∘ A) (V ×ˢ univ ×ˢ Icc 0 T₀)
    exact hG.comp hA.contDiffOn hAm
  intro p hp
  have hF (t : ℝ) (ht₀ : t ∈ Icc 0 T₀) := hTube.framed (t/S.c,p) ⟨ht t ht₀,hp⟩
  have hP (t : ℝ) (ht₀ : t ∈ Icc 0 T₀) := hTube.periodic (t/S.c,p) ⟨ht t ht₀,hp⟩
  have hSlice {f : ℝ → ℝ × P → ℝ³}
      (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) :
      ContDiffOn ℝ ∞ (uncurry fun s t ↦ f s (t/S.c,p)) (univ ×ˢ Icc 0 T₀) := by
    let F (z : ℝ × ℝ) := (z.1,(z.2/S.c,p))
    have hF' : ContDiff ℝ ∞ F := by unfold F; fun_prop
    exact hf.comp hF'.contDiffOn (fun z hz ↦ ⟨hz.1,ht z.2 hz.2,hp⟩)
  have hSpeed (t : ℝ) (ht₀ : t ∈ Icc 0 T₀) (s : ℝ) :
      ‖deriv ((D p).Γ · t) s‖ = X.lam (t/S.c,p) := (hF t ht₀).speed s
  refine ⟨⟨⟨hSlice hTube.curve.smooth,fun t ht₀ ↦ (hP t ht₀).1,?_,?_⟩,?_⟩,
    ⟨⟨hSlice hTube.fst.smooth,hSlice hTube.snd.smooth⟩,fun t ht₀ ↦ (hP t ht₀).2,
      fun t ht₀ ↦ (hF t ht₀).orthonormal,?_⟩,?_,hF⟩
  · intro t ht₀
    change InjOn (γ · (t/S.c,p)) (Ico 0 L)
    exact InnerField.chord_injective hL hm₀ (c := fun a ↦ γ a (t/S.c,p))
      (hP t ht₀).1 (hTube.chord (t/S.c,p) ⟨ht t ht₀,hp⟩)
  · intro t ht₀ s
    exact norm_ne_zero_iff.mp ((hSpeed t ht₀ s).trans_ne (hF t ht₀).pos.ne')
  · intro t ht₀ s
    exact (hSpeed t ht₀ s).trans (hSpeed t ht₀ 0).symm
  · intro t ht₀ s
    rw [hSpeed t ht₀ s]
    exact (hF t ht₀).cross_eq s
  · intro t ht₀ s
    change βₐ (s+L) (t/S.c,p) + X.α p (γ (s+L) (t/S.c,p)) (t/S.c) =
      βₐ s (t/S.c,p) + X.α p (γ s (t/S.c,p)) (t/S.c)
    have hγ : γ (s+L) (t/S.c,p) = γ s (t/S.c,p) := (hP t ht₀).1 s
    rw [(hPhase.periodic (t/S.c,p) ⟨ht t ht₀,hp⟩ s).1,hγ]

end GPFilament.TerminalStageFamily

end
