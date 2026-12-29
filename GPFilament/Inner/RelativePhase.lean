/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhasePrepared

/-! # A periodic relative phase for a bounded tube family -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament

open RelativePhase PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 650000 in
/-- I1. A single integer turn gives a real periodic phase and axis lift, and
the same construction satisfies the estimates at every available order. -/
theorem relative_phase {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∃ M' C : ℕ → ℝ, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      K.Nonempty → Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L 7 M m K lam γ e₁ e₂ →
      ∃ (n : ℤ) (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ),
        let f₁ := fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s
        let f₂ := fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s
        IsRelativePhase L ρ₀ K γ f₁ f₂ Φ β ∧
          ∀ N, IsTubeFamily L (N+7) M m K lam γ e₁ e₂ →
            IsTubeFamily L (N+7) M' m K lam γ f₁ f₂ ∧
              IsPhaseBounded L ρ₀ N (C N) K lam γ f₁ f₂ Φ β := by
  obtain ⟨ρ,hρ,hPrepare,hBounds⟩ := prepare_relative_phase (P := P) hL hm M
  obtain ⟨B,hB,hwind⟩ := hBounds 0
  let D := max 1 B
  let M' := turnedBounds D M
  obtain ⟨σ,hσ,hTurn,hQuant⟩ := prepare_relative_phase (P := P) hL hm M'
  choose C hC hCquant using hQuant
  refine ⟨σ,hσ,M',C,?_⟩
  intro K lam γ e₁ e₂ hKn hK hu hf
  let S : Set (ℝ × P) := univ ×ˢ K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hData := hPrepare hK hu hf
  obtain ⟨v,hv⟩ := hKn
  obtain ⟨β₀,hβ₀,he₀,_⟩ := lift_unit_phase (convex_univ.prod hK) hS
    (show (0,v) ∈ S from ⟨mem_univ _,hv⟩) hData.smooth hData.unit
  obtain ⟨n,hn⟩ := periodic_lift_jump hK hu ⟨v,hv⟩ hβ₀.continuousOn (fun w hw s ↦ by
    rw [he₀ (s+L,w) ⟨mem_univ _,hw⟩,he₀ (s,w) ⟨mem_univ _,hw⟩]
    exact axisValue_periodic hf hw ρ s)
  have hβBound := (hwind hK hu hf hData).2 hβ₀ he₀
  have hnB : |turnFrequency L n| ≤ D :=
    (winding_frequency_bound hL hu hβ₀ hv (by simpa only [zero_add] using hn v hv 0)
      (fun p hp ↦ by simpa only [norm_iteratedFDerivWithin_zero] using hβBound.bound 0 le_rfl p hp)).trans
      (le_max_right _ _)
  let f₁ (s : ℝ) (v : P) := (turnFrame L n (e₁ · v) (e₂ · v)).1 s
  let f₂ (s : ℝ) (v : P) := (turnFrame L n (e₁ · v) (e₂ · v)).2 s
  let α (s : ℝ) := turnFrequency L n*s
  let β (s : ℝ) (v : P) := β₀ (s,v)+α s
  let j (s : ℝ) (v : P) (z : ℝ²) := phaseJet L (lam v) (γ · v) (f₁ · v) (f₂ · v) s z
  let R (s : ℝ) (v : P) (z : ℝ²) := tubeRemainder L lam γ f₁ f₂ (s,v) z
  let Φ (s : ℝ) (v : P) (z : ℝ²) := β s v + j s v z + R s v z
  have hF : IsTubeFamily L 7 M' m K lam γ f₁ f₂ := turn_tube_family hL (le_max_left _ _) hnB hu hf
  have hd := hTurn hK hu hF
  have hα : ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ α p.1) S :=
    (contDiffOn_const (c := turnFrequency L n)).mul contDiff_fst.contDiffOn
  have hβ : ContDiffOn ℝ ∞ (uncurry β) S := hβ₀.add hα
  have heβ : EqOn (unitExp ∘ uncurry β) (tubeAxis L σ lam γ f₁ f₂) S := by
    intro p hp
    have hOld (z : ℝ²) (hz : z ∈ puncturedDisc ρ) :
        Tendsto (fun t : ℝ ↦ correctedPhase L (lam p.2)
          (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 (t • z)) (𝓝[>] 0)
          (𝓝 (tubeAxis L ρ lam γ e₁ e₂ p)) := hData.limit p hp z hz
    have hNew (z : ℝ²) (hz : z ∈ puncturedDisc σ) :
        Tendsto (fun t : ℝ ↦ correctedPhase L (lam p.2) (γ · p.2)
          (turnFrame L n (e₁ · p.2) (e₂ · p.2)).1
          (turnFrame L n (e₁ · p.2) (e₂ · p.2)).2 p.1 (t • z)) (𝓝[>] 0)
          (𝓝 (tubeAxis L σ lam γ f₁ f₂ p)) := hd.limit p hp z hz
    have H := axis_turn hL (hf.framed p.2 hp.2).pos hρ hσ n
      (c := fun t ↦ γ t p.2) (e₁ := fun t ↦ e₁ t p.2) (e₂ := fun t ↦ e₂ t p.2) (s := p.1)
      (b := tubeAxis L ρ lam γ e₁ e₂ p) (b' := tubeAxis L σ lam γ f₁ f₂ p) hOld hNew
    change unitExp (β₀ p + α p.1) = tubeAxis L σ lam γ f₁ f₂ p
    rw [H,unitExp_add,he₀ p hp,mul_comm]
  refine ⟨n,Φ,β,⟨?_,?_,hβ⟩,?_⟩
  · intro v hv s z hz hzσ
    have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
    have H := loopPhase_corrected (L := L) (lam := lam v) (γ · v) (f₁ · v) (f₂ · v) s hz
    have hb' : unitExp (β s v) = tubeAxis L σ lam γ f₁ f₂ (s,v) := heβ hp
    have he : correctedPhase L (lam v) (γ · v) (f₁ · v) (f₂ · v) s z =
        unitExp (β s v) * unitExp (R s v z) := by
      rw [hb']
      exact hd.representation (s,v) hp z ⟨hz,hzσ⟩
    rw [H,he]
    change polarUnit z * (unitExp (β s v) * unitExp (R s v z) * unitExp (j s v z)) =
      polarUnit z * unitExp (β s v+j s v z+R s v z)
    simp only [unitExp_add]
    ring
  · intro v hv s
    have hp : β (s+L) v = β s v := by
      change β₀ (s+L,v) + turnFrequency L n*(s+L) = β₀ (s,v) + turnFrequency L n*s
      rw [turnAngle_shift hL]
      linarith [hn v hv s]
    obtain ⟨h₀,h₁,h₂⟩ := hF.periodic v hv
    refine ⟨hp,fun z _ _ ↦ ?_⟩
    change β (s+L) v+j (s+L) v z+R (s+L) v z = β s v+j s v z+R s v z
    rw [hp,show j (s+L) v z = j s v z from phaseJet_periodic h₀ h₁ h₂ z s,
      show R (s+L) v z = R s v z from radialRemainder_periodic hF hv z s]
  · intro N ht
    have hF' : IsTubeFamily L (N+7) M' m K lam γ f₁ f₂ := turn_tube_family hL (le_max_left _ _) hnB hu ht
    obtain ⟨hr,hb'⟩ := hCquant N hK hu hF' hd
    have hb := hb' hβ heβ
    refine ⟨hF',⟨?_,?_⟩⟩
    · intro k hk hkN p hp
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [← norm_iteratedFDerivWithin_fderivWithin hS hp]
      exact hb.bound j (by omega) p hp
    · refine hr.congr fun s v _ z _ _ ↦ ?_
      change (β s v + j s v z + R s v z) - β s v - j s v z = R s v z
      ring

end GPFilament
