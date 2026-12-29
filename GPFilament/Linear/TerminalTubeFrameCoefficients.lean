/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeFrameModels
import GPFilament.Approximation.InnerFieldFrameBounds
import GPFilament.Approximation.ModulationTime
import GPFilament.Inner.RelativePhaseFamily

/-! # Slow curvature and matching coefficients, with the single leading logarithm -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate MotionTaylor InnerField ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2600000 in
theorem slow_frame_coefficients {L m₀ : ℝ} [Fact (0 < L)] (hm₀ : 0 < m₀)
    (n : ℕ) (M : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∀ {T T' c ε : ℝ} {ell : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³},
      0 < T → 0 < T' → 0 < c → c*T' = T → 0 < ε → 1 ≤ |Real.log ε| →
      IsTubeFamily L 4 M m₀ (Icc 0 T') ell γ e₁ e₂ →
      TimeJets T univ (n+3) (fun s t ↦ γ s (t/c)) A A A →
      TimeJets T univ n (fun s t ↦ e₁ s (t/c)) A A A →
      TimeJets T univ n (fun s t ↦ e₂ s (t/c)) A A A →
      let k (s t : ℝ) := frameCurvature ell γ e₁ e₂ (s,t/c)
      let b (s t : ℝ) := frameDrift L ε ell γ e₁ e₂ (s,t/c)
      TimeJets T univ n k B B B ∧
        TimeJets T univ n b (B * |Real.log ε|) (B * |Real.log ε|) (B * |Real.log ε|) := by
  obtain ⟨F,hF,hLoop⟩ := finite_part_slow_jets (L := L) hm₀ n M hA
  let D := max A F
  have hD : 0 ≤ D := hA.trans (le_max_left _ _)
  let O : Set FrameData := InnerField.frameDomain
  let K : Set FrameData := closedBall 0 D ∩ {p | m₀ ≤ ‖p.1‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
  have hKO : K ⊆ O := fun p hp ↦ hm₀.trans_le hp.2
  obtain ⟨C,hC,hModel⟩ := compose_time_model (H := ℝ) frameDomain_open hK hKO
    (curvatureModel_smooth.prodMk (driftModel_smooth (Fact.out : 0 < L))) n hD
  let R := ‖InnerField.rotation‖
  let B := (1+R)*C
  have hR : 0 ≤ R := norm_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCB : C ≤ B := by dsimp [B]; nlinarith only [mul_nonneg hR hC]
  refine ⟨B,hB,?_⟩
  intro T T' c ε ell γ e₁ e₂ hT hT' hc hcT hε hlog hTube hγ he₁ he₂ k b
  let Γ (s t : ℝ) := γ s (t/c)
  let E₁ (s t : ℝ) := e₁ s (t/c)
  let E₂ (s t : ℝ) := e₂ s (t/c)
  let N (s t : ℝ) := loopField L (γ · (t/c)) s
  let u (s t : ℝ) : FrameData := (deriv (Γ · t) s, deriv (deriv (Γ · t)) s, E₁ s t, E₂ s t, N s t)
  have hγ₁ := timeJets_spatial_iterate (k := 1) (n := n) hT (hγ.of_le_order (by omega))
  have hγ₂ := timeJets_spatial_iterate (k := 2) (n := n) hT (hγ.of_le_order (by omega))
  have hN := hLoop hT hT' hc hcT hTube hγ
  have hU₀ := hγ₁.pair (hγ₂.pair (he₁.pair (he₂.pair hN hT uniqueDiffOn_univ)
    hT uniqueDiffOn_univ) hT uniqueDiffOn_univ) hT uniqueDiffOn_univ
  have hU : TimeJets T univ n u D D D := by
    simpa only [D, ← max_assoc, max_self, iteratedDeriv_one, iteratedDeriv_succ' (n := 1)] using hU₀
  have huK : MapsTo (uncurry u) (uSet (Icc 0 T)) K := by
    intro p hp
    have hτ := ModulationTime.div_mem hc hcT hp.2
    refine ⟨(hU.value p.2 hp.2).mapsTo_ball hp.1, ?_⟩
    change m₀ ≤ ‖deriv (Γ · p.2) p.1‖
    rw [(hTube.framed _ hτ).speed]
    exact chord_speed_lower (Fact.out : 0 < L) hTube hτ p.1
  have H := hModel hT uniqueDiffOn_univ huK hU
  have hK₁ := H.map hT uniqueDiffOn_univ (fst ℝ ℝ² ℝ²)
  let a := -(Real.log ε)
  let L₁ : ℝ² × ℝ² →L[ℝ] ℝ² := snd ℝ ℝ² ℝ² + a • (rotation.comp (fst ℝ ℝ² ℝ²))
  have hLa : ‖L₁‖ ≤ (1+R) * |Real.log ε| := by
    have ha : ‖a‖ = |Real.log ε| := by simp [a,Real.norm_eq_abs]
    calc
      _ ≤ ‖snd ℝ ℝ² ℝ²‖ + ‖a‖ * ‖rotation.comp (fst ℝ ℝ² ℝ²)‖ := by
        have hmul := norm_smul_le a (InnerField.rotation.comp (fst ℝ ℝ² ℝ²))
        exact (norm_add_le _ _).trans (add_le_add le_rfl hmul)
      _ ≤ 1 + |Real.log ε| * R := by
        rw [ha]
        refine add_le_add (norm_snd_le ..) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        exact (rotation.opNorm_comp_le _).trans (mul_le_of_le_one_right hR (norm_fst_le ..))
      _ ≤ _ := by nlinarith only [hlog]
  have hK₂ := H.map hT uniqueDiffOn_univ L₁
  have hkEq (s t : ℝ) (ht : t ∈ Icc 0 T) : k s t = curvatureModel (u s t) := by
    have hτ := ModulationTime.div_mem hc hcT ht
    unfold k frameCurvature normalCurvature curvatureModel
    dsimp only [u, Γ, E₁, E₂]
    rw [(hTube.framed _ hτ).speed]
  have hbEq (s t : ℝ) (ht : t ∈ Icc 0 T) :
      b s t = L₁ (curvatureModel (u s t),driftModel L (u s t)) := by
    have hτ := ModulationTime.div_mem hc hcT ht
    have hEll := (hTube.framed _ hτ).pos
    change Real.log (L * ell (t/c) / ε) • rotPlane (k s t) +
      normalComponents (e₁ · (t/c)) (e₂ · (t/c)) s (N s t) = _
    rw [hkEq s t ht, Real.log_div (mul_pos (Fact.out : 0 < L) hEll).ne' hε.ne']
    unfold L₁ driftModel
    change _ = _ + a • rotation (curvatureModel (u s t))
    dsimp only [u, Γ, N, E₁, E₂]
    rw [(hTube.framed _ hτ).speed]
    change (Real.log (L * ell (t/c)) - Real.log ε) • rotation (curvatureModel (u s t)) +
      normalComponents (e₁ · (t/c)) (e₂ · (t/c)) s (N s t) =
      Real.log (L * ell (t/c)) • rotation (curvatureModel (u s t)) +
        normalComponents (e₁ · (t/c)) (e₂ · (t/c)) s (N s t) +
        a • rotation (curvatureModel (u s t))
    rw [sub_smul]
    dsimp only [a]
    rw [neg_smul]
    abel
  have h₁ : ‖fst ℝ ℝ² ℝ²‖ * C ≤ B :=
    (mul_le_of_le_one_left hC (norm_fst_le ..)).trans hCB
  have h₂ : ‖L₁‖ * C ≤ B * |Real.log ε| :=
    (mul_le_mul_of_nonneg_right hLa hC).trans_eq (by dsimp only [B]; ring)
  refine ⟨?_,?_⟩
  · have H' := hK₁.mono h₁ h₁ h₁
    have he (s : ℝ) : EqOn (k s) (fun t ↦ curvatureModel (u s t)) (Icc 0 T) := hkEq s
    have hRate (s t : ℝ) (ht : t ∈ Icc 0 T) :
        timeRate T k s t = timeRate T (fun s t ↦ curvatureModel (u s t)) s t :=
      derivWithin_congr (he s) (he s ht)
    exact ⟨H'.smooth.congr (fun p hp ↦ he p.1 hp.2),
      fun t ht ↦ (H'.value t ht).congr (fun s _ ↦ he s ht),
      fun t ht ↦ (H'.rate t ht).congr (fun s _ ↦ hRate s t ht),
      fun t ht ↦ (H'.accel t ht).congr (fun s _ ↦ derivWithin_congr (hRate s) (hRate s t ht))⟩
  · have H' := hK₂.mono h₂ h₂ h₂
    have he (s : ℝ) : EqOn (b s) (fun t ↦ L₁ (curvatureModel (u s t),driftModel L (u s t)))
        (Icc 0 T) := hbEq s
    have hRate (s t : ℝ) (ht : t ∈ Icc 0 T) :
        timeRate T b s t = timeRate T (fun s t ↦ L₁ (curvatureModel (u s t),driftModel L (u s t))) s t :=
      derivWithin_congr (he s) (he s ht)
    exact ⟨H'.smooth.congr (fun p hp ↦ he p.1 hp.2),
      fun t ht ↦ (H'.value t ht).congr (fun s _ ↦ he s ht),
      fun t ht ↦ (H'.rate t ht).congr (fun s _ ↦ hRate s t ht),
      fun t ht ↦ (H'.accel t ht).congr (fun s _ ↦ derivWithin_congr (hRate s) (hRate s t ht))⟩

end GPFilament.TerminalTube
