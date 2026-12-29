/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.MotionTaylorState
import GPFilament.Curve.CurveMapInput
import GPFilament.Phase.Quantitative

/-! # Background bounds and spatial smallness on the time slab -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ModulationTime

open CurveMap MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem background_jet_smooth {L T R 𝔞 δ₀ 𝔠₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 δ₀ 𝔠₀ b) (δ 𝔠 : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ backgroundJet (b p.2) δ 𝔠 p.1) (Slab T) := by
  let y := backgroundPath0 hT hb + parameterPath δ 𝔠
  exact (contDiff_snd.comp_contDiffOn (inputModel.symm.contDiff.comp_contDiffOn
    (pathSpace.smooth y))).congr (fun p hp ↦ (congrArg Prod.snd
      (backgroundPath_decode hT hb δ 𝔠 p.1 p.2 hp.2)).symm)

theorem background_family {L T R 𝔞 δ₀ 𝔠₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 δ₀ 𝔠₀ b) (n : ℕ) :
    ∃ B ≥ 0, IsBackgroundFamily L R 𝔞 δ₀ 𝔠₀ n B (Icc 0 T) b := by
  obtain ⟨J,hJ,hjet⟩ := compact_family hT n
    (f := fun s t ↦ backgroundJet (b t) δ₀ 𝔠₀ s) (background_jet_smooth hT hb δ₀ 𝔠₀)
    (backgroundFamily_periodic fun t ht ↦ (hb.slice t ht).1)
  obtain ⟨Q,hQ,hcurve⟩ := compact_family hT n (f := fun s t ↦ (b t).c s) hb.smooth.fst
    (fun t ht ↦ (hb.slice t ht).1.loop.periodic)
  exact ⟨max J Q,hJ.trans (le_max_left _ _),hb.slice,
    family_of_jet ((jet_of_family hJ hjet).mono (le_max_left _ _)),
    family_of_jet ((jet_of_family hQ hcurve).mono (le_max_right _ _))⟩

theorem backgrounds_rescaled {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) (hc₀ : 0 ≤ c₀)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (n : ℕ) : ∃ B ≥ 0, ∀ {δ 𝔠 c T' : ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ →
      0 < c → c ≤ 1 → c*T' = T →
      IsBackgroundFamily L R 𝔞 δ 𝔠 n B (Icc 0 T') (fun τ ↦ b (c*τ)) := by
  obtain ⟨B,hB,hbg⟩ := background_family hT
    (hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa using hc₀)) n
  let M := max 1 c₀
  refine ⟨B+M,by positivity,?_⟩
  intro δ 𝔠 c T' hδ h𝔠 hc hc₁ he
  have hT' := positive hc hT he
  let Q : BackgroundJet := (0,δ,𝔠)
  have hQ : ‖Q‖ ≤ M := by
    change max ‖(0 : Fin 11 → Fin 6 → ℝ³)‖ (max |δ| |𝔠|) ≤ M
    rw [norm_zero,abs_of_nonneg hδ.1]
    exact max_le (by positivity) (max_le_max hδ.2 h𝔠)
  have hjet : IsBoundedFamily n (fun _ ↦ B+M) (Icc 0 T) (fun s t ↦ backgroundJet (b t) δ 𝔠 s) := by
    refine family_of_jet ((((jet_of_family hB hbg.jet).add ((JetBound.const Q).mono hQ) (unique hT))).congr ?_)
    intro p _
    change backgroundJet (b p.2) δ 𝔠 p.1 = backgroundJet (b p.2) 0 0 p.1 + Q
    simp [backgroundJet,Q]
  exact ⟨fun τ hτ ↦ (hb δ hδ 𝔠 h𝔠).slice _ (mul_mem hc he hτ),
    family_rescale hT hT' hc hc₁ he (by positivity) hjet,
    family_of_jet ((jet_of_family hB (family_rescale hT hT' hc hc₁ he hB hbg.curve)).mono
      (le_add_of_nonneg_right (by positivity)))⟩

theorem graph_path_small {L r T : ℝ} {z : ℝ → ℝ → ℝ² × ℝ}
    (hs : ContDiffOn ℝ ∞ (uncurry z) (Slab T)) (hg : IsGraphFamily L r (Icc 0 T) z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ s i, i ≤ 3 → ‖iteratedDeriv i (fun s ↦ (z s t).1) s‖ < r) ∧ |(z 0 t).2| < r := by
  simpa only [one_smul,one_mul] using
    state_small hs (fun t ht ↦ (hg t ht).2.2) 1 (by norm_num) ht

end GPFilament.ModulationTime
