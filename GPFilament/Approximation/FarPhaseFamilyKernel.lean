/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilyCurve

/-! # Directional kernel bounds on product domains -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem shiftedCurve_bounds {S₀ : Set Q} {u : Q} {C D A ε σ : ℝ} {n : ℕ}
    (hKu : UniqueDiffOn ℝ S₀) (hI : S₀ ⊆ closure (interior S₀))
    {γ g : ℝ → Q → ℝ³}
    (hγ : CurveJets n S₀ u γ C D) (hg : CurveJets n S₀ u g A (ε*A))
    (hA : A ≤ 1) (hε : 0 ≤ ε) (hσ : σ ∈ Icc (0:ℝ) 1)
    {W : Set ℝ³} (hW : IsOpen W) (s : ℝ) :
    DirectionalBounds n (W ×ˢ S₀) (0,u)
      (fun z ↦ γ s z.2+σ • g s z.2) (fun _ ↦ C+1) (fun _ ↦ D+ε) ∧
    DirectionalBounds n (W ×ˢ S₀) (0,u)
      (fun z ↦ tangent γ s z.2+σ • tangent g s z.2) (fun _ ↦ C+1) (fun _ ↦ D+ε) := by
  have hS := hW.uniqueDiffOn.prod hKu
  obtain ⟨hγ₀,hγ₁⟩ := hγ.frozen hKu hI hW s
  obtain ⟨hg₀,hg₁⟩ := hg.frozen hKu hI hW s
  have hb : |σ| *A ≤ 1 := (mul_le_of_le_one_left hg.position.nonneg
    (by simpa only [abs_of_nonneg hσ.1] using hσ.2)).trans hA
  have hd : |σ| *(ε*A) ≤ ε := by
    calc
      _ = ε*(|σ| *A) := by ring
      _ ≤ ε := mul_le_of_le_one_right hε hb
  exact ⟨(hγ₀.add hS (hg₀.smul σ hS)).mono (fun _ _ ↦ add_le_add_right hb _)
      (fun _ _ ↦ add_le_add_right hd _),
    (hγ₁.add hS (hg₁.smul σ hS)).mono (fun _ _ ↦ add_le_add_right hb _)
      (fun _ _ ↦ add_le_add_right hd _)⟩

theorem tailData_bounds {n : ℕ} {S : Set (ℝ³ × Q)} {u : Q} (hS : UniqueDiffOn ℝ S)
    {B D μ : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hμ : μ ∈ Icc 0 ((4*B)⁻¹))
    (hX : ∀ p ∈ S, p.1 ∈ scaledAnnulus) {c : ℝ³ × Q → ℝ³}
    (hc : DirectionalBounds n S (0,u) c (fun _ ↦ B) (fun _ ↦ D)) :
    DirectionalBounds n S (0,u) (fun z ↦ (z.1,μ,c z)) (fun _ ↦ max (5/4) B) (fun _ ↦ D) ∧
    MapsTo (fun z ↦ (z.1,μ,c z)) S (tailBox B) := by
  let X := ContinuousLinearMap.fst ℝ ℝ³ Q
  have hX' : DirectionalBounds n S (0,u) X (fun _ ↦ 5/4) (fun _ ↦ 0) := by
    have H := DirectionalBounds.linear (n := n) (u := ((0,u):ℝ³ × Q)) X hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ Q).trans (by norm_num : (1:ℝ) ≤ 5/4))
      (fun p hp ↦ (hX p hp).2.le)
    simpa [X] using H
  have hμB : ‖μ‖ ≤ B := by
    rw [Real.norm_of_nonneg hμ.1]
    have h : (4*B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact hμ.2.trans (h.trans hB)
  refine ⟨(hX'.pair hS ((DirectionalBounds.const (n := n) (u := ((0,u):ℝ³ × Q)) μ hS).pair hS hc)).mono
    (fun _ _ ↦ max_le_max le_rfl (max_le hμB le_rfl))
    (fun _ _ ↦ max_le hD (max_le hD le_rfl)),?_⟩
  intro z hz
  have h := hc.value.bound 0 (Nat.zero_le _) z hz
  rw [norm_iteratedFDerivWithin_zero] at h
  exact ⟨⟨mem_closedBall_zero_iff.mpr (hX z hz).2.le,
    fun hi ↦ (not_lt_of_ge (hX z hz).1.le) (mem_ball_zero_iff.mp hi)⟩,
    hμ,mem_closedBall_zero_iff.mpr h⟩

theorem directional_tail_model {n : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {K : TailData → ℝ³} (hK : ContDiffOn ℝ ∞ K tailDomain)
    (hj : ∃ C ≥ 0, ∀ {S : Set (ℝ³ × Q)} {f : ℝ³ × Q → TailData},
      UniqueDiffOn ℝ S → MapsTo f S (tailBox B) → PhaseKernel.JetBound n S f (max (5/4) B) →
        PhaseKernel.JetBound n S (K ∘ f) C ∧ PhaseKernel.JetBound n S (fderiv ℝ K ∘ f) C) :
    ∃ C ≥ 0, ∀ {S : Set (ℝ³ × Q)} {u : Q} {D μ : ℝ} {c : ℝ³ × Q → ℝ³},
      UniqueDiffOn ℝ S → 0 ≤ D → μ ∈ Icc 0 ((4*B)⁻¹) →
      (∀ p ∈ S, p.1 ∈ scaledAnnulus) →
      DirectionalBounds n S (0,u) c (fun _ ↦ B) (fun _ ↦ D) →
      DirectionalBounds n S (0,u) (fun z ↦ K (z.1,μ,c z)) (fun _ ↦ C) (fun _ ↦ C*D) := by
  obtain ⟨C,hC,h⟩ := hj
  let I : (TailData →L[ℝ] ℝ³) →L[ℝ] TailData →L[ℝ] ℝ³ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ³)
  let E := max C (‖I‖*(2:ℝ)^n*C)
  refine ⟨E,hC.trans (le_max_left _ _),?_⟩
  intro S u D μ c hS hD hμ hX hc
  obtain ⟨hf,hm⟩ := tailData_bounds hS hB hD hμ hX hc
  obtain ⟨hv,hd⟩ := h hS hm ⟨by positivity,hf.value.smooth,hf.value.bound⟩
  exact (hf.smoothMap tailDomain_open hS hK (fun _ hx ↦ tailBox_subset (B := B) (by linarith) (hm hx))
    (Bounds.ofJetBound hv) (Bounds.ofJetBound hd)).mono (fun _ _ ↦ le_max_left _ _)
      (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) hD)


end GPFilament.FarPhaseFamily
