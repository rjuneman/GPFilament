/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleMotion

/-! # The uniform moving geometry used by the stage residual estimate -/

@[expose] public noncomputable section

open Set Function GLSolvability
open scoped ContDiff

namespace GPFilament.StageResidual

open PhaseKernel CurveStep GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Specialize the two-stage chart comparison to a single stage. A positive stage phase radius can be restricted to the common chart radius. -/
theorem geometry {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {S : StageSetting} {r₀ G A ρ₀ : ℝ} {C₀ : ℕ → ℝ} {n : ℕ} {X : StageData}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ},
        r₀ ≤ r → 0 < ρ₀ → 7 ≤ n →
        IsStageSetting L T₀ r₀ ρ₁ N b (n+10) G S →
        IsStageBase w L r₀ ρ₁ 𝔾 b S (n+10) G A X →
        IsStagePhase L ρ₀ b C₀ S (n+10) X Φ βₐ →
        let Γ := chartGeometry L b S.u S.gᵤ S.lamᵤ
        let γ (s t : ℝ) := (stageGeometry L b S X s t).1
        let e₁ (s t : ℝ) := (stageGeometry L b S X s t).2.1
        let e₂ (s t : ℝ) := (stageGeometry L b S X s t).2.2
        IsTubeFamily L n M m₀ (Icc 0 T₀) S.lamᵤ (fun s t ↦ (Γ s t).1)
          (fun s t ↦ (Γ s t).2.1.1) (fun s t ↦ (Γ s t).2.1.2) ∧
        IsTubeFamily L n M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ ∧
        (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³)),
          IsBoundedFamily n M (Icc 0 S.T) (physicalRate S.T S.c f)) ∧
        ∀ s, ∀ t ∈ Icc 0 S.T, ‖γ s t - (Γ s (S.c*t)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*G) := by
  obtain ⟨r, hr, m₀, hm₀, h⟩ := stage_motion hT₀ h𝔾 hb hc₀
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  obtain ⟨M,hM,ρmax,hρmax,hstage⟩ := h N
  refine ⟨M,hM,?_⟩
  intro S r₀ G A ρ₀ C₀ n X Φ βₐ hr₀ hρ hn hS hX hP
  let ρ' := min ρ₀ ρmax
  have hρ' : ρ' ∈ Ioc 0 ρmax := ⟨lt_min hρ hρmax,min_le_right _ _⟩
  have hP' : IsStagePhase L ρ' b (fun _ ↦ C₀ 0) S 0 X Φ βₐ := by
    have H := phase_restrict hP.1 (hP.2 0 (Nat.zero_le _)) (min_le_left ρ₀ ρmax) le_rfl
    refine ⟨H.1, fun k hk ↦ ?_⟩
    have he : k = 0 := by omega
    subst k
    exact H.2
  have h0 : IsBoundedFamily (n+10) (fun _ ↦ (0:ℝ)) (Icc 0 S.T)
      (fun _ _ ↦ (0 : ℝ² × ℝ)) := by
    refine ⟨contDiffOn_const,?_⟩
    intro k hk q hq
    exact (JetBound.const (N := n+10) (S := (univ : Set ℝ) ×ˢ Icc 0 S.T) (0 : ℝ² × ℝ)).bound k hk q hq |>.trans_eq (norm_zero)
  have hZ : IsBoundedFamily (n+10) (fun _ ↦ (0:ℝ)) (Icc 0 S.T) (X.z-X.z) := by
    rw [sub_self]
    exact h0
  have hZR : IsBoundedFamily (n+10) (fun _ ↦ S.c*0) (Icc 0 S.T)
      (fun s t ↦ derivWithin ((X.z-X.z) s) (Icc 0 S.T) t) := by
    simpa only [sub_self,Pi.zero_apply,derivWithin_zero,mul_zero] using h0
  have H := hstage (X := X) (Y := X) hr₀ hρ' hn le_rfl hS.logs.2.2.2.2.2.2
    le_rfl zero_le_one hS hX hX hP' hZ hZR
  exact ⟨H.1,H.2.1,H.2.2.1,fun s t ht ↦ (H.2.2.2.2.2.2.2.2 s t ht).2⟩

/-- The gate supplies a large core radius and leaves an overlap between the slow and stage tubes. -/
theorem stage_scales {L T r₀ ρ₁ G : ℝ} {N : ℕ → ℝ} {b : ℝ → Background}
    {S : StageSetting} {m p : ℕ} {C M : ℝ}
    (hS : IsStageSetting L T r₀ ρ₁ N b m G S) (hδ : S.δ ≤ 1/2) (hp : 1 ≤ p)
    (hC : 20 ≤ C) (_hM : 0 ≤ M) (hCM : 32*M ≤ C)
    (hGate : C * G^p * S.ε^(1/4:ℝ) ≤ 1) :
    IsStageScale G S.ε S.R (Icc 0 S.T) ∧ S.ε * S.R = 5*S.ϱ/4 ∧
      M*(S.ε^(5/4:ℝ)*G) ≤ S.ϱ/32 ∧ S.ε ≤ 2*S.c := by
  obtain ⟨hc,_,he,he₁,_,_,hlog,_,_,hpow⟩ := curve_scales hS
  have hG := hS.logs.1
  have hg₀ : 0 ≤ G := one_pos.le.trans hG
  have hεG := hS.logs.2.2.2.2.2.2
  have hϱ := hS.logs.2.2.2.2.2.1
  have hϱ₀ := hS.scale.2.2.2.2.1
  have hεq : S.ε ≤ S.ε^(1/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one S.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁.le (by norm_num)
  have hgP : G ≤ G^p := by
    nth_rw 1 [← pow_one G]
    exact pow_le_pow_right₀ hG hp
  have hGate' : C*G*S.ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgP (by linarith)) (by positivity)).trans hGate
  have hGate'' : 20*G*S.ε ≤ 1 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hC hg₀) hεq he.le (by positivity)).trans hGate'
  have hsmall : 20*S.ε ≤ S.ϱ := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hG)
    nlinarith only [hGate'', hϱ]
  have hR : 20 ≤ S.R := by
    unfold StageSetting.R
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hsmall,he.le]
  have heR : S.ε*S.R = 5*S.ϱ/4 := by
    unfold StageSetting.R
    field_simp [he.ne']
  have heR₁ : S.ε*S.R ≤ S.δ := heR ▸ hS.scale.2.2.2.2.2
  have hER : S.ε*(1+S.R) ≤ G := by
    nlinarith only [hG,hS.scale.2.1,heR₁,hδ]
  have hGR : 1 ≤ G*S.ε*S.R := by
    rw [mul_assoc,heR]
    nlinarith only [hϱ]
  have hMgate : (32*M)*G*S.ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM hg₀) (by positivity)).trans hGate'
  have hA : S.ε^(5/4:ℝ) = S.ε*S.ε^(1/4:ℝ) := by
    rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add he,Real.rpow_one]
  have hclose : M*(S.ε^(5/4:ℝ)*G) ≤ S.ϱ/32 := by
    rw [hA]
    have HH := mul_le_mul_of_nonneg_left hMgate he.le
    have Hε : S.ε ≤ S.ϱ := by linarith only [he.le,hsmall]
    nlinarith only [HH,Hε]
  have hlog₁ : 1 ≤ |Real.log S.ε| := by
    exact (inv_le_one₀ (abs_pos.mpr (Real.log_neg he he₁).ne)).mp hlog.2
  have hTime : S.ε ≤ 2*S.c := by
    unfold StageSetting.c
    have hs : (0:ℝ) < √2 := by positivity
    have h2 : (√2:ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hs]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hs).mpr
      ((mul_le_mul_of_nonneg_left h2 he.le).trans (by nlinarith only [mul_le_mul_of_nonneg_left hlog₁ he.le]))
  exact ⟨⟨convex_Icc 0 S.T,uniqueDiffOn_Icc hS.scale.2.2.1,hG,he,hεG,hR,hER,hGR,hS.logs.2.2.2.2.1⟩,
    heR,hclose,hTime⟩

end GPFilament.StageResidual
