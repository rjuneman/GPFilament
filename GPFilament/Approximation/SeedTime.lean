/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedField
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.TubeStepSlab
import GPFilament.Approximation.SlabRescale
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.ModulationTime

/-! # The initial stage in fast time -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.Seed

open ProfileUpdate PhaseKernel ModulationTime CurveStep TubeStep TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def draft (S : StageSetting) (Θ : Family ℝ) (U : ℝ³ → ℝ → ℂ) (χ a b : ℝ³ → ℝ → ℝ) : StageData :=
  ⟨fun s τ ↦ S.u s (S.c*τ),0,fun s τ ↦ S.gᵤ s (S.c*τ),fun τ ↦ S.lamᵤ (S.c*τ),
    0,0,a,b,fun v y ↦ Θ (v.1,S.c*v.2) y,U,χ⟩

def slowGeometry (L : ℝ) (b : ℝ → Background) (S : StageSetting) : ℝ → ℝ → ℝ³ × ℝ³ × ℝ³ :=
  turnedGeometry L S.n b S.u S.gᵤ S.lamᵤ

def slowPoint (L : ℝ) (b : ℝ → Background) (S : StageSetting) (v : ℝ × ℝ) (y : ℝ²) : ℝ³ :=
  let Z := slowGeometry L b S
  tubePoint (fun s ↦ (Z s v.2).1) (fun s ↦ (Z s v.2).2.1) (fun s ↦ (Z s v.2).2.2) v.1 (S.ε • y)

def slowCorrection {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background)
    (S : StageSetting) (Θ : Family ℝ) : Family ℝ :=
  let Z := slowGeometry L b S
  cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) S.lamᵤ
    (fun s t ↦ (Z s t).1) (fun s t ↦ (Z s t).2.1) (fun s t ↦ (Z s t).2.2)) + Θ

def timeMap (c : ℝ) : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ

theorem timeMap_norm {c : ℝ} (hc : 0 ≤ c) (h₁ : c ≤ 1) : ‖timeMap c‖ ≤ 1 := by
  refine (timeMap c).opNorm_le_bound zero_le_one fun x ↦ ?_
  change ‖c*x‖ ≤ 1 * ‖x‖
  rw [norm_mul,Real.norm_of_nonneg hc,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h₁

theorem setting_mono {L T r ρ G H : ℝ} {S : StageSetting} {b : ℝ → Background}
    {N : ℕ → ℝ} {m n : ℕ} (h : IsStageSetting L T r ρ N b n G S)
    (hm : m ≤ n) (hGH : G ≤ H) (hεH : S.ε*H ≤ 1) :
    IsStageSetting L T r ρ N b m H S := by
  have B := CurveStep.setting_mono h hm
  obtain ⟨h₁,hlog,ht,hlogt,hlogr,hr,_⟩ := h.logs
  exact ⟨B.scale,⟨h₁.trans hGH,hlog.trans hGH,ht.trans hGH,hlogt.trans hGH,hlogr.trans hGH,
    hr.trans (mul_le_mul_of_nonneg_right hGH h.scale.2.2.2.2.1.le),hεH⟩,
    B.graph,B.small,B.slow,
    finite_family_mono B.forcing.1 le_rfl (fun _ _ ↦ mul_le_mul_of_nonneg_left hGH h.scale.1.le),
    B.forcing.2⟩

theorem stage_time_phase {L T ρ : ℝ} {S : StageSetting} {b : ℝ → Background}
    {C₀ : ℕ → ℝ} {m : ℕ} {Θ : Family ℝ} {U : ℝ³ → ℝ → ℂ} {χ a d : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hT' : 0 < S.T) (hc : 0 < S.c) (hc₁ : S.c ≤ 1) (ht : S.c*S.T = T)
    {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ}
    (hΦ : let Z := slowGeometry L b S
      IsRelativePhase L ρ (Icc 0 T) (fun s t ↦ (Z s t).1) (fun s t ↦ (Z s t).2.1) (fun s t ↦ (Z s t).2.2) Φ β)
    (hΦB : let Z := slowGeometry L b S
      ∀ k ≤ m, IsPhaseBounded L ρ k (C₀ k) (Icc 0 T) S.lamᵤ
        (fun s t ↦ (Z s t).1) (fun s t ↦ (Z s t).2.1) (fun s t ↦ (Z s t).2.2) Φ β) :
    IsStagePhase L ρ b C₀ S m (draft S Θ U χ a d) (fun s τ y ↦ Φ s (S.c*τ) y) (fun s τ ↦ β s (S.c*τ)) := by
  have H (k : ℕ) (hk : k ≤ m) := phase_affine (timeMap S.c).toContinuousAffineMap
    (timeMap_norm hc.le hc₁) (fun _ hτ ↦ mul_mem hc ht hτ)
    (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hT') hΦ (hΦB k hk)
  exact ⟨(H 0 (Nat.zero_le _)).1,fun k hk ↦ (H k hk).2⟩

theorem stage_time_symbol {w : ℝ → ℝ} {T p q B R : ℝ} {S : StageSetting} {m : ℕ} {F : Family ℝ}
    (hT : 0 < T) (hT' : 0 < S.T) (hc : 0 < S.c) (hc₁ : S.c ≤ 1) (ht : S.c*S.T = T)
    (h : IsFieldSymbol w m B p q (uSet (Icc 0 T)) R F) :
    IsFieldSymbol w m B p q (uSet (Icc 0 S.T)) R (fun v y ↦ F (v.1,S.c*v.2) y) :=
  pull_field (paramAffine (timeMap S.c).toContinuousAffineMap) (paramAffine_norm _ (timeMap_norm hc.le hc₁))
    (fun _ hv ↦ show _ ∈ uSet (Icc 0 T) from ⟨hv.1,mul_mem hc ht hv.2⟩)
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT')) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) h

theorem time_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T : ℝ} {S : StageSetting} {b : ℝ → Background}
    {Θ : Family ℝ} {U : ℝ³ → ℝ → ℂ} {χ a d : ℝ³ → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} (ht : S.c*S.T = T) (v : ℝ × ℝ) (y : ℝ²) :
    fieldResidual hw L b S (draft S Θ U χ a d) (fun s τ y ↦ Φ s (S.c*τ) y)
      (fun s τ ↦ β s (S.c*τ)) U v y =
      gpResidual S.ε T U (slowPoint L b S (v.1,S.c*v.2) y) (S.c*v.2) /
        Complex.exp (innerExponent w S.ε S.R Φ β (v.1,S.c*v.2) y +
          logPart w (slowCorrection hw L b S Θ (v.1,S.c*v.2)) y) := by
  unfold fieldResidual stageExponent
  rw [ht]
  simp only [draft,Pi.zero_apply,Complex.ofReal_zero,mul_zero,sub_zero,add_zero]
  rfl

set_option maxHeartbeats 1000000 in
theorem stage_time_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T : ℝ} {S : StageSetting} {b : ℝ → Background}
    {Θ : Family ℝ} {U : ℝ³ → ℝ → ℂ} {χ a d : ℝ³ → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} (hc : 0 < S.c) (ht : S.c*S.T = T)
    (h : ∀ v ∈ uSet (Icc 0 T), ∀ y ∈ ball 0 S.R,
      U (slowPoint L b S v y) v.2 = Complex.exp (innerExponent w S.ε S.R Φ β v y) *
        innerFactor w (slowCorrection hw L b S Θ v) y ∧
      χ (slowPoint L b S v y) v.2 = matchingCutoff 8 y) :
    IsStageField hw L b S (draft S Θ U χ a d) (fun s τ y ↦ Φ s (S.c*τ) y) (fun s τ ↦ β s (S.c*τ)) U ∧
    ∀ v ∈ uSet (Icc 0 S.T), ∀ y ∈ ball 0 S.R,
      χ (stagePoint L b S (draft S Θ U χ a d) v y) (S.c*v.2) = matchingCutoff 8 y := by
  constructor
  · intro v hv y hy
    have H := (h (v.1,S.c*v.2) ⟨hv.1,mul_mem hc ht hv.2⟩ y hy).1
    change U (slowPoint L b S (v.1,S.c*v.2) y) (S.c*v.2) =
      Complex.exp (innerExponent w S.ε S.R Φ β (v.1,S.c*v.2) y +
        (Complex.I * (↑(0:ℝ) : ℂ) - ↑(0:ℝ))) *
        innerFactor w (slowCorrection hw L b S Θ (v.1,S.c*v.2)) y
    simpa only [Complex.ofReal_zero,mul_zero,sub_zero,add_zero] using H
  · intro v hv y hy
    exact (h (v.1,S.c*v.2) ⟨hv.1,mul_mem hc ht hv.2⟩ y hy).2

set_option maxHeartbeats 1000000 in
theorem stage_base {w : ℝ → ℝ} {L T r ρ A G : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    {b : ℝ → Background} {S : StageSetting} {m : ℕ} {N : ℕ → ℝ}
    {Θ : Family ℝ} {U : ℝ³ → ℝ → ℂ} {χ a d : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hc : 0 < S.c) (hc₁ : S.c ≤ 1) (hAG : 0 ≤ A*G)
    (hS : IsStageSetting L T r ρ N b m G S)
    (hDef : ∀ s, ∀ t ∈ Icc 0 T, chartDefect L 1 |Real.log S.ε|⁻¹
      (coreConstant w (S.δ/S.ε)) T 𝔾 b S.u S.gᵤ S.lamᵤ 0 s t = S.r s t)
    (hΘ₀ : ∀ v, Θ v 0 = 0) (hΘP : ∀ s t y, Θ (s+L,t) y = Θ (s,t) y)
    (hΘcut : ∀ v y, 15/32*S.R ≤ ‖y‖ → Θ v y = 0)
    (hΘB : IsFieldSymbol w m (S.ε^2*G) 0 0 (uSet (Icc 0 T)) S.R Θ) :
    IsStageBase w L r ρ 𝔾 b S m G A (draft S Θ U χ a d) := by
  let X := draft S Θ U χ a d
  have hT' := hS.scale.2.2.1
  have ht := hS.scale.2.2.2.1
  have he := hS.scale.1
  have hG := zero_le_one.trans hS.logs.1
  have hx : (fun s τ ↦ X.z s τ - S.u s (S.c*τ)) = 0 := by
    funext s τ
    exact sub_self _
  have hrate : (fun s ↦ derivWithin (fun τ ↦ X.z s τ - S.u s (S.c*τ)) (Icc 0 S.T)) = 0 := by
    funext s τ
    have hs : (fun τ ↦ X.z s τ - S.u s (S.c*τ)) = fun _ ↦ (0 : ℝ² × ℝ) := congrFun hx s
    rw [hs]
    exact congrFun (derivWithin_const (Icc 0 S.T) (0 : ℝ² × ℝ)) τ
  have zero_bound {B : ℝ} (hB : 0 ≤ B) :
      IsBoundedFamily m (fun _ ↦ B) (Icc 0 S.T) (0 : ℝ → ℝ → ℝ² × ℝ) :=
    family_of_jet ((JetBound.const (N := m) (S := Slab S.T) (0 : ℝ² × ℝ)).mono (by simpa using hB))
  refine ⟨⟨fun τ hτ ↦ hS.graph.1 _ (mul_mem hc ht hτ),fun τ hτ ↦ hS.graph.2 _ (mul_mem hc ht hτ)⟩,
    fun s ↦ by change S.u s (S.c*0) = _; rw [mul_zero],?_ ,?_ ,?_ ,
    ⟨fun v ↦ hΘ₀ (v.1,S.c*v.2),fun s t y ↦ hΘP s (S.c*t) y,fun v y hy ↦ hΘcut (v.1,S.c*v.2) y hy,
      stage_time_symbol hT hT' hc hc₁ ht hΘB⟩⟩
  · change IsBoundedFamily m _ _ (fun s τ ↦ X.z s τ - S.u s (S.c*τ)) ∧
      IsBoundedFamily m _ _ (fun s ↦ derivWithin (fun τ ↦ X.z s τ - S.u s (S.c*τ)) (Icc 0 S.T))
    rw [hx,hrate]
    exact ⟨zero_bound (by positivity),zero_bound (by positivity)⟩
  · refine ⟨zero_bound (by simpa only [mul_assoc] using mul_nonneg he.le hAG),fun τ hτ ↦
      ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun s ↦ ?_⟩⟩
    have hs := mul_mem hc ht hτ
    have hZ := rate_mul hc hT' ht hτ ((time_slice hS.slow.smooth s _ hs).differentiableWithinAt (by simp))
    have h := hDef s (S.c*τ) hs
    unfold chartDefect at h ⊢
    simpa only [draft,hZ,Pi.zero_apply,one_mul,inv_one,one_smul,smul_smul,inv_mul_cancel₀ hc.ne',mul_zero,add_zero] using h
  · refine ⟨⟨contDiffOn_const,contDiffOn_const⟩,fun k hk _ p hp ↦ ?_⟩
    change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (0:ℝ)) (univ ×ˢ Icc 0 S.T) p‖ ≤ _
    rw [iteratedFDerivWithin_const_of_ne (by omega : k ≠ 0),Pi.zero_apply,norm_zero]
    positivity

theorem fast_source_bounds {T T' c ε B ϱ : ℝ} {n : ℕ} {F H : ℝ³ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (ht : c*T' = T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T))
    (h : ∀ j ≤ n+1, ∀ x, ∀ t ∈ Icc 0 T, (∃ s, ‖x-γ s t‖ ≤ ϱ) →
      ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε^2*B ∧
      ‖iteratedFDerivWithin ℝ j (uncurry H) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε^2*B) :
    let F' := fun x τ ↦ F x (c*τ)
    let H' := fun x τ ↦ H x (c*τ)
    ∀ j ≤ n, ∀ x, ∀ τ ∈ Icc 0 T', (∃ s, ‖x-γ s (c*τ)‖ ≤ ϱ) →
      ‖iteratedFDerivWithin ℝ j (uncurry F') (univ ×ˢ Icc 0 T') (x,τ)‖ ≤ ε^2*B ∧
      ‖iteratedFDerivWithin ℝ j (uncurry H') (univ ×ˢ Icc 0 T') (x,τ)‖ ≤ ε^2*B ∧
      ‖iteratedFDerivWithin ℝ j (uncurry (slabRate T' H')) (univ ×ˢ Icc 0 T') (x,τ)‖ ≤ c*(ε^2*B) := by
  intro F' H' j hj x τ hτ hx
  have hp := mul_mem hc ht hτ
  obtain ⟨hF',_⟩ := slab_rescale hT hc hc₁ hF hp (m := n) (fun i hi ↦ (h i hi x _ hp hx).1) j hj
  obtain ⟨hH',hRate⟩ := slab_rescale hT hc hc₁ hH hp (m := n) (fun i hi ↦ (h i hi x _ hp hx).2) j hj
  have ht' : T/c = T' := (div_eq_iff hc.ne').mpr (by rw [mul_comm,ht])
  have hτ' : c*τ/c = τ := (div_eq_iff hc.ne').mpr (mul_comm _ _)
  rw [ht',hτ'] at hF' hH' hRate
  exact ⟨hF',hH',hRate⟩

end GPFilament.Seed
