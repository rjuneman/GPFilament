/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleChart
public import GPFilament.Approximation.DefectIncrementBounds

/-! # Uniform geometry of the slow curve and the successive stage curves -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.Cycle

open PhaseKernel CurveStep ModulationTime MotionTaylor ChartForcing RelativePhase TubeComparison TubeStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem stage_setting_enlarge {L T r ρ G H : ℝ} {S : StageSetting} {b : ℝ → Background}
    {N : ℕ → ℝ} {m : ℕ} (h : IsStageSetting L T r ρ N b m G S) (hGH : G ≤ H)
    (hH : S.ε*H ≤ 1) : IsStageSetting L T r ρ N b m H S := by
  refine ⟨h.scale,⟨h.logs.1.trans hGH,h.logs.2.1.trans hGH,h.logs.2.2.1.trans hGH,
    h.logs.2.2.2.1.trans hGH,h.logs.2.2.2.2.1.trans hGH,
    h.logs.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hGH h.scale.2.2.2.2.1.le),hH⟩,
    h.graph,h.small,h.slow,?_,h.forcing.2⟩
  exact finite_family_mono h.forcing.1 le_rfl (fun _ _ ↦ mul_le_mul_of_nonneg_left hGH h.scale.1.le)

theorem fast_background {L T₀ R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : 0 ≤ c₀) (n : ℕ) :
    ∃ B ≥ 0, ∀ {T c δ d : ℝ}, 0 < c → c ≤ 1 → c*T = T₀ → δ ∈ Icc (0:ℝ) 1 → |d| ≤ c₀ →
      IsBackgroundFamily L R 𝔞 δ d n B (Icc 0 T) (fun t ↦ b (c*t)) ∧
        IsBoundedFamily n (fun _ ↦ B) (Icc 0 T)
          (physicalRate T c fun s t ↦ (backgroundJet (b (c*t)) δ d s,(b (c*t)).c s)) := by
  obtain ⟨B,hB,hBg⟩ := stage_time_background hT₀ hb hc₀ n
  refine ⟨B,hB,?_⟩
  intro T c δ d hc hc₁ hce hδ hd
  have hT := positive hc hT₀ hce
  let q := inl ℝ ℝ (Unit × ℝ)
  have hq : ‖q‖ ≤ 1 := norm_inl_le_one ..
  have hMap : MapsTo q (Icc 0 T) (params T 1) := fun _ h ↦ endpoint_mem (by norm_num : (0:ℝ) ∈ Icc 0 1) h
  have H := hBg one_pos hc hc₁ hce hδ hd
  have pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Parameter → E}
      (hf : IsBoundedFamily n (fun _ ↦ B) (params T 1) f) :=
    family_comp q hq hMap (params_unique hT one_pos) (uniqueDiffOn_Icc hT) hB hf
  have hp := pull H.2
  refine ⟨⟨fun t ht ↦ H.1.slice _ (hMap ht),pull H.1.jet,pull H.1.curve⟩,family_congr hp ?_⟩
  intro p hp
  let f (s : ℝ) (v : Parameter) := (backgroundJet (b (c*v.1)) δ d s,(b (c*v.1)).c s)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (Domain (params T 1)) := H.1.jet.smooth.prodMk H.1.curve.smooth
  change c⁻¹ • derivWithin (fun t ↦ f p.1 (q t)) (Icc 0 T) p.2 =
    c⁻¹ • fderivWithin ℝ (f p.1) (params T 1) (q p.2) tangentTime
  rw [timeDirection_eq hT one_pos (smooth_param_slice hf p.1) (hMap hp.2)]
  rfl

theorem scaled_difference_rate {T c H : ℝ} (hT : 0 < T) (hc : 0 < c) (hH : 0 ≤ H)
    {u : ℝ → ℝ → State} {n : ℕ}
    (hu : IsBoundedFamily n (fun _ ↦ c*H) (Icc 0 T)
      (fun s t ↦ derivWithin (u s) (Icc 0 T) t)) :
    IsBoundedFamily n (fun _ ↦ H) (Icc 0 T) (physicalRate T c u) := by
  have hh := DefectIncrement.scale_jet (unique hT) (jet_of_family (mul_nonneg hc.le hH) hu) c⁻¹
  rw [abs_of_pos (inv_pos.mpr hc),← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at hh
  exact family_of_jet hh

theorem pull_tube_unit {L T m₀ : ℝ} (hT : 0 < T) {n : ℕ} {M : ℕ → ℝ}
    {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (h : IsTubeFamily L n M m₀ (Icc 0 T) lam γ e₁ e₂) :
    IsTubeFamily L n M m₀ (tubeTimes T) (lam ∘ Prod.fst)
      (fun s v ↦ γ s v.1) (fun s v ↦ e₁ s v.1) (fun s v ↦ e₂ s v.1) := by
  let A := (fst ℝ ℝ Unit).toContinuousAffineMap
  have hA : ‖A.contLinear‖ ≤ 1 := norm_fst_le ..
  have hMap : MapsTo A (tubeTimes T) (Icc 0 T) := fun _ h ↦ h.1
  have pull {f : ℝ → ℝ → ℝ³} (hf : IsBoundedFamily n M (Icc 0 T) f) :=
    pull_family A hA hMap (time_unique hT) (uniqueDiffOn_Icc hT) hf
  exact ⟨fun _ ht ↦ h.framed _ ht.1,fun _ ht ↦ h.periodic _ ht.1,fun _ ht ↦ h.chord _ ht.1,
    pull h.curve,pull h.fst,pull h.snd⟩

theorem pull_velocity_unit {T c : ℝ} (hT : 0 < T) {n : ℕ} {M : ℕ → ℝ} {f : ℝ → ℝ → ℝ³}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T))
    (h : IsBoundedFamily n M (Icc 0 T) (physicalRate T c f)) :
    IsBoundedFamily n M (tubeTimes T) (fun s v ↦
      c⁻¹ • fderivWithin ℝ (fun v : ℝ × Unit ↦ f s v.1) (tubeTimes T) v (1,0)) := by
  let A := (fst ℝ ℝ Unit).toContinuousAffineMap
  have hA : ‖A.contLinear‖ ≤ 1 := norm_fst_le ..
  have hMap : MapsTo A (tubeTimes T) (Icc 0 T) := fun _ h ↦ h.1
  refine family_congr (pull_family A hA hMap (time_unique hT) (uniqueDiffOn_Icc hT) h) ?_
  intro p hp
  have H := ((time_slice hf p.1).differentiableOn (by simp) _ hp.2.1).hasFDerivWithinAt
  have hm : MapsTo (fst ℝ ℝ Unit) (tubeTimes T) (Icc 0 T) := fun _ hq ↦ hq.1
  have he := H.comp p.2 (fst ℝ ℝ Unit).hasFDerivAt.hasFDerivWithinAt hm
  change c⁻¹ • fderivWithin ℝ (f p.1 ∘ (Prod.fst : ℝ × Unit → ℝ)) (tubeTimes T) p.2 (1,0) =
    physicalRate T c f p.1 p.2.1
  rw [he.fderivWithin (time_unique hT p.2 hp.2),physicalRate_eq]
  rfl

theorem turn_rate_at {L T c : ℝ} (hT : 0 < T) (n : ℤ)
    {e₁ e₂ : ℝ → ℝ → ℝ³} (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (Slab T))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (Slab T)) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (physicalRate T c (fun s t ↦ (turnFrame L n (e₁ · t) (e₂ · t)).1 s) s t,
      physicalRate T c (fun s t ↦ (turnFrame L n (e₁ · t) (e₂ · t)).2 s) s t) =
      ((turnFrame L n (physicalRate T c e₁ · t) (physicalRate T c e₂ · t)).1 s,
        (turnFrame L n (physicalRate T c e₁ · t) (physicalRate T c e₂ · t)).2 s) := by
  let a := Real.cos (turnFrequency L n*s)
  let d := Real.sin (turnFrequency L n*s)
  have h₁' := ((time_slice h₁ s).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have h₂' := ((time_slice h₂ s).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have ht' := uniqueDiffOn_Icc hT t ht
  change (c⁻¹ • derivWithin (a • e₁ s+d • e₂ s) (Icc 0 T) t,
    c⁻¹ • derivWithin ((-d) • e₁ s+a • e₂ s) (Icc 0 T) t) = _
  rw [((h₁'.const_smul a).add (h₂'.const_smul d)).derivWithin ht',
    ((h₁'.const_smul (-d)).add (h₂'.const_smul a)).derivWithin ht']
  simp only [turnFrame,physicalRate,smul_add,smul_smul]
  simp only [a,d,turnFrequency,mul_comm c⁻¹]

theorem cycle_turn_rates {L T c D : ℝ} {n : ℤ} {k : ℕ} {M : ℕ → ℝ}
    (hT : 0 < T) (hD : 1 ≤ D) (hn : |turnFrequency L n| ≤ D)
    {e₁ e₂ : ℝ → ℝ → ℝ³} (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (Slab T))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (Slab T))
    (hr₁ : IsBoundedFamily k M (Icc 0 T) (physicalRate T c e₁))
    (hr₂ : IsBoundedFamily k M (Icc 0 T) (physicalRate T c e₂)) :
    let V (j : ℕ) := rotationBound j D ℝ³ * orderBound M j
    IsBoundedFamily k V (Icc 0 T) (physicalRate T c (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)) ∧
    IsBoundedFamily k V (Icc 0 T) (physicalRate T c (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s)) := by
  intro V
  have hK := uniqueDiffOn_Icc hT
  have hS := unique hT
  have H {j : ℕ} (hj : j ≤ k) :
      JetBound j (Slab T) (uncurry (physicalRate T c e₁)) (orderBound M j) ∧
        JetBound j (Slab T) (uncurry (physicalRate T c e₂)) (orderBound M j) :=
    ⟨jet_of_family (orderBound_nonneg M j) (finite_family_mono hr₁ hj (fun i hi ↦ le_orderBound M hi)),
      jet_of_family (orderBound_nonneg M j) (finite_family_mono hr₂ hj (fun i hi ↦ le_orderBound M hi))⟩
  constructor <;> apply orderwise_family
  · intro j hj
    have ha := trig_jetBound hK (N := j) hD hn Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    have hb := trig_jetBound hK (N := j) hD hn Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    have HH := (ha.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).1 hS).add
      (hb.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).2 hS) hS
    refine family_of_jet ((HH.mono (le_of_eq (by unfold V rotationBound; ring))).congr ?_)
    intro p hp
    exact congrArg Prod.fst (turn_rate_at (L := L) (c := c) hT n h₁ h₂ p.1 hp.2)
  · intro j hj
    have ha := trig_jetBound hK (N := j) hD hn Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    have hb := trig_jetBound hK (N := j) hD hn Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    have HH := (jet_const_smul (hb.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).1 hS)
      hS (by norm_num : |(-1:ℝ)| ≤ 1)).add (ha.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).2 hS) hS
    refine family_of_jet ((HH.mono (le_of_eq (by unfold V rotationBound; ring))).congr ?_)
    intro p hp
    have he := congrArg Prod.snd (turn_rate_at (L := L) (c := c) hT n h₁ h₂ p.1 hp.2)
    refine he.trans ?_
    simp only [turnFrame,turnFrequency,neg_smul,one_smul]
    rfl

end GPFilament.Cycle
