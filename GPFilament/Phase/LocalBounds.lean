/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.LocalKernel
public import GPFilament.Phase.Quantitative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Bounds for the normalized local remainder on compact coefficient sets -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament.PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev LocalData := ℝ × ℝ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³

def radiusAt (p : LocalData) : ℝ :=
  ‖normalizedOffset p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2‖

def modelAt (p : LocalData) : ℝ :=
  normalizedModel p.2.1 p.2.2.1 p.2.2.2.1

def localDomain : Set LocalData := {p | 0 < radiusAt p ∧ 0 < modelAt p}

def localAt (p : LocalData) : ℝ³ :=
  normalizedLocalRemainder p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2

private theorem offset_smooth :
    ContDiff ℝ ∞ (fun p : LocalData ↦
      normalizedOffset p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold normalizedOffset
  fun_prop

private theorem modelRadicand_smooth :
    ContDiff ℝ ∞ (fun p : LocalData ↦ ‖p.2.2.1‖^2 + p.2.1^2 * ‖p.2.2.2.1‖^2) := by
  exact (contDiff_snd.snd.fst.norm_sq ℝ).add ((contDiff_snd.fst.pow 2).mul
    (contDiff_snd.snd.snd.fst.norm_sq ℝ))

theorem radiusAt_continuous : Continuous radiusAt := offset_smooth.continuous.norm

theorem modelAt_continuous : Continuous modelAt := modelRadicand_smooth.continuous.sqrt

theorem localDomain_open : IsOpen localDomain :=
  (isOpen_lt continuous_const radiusAt_continuous).inter
    (isOpen_lt continuous_const modelAt_continuous)

theorem modelAt_smooth : ContDiffOn ℝ ∞ modelAt localDomain := by
  apply modelRadicand_smooth.contDiffOn.sqrt
  intro p hp h0
  have H : 0 < modelAt p := hp.2
  change 0 < √(‖p.2.2.1‖^2 + p.2.1^2 * ‖p.2.2.2.1‖^2) at H
  rw [h0,Real.sqrt_zero] at H
  exact (lt_irrefl _ H)

theorem localAt_smooth : ContDiffOn ℝ ∞ localAt localDomain := by
  have hr (p : LocalData) (hp : p ∈ localDomain) : 0 < radiusAt p := hp.1
  have hd (p : LocalData) (hp : p ∈ localDomain) : 0 < modelAt p := hp.2
  have hR : ContDiffOn ℝ ∞ radiusAt localDomain :=
    offset_smooth.contDiffOn.norm ℝ fun p hp ↦ norm_ne_zero_iff.mp (hr p hp).ne'
  have hD := modelAt_smooth
  let e (p : LocalData) := p.1
  let h (p : LocalData) := p.2.1
  let Z (p : LocalData) := p.2.2.1
  let T (p : LocalData) := p.2.2.2.1
  let Q (p : LocalData) := p.2.2.2.2.1
  let U (p : LocalData) := p.2.2.2.2.2.1
  let W (p : LocalData) := p.2.2.2.2.2.2
  have hE : ContDiff ℝ ∞ e := contDiff_fst
  have hH : ContDiff ℝ ∞ h := contDiff_snd.fst
  have hZ : ContDiff ℝ ∞ Z := contDiff_snd.snd.fst
  have hT : ContDiff ℝ ∞ T := contDiff_snd.snd.snd.fst
  have hQ : ContDiff ℝ ∞ Q := contDiff_snd.snd.snd.snd.fst
  have hU : ContDiff ℝ ∞ U := contDiff_snd.snd.snd.snd.snd.fst
  have hW : ContDiff ℝ ∞ W := contDiff_snd.snd.snd.snd.snd.snd
  have hcross {f g : LocalData → ℝ³} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p ↦ Field.cross (f p) (g p)) :=
    (Field.cross.contDiff.comp hf).clm_apply hg
  have hc := (hH.pow 2).mul (hZ.inner ℝ hQ)
  have he₀ : ContDiff ℝ ∞ (fun p ↦ Z p - h p • T p - (e p*h p^2/2) • Q p) := by
    fun_prop
  have hDD : ContDiff ℝ ∞ (fun p ↦ (h p^4/4) * ‖Q p‖^2 +
      2*h p^3 * ⟪Z p-h p • T p-(e p*h p^2/2) • Q p,W p⟫_ℝ +
      e p^2*h p^6*‖W p‖^2) := by
    have h₁ := ((hH.pow 4).div_const 4).mul (hQ.norm_sq ℝ)
    have h₂ := ((hH.pow 3).const_smul (2:ℝ)).mul (he₀.inner ℝ hW)
    have h₃ := ((hE.pow 2).mul (hH.pow 6)).mul (hW.norm_sq ℝ)
    exact (h₁.add h₂).add h₃
  have hA := hcross hT hZ
  have hB := (hH.smul (hcross hQ hZ)).add (((hH.pow 2).div_const 2).smul (hcross hT hQ))
  have hErr := (((hH.pow 3).smul (hcross hT hW)).add
    ((hE.mul (hH.pow 4)).smul (hcross hQ hW))).add ((hH.pow 2).smul (hcross hU offset_smooth))
  have hr' (p : LocalData) (hp : p ∈ localDomain) : radiusAt p ≠ 0 := (hr p hp).ne'
  have hd' (p : LocalData) (hp : p ∈ localDomain) : modelAt p ≠ 0 := (hd p hp).ne'
  have hiR := (hR.pow 3).inv (fun p hp ↦ pow_ne_zero 3 (hr' p hp))
  have hiD := (hD.pow 5).inv (fun p hp ↦ pow_ne_zero 5 (hd' p hp))
  have hC := ((hc.const_smul (3/2:ℝ)).contDiffOn.mul hiD)
  have hΔ := hc.neg.add (hE.mul hDD)
  have hI : ContDiffOn ℝ ∞ (fun p ↦ inverseCubeRemainder (radiusAt p) (modelAt p)) localDomain := by
    unfold inverseCubeRemainder
    apply ((((hR.pow 3).const_smul (3:ℝ)).add (((hR.pow 2).const_smul (6:ℝ)).mul hD)).add
      ((hR.const_smul (4:ℝ)).mul (hD.pow 2)) |>.add ((hD.pow 3).const_smul (2:ℝ))).div
      ((((hR.pow 3).const_smul (2:ℝ)).mul (hD.pow 5)).mul ((hR.add hD).pow 2))
    intro p hp
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hr' p hp)))
      (pow_ne_zero _ (hd' p hp))) (pow_ne_zero _ (add_pos (hr p hp) (hd p hp)).ne')
  have hJ := ((hΔ.pow 2).contDiffOn.mul hI).sub ((hDD.const_smul (3/2:ℝ)).contDiffOn.mul hiD)
  exact ((hiR.smul hErr.contDiffOn).add ((hC.add (hE.contDiffOn.mul hJ)).smul hB.contDiffOn)).add
    (hJ.smul hA.contDiffOn)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem normalized_local_bound (N : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ {S : Set H} {f : H → LocalData}, UniqueDiffOn ℝ S →
      JetBound N S f C → (∀ x ∈ S, ε ≤ radiusAt (f x) ∧ ε ≤ modelAt (f x)) →
      JetBound N S (localAt ∘ f) B := by
  let T := Metric.closedBall (0 : LocalData) C ∩ {p | ε ≤ radiusAt p} ∩ {p | ε ≤ modelAt p}
  have hT : IsCompact T :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const radiusAt_continuous)).inter_right
      (isClosed_le continuous_const modelAt_continuous)
  have hTV : T ⊆ localDomain := fun _ h ↦ ⟨hε.trans_le h.1.2,hε.trans_le h.2⟩
  obtain ⟨B,hB,h⟩ := compose_compact_model (H := H) localDomain_open hT hTV localAt_smooth N hC
  refine ⟨B,hB,?_⟩
  intro S f hS hf hm
  apply h hS _ hf
  intro x hx
  exact ⟨⟨hf.mapsTo_ball hx,(hm x hx).1⟩,(hm x hx).2⟩

end GPFilament.PhaseKernel

end
