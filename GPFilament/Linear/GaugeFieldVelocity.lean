/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldPull
import GPFilament.Linear.TerminalTubeFrameJets
import GPFilament.Linear.TerminalOuterGeometry
import GPFilament.Linear.TerminalOuterJets
import GPFilament.Approximation.ModulationTime

/-! # The cut material velocity and its spatial and Eulerian time bounds -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.GaugeField

open PhaseKernel TerminalTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def cutoff (a b : ℝ) (z : ℝ²) : ℝ :=
  1 - Real.smoothTransition ((‖z‖^2-a^2)/(b^2-a^2))

theorem cutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_norm_sq ℝ).sub contDiff_const |>.div_const _))

theorem cutoff_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℝ²} (hz : ‖z‖ ≤ a) :
    cutoff a b z = 1 := by
  have hd : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < b+a)]
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hz _)) hd.le),sub_zero]

theorem cutoff_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℝ²} (hz : b ≤ ‖z‖) :
    cutoff a b z = 0 := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hd : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < b+a)]
  rw [cutoff,Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
    (by linarith only [pow_le_pow_left₀ hb hz 2])),sub_self]

theorem cutoff_jet (r a b : ℝ) (n : ℕ) :
    ∃ C ≥ 0, JetBound n (tube r) (fun p : Q ↦ cutoff a b p.2) C := by
  obtain ⟨C,hC,h⟩ := compact_model_bound isOpen_univ (isCompact_closedBall (0:ℝ²) r)
    (subset_univ _) (cutoff_smooth a b).contDiffOn n
  let A := snd ℝ ℝ ℝ²
  have hU : UniqueDiffOn ℝ (tube r) := (isOpen_univ.prod isOpen_ball).uniqueDiffOn
  refine ⟨C,hC,hC,(cutoff_smooth a b).contDiffOn.comp A.contDiff.contDiffOn (mapsTo_univ _ _),?_⟩
  intro i hi p hp
  have hm : MapsTo A (tube r) univ := mapsTo_univ _ _
  have H := affine_iterated_bound A.toContinuousAffineMap uniqueDiffOn_univ hU hm hp
    ((cutoff_smooth a b).contDiffOn.of_le (by simp : (i : ℕ∞ω) ≤ ∞))
  refine H.trans ((mul_le_mul_of_nonneg_left
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ²)) (norm_nonneg _)).trans ?_)
  rw [mul_one]
  exact h i hi p.2 (ball_subset_closedBall hp.2)

private theorem time_rate_periodic {L T : ℝ} {a : ℝ → ℝ → ℝ³}
    (h : ∀ t ∈ Icc 0 T, Periodic (a · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Periodic (timeRate T a · t) L :=
  fun s ↦ derivWithin_congr (fun τ hτ ↦ h τ hτ s) (h t ht s)

def frameVelocity (B : FilamentData) (s : ℝ) (z : ℝ²) (t : ℝ) : ℝ³ :=
  tubePoint (timeRate B.T B.γ · t) (timeRate B.T B.e₁ · t) (timeRate B.T B.e₂ · t) s z

def frameAcceleration (B : FilamentData) (s : ℝ) (z : ℝ²) (t : ℝ) : ℝ³ :=
  tubePoint (timeRate B.T (timeRate B.T B.γ) · t) (timeRate B.T (timeRate B.T B.e₁) · t)
    (timeRate B.T (timeRate B.T B.e₂) · t) s z

private theorem tube_comp_smooth {B : FilamentData} {g a b : ℝ → ℝ → ℝ³}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 B.T))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 B.T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 B.T)) :
    ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ tubePoint (g · p.2) (a · p.2) (b · p.2) p.1.1 p.1.2)
      (tube (8*B.d) ×ˢ Icc 0 B.T) := by
  let A (p : Q × ℝ) := (p.1.1,p.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk contDiff_snd
  have hm : MapsTo A (tube (8*B.d) ×ˢ Icc 0 B.T) (univ ×ˢ Icc 0 B.T) :=
    fun p hp ↦ ⟨mem_univ _,hp.2⟩
  have hProj (i : Fin 2) : ContDiff ℝ ∞ (fun p : Q × ℝ ↦ p.1.2 i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd
  exact ((hg.comp hA.contDiffOn hm).add ((hProj 0).contDiffOn.smul (ha.comp hA.contDiffOn hm))).add
    ((hProj 1).contDiffOn.smul (hb.comp hA.contDiffOn hm))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2600000 in
theorem velocity_construct {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → IsMovingTube K B → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) →
      ∃ (Y : ℝ³ → ℝ → ℝ³),
        ContDiffOn ℝ ∞ (uncurry Y) (slab B.T) ∧
        (∀ t ∈ Icc 0 B.T, ∀ x, (∀ i ≤ 2, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ C*B.ε^(i-1:ℝ)) ∧
          ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 B.T) t) x‖ ≤ C*B.ε^(i-1:ℝ)) ∧
        (∀ t ∈ Icc 0 B.T, ∀ x, 13/2*B.d/B.ε ≤ B.dist t x → Y x t = 0) ∧
        ∀ t ∈ Icc 0 B.T, ∀ s y, ‖y‖ ≤ 6*B.d/B.ε →
          HasDerivWithinAt (fun τ ↦ B.point τ s y) (Y (B.point t s y) t) (Icc 0 B.T) t := by
  let r := 8*d
  let J (n : ℕ) (A : ℝ) := A+‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^n*(max 1 r)*A+
    ‖lsmul ℝ ℝ (E := ℝ³)‖*(2:ℝ)^n*(max 1 r)*A
  have hr : 0 < r := by positivity
  have hK₀ := zero_le_one.trans hK
  have hJ (n : ℕ) (A : ℝ) (hA : 0 ≤ A) : 0 ≤ J n A := by dsimp [J]; positivity
  obtain ⟨D₂,hD₂,hTransfer₂⟩ := spatial_transfer (E := ℝ³) 2 (hJ 3 K hK₀) hr hK
  obtain ⟨D₁,hD₁,hTransfer₁⟩ := spatial_transfer (E := ℝ³) 1 (hJ 3 K hK₀) hr hK
  obtain ⟨A,hA,hCut⟩ := cutoff_jet r (6*d) (25/4*d) 2
  obtain ⟨F,hF,hCut'⟩ := cutoff_jet r (25/4*d) (13/2*d) 1
  let N := ‖lsmul ℝ ℝ (E := ℝ³)‖*4*A*J 2 K
  let M := ‖lsmul ℝ ℝ (E := ℝ³)‖*2*F*J 1 K
  let C₀ := D₂*N
  let C₁ := D₁*N+2*(D₁*M)*C₀
  have hN : 0 ≤ N := by dsimp [N]; positivity [hJ 2 K hK₀]
  have hM : 0 ≤ M := by dsimp [M]; positivity [hJ 1 K hK₀]
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left _ _),?_⟩
  intro w P B μ hdB h hBg
  obtain ⟨_,hT,he,hd'⟩ := h.positive
  have hR : 8*B.d = r := by rw [hdB]
  have hLam (t : ℝ) (ht : t ∈ Icc 0 B.T) := (hBg t ht).speed_mem
  have hFamily (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      TimeJets B.T univ 3 f K K K :=
    timeJets_from_mixed hT hK₀ (h.frameSmooth f hf)
      (fun k hk q hq s t ht ↦ (hBg t ht).curveJets f hf k (hk.trans (by decide)) q hq s)
  have hγ := hFamily B.γ (by simp)
  have h₁ := hFamily B.e₁ (by simp)
  have h₂ := hFamily B.e₂ (by simp)
  have hFull (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      JetBound 1 (univ ×ˢ Icc 0 B.T) (uncurry f) (4*K) :=
    (TerminalOuter.curve_jet hT hK₀ (h.frameSmooth f hf)
      (fun k hk q hq s t ht ↦ (hBg t ht).curveJets f hf k (hk.trans (by decide)) q hq s)).of_le_order (by decide)
  have hChart : JetBound 1 (tube (8*B.d) ×ˢ Icc 0 B.T)
      (fun p ↦ point B p.2 p.1.1 p.1.2) (J 1 (4*K)) := by
    rw [hR]
    exact model_jet hT hr (hFull B.γ (by simp)) (hFull B.e₁ (by simp)) (hFull B.e₂ (by simp))
  have hX t (ht : t ∈ Icc 0 B.T) :
      JetBound 3 (tube r) (uncurry (tubePoint (B.γ · t) (B.e₁ · t) (B.e₂ · t))) (J 3 K) :=
    point_jet hr (hγ.value t ht) (h₁.value t ht) (h₂.value t ht)
  let χ := cutoff (6*d) (25/4*d)
  let χ' := cutoff (25/4*d) (13/2*d)
  let f (s : ℝ) (z : ℝ²) (t : ℝ) := χ z • frameVelocity B s z t
  let g (s : ℝ) (z : ℝ²) (t : ℝ) := χ z • frameAcceleration B s z t
  let v (s : ℝ) (z : ℝ²) (t : ℝ) := χ' z • frameVelocity B s z t
  let F₀ := pull B f
  let F₁ := pull B g
  let F₂ := pull B v
  have hH₀ : 6*d < 25/4*d := by linarith
  have hH₁ : 25/4*d < 13/2*d := by linarith
  have hf0 : ∀ s z t, t ∈ Icc 0 B.T → 25/4*d ≤ ‖z‖ → f s z t = 0 := by
    intro s z t ht hz
    simp [f,χ,cutoff_zero (by positivity : 0 ≤ 6*d) hH₀ hz]
  have hg0 : ∀ s z t, t ∈ Icc 0 B.T → 25/4*d ≤ ‖z‖ → g s z t = 0 := by
    intro s z t ht hz
    simp [g,χ,cutoff_zero (by positivity : 0 ≤ 6*d) hH₀ hz]
  have hv0 : ∀ s z t, t ∈ Icc 0 B.T → 13/2*d ≤ ‖z‖ → v s z t = 0 := by
    intro s z t ht hz
    simp [v,χ',cutoff_zero (by positivity : 0 ≤ 25/4*d) hH₁ hz]
  have hs₀ : 25/4*d < 8*B.d := by rw [hdB]; linarith
  have hs₁ : 13/2*d < 8*B.d := by rw [hdB]; linarith
  have hFper (a : ℝ → ℝ → ℝ³) (ha : a ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (t : ℝ) (ht : t ∈ Icc 0 B.T) : Periodic (a · t) B.L := by
    have H := (physical_tube h ht).periodic
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    exacts [H.1,H.2.1,H.2.2]
  have hpRate (a : ℝ → ℝ → ℝ³) (ha : a ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (t : ℝ) (ht : t ∈ Icc 0 B.T) : Periodic (timeRate B.T a · t) B.L :=
    time_rate_periodic (hFper a ha) ht
  have hpAcc (a : ℝ → ℝ → ℝ³) (ha : a ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (t : ℝ) (ht : t ∈ Icc 0 B.T) : Periodic (timeRate B.T (timeRate B.T a) · t) B.L :=
    time_rate_periodic (hpRate a ha) ht
  have hpF (t : ℝ) (ht : t ∈ Icc 0 B.T) (z : ℝ²) : Periodic (fun s ↦ frameVelocity B s z t) B.L := by
    intro s
    simp only [frameVelocity,tubePoint,hpRate B.γ (by simp) t ht s,
      hpRate B.e₁ (by simp) t ht s,hpRate B.e₂ (by simp) t ht s]
  have hpG (t : ℝ) (ht : t ∈ Icc 0 B.T) (z : ℝ²) : Periodic (fun s ↦ frameAcceleration B s z t) B.L := by
    intro s
    simp only [frameAcceleration,tubePoint,hpAcc B.γ (by simp) t ht s,
      hpAcc B.e₁ (by simp) t ht s,hpAcc B.e₂ (by simp) t ht s]
  have hpf (t : ℝ) (ht : t ∈ Icc 0 B.T) (z : ℝ²) (_ : ‖z‖ < 8*B.d) :
      Periodic (fun s ↦ f s z t) B.L := fun s ↦ congrArg (χ z • ·) (hpF t ht z s)
  have hpg (t : ℝ) (ht : t ∈ Icc 0 B.T) (z : ℝ²) (_ : ‖z‖ < 8*B.d) :
      Periodic (fun s ↦ g s z t) B.L := fun s ↦ congrArg (χ z • ·) (hpG t ht z s)
  have hpv (t : ℝ) (ht : t ∈ Icc 0 B.T) (z : ℝ²) (_ : ‖z‖ < 8*B.d) :
      Periodic (fun s ↦ v s z t) B.L := fun s ↦ congrArg (χ' z • ·) (hpF t ht z s)
  have hs (a : ℝ → ℝ → ℝ³) (ha : a ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ContDiffOn ℝ ∞ (uncurry (timeRate B.T a)) (univ ×ˢ Icc 0 B.T) :=
    timeRate_smooth hT uniqueDiffOn_univ (h.frameSmooth a ha)
  have hfSm : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ frameVelocity B p.1.1 p.1.2 p.2)
      (tube (8*B.d) ×ˢ Icc 0 B.T) := tube_comp_smooth (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
  have hgSm : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ frameAcceleration B p.1.1 p.1.2 p.2)
      (tube (8*B.d) ×ˢ Icc 0 B.T) := tube_comp_smooth
    (timeRate_smooth hT uniqueDiffOn_univ (hs _ (by simp)))
    (timeRate_smooth hT uniqueDiffOn_univ (hs _ (by simp)))
    (timeRate_smooth hT uniqueDiffOn_univ (hs _ (by simp)))
  have hF₀ := pull_smooth h hK hLam hChart
    (((cutoff_smooth _ _).comp contDiff_fst.snd).contDiffOn.smul hfSm) hpf hs₀ hf0
  have hF₁ := pull_smooth h hK hLam hChart
    (((cutoff_smooth _ _).comp contDiff_fst.snd).contDiffOn.smul hgSm) hpg hs₀ hg0
  have hF₂ := pull_smooth h hK hLam hChart
    (((cutoff_smooth _ _).comp contDiff_fst.snd).contDiffOn.smul hfSm) hpv hs₁ hv0
  have hSpace (t : ℝ) (ht : t ∈ Icc 0 B.T) :
      JetBound 2 univ (F₀ · t) C₀ ∧ JetBound 1 univ (F₁ · t) (D₁*N) ∧
        JetBound 1 univ (F₂ · t) (D₁*M) := by
    have hU : UniqueDiffOn ℝ (tube r) := (isOpen_univ.prod isOpen_ball).uniqueDiffOn
    have hB (q : ℝ) (hq : q ∈ Icc 0 B.T) :
        IsControlledTube K B.L r (speed B.γ q) (B.γ · q) (B.e₁ · q) (B.e₂ · q) := hR ▸ physical_tube h hq
    refine ⟨pull_bound h hD₂ hF₀ hpf hs₀ hf0 ?_ ?_ t ht,
      pull_bound h hD₁ hF₁ hpg hs₀ hg0 ?_ ?_ t ht,pull_bound h hD₁ hF₂ hpv hs₁ hv0 ?_ ?_ t ht⟩
    · intro q hq
      rw [hR]
      have HH := hCut.bilinear (lsmul ℝ ℝ) (point_jet hr ((hγ.rate q hq).of_le_order (by decide : 2 ≤ 3))
        ((h₁.rate q hq).of_le_order (by decide)) ((h₂.rate q hq).of_le_order (by decide))) hU
      simpa only [f,g,χ,frameVelocity,frameAcceleration,uncurry,lsmul_apply,N,J,show (2:ℝ)^2 = 4 by norm_num] using HH
    · intro q hq
      rw [hR]
      exact hTransfer₂ (hB q hq) (hLam q hq) (hX q hq)
    · intro q hq
      rw [hR]
      have HH := hCut.bilinear (lsmul ℝ ℝ) (point_jet hr ((hγ.accel q hq).of_le_order (by decide : 2 ≤ 3))
        ((h₁.accel q hq).of_le_order (by decide)) ((h₂.accel q hq).of_le_order (by decide))) hU
      simpa only [f,g,χ,frameVelocity,frameAcceleration,uncurry,lsmul_apply,N,J,show (2:ℝ)^2 = 4 by norm_num] using HH.of_le_order (by decide : 1 ≤ 2)
    · intro q hq
      rw [hR]
      exact hTransfer₁ (hB q hq) (hLam q hq) ((hX q hq).of_le_order (by decide))
    · intro q hq
      rw [hR]
      have HH := hCut'.bilinear (lsmul ℝ ℝ) (point_jet hr ((hγ.rate q hq).of_le_order (by decide : 1 ≤ 3))
        ((h₁.rate q hq).of_le_order (by decide)) ((h₂.rate q hq).of_le_order (by decide))) hU
      simpa only [v,χ',frameVelocity,uncurry,lsmul_apply,M,J,pow_one] using HH
    · intro q hq
      rw [hR]
      exact hTransfer₁ (hB q hq) (hLam q hq) ((hX q hq).of_le_order (by decide))
  have hMat (s : ℝ) (z : ℝ²) (t : ℝ) (ht : t ∈ Icc 0 B.T) :
      HasDerivWithinAt (f s z) (g s z t) (Icc 0 B.T) t := by
    have hDeriv (a : ℝ → ℝ → ℝ³) (ha : a ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
      ((ModulationTime.time_slice (hs a ha) s t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    exact (((hDeriv B.γ (by simp)).add ((hDeriv B.e₁ (by simp)).const_smul (z 0))).add
      ((hDeriv B.e₂ (by simp)).const_smul (z 1))).const_smul (χ z)
  have hEuler (t : ℝ) (ht : t ∈ Icc 0 B.T) (x : ℝ³) :
      derivWithin (F₀ x) (Icc 0 B.T) t = F₁ x t - fderiv ℝ (F₀ · t) x (F₂ x t) := by
    by_cases hx : dist B t x ≤ 25/4*d
    · obtain ⟨p,hp,hz,rfl⟩ := point_exists h ht (hx.trans_lt hs₀)
      have hpz : ‖p.2‖ ≤ 25/4*d := (point_in_tube h ht p.1 hz).symm.trans_le hx
      have hA := material_chain hT hF₀ ht (point_rate B h ht p.1 p.2)
      have hB := (hMat p.1 p.2 t ht).congr
        (fun τ hτ ↦ pull_point h hτ (hpf τ hτ) p.1 hz)
        (pull_point h ht (hpf t ht) p.1 hz)
      have hEq := (hA.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
        (hB.derivWithin (uniqueDiffOn_Icc hT t ht))
      dsimp only [F₁,F₂]
      rw [pull_point h ht (hpg t ht) p.1 hz,pull_point h ht (hpv t ht) p.1 hz]
      change _ = _ - fderiv ℝ (F₀ · t) _ (χ' p.2 • frameVelocity B p.1 p.2 t)
      rw [show χ' p.2 = 1 from cutoff_one (by positivity) hH₁ hpz,one_smul]
      exact eq_sub_of_add_eq hEq
    · have hNear := dist_above h ht (lt_of_not_ge hx)
      have hTime : F₀ x =ᶠ[𝓝[Icc 0 B.T] t] fun _ ↦ 0 := by
        have hMap : Tendsto (fun τ : ℝ ↦ (x,τ)) (𝓝[Icc 0 B.T] t) (𝓝[slab B.T] (x,t)) :=
          ((continuous_const.prodMk continuous_id).continuousWithinAt).tendsto_nhdsWithin
            (fun _ hτ ↦ ⟨mem_univ _,hτ⟩)
        filter_upwards [hMap.eventually hNear,self_mem_nhdsWithin] with τ hτ hτ'
        exact pull_zero h hf0 hτ' hτ.le
      have hSpace := (isOpen_lt continuous_const (continuous_infDist_pt _)).mem_nhds (lt_of_not_ge hx)
      have hLoc : (F₀ · t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hSpace] with y hy using pull_zero h hf0 ht hy.le
      dsimp only [F₁]
      rw [hTime.derivWithin_eq_of_mem ht,derivWithin_fun_const,
        hLoc.fderiv_eq,fderiv_const_apply,pull_zero h hg0 ht (le_of_not_ge hx),zero_apply,sub_zero]
  have hEulerBound (t : ℝ) (ht : t ∈ Icc 0 B.T) :
      JetBound 1 univ (fun x ↦ derivWithin (F₀ x) (Icc 0 B.T) t) C₁ := by
    obtain ⟨h0,h1,h2⟩ := hSpace t ht
    have hD : JetBound 1 univ (fderiv ℝ (F₀ · t)) C₀ := by
      refine ⟨hC₀,((contDiffOn_univ.mp h0.smooth).fderiv_right (by simp)).contDiffOn,?_⟩
      intro i hi x _
      rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_fderiv]
      simpa only [iteratedFDerivWithin_univ] using h0.bound (i+1) (by omega) x (mem_univ x)
    let u (x : ℝ³) := fderiv ℝ (F₀ · t) x (F₂ x t)
    have hU : ContDiffOn ℝ ∞ u univ := hD.smooth.clm_apply h2.smooth
    have hu : JetBound 1 univ u (2*(D₁*M)*C₀) := by
      refine ⟨by positivity,hU,?_⟩
      intro i hi x _
      have hNx : ‖F₂ x t‖ ≤ D₁*M := by
        simpa only [norm_iteratedFDerivWithin_zero] using h2.bound 0 (Nat.zero_le _) x (mem_univ _)
      have hDx : ‖fderiv ℝ (F₀ · t) x‖ ≤ C₀ := by
        simpa only [norm_iteratedFDerivWithin_zero] using hD.bound 0 (Nat.zero_le _) x (mem_univ _)
      interval_cases i
      · rw [norm_iteratedFDerivWithin_zero]
        exact ((fderiv ℝ (F₀ · t) x).le_opNorm _).trans
          ((mul_le_mul hDx hNx (norm_nonneg _) hC₀).trans (by nlinarith only [mul_nonneg hM hD₁,mul_nonneg (mul_nonneg hD₁ hM) hC₀]))
      · rw [norm_iteratedFDerivWithin_one _ uniqueDiffWithinAt_univ,fderivWithin_univ]
        have hDiffA := (contDiffOn_univ.mp hD.smooth).differentiable (by simp) x
        have hDiffB := (contDiffOn_univ.mp h2.smooth).differentiable (by simp) x
        have H := (hDiffA.hasFDerivAt.clm_apply hDiffB.hasFDerivAt).fderiv
        change fderiv ℝ u x = _ at H
        rw [H]
        refine opNorm_le_bound _ (by positivity) fun z ↦ ?_
        simp only [add_apply,flip_apply]
        have HA := hD.bound 1 le_rfl x (mem_univ x)
        have HB := h2.bound 1 le_rfl x (mem_univ x)
        rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at HA HB
        have H₁ := ((fderiv ℝ (F₀ · t) x).le_opNorm _).trans
          (mul_le_mul hDx (((fderiv ℝ (F₂ · t) x).le_opNorm z).trans
            (mul_le_mul_of_nonneg_right HB (norm_nonneg _))) (norm_nonneg _) hC₀)
        have H₂ := ((fderiv ℝ (fderiv ℝ (F₀ · t)) x z).le_opNorm _).trans
          (mul_le_mul (((fderiv ℝ (fderiv ℝ (F₀ · t)) x).le_opNorm z).trans
            (mul_le_mul_of_nonneg_right HA (norm_nonneg _))) hNx (norm_nonneg _) (by positivity))
        exact ((norm_add_le ..).trans (add_le_add H₁ H₂)).trans_eq (by ring)
    have hNeg : JetBound 1 univ (-u) (2*(D₁*M)*C₀) := by
      refine ⟨hu.nonneg,hu.smooth.neg,?_⟩
      intro i hi x hx
      rw [iteratedFDerivWithin_neg_apply uniqueDiffOn_univ hx,norm_neg]
      exact hu.bound i hi x hx
    refine (h1.add hNeg uniqueDiffOn_univ).congr ?_
    intro x _
    exact (hEuler t ht x).trans (sub_eq_add_neg _ _)
  let Y (x : ℝ³) (t : ℝ) := B.ε⁻¹ • F₀ (B.ε • x) t
  have hY : ContDiffOn ℝ ∞ (uncurry Y) (slab B.T) := by
    let A : ℝ³ × ℝ →L[ℝ] ℝ³ × ℝ := ((B.ε • ContinuousLinearMap.id ℝ ℝ³).comp
      (fst ℝ ℝ³ ℝ)).prod (snd ℝ ℝ³ ℝ)
    exact (hF₀.comp A.contDiff.contDiffOn
      (show MapsTo A (slab B.T) (slab B.T) from fun p hp ↦ ⟨mem_univ _,hp.2⟩)).const_smul B.ε⁻¹
  have bound_scaled {G : ℝ³ → ℝ³} {j : ℕ} {C : ℝ} (hG : JetBound j univ G C)
      (i : ℕ) (hi : i ≤ j) (x : ℝ³) :
      ‖iteratedFDeriv ℝ i (fun y ↦ B.ε⁻¹ • G (B.ε • y)) x‖ ≤ C*B.ε^(i-1:ℝ) := by
    have hb := hG.bound i hi (B.ε • x) (mem_univ _)
    rw [iteratedFDerivWithin_univ] at hb
    let A : ℝ³ →L[ℝ] ℝ³ := B.ε • ContinuousLinearMap.id ℝ ℝ³
    have hs : ContDiff ℝ ∞ G := contDiffOn_univ.mp hG.smooth
    have hComp : ContDiff ℝ ∞ (fun y : ℝ³ ↦ G (B.ε • y)) := hs.comp A.contDiff
    change ‖iteratedFDeriv ℝ i (B.ε⁻¹ • (fun y ↦ G (B.ε • y))) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (hComp.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
    refine (mul_le_mul_of_nonneg_left ((TerminalOuter.scaled_spatial he.le hs x).trans
      (mul_le_mul_of_nonneg_right hb (pow_nonneg he.le _))) (inv_nonneg.mpr he.le)).trans_eq ?_
    rw [Real.rpow_sub he,Real.rpow_natCast,Real.rpow_one,div_eq_mul_inv]
    ring
  refine ⟨Y,hY,?_,?_,?_⟩
  · intro t ht x
    refine ⟨fun i hi ↦ (bound_scaled (hSpace t ht).1 i hi x).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg he.le _)),fun i hi ↦ ?_⟩
    have H (y : ℝ³) : derivWithin (Y y) (Icc 0 B.T) t =
        B.ε⁻¹ • derivWithin (F₀ (B.ε • y)) (Icc 0 B.T) t :=
      (((ModulationTime.time_slice hF₀ _ t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.const_smul
        B.ε⁻¹).derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [funext H]
    exact (bound_scaled (hEulerBound t ht) i hi x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg he.le _))
  · intro t ht x hx
    have HH : 25/4*d ≤ dist B t (B.ε • x) := by
      rw [dist_scale B he t x]
      have H := (div_le_iff₀ he).mp hx
      rw [hdB] at H
      nlinarith only [H,hd]
    simp [Y,F₀,pull_zero h hf0 ht HH]
  · intro t ht s y hy
    let z := B.ε • y
    have hz : ‖z‖ ≤ 6*d := by
      rw [norm_smul,Real.norm_of_nonneg he.le]
      have HH := (le_div_iff₀ he).mp hy
      simpa only [hdB,mul_comm B.ε] using HH
    have hz' : ‖z‖ < 8*B.d := hz.trans_lt (by rw [hdB]; linarith)
    have HH : Y (B.point t s y) t = B.ε⁻¹ • frameVelocity B s z t := by
      change B.ε⁻¹ • F₀ (B.ε • B.point t s y) t = _
      dsimp only [F₀]
      rw [← point_scale B he,pull_point h ht (hpf t ht) s hz']
      simp [f,χ,cutoff_one (by positivity : 0 ≤ 6*d) hH₀ hz]
    have hPt : (fun τ ↦ B.point τ s y) = fun τ ↦ B.ε⁻¹ • point B τ s z := by
      funext τ
      rw [point_scale B he,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    rw [HH,hPt]
    exact (point_rate B h ht s z).const_smul B.ε⁻¹

end GPFilament.GaugeField
