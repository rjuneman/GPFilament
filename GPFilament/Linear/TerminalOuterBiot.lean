/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalOuterJets
public import GPFilament.Approximation.FarPhaseRegular
import GPFilament.Approximation.StageResidualExterior
import GPFilament.Approximation.FarPhaseBiotBounds
import GPFilament.Approximation.FarPhaseCurveJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Mixed exterior Biot–Savart derivatives using two joint jets of the curve -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalOuter

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

set_option maxHeartbeats 1000000 in
theorem biot_direction_jet {L r B : ℝ} (hL : 0 < L) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {T : ℝ} (_hT : 0 < T) {γ : ℝ → ℝ → ℝ³},
      JetBound 2 (univ ×ˢ Icc 0 T) (uncurry γ) B →
      ∀ u : ℝ³, JetBound 1 (Slab T)
        (directionWithin (Slab T) (u,0) (fun z ↦ bsRegular r L (γ · z.2) z.1)) (C*‖u‖) := by
  obtain ⟨J,hJ,hKernel⟩ := StageResidual.regularKernel_jet hr 2
  let C := (1/2)*L*(‖Field.cross‖*2*B*(J*(1+B)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro T hT γ hg u
  let S := Slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let d (x : ℝ³) := fderiv ℝ (regularKernel r) x u
  have hd : JetBound 1 univ d (‖u‖*J) := by
    have H := (Bounds.ofJetBound hKernel).dir uniqueDiffOn_univ u
    have H' := H.congr (show EqOn d _ univ from fun _ _ ↦ by
      simp only [directionWithin,fderivWithin_univ,d])
    exact ⟨by positivity,H'.smooth,H'.bound⟩
  let K (x y : ℝ³) := d (x-y)
  let P (s : ℝ) (z : ℝ³ × ℝ) := z.1-γ s z.2
  have hP (s : ℝ) : ContDiffOn ℝ ∞ (P s) S :=
    contDiff_fst.contDiffOn.sub (freeze_jet hT (hg.of_le_order (by decide : 1 ≤ 2)) univ isOpen_univ s).smooth
  have hPD (s : ℝ) (z : ℝ³ × ℝ) (hz : z ∈ S) : ‖fderivWithin ℝ (P s) S z‖ ≤ 1+B := by
    have H := (freeze_jet hT (hg.of_le_order (by decide : 1 ≤ 2)) univ isOpen_univ s)
    have hb := H.bound 1 le_rfl z hz
    change ‖iteratedFDerivWithin ℝ 1 (fun p ↦ γ s p.2) S z‖ ≤ B at hb
    rw [norm_iteratedFDerivWithin_one _ (hS z hz)] at hb
    have hF : HasFDerivWithinAt (P s)
        (fst ℝ ℝ³ ℝ - fderivWithin ℝ (fun p ↦ γ s p.2) S z) S z :=
      (fst ℝ ℝ³ ℝ).hasFDerivWithinAt.sub
        ((H.smooth z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [hF.fderivWithin (hS z hz)]
    exact (norm_sub_le ..).trans (add_le_add (norm_fst_le ℝ ℝ³ ℝ) hb)
  have hk (s : ℝ) (_ : s ∈ Icc 0 L) :
      Bounds 1 S (fun z ↦ K z.1 (γ s z.2)) (fun _ ↦ ‖u‖*J*(1+B)) := by
    refine ⟨hd.smooth.comp (hP s) (mapsTo_univ _ _),?_⟩
    intro i hi z hz
    have H := hd.bound i hi (P s z) (mem_univ _)
    interval_cases i
    · simp only [norm_iteratedFDerivWithin_zero] at H ⊢
      exact H.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    · rw [norm_iteratedFDerivWithin_one _ (hS z hz)]
      rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at H
      have h := (contDiffOn_univ.mp hd.smooth).differentiable (by simp) (P s z)
      have hd' := (h.hasFDerivAt.comp_hasFDerivWithinAt z
        ((hP s z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin (hS z hz)
      change ‖fderivWithin ℝ (d ∘ P s) S z‖ ≤ _
      rw [hd']
      exact (opNorm_comp_le ..).trans (mul_le_mul H (hPD s z hz) (norm_nonneg _) (by positivity))
  have harg : ContDiffOn ℝ ∞
      (fun p : (ℝ³ × ℝ) × ℝ ↦ p.1.1-γ p.2 p.1.2) (S ×ˢ Icc 0 L) :=
    contDiff_fst.fst.contDiffOn.sub (hg.smooth.comp
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
      (fun _ h ↦ ⟨mem_univ _,h.1.2⟩))
  have hModel := biotModel_bounds hL 1 hT isOpen_univ hg hk
    (show ContDiffOn ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦ K w.1.1 (γ w.2 w.1.2))
      (S ×ˢ Icc 0 L) from hd.smooth.comp harg (mapsTo_univ _ _))
  have hModel' : JetBound 1 S (biotModel L K γ) (C*‖u‖) :=
    ⟨by positivity,hModel.smooth,fun i hi z hz ↦
      (hModel.bound i hi z hz).trans_eq (by dsimp [C]; ring)⟩
  refine hModel'.congr ?_
  rintro ⟨x,t⟩ hz
  let H (x : ℝ³) (s : ℝ) := Field.cross (deriv (γ · t) s) (regularKernel r (x-γ s t))
  have hSlice : ContDiff ℝ ∞ (γ · t) := SolidAngle.smooth_slice hg.smooth hz.2
  have hH : ContDiffOn ℝ ∞ (uncurry H) ((univ : Set ℝ³) ×ˢ Icc 0 L) := by
    have hTang := (contDiff_infty_iff_deriv.mp hSlice).2.comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ³ × ℝ → ℝ))
    have hArg := contDiff_fst.sub (hSlice.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ³ × ℝ → ℝ)))
    exact (Field.cross.contDiff.comp hTang).clm_apply
      ((regularKernel_smooth hr).comp hArg) |>.contDiffOn
  have hBS : ContDiffOn ℝ ∞ (uncurry (fun x t ↦ bsRegular r L (γ · t) x)) S := by
    obtain ⟨_,_,h⟩ := StageResidual.regular_phase_jets hr hL hB 1
    exact (h hT hg).1.smooth
  have htm : t ∈ Icc 0 T := hz.2
  have Hslice := direction_slice uniqueDiffOn_univ (uniqueDiffOn_Icc hT) hBS (mem_univ x) htm u
  change directionWithin univ u (bsRegular r L (γ · t)) x =
    directionWithin (Slab T) (u,0) (fun z ↦ bsRegular r L (γ · z.2) z.1) (x,t) at Hslice
  rw [← Hslice]
  let scale : ℝ³ →L[ℝ] ℝ³ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ³
  have hFull : UniqueDiffOn ℝ ((univ : Set ℝ³) ∩ univ) := by
    simpa only [inter_univ] using (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ³))
  have hH' : ContDiffOn ℝ ∞ (uncurry H) (((univ : Set ℝ³) ∩ univ) ×ˢ Icc 0 L) := by
    simpa only [inter_univ] using hH
  have hInt : ContDiffOn ℝ ∞ (fun y ↦ ∫ s in (0:ℝ)..L, H y s) univ := by
    simpa only [inter_univ] using interval_integral_contDiffOn convex_univ isOpen_univ hFull hL hH'
  have hScale := direction_chain uniqueDiffOn_univ hInt isOpen_univ scale.contDiff.contDiffOn
    (mapsTo_univ _ _) (mem_univ x) u
  rw [scale.fderiv] at hScale
  change directionWithin univ u (scale ∘ (fun y ↦ ∫ s in (0:ℝ)..L, H y s)) x = _
  have hDiffInt : directionWithin univ u (fun y ↦ ∫ s in (0:ℝ)..L, H y s) x =
      ∫ s in (0:ℝ)..L, directionWithin univ u (H · s) x := by
    simpa only [inter_univ] using direction_integral convex_univ isOpen_univ hFull hL hH'
      (show x ∈ (univ : Set ℝ³) ∩ univ from ⟨mem_univ _,mem_univ _⟩) u
  rw [hScale,hDiffInt]
  change (1/2:ℝ) • (∫ s in (0:ℝ)..L, directionWithin univ u (H · s) x) = _
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hP' : HasFDerivAt (fun y : ℝ³ ↦ y-γ s t) (ContinuousLinearMap.id ℝ ℝ³) x := by
    have H := (hasFDerivAt_id x (𝕜 := ℝ)).sub (hasFDerivAt_const (γ s t) x)
    change HasFDerivAt (fun y : ℝ³ ↦ y-γ s t) (ContinuousLinearMap.id ℝ ℝ³-0) x at H
    rwa [sub_zero] at H
  have hD := (regularKernel_smooth hr).differentiable (by simp) (x-γ s t)
  have hK' := hD.hasFDerivAt.comp x hP'
  have HH := (Field.cross (deriv (γ · t) s)).hasFDerivAt.comp x hK'
  change HasFDerivAt (H · s) _ x at HH
  change fderivWithin ℝ (H · s) univ x u = _
  rw [fderivWithin_univ,HH.fderiv]
  rfl

set_option maxHeartbeats 1000000 in
theorem biot_mixed {L r B : ℝ} (hL : 0 < L) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {T : ℝ} (_hT : 0 < T) {γ : ℝ → ℝ → ℝ³},
      JetBound 2 (univ ×ˢ Icc 0 T) (uncurry γ) B →
      let f (x : ℝ³) (t : ℝ) := bsRegular r L (γ · t) x
      JetBound 1 (Slab T) (uncurry f) C ∧
      (∀ q ≤ 1, ∀ t ∈ Icc 0 T,
        JetBound 1 univ (fun x ↦ iteratedDerivWithin q (f x) (Icc 0 T) t) C) ∧
      ∀ t ∈ Icc 0 T, ∀ x,
        |rateRegular r L (γ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) x| ≤ C := by
  obtain ⟨A,hA,hRegular⟩ := StageResidual.regular_phase_jets hr hL hB 1
  obtain ⟨D,hD,hDx⟩ := biot_direction_jet hL hr hB
  refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
  intro T hT γ hg f
  obtain ⟨hf,hrate⟩ := hRegular hT hg
  change JetBound 1 (Slab T) (uncurry f) A at hf
  let S := Slab T
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hI
  refine ⟨hf.mono (le_max_left _ _),?_,?_⟩
  · intro q hq t ht
    interval_cases q
    · simpa only [iteratedDerivWithin_zero] using ((space_jet hT hf) t ht).mono (le_max_left A D)
    · simp only [iteratedDerivWithin_one]
      let b (x : ℝ³) (t : ℝ) := derivWithin (f x) (Icc 0 T) t
      have hb : JetBound 0 S (uncurry b) A := time_jet hT hf
      have hSlice := (space_jet hT hb) t ht
      refine ⟨hA.trans (le_max_left _ _),hSlice.smooth,?_⟩
      intro i hi x _
      interval_cases i
      · exact (hSlice.bound 0 le_rfl x (mem_univ _)).trans (le_max_left _ _)
      · rw [norm_iteratedFDerivWithin_one _ uniqueDiffWithinAt_univ, fderivWithin_univ]
        refine opNorm_le_bound _ (hA.trans (le_max_left _ _)) fun u ↦ ?_
        let d (x : ℝ³) (t : ℝ) := directionWithin S (u,0) (uncurry f) (x,t)
        have hd : JetBound 1 S (uncurry d) (D*‖u‖) := hDx hT hg u
        have hdt := (time_jet hT hd).bound 0 le_rfl (x,t) ⟨mem_univ _,ht⟩
        rw [norm_iteratedFDerivWithin_zero] at hdt
        have hclosure : (x,t) ∈ closure (interior S) := by
          change (x,t) ∈ closure (interior ((univ : Set ℝ³) ×ˢ Icc 0 T))
          rw [interior_prod_eq,closure_prod_eq,interior_univ,closure_univ,closure_interior_Icc hT.ne]
          exact ⟨mem_univ _,ht⟩
        have H := direction_commute hS hf.smooth (hx := ⟨mem_univ x,ht⟩) hclosure (u,0) (0,1)
        have he : EqOn (uncurry b) (directionWithin S (0,1) (uncurry f)) S :=
          fun z hz ↦ time_slice hT hf.smooth hz.2 z.1
        have hxt : (x,t) ∈ S := ⟨mem_univ _,ht⟩
        have hCong := fderivWithin_congr (𝕜 := ℝ) he (he hxt)
        change fderivWithin ℝ (directionWithin S (0,1) (uncurry f)) S (x,t) (u,0) =
          directionWithin S (0,1) (uncurry d) (x,t) at H
        have hDt := time_slice hT hd.smooth ht x
        change derivWithin (d x) (Icc 0 T) t = directionWithin S (0,1) (uncurry d) (x,t) at hDt
        rw [← hCong,← hDt] at H
        have hh := direction_slice uniqueDiffOn_univ hI hb.smooth (mem_univ x) ht u
        simp only [directionWithin,fderivWithin_univ] at hh
        change ‖fderiv ℝ (b · t) x u‖ ≤ _
        rw [hh]
        exact ((congrArg norm H).le.trans hdt).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro t ht x
    have H := hrate.bound 0 (Nat.zero_le _) (x,t) ⟨mem_univ _,ht⟩
    rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at H
    exact H.trans (le_max_left _ _)

end GPFilament.TerminalOuter
