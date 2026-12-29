/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalOuterJets
public import GPFilament.Approximation.FarPhaseRegular
public import GPFilament.Linear.TerminalTubeTimeModels
import GPFilament.Approximation.ModulationTime

/-! # Bounds for the slow-time amplitude and phase models in the exterior -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.TerminalOuter

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem time_slice_smooth {T : ℝ} (hT : 0 < T) {b : ℝ³ → ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (Slab T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    {q : ℕ} (hq : q ≤ 2) :
    ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin q (b x) (Icc 0 T) t) := by
  have h₁ := TerminalTube.timeRate_smooth hT uniqueDiffOn_univ hb
  have h₂ := TerminalTube.timeRate_smooth hT uniqueDiffOn_univ h₁
  interval_cases q
  · simpa only [iteratedDerivWithin_zero] using ModulationTime.space_slice hb ht
  · simpa only [iteratedDerivWithin_one,TerminalTube.timeRate] using ModulationTime.space_slice h₁ ht
  · have H := ModulationTime.space_slice (f := TerminalTube.timeRate T (TerminalTube.timeRate T b)) h₂ ht
    simp only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one]
    change ContDiff ℝ ∞ (fun x ↦ TerminalTube.timeRate T (TerminalTube.timeRate T b) x t)
    exact H

def amplitudePower (q : ℕ) : ℝ := if q = 0 then 15/8 else 17/8-q

theorem modulus_model {T ε : ℝ} (hT : 0 < T) (he : 0 < ε) {b : ℝ³ → ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (Slab T))
    (hBound : ∀ i ≤ 2, ∀ q ≤ 2, ∀ t ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin q (b x) (Icc 0 T) t) x‖ ≤ ε^(amplitudePower q)) :
    ∀ i ≤ 2, ∀ q ≤ 2, ∀ t ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin q (fun τ ↦ -b (ε • y) τ) (Icc 0 T) t) x‖ ≤
        ε^((i:ℝ)+amplitudePower q) := by
  intro i hi q hq t ht x
  let f (z : ℝ³) := iteratedDerivWithin q (b z) (Icc 0 T) t
  simp only [iteratedDerivWithin_fun_neg]
  change ‖iteratedFDeriv ℝ i (-(fun y ↦ f (ε • y))) x‖ ≤ _
  rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  have H := scaled_spatial he.le (time_slice_smooth hT hb ht hq) (i := i) x
  refine H.trans ((mul_le_mul_of_nonneg_right (hBound i hi q hq t ht _) (pow_nonneg he.le _)).trans_eq ?_)
  rw [Real.rpow_add he,Real.rpow_natCast,mul_comm]

/-- The spatial phase coefficient from the stage exponent, and its slow-time derivative. -/
theorem alpha_model {T T' c B : ℝ} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c) (hEq : c*T' = T)
    {a : ℝ³ → ℝ → ℝ} (ha : ContDiffOn ℝ ∞ (uncurry a) (Slab T'))
    (hB : 0 ≤ B) (hB₁ : B ≤ 1) (hBc : c⁻¹*B ≤ 1)
    (hDeriv : ∀ i, 1 ≤ i → i ≤ 3 → ∀ z ∈ Slab T',
      ‖iteratedFDerivWithin ℝ i (uncurry a) (Slab T') z‖ ≤ B) :
    let a' (x : ℝ³) (t : ℝ) := a x (t/c)
    (∀ u : ℝ³, ∀ q ≤ 1, ∀ t ∈ Icc 0 T,
      JetBound 1 univ (fun x ↦ iteratedDerivWithin q (fun τ ↦ fderiv ℝ (a' · τ) x u) (Icc 0 T) t) ‖u‖) ∧
    ∀ t ∈ Icc 0 T, ∀ x, |derivWithin (a' x) (Icc 0 T) t| ≤ 1 := by
  intro a'
  let H := (univ : Set ℝ³) ×ˢ Icc 0 T'
  have hI := uniqueDiffOn_Icc hT'
  refine ⟨?_,?_⟩
  · intro u q hq t ht
    let d (x : ℝ³) (τ : ℝ) := directionWithin H (u,0) (uncurry a) (x,τ)
    have hd : JetBound 2 H (uncurry d) (‖u‖*B) := by
      have he : uncurry d = directionWithin (Slab T') (u,0) (uncurry a) := by
        funext z
        rcases z with ⟨x,τ⟩
        rfl
      rw [he]
      change JetBound 2 (Slab T') (directionWithin (Slab T') (u,0) (uncurry a)) (‖u‖*B)
      simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg u)] using
        positive_direction hT' ha hB hDeriv (u,0)
    have hτ := ModulationTime.div_mem hc hEq ht
    have he (x : ℝ³) : EqOn (fun τ ↦ fderiv ℝ (a' · τ) x u)
        (fun τ ↦ d x (τ/c)) (Icc 0 T) := by
      intro τ hτ'
      simpa only [d,H,a',directionWithin,fderivWithin_univ] using
        direction_slice uniqueDiffOn_univ hI ha (mem_univ x) (ModulationTime.div_mem hc hEq hτ') u
    have hC (x : ℝ³) := iteratedDerivWithin_congr (n := q) (he x) ht
    interval_cases q
    · simp only [iteratedDerivWithin_zero] at hC ⊢
      refine (((space_jet hT' hd) (t/c) hτ).of_le_order (by decide : 1 ≤ 2)).mono
        (mul_le_of_le_one_right (norm_nonneg _) hB₁) |>.congr (fun x _ ↦ hC x)
    · simp only [iteratedDerivWithin_one] at hC ⊢
      let A : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
      have hA : ‖A‖ ≤ c⁻¹ := A.opNorm_le_bound (inv_nonneg.mpr hc.le) fun v ↦ by
        change ‖c⁻¹ • v‖ ≤ c⁻¹*‖v‖
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      refine ((((space_jet hT' (time_jet hT' hd)) (t/c) hτ).clm A uniqueDiffOn_univ).mono ?_).congr ?_
      · calc
          ‖A‖*(‖u‖*B) ≤ c⁻¹*(‖u‖*B) := mul_le_mul_of_nonneg_right hA (by positivity)
          _ = ‖u‖*(c⁻¹*B) := by ring
          _ ≤ ‖u‖ := mul_le_of_le_one_right (norm_nonneg _) hBc
      · intro x _
        exact (hC x).trans (scaled_time hT hc hEq hd.smooth ht x)
  · intro t ht x
    have hτ := ModulationTime.div_mem hc hEq ht
    have hd := positive_direction hT' ha hB hDeriv ((0,1) : ℝ³ × ℝ)
    have H := hd.bound 0 (Nat.zero_le _) (x,t/c) ⟨mem_univ _,hτ⟩
    rw [norm_iteratedFDerivWithin_zero] at H
    change ‖directionWithin (univ ×ˢ Icc 0 T') (0,1) (uncurry a) (x,t/c)‖ ≤ ‖((0,1) : ℝ³ × ℝ)‖*B at H
    rw [← time_slice hT' ha hτ x] at H
    change |derivWithin (fun τ ↦ a x (τ/c)) (Icc 0 T) t| ≤ 1
    rw [scaled_time hT hc hEq ha ht x,← Real.norm_eq_abs,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    have H' : ‖derivWithin (a x) (Icc 0 T') (t/c)‖ ≤ B := by
      simpa only [Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,one_mul] using H
    exact (mul_le_mul_of_nonneg_left H' (inv_nonneg.mpr hc.le)).trans hBc

def phaseModel (r L : ℝ) (γ : ℝ → ℝ → ℝ³) (a : ℝ³ → ℝ → ℝ) (u x : ℝ³) (t : ℝ) : ℝ :=
  ⟪bsRegular r L (γ · t) x,u⟫_ℝ + fderiv ℝ (a · t) x u

theorem slope_model {r L T ε C : ℝ} (hT : 0 < T) (he : 0 < ε)
    {γ : ℝ → ℝ → ℝ³} {a : ℝ³ → ℝ → ℝ}
    (hBS : JetBound 1 (Slab T) (fun z ↦ bsRegular r L (γ · z.2) z.1) C)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (Slab T))
    (hBiot : ∀ q ≤ 1, ∀ t ∈ Icc 0 T, JetBound 1 univ (fun x ↦ iteratedDerivWithin q
      (fun τ ↦ bsRegular r L (γ · τ) x) (Icc 0 T) t) C)
    (hAlpha : ∀ u : ℝ³, ∀ q ≤ 1, ∀ t ∈ Icc 0 T, JetBound 1 univ
      (fun x ↦ iteratedDerivWithin q (fun τ ↦ fderiv ℝ (a · τ) x u) (Icc 0 T) t) ‖u‖) :
    ∀ u : ℝ³, ∀ i ≤ 1, ∀ q ≤ 1, ∀ t ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin q
        (fun τ ↦ ε*phaseModel r L γ a u (ε • y) τ) (Icc 0 T) t) x‖ ≤
          (C+1)*ε^(i+1)*‖u‖ := by
  intro u i hi q hq t ht x
  let I : ℝ³ →L[ℝ] ℝ := (innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ).flip u
  have hI : ‖I‖ ≤ ‖u‖ := I.opNorm_le_bound (norm_nonneg _) fun v ↦ by
    change |⟪v,u⟫_ℝ| ≤ ‖u‖*‖v‖
    exact (abs_real_inner_le_norm v u).trans_eq (mul_comm _ _)
  let f (y : ℝ³) := iteratedDerivWithin q (phaseModel r L γ a u y) (Icc 0 T) t
  have hBound : ‖I‖*C + ‖u‖ ≤ (C+1)*‖u‖ := calc
    _ ≤ ‖u‖*C + ‖u‖ := add_le_add (mul_le_mul_of_nonneg_right hI hBS.nonneg) le_rfl
    _ = _ := by ring
  have hJet := (((hBiot q hq t ht).clm I uniqueDiffOn_univ).add
    (hAlpha u q hq t ht) uniqueDiffOn_univ).mono hBound
  have hSmooth (y : ℝ³) : ContDiffOn ℝ ∞ (fun τ ↦ fderiv ℝ (a · τ) y u) (Icc 0 T) := by
    have H := direction_slices_smooth uniqueDiffOn_univ (uniqueDiffOn_Icc hT) ha u
    simp only [directionWithin,fderivWithin_univ] at H
    exact ModulationTime.time_slice H y
  have hPair (y : ℝ³) :
      iteratedDerivWithin q (phaseModel r L γ a u y) (Icc 0 T) t =
        I (iteratedDerivWithin q (fun τ ↦ bsRegular r L (γ · τ) y) (Icc 0 T) t) +
          iteratedDerivWithin q (fun τ ↦ fderiv ℝ (a · τ) y u) (Icc 0 T) t := by
    interval_cases q
    · simp only [iteratedDerivWithin_zero]
      rfl
    · simp only [iteratedDerivWithin_one]
      have hB := ((ModulationTime.time_slice (f := fun z τ ↦ bsRegular r L (γ · τ) z)
        hBS.smooth y t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
      have hA := ((hSmooth y t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
      exact ((I.hasFDerivAt.comp_hasDerivWithinAt t hB).add hA).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hf : JetBound 1 univ f ((C+1)*‖u‖) :=
    hJet.congr (fun y _ ↦ hPair y)
  have hEq (y : ℝ³) :
      iteratedDerivWithin q (fun τ ↦ ε*phaseModel r L γ a u (ε • y) τ) (Icc 0 T) t =
        ε * f (ε • y) := by
    dsimp only [f]
    interval_cases q
    · simp only [iteratedDerivWithin_zero]
    · simp only [iteratedDerivWithin_one]
      have hB := ModulationTime.time_slice (f := fun z τ ↦ bsRegular r L (γ · τ) z) hBS.smooth (ε • y)
      have hmm : ContDiffOn ℝ ∞ (phaseModel r L γ a u (ε • y)) (Icc 0 T) :=
        (I.contDiff.comp_contDiffOn hB).add (hSmooth (ε • y))
      rw [derivWithin_const_mul _ ((hmm t ht).differentiableWithinAt (by simp))]
  rw [funext hEq]
  change ‖iteratedFDeriv ℝ i (ε • (fun y ↦ f (ε • y))) x‖ ≤ _
  have hs : ContDiff ℝ ∞ f := contDiffOn_univ.mp hf.smooth
  let E : ℝ³ →L[ℝ] ℝ³ := ε • ContinuousLinearMap.id ℝ ℝ³
  have hComp : ContDiff ℝ ∞ (fun y : ℝ³ ↦ f (ε • y)) :=
    hs.comp E.contDiff
  rw [iteratedFDeriv_const_smul_apply (hComp.contDiffAt.of_le (by simp)),norm_smul,Real.norm_of_nonneg he.le]
  have H := (scaled_spatial he.le hs (i := i) x).trans
    (mul_le_mul_of_nonneg_right (by
      simpa only [iteratedFDerivWithin_univ] using hf.bound i hi (ε • x) (mem_univ _))
      (pow_nonneg he.le _))
  exact (mul_le_mul_of_nonneg_left H he.le).trans_eq (by
    rw [pow_succ]
    ring)

end GPFilament.TerminalOuter
