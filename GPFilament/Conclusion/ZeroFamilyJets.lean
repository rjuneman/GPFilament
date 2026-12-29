/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZeroFamilyFixed
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology NNReal Nat

namespace GPFilament.ZeroFamily

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

abbrev LocalMap (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := ℝ × Y →L[ℝ] Y

def slopeDomain (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Set (LocalMap Y) :=
  {L | ‖L.comp (ContinuousLinearMap.inr ℝ ℝ Y)‖ < 1}

omit [FiniteDimensional ℝ Y] in
theorem slopeDomain_open : IsOpen (slopeDomain Y) := by
  exact isOpen_lt ((ContinuousLinearMap.compL ℝ Y (ℝ × Y) Y).flip
    (ContinuousLinearMap.inr ℝ ℝ Y)).continuous.norm continuous_const

theorem slope_bounds (B : ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ L : LocalMap Y, ‖L‖ ≤ B →
      ‖L.comp (ContinuousLinearMap.inr ℝ ℝ Y)‖ ≤ 1/2 →
      ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i fixedSlope (slopeDomain Y) L‖ ≤ C := by
  let S : Set (LocalMap Y) := closedBall 0 B ∩
    {L | ‖L.comp (ContinuousLinearMap.inr ℝ ℝ Y)‖ ≤ 1/2}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le ((ContinuousLinearMap.compL ℝ Y (ℝ × Y) Y).flip
      (ContinuousLinearMap.inr ℝ ℝ Y)).continuous.norm continuous_const)
  have hsu : S ⊆ slopeDomain Y := fun _ h ↦ (show _ ≤ (1/2:ℝ) from h.2).trans_lt (by norm_num)
  have h (i : ℕ) : ∃ C ≥ 0, ∀ L ∈ S, ‖iteratedFDerivWithin ℝ i fixedSlope (slopeDomain Y) L‖ ≤ C := by
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
      (((fixedSlope_smooth (X := ℝ) (Y := Y)).continuousOn_iteratedFDerivWithin
        (by simp : (i:ℕ∞ω) ≤ ∞) slopeDomain_open.uniqueDiffOn).mono hsu)
    exact ⟨max C 0,le_max_right _ _,fun L hL ↦ (hC L hL).trans (le_max_left _ _)⟩
  choose C hC h using h
  let B' := ∑ i ∈ Finset.range (n+1), C i
  refine ⟨B',Finset.sum_nonneg fun i _ ↦ hC i,fun L hL hN i hi ↦ ?_⟩
  exact (h i L ⟨mem_closedBall_zero_iff.mpr hL,hN⟩).trans
    (Finset.single_le_sum (f := C) (fun j _ ↦ hC j) (Finset.mem_range_succ_iff.mpr hi))

omit [FiniteDimensional ℝ Y] in
theorem graph_jet {ξ : ℝ → Y} (hξ : ContDiff ℝ ∞ ξ) (s : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun t ↦ (t,ξ t)) s‖ ≤ max 1 ‖iteratedFDeriv ℝ i ξ s‖ := by
  change ‖iteratedFDeriv ℝ i (fun t ↦ (id t,ξ t)) s‖ ≤ _
  rw [iteratedFDeriv_prodMk contDiff_id.contDiffAt hξ.contDiffAt (by simp : (i:ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod]
  apply max_le_max _ le_rfl
  cases i with
  | zero => omega
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ i (fun x : ℝ ↦ fderiv ℝ id x) s‖ ≤ 1
    simp only [fderiv_id]
    cases i with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ i => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]

theorem fixed_jet_bound (R B : ℝ) (_hR : 0 ≤ R) (hB : 0 ≤ B) (p : ℕ) :
    ∃ C ≥ 1, ∀ {F : ℝ × Y → Y} {ξ : ℝ → Y},
      ContDiffOn ℝ ∞ F (univ ×ˢ ball 0 R) → ContDiff ℝ ∞ ξ →
      (∀ s, ξ s ∈ ball 0 R) →
      (∀ s, F (s,ξ s) = ξ s) →
      (∀ s, ∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R, ‖F (s,y) - F (s,z)‖ ≤ (1/2:ℝ)*‖y-z‖) →
      (∀ i ≤ p, ∀ s, ‖iteratedFDeriv ℝ i F (s,ξ s)‖ ≤ B) →
      (∀ s, ‖(fderiv ℝ F (s,ξ s)).comp (ContinuousLinearMap.inr ℝ ℝ Y)‖ ≤ 1/2) →
      ∀ i ≤ p, ∀ s, ‖iteratedFDeriv ℝ i ξ s‖ ≤ C := by
  induction p with
  | zero =>
    refine ⟨max 1 R,le_max_left _ _,?_⟩
    intro F ξ hF hξ hball hfix hc hb hN i hi s
    have : i = 0 := by omega
    subst i
    rw [norm_iteratedFDeriv_zero]
    exact (mem_ball_zero_iff.mp (hball s)).le.trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨J,hJ,hj⟩ := slope_bounds (Y := Y) B n
    let B₁ := n.factorial * B * D^n
    let B₂ := max 1 B₁
    let C₁ := n.factorial * J * B₂^n
    refine ⟨max D C₁,hD.trans (le_max_left _ _),?_⟩
    intro F ξ hF hξ hball hfix hc hb hN i hi s
    have hlow := h hF hξ hball hfix hc (fun i hi s ↦ hb i (by omega) s) hN
    by_cases hI : i ≤ n
    · exact (hlow i hI s).trans (le_max_left _ _)
    have hI' : i = n+1 := by omega
    subst i
    let U : Set (ℝ × Y) := univ ×ˢ ball 0 R
    let g (t : ℝ) := (t,ξ t)
    let L (t : ℝ) := fderiv ℝ F (g t)
    have hU : IsOpen U := isOpen_univ.prod isOpen_ball
    have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk hξ
    have hgu : range g ⊆ U := by
      rintro _ ⟨t,rfl⟩
      exact ⟨mem_univ _,hball t⟩
    have hF' : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
      hF.fderiv_of_isOpen hU (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
    have hlc : ContDiff ℝ ∞ L := contDiffOn_univ.mp
      (hF'.comp hg.contDiffOn (fun t _ ↦ hgu ⟨t,rfl⟩))
    have hjL (j : ℕ) (hj' : j ≤ n) : ‖iteratedFDeriv ℝ j L s‖ ≤ B₁ := by
      have H := norm_iteratedFDeriv_comp_le' hgu hU.uniqueDiffOn hF' hg
        (by simp : (j:ℕ∞ω) ≤ ∞) s
        (C := B) (D := D) (fun l hl ↦ by
          rw [iteratedFDerivWithin_of_isOpen _ hU (hgu ⟨s,rfl⟩),norm_iteratedFDeriv_fderiv]
          exact hb (l+1) (by omega) s)
        (fun l hl hl' ↦ (graph_jet hξ s hl).trans
          ((max_le hD (hlow l (hl'.trans hj') s)).trans (le_self_pow₀ hD (by omega))))
      exact H.trans (by
        dsimp [B₁]
        gcongr)
    have hLnorm (s : ℝ) : ‖L s‖ ≤ B := by
      have H := hb 1 (by omega) s
      rwa [norm_iteratedFDeriv_one] at H
    have hD' : ∀ t, fderiv ℝ ξ t = fixedSlope (L t) := by
      intro t
      have hFAt := (hF.contDiffAt (hU.mem_nhds (hgu ⟨t,rfl⟩))).differentiableAt (by simp)
      have H := fixed_hasFDeriv (S := univ) isOpen_ball
        (fun x _ ↦ hball x) (fun x _ ↦ hfix x) (fun x _ ↦ hc x) (mem_univ t)
        hFAt.hasFDerivAt.hasFDerivWithinAt ((hN t).trans_lt (by norm_num))
      exact (hasFDerivWithinAt_univ.mp H).fderiv
    have hRange : range L ⊆ slopeDomain Y := by
      rintro _ ⟨t,rfl⟩
      exact (hN t).trans_lt (by norm_num)
    have H := norm_iteratedFDeriv_comp_le' hRange slopeDomain_open.uniqueDiffOn (fixedSlope_smooth (X := ℝ) (Y := Y)) hlc
      (by simp : (n:ℕ∞ω) ≤ ∞) s
      (C := J) (D := B₂) (fun j hj' ↦ hj (L s) (hLnorm s) (hN s) j hj')
      (fun j hj₁ hj' ↦ (hjL j hj').trans
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))))
    rw [← norm_iteratedFDeriv_fderiv, funext hD']
    exact H.trans (le_max_right _ _)

end GPFilament.ZeroFamily
