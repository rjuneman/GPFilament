/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleWaveCutoff
public import GPFilament.Approximation.CycleWaveCutoffFamilyJets
import GPFilament.Approximation.CycleWaveCutoffFamilyUniform
import GPFilament.Phase.Derivatives

/-! # Near and far cycle cutoffs for a family of curves -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CycleWave

open FarSource PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T c : ℝ}

private theorem slabFamily_of_joint {f : ℝ³ → ℝ × P → ℝ} {B : ℝ} {n : ℕ}
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : JetBound n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) B) :
    JetBound n (V ×ˢ univ ×ˢ Icc 0 T) (fun z : P × ℝ³ × ℝ ↦ f z.2.1 (z.2.2,z.1)) B := by
  let A : (P × ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ × P) :=
    let spaceTime := snd ℝ P (ℝ³ × ℝ)
    ((fst ℝ ℝ³ ℝ).comp spaceTime).prod
      (((snd ℝ ℝ³ ℝ).comp spaceTime).prod (fst ℝ P (ℝ³ × ℝ)))
  have hAn : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖(z.2.1,z.2.2,z.1)‖ ≤ 1 * ‖z‖
    simp only [one_mul,Prod.norm_def]
    exact le_of_eq (by ac_rfl)
  have ht := uniqueDiffOn_Icc hT
  exact hf.affine A.toContinuousAffineMap (uniqueDiffOn_univ.prod (ht.prod hV))
    (hV.prod (uniqueDiffOn_univ.prod ht)) (fun _ hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩) hAn

private theorem pull_slab_family {f : P → ℝ³ → ℝ → ℝ} (hc : 0 < c)
    (hf : IsSmoothSlabFamily V (c*T) f) :
    IsSmoothSlabFamily V T (fun p ↦ pullTime c (f p)) := by
  have hJ : ContDiff ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.1,z.2.1,c*z.2.2)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  exact hf.comp hJ.contDiffOn (fun _ hz ↦ ⟨hz.1,hz.2.1,FarResidual.mul_mem hc hz.2.2⟩)

private theorem paramJet_bounds_of_joint {f : P → ℝ³ → ℝ → ℝ} {B : ℝ} {N q : ℕ}
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : JetBound (N+q+1) (V ×ˢ univ ×ˢ Icc 0 T)
      (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) B) :
    OnJets V q f (HasSlabBound T (N+1) B) := by
  intro j hj p hp v hv
  refine ⟨hf.nonneg,fun k hk x t ht ↦ ?_⟩
  exact (norm_iteratedFDerivWithin_paramJet_le hf.smooth hV hT hp x ht j k v hv).trans
    (hf.bound (j+k) (by omega) (p,x,t) ⟨hp,mem_univ _,ht⟩)

set_option maxHeartbeats 800000 in
/-- A11: the moving cutoffs of a family of curves. The radii are fixed, the cutoffs of each parameter are those of `moving_cutoffs`, and their derivatives in the parameter up to the order `q` have the same
bounds; a derivative in the fast time gains the factor `c`. -/
theorem moving_cutoffs_family {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) : ∃ d > 0, ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ d → ∀ N q : ℕ, ∃ B ≥ 1,
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {c T : ℝ} {lam : ℝ × P → ℝ} {Γ f₁ f₂ : ℝ → ℝ × P → ℝ³}, IsOpen V → Convex ℝ V → 0 < c → c ≤ 1 → 0 < T →
      IsTubeFamily L (N + q + 4) M m₀ (Icc 0 (c * T) ×ˢ V) lam Γ f₁ f₂ → ∃ χ ζ : P → ℝ³ → ℝ → ℝ, IsSmoothSlabFamily V T χ ∧ IsSmoothSlabFamily V T ζ ∧
        (∀ p ∈ V, Cutoffs (fun s t ↦ Γ s (t, p)) c T ϱ (cycleBall M ϱ) N B (χ p) (ζ p)) ∧ OnJets V q χ (HasSlabBound T N B) ∧
        OnJets V q ζ (fun f ↦ HasSlabBound T N B f ∧ HasSlabBound T N (c * B) (slabRate T f)) := by
  obtain ⟨d,hd,hcut⟩ := tube_cutoff_family_uniform hL hm M
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro ϱ hϱ hϱd N q
  obtain ⟨C,hC,hCut⟩ := hcut (N+q+1)
  let r := 13/15*ϱ
  have hr : 0 < r := by dsimp [r]; positivity
  have hrϱ : r ≤ ϱ := by dsimp [r]; linarith
  have hϱ₁ : ϱ ≤ 1 := hϱd.trans (min_le_right _ _)
  let B₀ := C * (r^(N+q+1))⁻¹
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  let B := 1+B₀
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro P _ _ V c T lam Γ f₁ f₂ hV hVC hc hc₁ hT hF
  let K := Icc 0 (c*T) ×ˢ V
  have hTc := mul_pos hc hT
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hTc).prod hV.uniqueDiffOn
  have hdϱ : ϱ ≤ d := hϱd.trans (min_le_left _ _)
  have hF' : IsTubeFamily L ((N+q+1)+3) M m₀ K lam Γ f₁ f₂ := by
    simpa only [Nat.add_assoc] using hF
  obtain ⟨u,hu,huval,hub⟩ := hCut hTc hϱ hdϱ hV hVC hF'
  obtain ⟨w,hw,hwval,hwb⟩ := hCut hTc hr (hrϱ.trans hdϱ) hV hVC hF'
  have bound {a : ℝ} (ha : r ≤ a) {f : ℝ³ → ℝ × P → ℝ}
      (hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K))
      (hfb : ∀ k ≤ N+q+1, ∀ x, ∀ p ∈ K,
        ‖iteratedFDerivWithin ℝ k (uncurry f) (univ ×ˢ K) (x,p)‖ ≤ C*(a^k)⁻¹) :
      JetBound (N+q+1) (univ ×ˢ K) (uncurry f) B₀ := by
    refine ⟨hB₀,hfs,fun k hk z hz ↦ (hfb k hk z.1 z.2 hz.2).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hC
    apply inv_anti₀ (pow_pos hr _)
    exact (pow_le_pow_of_le_one hr.le (hrϱ.trans hϱ₁) hk).trans (pow_le_pow_left₀ hr.le ha _)
  have hUb := (bound hrϱ hu hub).mono (le_add_of_nonneg_left zero_le_one : B₀ ≤ B)
  have hWb := bound le_rfl hw hwb
  let wFar (x : ℝ³) (p : ℝ × P) := 1 - w x p
  have hFar : JetBound (N+q+1) (univ ×ˢ K) (uncurry wFar) B := by
    have hS : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K) := uniqueDiffOn_univ.prod hKu
    have hneg : JetBound (N+q+1) (univ ×ˢ K) (-uncurry w) B₀ := by
      refine ⟨hB₀,hw.neg,fun k hk y hy ↦ ?_⟩
      rw [iteratedFDerivWithin_neg_apply hS hy,norm_neg]
      exact hWb.bound k hk y hy
    have hh := (JetBound.const (N := N+q+1) (S := univ ×ˢ K) (1:ℝ)).add hneg hS
    rw [Real.norm_eq_abs,abs_one] at hh
    apply hh.congr
    intro y _
    change 1 - w y.1 y.2 = 1 + (-uncurry w) y
    rw [Pi.neg_apply,sub_eq_add_neg]
    rfl
  let U (p : P) (x : ℝ³) (t : ℝ) := u x (t,p)
  let W (p : P) (x : ℝ³) (t : ℝ) := wFar x (t,p)
  have hUJ := slabFamily_of_joint hV.uniqueDiffOn hTc hUb
  have hWJ := slabFamily_of_joint hV.uniqueDiffOn hTc hFar
  have hUs : IsSmoothSlabFamily V (c*T) U := hUJ.smooth
  have hWs : IsSmoothSlabFamily V (c*T) W := hWJ.smooth
  let χ (p : P) (x : ℝ³) (τ : ℝ) := u x (c*(Set.projIcc 0 T hT.le τ : ℝ),p)
  let ζ (p : P) : Field := pullTime c (W p)
  have hχ (p : P) (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) :
      χ p x τ = pullTime c (U p) x τ := by
    simp [χ,U,Set.projIcc_of_mem hT.le ht]
  have hχs : IsSmoothSlabFamily V T χ :=
    (pull_slab_family hc hUs).congr (fun z hz ↦ hχ z.1 z.2.1 z.2.2 hz.2.2)
  have hζs : IsSmoothSlabFamily V T ζ := pull_slab_family hc hWs
  have hχb : OnJets V q χ (HasSlabBound T N B) := by
    intro j hj p hp v hv
    have hUs' := (hUs.paramJet hV.uniqueDiffOn hTc j v).slice hp
    have hb := paramJet_bounds_of_joint (f := U) (N := N) hV.uniqueDiffOn hTc hUJ j hj p hp v hv
    have hb' := (pull_bounds hT hc hc₁ hUs' hb).1
    refine ((weighted_of_slab (pull_smooth hc hUs') hb').congr (fun x τ ht ↦ ?_)).slabBound
    exact congrArg (fun A : P [×j]→L[ℝ] ℝ ↦ A v)
      ((show EqOn (fun p ↦ χ p x τ) (fun p ↦ U p x (c*τ)) V from fun p _ ↦ hχ p x τ ht).iteratedFDerivWithin j hp)
  have hζb : OnJets V q ζ (fun f ↦ HasSlabBound T N B f ∧ HasSlabBound T N (c * B) (slabRate T f)) := by
    intro j hj p hp v hv
    exact pull_bounds hT hc hc₁ ((hWs.paramJet hV.uniqueDiffOn hTc j v).slice hp)
      (paramJet_bounds_of_joint (f := W) (N := N) hV.uniqueDiffOn hTc hWJ j hj p hp v hv)
  refine ⟨χ,ζ,hχs,hζs,?_,hχb,hζb⟩
  intro p hp
  have hΓ : ContDiffOn ℝ ∞ (uncurry (fun s t ↦ Γ s (t,p))) (univ ×ˢ Icc 0 (c*T)) :=
    hF.curve.smooth.comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ h ↦ ⟨h.1,h.2,hp⟩)
  have hAxis (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (c*T)) : ‖Γ s (t,p)‖ ≤ |M 0| := by
    simpa only [norm_iteratedFDerivWithin_zero,uncurry_apply_pair] using
      (hF.curve.bound 0 (Nat.zero_le _) (s,t,p) ⟨mem_univ _,ht,hp⟩).trans (le_abs_self _)
  have hn := hχb 0 (Nat.zero_le _) p hp Fin.elim0 (fun i ↦ i.elim0)
  have hf := hζb 0 (Nat.zero_le _) p hp Fin.elim0 (fun i ↦ i.elim0)
  have zeroJet (f : P → ℝ³ → ℝ → ℝ) : paramJet V f 0 Fin.elim0 p = f p := by
    funext x t
    rfl
  rw [zeroJet] at hn hf
  refine ⟨hχs.slice hp,hζs.slice hp,hn,hf.1,hf.2,?_,?_,?_,?_,?_⟩
  · intro x τ ht hx
    obtain ⟨s,hs⟩ := clamped_support hL hc hT hΓ (fun t ht ↦ (hF.periodic (t,p) ⟨ht,hp⟩).1)
      (fun t ht x ↦ (huval (t,p) ⟨ht,hp⟩ x).1) ht hx
    have H := norm_add_le (x-Γ s (c*τ,p)) (Γ s (c*τ,p))
    rw [sub_add_cancel] at H
    exact ⟨H.trans (by unfold cycleBall; linarith [hAxis s (FarResidual.mul_mem hc ht)]),s,hs⟩
  · intro x τ ht h s
    exact lt_of_not_ge (fun hs ↦ h ((hχ p x τ ht).trans
      ((huval (c*τ,p) ⟨FarResidual.mul_mem hc ht,hp⟩ x).2 s hs)))
  · intro x τ ht h s
    apply lt_of_not_ge
    intro hs
    have hw1 := (hwval (c*τ,p) ⟨FarResidual.mul_mem hc ht,hp⟩ x).2 s
      (show ‖x - Γ s (c*τ,p)‖ ≤ 7/8*r by dsimp only [r]; linarith)
    exact h (show 1 - w x (c*τ,p) = 0 by rw [hw1,sub_self])
  · intro x τ ht h
    exact sub_eq_self.mpr ((hwval (c*τ,p) ⟨FarResidual.mul_mem hc ht,hp⟩ x).1 h)
  · intro x τ ht hx
    apply sub_eq_self.mpr
    apply (hwval (c*τ,p) ⟨FarResidual.mul_mem hc ht,hp⟩ x).1
    intro s
    have H := norm_sub_norm_le x (Γ s (c*τ,p))
    unfold cycleBall at hx
    linarith [hAxis s (FarResidual.mul_mem hc ht)]

end GPFilament.CycleWave

end
