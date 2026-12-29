/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilySource
import GPFilament.Approximation.CutSourceTubeAux
import GPFilament.Approximation.CutSourceCalculus
import GPFilament.Approximation.FarResidualTime

/-! # Joint smoothness of the cut residual and wave source -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap InnerProductSpace GLSolvability
open scoped ContDiff Topology InnerProductSpace Laplacian ComplexConjugate

namespace GPFilament.CycleFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FamilySlab (V : Set P) (T : ℝ) : Set (P × ℝ³ × ℝ) :=
  V ×ˢ univ ×ˢ Icc 0 T

abbrev SmoothFamily (V : Set P) (T : ℝ) (f : P → ℝ³ → ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (FamilySlab V T)

theorem slice_smooth_family {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E}
    (hf : SmoothFamily V T f) {p : P} (hp : p ∈ V) :
    ContDiffOn ℝ ∞ (uncurry (f p)) (univ ×ˢ Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hp,hz⟩)

private theorem partialFamily {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E}
    (hf : SmoothFamily V T f) (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (w : P × ℝ³ × ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
      (FamilySlab V T) z w) (FamilySlab V T) :=
  (hf.fderivWithin (hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))) (by simp)).clm_apply contDiffOn_const

theorem family_smooth_space {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E}
    (hf : SmoothFamily V T f) (hV : UniqueDiffOn ℝ V) (hT : 0 < T) (w : ℝ³) :
    SmoothFamily V T (fun p x t ↦ fderiv ℝ (f p · t) x w) := by
  refine (partialFamily hf hV hT (0,w,0)).congr ?_
  intro z hz
  let A (x : ℝ³) : P × ℝ³ × ℝ := (z.1,x,z.2.2)
  let DA : ℝ³ →L[ℝ] (P × ℝ³ × ℝ) := (0 : ℝ³ →L[ℝ] P).prod
    ((ContinuousLinearMap.id ℝ ℝ³).prod (0 : ℝ³ →L[ℝ] ℝ))
  have hA : HasFDerivAt A DA z.2.1 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have hd := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have H := hd.comp z.2.1 hA.hasFDerivWithinAt
    (show MapsTo A univ (FamilySlab V T) from fun _ _ ↦ ⟨hz.1,mem_univ _,hz.2.2⟩)
  rw [hasFDerivWithinAt_univ] at H
  exact congrArg (fun D : ℝ³ →L[ℝ] E ↦ D w) H.fderiv

theorem family_smooth_rate {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E}
    (hf : SmoothFamily V T f) (hV : UniqueDiffOn ℝ V) (hT : 0 < T) :
    SmoothFamily V T (fun p x t ↦ derivWithin (f p x) (Icc 0 T) t) := by
  refine (partialFamily hf hV hT (0,0,1)).congr ?_
  intro z hz
  let A (t : ℝ) : P × ℝ³ × ℝ := (z.1,z.2.1,t)
  have hA : HasDerivWithinAt A (0,0,1) (Icc 0 T) z.2.2 :=
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).hasDerivWithinAt
  have hd := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact (hd.comp_hasDerivWithinAt z.2.2 hA
    (show MapsTo A (Icc 0 T) (FamilySlab V T) from fun _ ht ↦ ⟨hz.1,mem_univ _,ht⟩)).derivWithin
      (uniqueDiffOn_Icc hT z.2.2 hz.2.2)

private theorem family_smooth_lap {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E} [CompleteSpace E]
    (hf : SmoothFamily V T f) (hV : UniqueDiffOn ℝ V) (hT : 0 < T) :
    SmoothFamily V T (fun p x t ↦ (Δ (f p · t)) x) := by
  have H : SmoothFamily V T (fun p x t ↦ ∑ j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (f p · t) y (e j)) x (e j)) :=
    ContDiffOn.sum (fun j _ ↦ family_smooth_space (family_smooth_space hf hV hT (e j)) hV hT (e j))
  refine H.congr ?_
  intro z hz
  let g := fun x ↦ f z.1 x z.2.2
  have hg : ContDiff ℝ ∞ g := FarResidual.space_slice (slice_smooth_family hf hz.1) hz.2.2
  change (Δ g) z.2.1 = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  have HD := ((ContinuousLinearMap.apply ℝ E (e j)).hasFDerivAt.comp z.2.1
    ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp) z.2.1).hasFDerivAt).fderiv
  have H' := (congrArg (fun D : ℝ³ →L[ℝ] E ↦ D (e j)) HD).symm
  change fderiv ℝ (fderiv ℝ g) z.2.1 (e j) (e j) =
    fderiv ℝ (fun y ↦ fderiv ℝ g y (e j)) z.2.1 (e j) at H'
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using H'

set_option maxHeartbeats 1500000 in
theorem family_cut_fields_smooth {V : Set P} {ε T c : ℝ} {U : P → ℝ³ → ℝ → ℂ}
    {χ : P → ℝ³ → ℝ → ℝ} (hε : 0 < ε) (hT : 0 < T) (hc : 0 < c) (hu : UniqueDiffOn ℝ V)
    (hU : SmoothFamily V (c*T) U) (hχ : IsSmoothSlabFamily V (c*T) χ)
    (hz : ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (c*T), U p x t = 0 →
      ∀ᶠ q in 𝓝[V ×ˢ univ ×ˢ Icc 0 (c*T)] (p,x,t), χ q.1 q.2.1 q.2.2 = 1) :
    SmoothFamily V (c*T) (fun p ↦ cutResidual ε (c*T) (χ p) (U p)) ∧
    IsSmoothSlabFamily V T (fun p ↦ CycleWave.realResidual ε T c (χ p) (U p)) ∧
    IsSmoothSlabFamily V T (fun p ↦ CycleWave.imagResidual ε T c (χ p) (U p)) ∧
    IsSmoothSlabFamily V T (fun p ↦ CycleWave.source ε T c (χ p) (U p)) := by
  let d := c*T
  have hd : 0 < d := mul_pos hc hT
  let S := FamilySlab V d
  let W := (univ : Set ℝ³) ×ˢ (Icc 0 d ×ˢ V)
  let U₀ (z : P × ℝ³ × ℝ) := U z.1 z.2.1 z.2.2
  let χ₀ (z : P × ℝ³ × ℝ) := χ z.1 z.2.1 z.2.2
  let R (p : P) := gpResidual ε d (U p)
  let H (p : P) := cutResidual ε d (χ p) (U p)
  let F (p : P) := cutSource ε d (χ p) (U p)
  have hnorm := (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hU
  have hR : SmoothFamily V d R :=
    (((family_smooth_rate hU hu hd).const_smul Complex.I).const_smul (ε ^ 2 * |Real.log ε|)).add
      ((family_smooth_lap hU hu hd).const_smul (ε ^ 2)) |>.add ((contDiffOn_const.sub hnorm).smul hU)
  have hH : SmoothFamily V d H := by
    intro z h
    by_cases hz₀ : U₀ z = 0
    · have hvan : (fun q : P × ℝ³ × ℝ ↦ H q.1 q.2.1 q.2.2) =ᶠ[𝓝[S] z] fun _ ↦ 0 := by
        filter_upwards [hz z.1 h.1 z.2.1 z.2.2 h.2.2 hz₀] with q hq
        simp [H,cutResidual,hq]
      exact contDiffWithinAt_const.congr_of_eventuallyEq hvan (hvan.self_of_nhdsWithin h)
    · have hC := Complex.ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt z
        (contDiffWithinAt_const (c := (1:ℝ)).sub (hχ z h))
      have hI : ContDiffWithinAt ℝ ∞ (fun q ↦ Complex.I * U₀ q) S z :=
        (hU z h).const_smul Complex.I
      change ContDiffWithinAt ℝ ∞ (fun q : P × ℝ³ × ℝ ↦
        ((1 - χ₀ q : ℝ) : ℂ) * (R q.1 q.2.1 q.2.2 / (Complex.I * U₀ q))) S z
      simp only [div_eq_mul_inv]
      exact hC.mul ((hR z h).mul (hI.fun_inv (mul_ne_zero Complex.I_ne_zero hz₀)))
  let H₂ (p : P) (x : ℝ³) (t : ℝ) := (H p x t).im
  have hHs : SmoothFamily V d H₂ := Complex.imCLM.contDiff.comp_contDiffOn hH
  have hF : SmoothFamily V d F := by
    intro z h
    by_cases hz₀ : U₀ z = 0
    · let A (q : ℝ³ × (ℝ × P)) : P × ℝ³ × ℝ := (q.2.2,q.1,q.2.1)
      let B (q : P × ℝ³ × ℝ) : ℝ³ × (ℝ × P) := (q.2.1,q.2.2,q.1)
      have hA : Continuous A := by unfold A; fun_prop
      have hB : Continuous B := by unfold B; fun_prop
      have hmA : MapsTo A W S := fun _ hq ↦ ⟨hq.2.2,hq.1,hq.2.1⟩
      have hmB : MapsTo B S W := fun _ hq ↦ ⟨hq.2.1,hq.2.2,hq.1⟩
      have hAz : Tendsto A (𝓝[W] (B z)) (𝓝[S] z) := hA.continuousWithinAt.tendsto_nhdsWithin hmA
      have hBz : Tendsto B (𝓝[S] z) (𝓝[W] (B z)) := hB.continuousWithinAt.tendsto_nhdsWithin hmB
      have hχz : ∀ᶠ q in 𝓝[S] z, χ q.1 q.2.1 q.2.2 = 1 :=
        hz z.1 h.1 z.2.1 z.2.2 h.2.2 hz₀
      have hχ' : ∀ᶠ q in 𝓝[W] (B z), χ q.2.2 q.1 (1*q.2.1) = 1 := by
        simpa only [A,one_mul] using hAz.eventually hχz
      have H := (CutSourceTube.zero_germ (U := U) hε one_pos hd
        ((uniqueDiffOn_Icc hd).prod hu) hχ').2.2
      have he : (fun q : P × ℝ³ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[𝓝[S] z] fun _ ↦ 0 := by
        simpa only [Filter.EventuallyEq,F,B,one_mul] using hBz.eventually H
      exact contDiffWithinAt_const.congr_of_eventuallyEq he (he.self_of_nhdsWithin h)
    · have hconj := Complex.conjCLE.contDiff.comp_contDiffOn hU
      have hcomp (j : Fin 3) : ContDiffWithinAt ℝ ∞
          (fun q : P × ℝ³ × ℝ ↦ phaseGradient (U q.1 · q.2.2) q.2.1 j *
            gradient (H₂ q.1 · q.2.2) q.2.1 j) S z := by
        have hI := Complex.imCLM.contDiff.comp_contDiffOn (hconj.mul (family_smooth_space hU hu hd (e j)))
        have hG := family_smooth_space hHs hu hd (e j)
        simp only [FarResidual.gradient_coord]
        change ContDiffWithinAt ℝ ∞ (fun q : P × ℝ³ × ℝ ↦
          (conj (U₀ q)*fderiv ℝ (U q.1 · q.2.2) q.2.1 (e j)).im / ‖U₀ q‖^2 *
          fderiv ℝ (H₂ q.1 · q.2.2) q.2.1 (e j)) S z
        exact ((hI z h).div (hnorm z h) (pow_ne_zero _ (norm_ne_zero_iff.mpr hz₀))).mul (hG z h)
      have hi : ContDiffWithinAt ℝ ∞ (fun q : P × ℝ³ × ℝ ↦
          ⟪phaseGradient (U q.1 · q.2.2) q.2.1,gradient (H₂ q.1 · q.2.2) q.2.1⟫_ℝ) S z := by
        simp only [FarResidual.inner_coords]
        exact ContDiffWithinAt.sum (fun j _ ↦ hcomp j)
      have hrate := family_smooth_rate hHs hu hd
      have ht₀ := ((hrate.const_smul (ε*|Real.log ε|/√2)).div_const (√2*ε)) z h
      have hre := ((Complex.reCLM.contDiff.comp_contDiffOn hH).div_const (ε^2)) z h
      exact (ht₀.add hi).sub hre
  let A (q : P × ℝ³ × ℝ) := (q.1,q.2.1,c*q.2.2)
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hm : MapsTo A (FamilySlab V T) S := fun _ h ↦
    ⟨h.1,h.2.1,mul_nonneg hc.le h.2.2.1,mul_le_mul_of_nonneg_left h.2.2.2 hc.le⟩
  have HH := hH.comp hA.contDiffOn hm
  exact ⟨hH,Complex.reCLM.contDiff.comp_contDiffOn HH,Complex.imCLM.contDiff.comp_contDiffOn HH,
    hF.comp hA.contDiffOn hm⟩

end GPFilament.CycleFamily
