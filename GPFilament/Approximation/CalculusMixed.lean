/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusLimits
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-! # Commuting normal and parameter derivatives -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace GPFilament.SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalOp (b : ℝ²) (f : Q → ℝ² → E) (v : Q) (y : ℝ²) : E :=
  fderiv ℝ (f v) y b

def paramOp (K : Set Q) (a : Q) (f : Q → ℝ² → E) (v : Q) (y : ℝ²) : E :=
  fderivWithin ℝ (f · y) K v a

theorem smooth_param {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) :
    ContDiffOn ℝ ∞ (fun z : Q × ℝ² ↦ fderivWithin ℝ (f · z.2) K z.1) (K ×ˢ D) := by
  let L : ((Q × ℝ²) →L[ℝ] E) →L[ℝ] (Q →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ Q (Q × ℝ²) E).flip (ContinuousLinearMap.inl ℝ Q ℝ²)
  exact (L.contDiff.comp_contDiffOn (hf.fderivWithin (hK.prod hD.uniqueDiffOn) (by simp))).congr
    (fun z hz ↦ param_deriv_eq hK hD hf hz.1 hz.2)

theorem smooth_normal {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) :
    ContDiffOn ℝ ∞ (fun z : Q × ℝ² ↦ fderiv ℝ (f z.1) z.2) (K ×ˢ D) := by
  let L : ((Q × ℝ²) →L[ℝ] E) →L[ℝ] (ℝ² →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ ℝ² (Q × ℝ²) E).flip (ContinuousLinearMap.inr ℝ Q ℝ²)
  exact (L.contDiff.comp_contDiffOn (hf.fderivWithin (hK.prod hD.uniqueDiffOn) (by simp))).congr
    (fun z hz ↦ normal_deriv_eq hK hD hf hz.1 hz.2)

theorem smooth_normalOp {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) (b : ℝ²) :
    ContDiffOn ℝ ∞ (uncurry (normalOp b f)) (K ×ˢ D) :=
  (ContinuousLinearMap.apply ℝ E b).contDiff.comp_contDiffOn (smooth_normal hK hD hf)

theorem smooth_paramOp {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) (a : Q) :
    ContDiffOn ℝ ∞ (uncurry (paramOp K a f)) (K ×ˢ D) :=
  (ContinuousLinearMap.apply ℝ E a).contDiff.comp_contDiffOn (smooth_param hK hD hf)

theorem smooth_section_left {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) {v : Q} (hv : v ∈ K) :
    ContDiffOn ℝ ∞ (f v) D :=
  hf.comp (PhaseKernel.freezeLeft (J := ℝ²) v).contDiff.contDiffOn (fun _ hz ↦ ⟨hv,hz⟩)

theorem smooth_section_right {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) {y : ℝ²} (hy : y ∈ D) :
    ContDiffOn ℝ ∞ (f · y) K :=
  hf.comp (PhaseKernel.freezeRight (H := Q) y).contDiff.contDiffOn (fun _ hv ↦ ⟨hv,hy⟩)

/-- The normal direction can be interchanged with a parameter direction, even for
a parameter set whose points need not be accumulated by its interior. -/
theorem normal_param_comm {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D))
    {v : Q} (hv : v ∈ K) {y : ℝ²} (hy : y ∈ D) (a : Q) (b : ℝ²) :
    normalOp b (paramOp K a f) v y = paramOp K a (normalOp b f) v y := by
  classical
  let f₁ := normalOp b f
  let f₂ := normalOp b f₁
  have hf₁ := smooth_normalOp hK hD hf b
  have hf₂ := smooth_normalOp hK hD hf₁ b
  let P (z : ℝ²) := fderivWithin ℝ (f · z) K v
  have hP : ContDiffOn ℝ ∞ P D := smooth_section_left (f := fun t z ↦ fderivWithin ℝ (f · z) K t) (smooth_param hK hD hf) hv
  have hPd := ((hP.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hEval (a' : Q) : normalOp b (paramOp K a' f) v y = (fderiv ℝ P y b) a' := by
    exact congrArg (fun L : ℝ² →L[ℝ] E ↦ L b)
      (((ContinuousLinearMap.apply ℝ E a').hasFDerivAt.comp y hPd).fderiv)
  rw [hEval]
  have hTest : EqOn (fderiv ℝ P y b) (fderivWithin ℝ (f₁ · y) K v) (tangentConeAt ℝ K v) := by
    intro w hw
    obtain ⟨c,d,hd,hdK,hcd⟩ := mem_tangentConeAt_iff_exists_seq.mp hw
    let x (n : ℕ) := if v+d n ∈ K then v+d n else v
    have hx (n : ℕ) : x n ∈ K := by
      unfold x
      split <;> assumption
    have hlim {g : Q → E} (hg : DifferentiableWithinAt ℝ g K v) :
        Tendsto (fun n ↦ c n • (g (x n) - g v)) atTop
          (𝓝 (fderivWithin ℝ g K v w)) := by
      refine (hg.hasFDerivWithinAt.lim hd hdK hcd).congr' ?_
      filter_upwards [hdK] with n hn
      simp [x,hn]
    let line (t : ℝ) := y + t • b
    let U := line ⁻¹' D
    have hlc : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hU : IsOpen U := hD.preimage hlc.continuous
    have h0 : (0:ℝ) ∈ U := by
      change y + (0:ℝ) • b ∈ D
      simpa only [zero_smul,add_zero] using hy
    have hline (t : ℝ) : HasDerivAt line b t := by
      simpa [line] using ((hasDerivAt_id t).smul_const b).const_add y
    let F (i : ℕ) (t : ℝ) := c i • (f (x i) (line t) - f v (line t))
    let G (i : ℕ) (t : ℝ) := c i • (f₁ (x i) (line t) - f₁ v (line t))
    let H (i : ℕ) (t : ℝ) := c i • (f₂ (x i) (line t) - f₂ v (line t))
    let F₀ (t : ℝ) := paramOp K w f v (line t)
    let G₀ (t : ℝ) := paramOp K w f₁ v (line t)
    have hlineDeriv {g : Q → ℝ² → E} (hg : ContDiffOn ℝ ∞ (uncurry g) (K ×ˢ D))
        {z : Q} (hz : z ∈ K) {t : ℝ} (ht : t ∈ U) :
        HasDerivAt (fun s ↦ g z (line s)) (normalOp b g z (line t)) t := by
      have hh := (smooth_section_left hg hz).contDiffAt (hD.mem_nhds ht)
      exact (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hF (n : ℕ) (t : ℝ) (ht : t ∈ U) : HasDerivAt (F n) (G n t) t :=
      ((hlineDeriv hf (hx n) ht).sub (hlineDeriv hf hv ht)).const_smul (c n)
    have hG (n : ℕ) (t : ℝ) (ht : t ∈ U) : HasDerivAt (G n) (H n t) t :=
      ((hlineDeriv hf₁ (hx n) ht).sub (hlineDeriv hf₁ hv ht)).const_smul (c n)
    have hl : MapsTo line U D := mapsTo_preimage _ _
    have hH (n : ℕ) : ContinuousOn (H n) U :=
      (((smooth_section_left hf₂ (hx n)).continuousOn.comp hlc.continuous.continuousOn hl).sub
        ((smooth_section_left hf₂ hv).continuousOn.comp hlc.continuous.continuousOn hl)).const_smul _
    have hF₀ (t : ℝ) (ht : t ∈ U) : Tendsto (fun n ↦ F n t) atTop (𝓝 (F₀ t)) :=
      hlim ((smooth_section_right hf ht).differentiableOn (by simp) v hv)
    have hG₀ (t : ℝ) (ht : t ∈ U) : Tendsto (fun n ↦ G n t) atTop (𝓝 (G₀ t)) :=
      hlim ((smooth_section_right hf₁ ht).differentiableOn (by simp) v hv)
    have hbnd (t : ℝ) (ht : t ∈ U) : BddAbove (range fun n ↦ ‖H n t‖) := by
      have h := hlim ((smooth_section_right hf₂ ht).differentiableOn (by simp) v hv)
      exact h.norm.isBoundedUnder_le.bddAbove_range
    have hFs : ContDiffOn ℝ ∞ F₀ U :=
      (smooth_section_left (smooth_paramOp hK hD hf w) hv).comp hlc.contDiffOn hl
    have hGs : ContinuousOn G₀ U :=
      (smooth_section_left (smooth_paramOp hK hD hf₁ w) hv).continuousOn.comp hlc.continuous.continuousOn hl
    have he := deriv_eq_of_pointwise_limits hU hF hG hH hF₀ hG₀ hbnd (hFs.of_le (by simp)) hGs h0
    have hl0 : line 0 = y := by simp [line]
    have hPd₀ : HasFDerivAt P (fderiv ℝ P y) (line 0) := by rwa [hl0]
    have hD₀ : HasDerivAt F₀ ((fderiv ℝ P y b) w) 0 :=
      ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (line 0) hPd₀).comp_hasDerivAt
        (0:ℝ) (hline 0)
    rw [hD₀.deriv] at he
    simpa only [G₀,hl0,paramOp] using he
  exact congrArg (fun L : Q →L[ℝ] E ↦ L a)
    (ContinuousLinearMap.ext_on (hK v hv).dense_tangentConeAt hTest)

end GPFilament.SymbolCalculus
