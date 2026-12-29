/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Stage
public import GPFilament.Approximation.Calculus

/-! # Directional differentiation and the tube operator -/

@[expose] public noncomputable section

open Set Function Filter InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open SymbolCalculus PhaseKernel

inductive Direction
  | along
  | time
  | normal (i : Fin 2)
  deriving DecidableEq

abbrev Family (P : Type) := ℝ × P → ℝ² → ℂ

abbrev uSet (K : Set P) := (univ : Set ℝ) ×ˢ K
abbrev Smooth (K : Set P) (D : Set ℝ²) (f : Family P) :=
  ContDiffOn ℝ ∞ (uncurry f) (uSet K ×ˢ D)

def D (K : Set P) (τ : P) (d : Direction) (f : Family P) : Family P :=
  match d with
  | .along => alongDeriv f
  | .time => paramDeriv K τ f
  | .normal i => normalDeriv i f

theorem along_eq_paramOp {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (_hV : IsOpen V) (hf : Smooth K V f)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    alongDeriv f v y = paramOp (uSet K) (1,0) f v y :=
  spatial_deriv_eq (f := fun s p ↦ f (s,p) y) hK (smooth_section_right (f := f) hf hy) v hv

theorem time_eq_paramOp {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (_hV : IsOpen V) (hf : Smooth K V f)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (τ : P) :
    paramDeriv K τ f v y = paramOp (uSet K) (0,τ) f v y := by
  let A : P →ᴬ[ℝ] (ℝ × P) := freezeLeft v.1
  have hm : MapsTo A K (uSet K) := fun z hz ↦ ⟨mem_univ _,hz⟩
  have h := (smooth_section_right (f := f) hf hy).differentiableOn (by simp) v hv
  have hA : HasFDerivAt A (ContinuousLinearMap.inr ℝ ℝ P) v.2 := A.hasFDerivAt
  have h' := (h.hasFDerivWithinAt.comp v.2 hA.hasFDerivWithinAt hm).fderivWithin (hK v.2 hv.2)
  change fderivWithin ℝ (fun q ↦ f (v.1,q) y) K v.2 τ = _
  exact congrArg (fun L : P →L[ℝ] ℂ ↦ L τ) h'

theorem D_smooth {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (τ : P) (d : Direction) :
    Smooth K V (D K τ d f) := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  cases d with
  | along =>
    exact (smooth_paramOp (f := f) hU hV hf (1,0)).congr
      (fun z hz ↦ along_eq_paramOp hK hV hf hz.1 hz.2)
  | time =>
    exact (smooth_paramOp (f := f) hU hV hf (0,τ)).congr
      (fun z hz ↦ time_eq_paramOp hK hV hf hz.1 hz.2 τ)
  | normal i => exact smooth_normalOp (f := f) hU hV hf (EuclideanSpace.single i 1)

theorem D_congr {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hV : IsOpen V) (he : EqOn (uncurry f) (uncurry g) (uSet K ×ˢ V)) (τ : P) (d : Direction) :
    EqOn (uncurry (D K τ d f)) (uncurry (D K τ d g)) (uSet K ×ˢ V) := by
  intro z hz
  cases d with
  | along =>
    have h : (fun s ↦ f (s,z.1.2) z.2) = (fun s ↦ g (s,z.1.2) z.2) :=
      funext fun s ↦ he (show ((s,z.1.2),z.2) ∈ uSet K ×ˢ V from ⟨⟨mem_univ _,hz.1.2⟩,hz.2⟩)
    change deriv (fun s ↦ f (s,z.1.2) z.2) z.1.1 = deriv (fun s ↦ g (s,z.1.2) z.2) z.1.1
    rw [h]
  | time =>
    have h : EqOn (fun p ↦ f (z.1.1,p) z.2) (fun p ↦ g (z.1.1,p) z.2) K :=
      fun p hp ↦ he (show ((z.1.1,p),z.2) ∈ uSet K ×ˢ V from ⟨⟨mem_univ _,hp⟩,hz.2⟩)
    change fderivWithin ℝ (fun p ↦ f (z.1.1,p) z.2) K z.1.2 τ =
      fderivWithin ℝ (fun p ↦ g (z.1.1,p) z.2) K z.1.2 τ
    rw [fderivWithin_congr h (h hz.1.2)]
  | normal i =>
    have h : f z.1 =ᶠ[𝓝 z.2] g z.1 := eventually_of_mem (hV.mem_nhds hz.2)
      (fun y hy ↦ he (show (z.1,y) ∈ uSet K ×ˢ V from ⟨hz.1,hy⟩))
    change fderiv ℝ (f z.1) z.2 _ = fderiv ℝ (g z.1) z.2 _
    rw [h.fderiv_eq]

theorem D_add {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (τ : P) (d : Direction) :
    D K τ d (f+g) v y = D K τ d f v y + D K τ d g v y := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hpF := ((smooth_section_right (f := f) hf hy).differentiableOn (by simp)) v hv
  have hpG := ((smooth_section_right (f := g) hg hy).differentiableOn (by simp)) v hv
  have hnF := ((smooth_section_left (f := f) hf hv).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hnG := ((smooth_section_left (f := g) hg hv).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hfg : Smooth K V (f+g) := hf.add hg
  cases d with
  | along =>
    change alongDeriv (f+g) v y = alongDeriv f v y + alongDeriv g v y
    rw [along_eq_paramOp hK hV hfg hv hy,along_eq_paramOp hK hV hf hv hy,along_eq_paramOp hK hV hg hv hy]
    exact congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L (1,0))
      ((hpF.hasFDerivWithinAt.add hpG.hasFDerivWithinAt).fderivWithin (hU v hv))
  | time =>
    change paramDeriv K τ (f+g) v y = paramDeriv K τ f v y + paramDeriv K τ g v y
    rw [time_eq_paramOp hK hV hfg hv hy,time_eq_paramOp hK hV hf hv hy,time_eq_paramOp hK hV hg hv hy]
    exact congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L (0,τ))
      ((hpF.hasFDerivWithinAt.add hpG.hasFDerivWithinAt).fderivWithin (hU v hv))
  | normal i =>
    exact congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1))
      ((hnF.hasFDerivAt.add hnG.hasFDerivAt).fderiv)

theorem D_mul {K : Set P} {V : Set ℝ²} {f g : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f) (hg : Smooth K V g)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (τ : P) (d : Direction) :
    D K τ d (f*g) v y = f v y * D K τ d g v y + g v y * D K τ d f v y := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hpF := ((smooth_section_right (f := f) hf hy).differentiableOn (by simp)) v hv
  have hpG := ((smooth_section_right (f := g) hg hy).differentiableOn (by simp)) v hv
  have hnF := ((smooth_section_left (f := f) hf hv).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hnG := ((smooth_section_left (f := g) hg hv).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hfg : Smooth K V (f*g) := hf.mul hg
  cases d with
  | along =>
    change alongDeriv (f*g) v y = f v y * alongDeriv g v y + g v y * alongDeriv f v y
    rw [along_eq_paramOp hK hV hfg hv hy,along_eq_paramOp hK hV hf hv hy,along_eq_paramOp hK hV hg hv hy]
    exact congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L (1,0))
      ((hpF.hasFDerivWithinAt.mul hpG.hasFDerivWithinAt).fderivWithin (hU v hv))
  | time =>
    change paramDeriv K τ (f*g) v y = f v y * paramDeriv K τ g v y + g v y * paramDeriv K τ f v y
    rw [time_eq_paramOp hK hV hfg hv hy,time_eq_paramOp hK hV hf hv hy,time_eq_paramOp hK hV hg hv hy]
    exact congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L (0,τ))
      ((hpF.hasFDerivWithinAt.mul hpG.hasFDerivWithinAt).fderivWithin (hU v hv))
  | normal i =>
    exact congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1))
      ((hnF.hasFDerivAt.mul hnG.hasFDerivAt).fderiv)

theorem D_const {K : Set P} (τ : P) (d : Direction) (c : ℂ) (v : ℝ × P) (y : ℝ²) :
    D K τ d (fun _ _ ↦ c) v y = 0 := by
  cases d <;> simp [D,alongDeriv,paramDeriv,normalDeriv]

theorem D_exp {K : Set P} {V : Set ℝ²} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (τ : P) (d : Direction) :
    D K τ d (fun v y ↦ Complex.exp (f v y)) v y = Complex.exp (f v y) * D K τ d f v y := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hpF := ((smooth_section_right (f := f) hf hy).differentiableOn (by simp)) v hv
  have hnF := ((smooth_section_left (f := f) hf hv).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hfg : Smooth K V (fun v y ↦ Complex.exp (f v y)) := Complex.contDiff_exp.comp_contDiffOn hf
  cases d with
  | along =>
    change alongDeriv (fun v y ↦ Complex.exp (f v y)) v y = Complex.exp (f v y) * alongDeriv f v y
    rw [along_eq_paramOp hK hV hfg hv hy,along_eq_paramOp hK hV hf hv hy]
    simpa [paramOp,comp_def,smul_eq_mul,mul_comm] using congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L (1,0))
      ((Complex.hasDerivAt_exp (f v y)).hasFDerivAt.restrictScalars ℝ
        |>.comp_hasFDerivWithinAt v hpF.hasFDerivWithinAt |>.fderivWithin (hU v hv))
  | time =>
    change paramDeriv K τ (fun v y ↦ Complex.exp (f v y)) v y = Complex.exp (f v y) * paramDeriv K τ f v y
    rw [time_eq_paramOp hK hV hfg hv hy,time_eq_paramOp hK hV hf hv hy]
    simpa [paramOp,comp_def,smul_eq_mul,mul_comm] using congrArg (fun L : (ℝ × P) →L[ℝ] ℂ ↦ L (0,τ))
      ((Complex.hasDerivAt_exp (f v y)).hasFDerivAt.restrictScalars ℝ
        |>.comp_hasFDerivWithinAt v hpF.hasFDerivWithinAt |>.fderivWithin (hU v hv))
  | normal i =>
    simpa [D,normalDeriv,comp_def,smul_eq_mul,mul_comm] using congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1))
      ((Complex.hasDerivAt_exp (f v y)).hasFDerivAt.restrictScalars ℝ
        |>.comp y hnF.hasFDerivAt |>.fderiv)

theorem laplacian_eq_normal {K : Set P} {V : Set ℝ²} {f : Family P}
    (hV : IsOpen V) (hf : Smooth K V f) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) :
    Δ (f v) y = ∑ i, normalDeriv i (normalDeriv i f) v y := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  have hs := (smooth_section_left (f := f) hf hv).contDiffAt (hV.mem_nhds hy)
  have hF := ((hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h := ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).hasFDerivAt.comp y hF).fderiv
  exact (congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1)) h).symm

end GPFilament.ProfileUpdate
