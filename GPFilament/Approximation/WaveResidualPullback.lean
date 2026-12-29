/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.PullbackSymbol
public import GPFilament.Approximation.TubeOperator
public import GPFilament.Approximation.CalculusDerivatives
public import GPFilament.Wave.Cancellation

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology Laplacian

namespace GPFilament.WaveResidual

open PhaseKernel TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def spatialMap (F : ℝ³ → P → E) (K : Set P) (x : ℝ³) (p : P) : ℝ³ →L[ℝ] E :=
  (fderivWithin ℝ (uncurry F) (univ ×ˢ K) (x,p)).comp (ContinuousLinearMap.inl ℝ ℝ³ P)

theorem spatialMap_eq {F : ℝ³ → P → E} {K : Set P}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K)) {p : P} (hp : p ∈ K) (x : ℝ³) :
    spatialMap F K x p = fderiv ℝ (F · p) x := by
  let A := freezeRight (H := ℝ³) p
  have hm : MapsTo A univ (univ ×ˢ K) := fun z _ ↦ ⟨mem_univ _,hp⟩
  have HD := (hF.differentiableOn (by simp) _ (show (x,p) ∈ univ ×ˢ K from ⟨mem_univ _,hp⟩)).hasFDerivWithinAt
  have HA : HasFDerivAt A (ContinuousLinearMap.inl ℝ ℝ³ P) x := A.hasFDerivAt
  exact ((HD.comp x HA.hasFDerivWithinAt hm).hasFDerivAt (by simp)).fderiv.symm

theorem spatialMap_smooth {F : ℝ³ → P → E} {K : Set P} (hK : UniqueDiffOn ℝ K)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (uncurry (spatialMap F K)) (univ ×ˢ K) := by
  let A := ContinuousLinearMap.inl ℝ ℝ³ P
  let L : ((ℝ³ × P) →L[ℝ] E) →L[ℝ] (ℝ³ →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ ℝ³ (ℝ³ × P) E).flip A
  exact L.contDiff.comp_contDiffOn (hF.fderivWithin (uniqueDiffOn_univ.prod hK) (by simp))

theorem spatialMap_jet {F : ℝ³ → P → E} {K : Set P} (hK : UniqueDiffOn ℝ K)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K)) {p : P} (hp : p ∈ K) (x : ℝ³) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (uncurry (spatialMap F K)) (univ ×ˢ K) (x,p)‖ ≤
      ‖iteratedFDerivWithin ℝ (n+1) (uncurry F) (univ ×ˢ K) (x,p)‖ :=
  SymbolCalculus.projected_deriv_bound (T := (univ : Set ℝ³) ×ˢ K) (x := (x,p))
    (uniqueDiffOn_univ.prod hK) ⟨mem_univ _,hp⟩ hF
    (ContinuousLinearMap.inl ℝ ℝ³ P) (ContinuousLinearMap.norm_inl_le_one _ _ _) n

def fastMap (F : ℝ³ → ℝ × P → E) (K : Set (ℝ × P)) (x : ℝ³) (p : ℝ × P) : E :=
  fderivWithin ℝ (uncurry F) (univ ×ˢ K) (x,p) (0,(1,0))

theorem fastMap_smooth {F : ℝ³ → ℝ × P → E} {K : Set (ℝ × P)} (hK : UniqueDiffOn ℝ K)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (uncurry (fastMap F K)) (univ ×ˢ K) :=
  (ContinuousLinearMap.apply ℝ E ((0,(1,0)) : ℝ³ × (ℝ × P))).contDiff.comp_contDiffOn
    (hF.fderivWithin (uniqueDiffOn_univ.prod hK) (by simp))

theorem fastMap_jet {F : ℝ³ → ℝ × P → E} {K : Set (ℝ × P)} (hK : UniqueDiffOn ℝ K)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K)) {p : ℝ × P} (hp : p ∈ K) (x : ℝ³) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (uncurry (fastMap F K)) (univ ×ˢ K) (x,p)‖ ≤
      ‖iteratedFDerivWithin ℝ (n+1) (uncurry F) (univ ×ˢ K) (x,p)‖ := by
  let A := ContinuousLinearMap.apply ℝ E ((0,(1,0)) : ℝ³ × (ℝ × P))
  have hA : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun f ↦ ?_
    change ‖f (0,(1,0))‖ ≤ _
    exact (f.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K) := uniqueDiffOn_univ.prod hK
  have hx : (x,p) ∈ (univ : Set ℝ³) ×ˢ K := ⟨mem_univ _,hp⟩
  have hd := hF.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  refine (A.norm_iteratedFDerivWithin_comp_left (hd _ hx) hu hx (by simp : (n:ℕ∞ω) ≤ ∞)).trans ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
  exact mul_le_of_le_one_left (norm_nonneg _) hA

theorem physical_smooth {c T : ℝ} (hc : 0 < c) {K : Set P}
    {f : P → ℝ³ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × P) ↦ f p.2 x (c*p.1)) (univ ×ˢ (Icc 0 T ×ˢ K)))
    {q : P} (hq : q ∈ K) : ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T)) := by
  let A (p : ℝ³ × ℝ) : ℝ³ × (ℝ × P) := (p.1,(p.2/c,q))
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  refine (hf.comp hA.contDiffOn (fun p hp ↦ ?_)).congr (fun p hp ↦ ?_)
  · exact ⟨mem_univ _,⟨div_nonneg hp.2.1 hc.le,(div_le_iff₀ hc).mpr (by simpa [mul_comm] using hp.2.2)⟩,hq⟩
  · have H : c*(p.2/c) = p.2 := by field_simp [hc.ne']
    change f q p.1 p.2 = f q p.1 (c*(p.2/c))
    rw [H]

theorem fastMap_eq {ε c T : ℝ} (hc : c = ε*|Real.log ε|/√2) (hc₀ : 0 < c) (hT : 0 < T)
    {K : Set P} (hK : UniqueDiffOn ℝ K) {f : P → ℝ³ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × P) ↦ f p.2 x (c*p.1)) (univ ×ˢ (Icc 0 T ×ˢ K)))
    {p : ℝ × P} (hp : p ∈ Icc 0 T ×ˢ K) (x : ℝ³) :
    fastMap (fun x (p : ℝ × P) ↦ f p.2 x (c*p.1)) (Icc 0 T ×ˢ K) x p =
      fastDeriv ε (c*T) (f p.2) x (c*p.1) := by
  let F (z : ℝ³ × (ℝ × P)) := f z.2.2 z.1 (c*z.2.1)
  let S := Icc 0 T ×ˢ K
  let J := freezeLeft (J := ℝ × P) x
  have hm : MapsTo J S (univ ×ˢ S) := fun p hp ↦ ⟨mem_univ _,hp⟩
  have hf' : ContDiffOn ℝ ∞ F (univ ×ˢ S) := hf
  have hd₀ := (hf'.differentiableOn (by simp) (x,p) ⟨mem_univ _,hp⟩).hasFDerivWithinAt
  have hJ : HasFDerivAt J (ContinuousLinearMap.inr ℝ ℝ³ (ℝ × P)) p := J.hasFDerivAt
  have hd : HasFDerivWithinAt (F ∘ J)
      ((fderivWithin ℝ F (univ ×ˢ S) (x,p)).comp (ContinuousLinearMap.inr ℝ ℝ³ (ℝ × P))) S p :=
    hd₀.comp p hJ.hasFDerivWithinAt hm
  have hU : UniqueDiffWithinAt ℝ S p :=
    ((uniqueDiffOn_Icc hT).prod hK) p hp
  have he := scaledTime_deriv hT hc₀ hp.1 hp.2 hd.differentiableWithinAt
  have hh : (fun t ↦ F (J (t/c,p.2))) = f p.2 x := by
    funext t
    change f p.2 x (c*(t/c)) = f p.2 x t
    rw [show c*(t/c) = t by field_simp [hc₀.ne']]
  change derivWithin (fun t ↦ F (J (t/c,p.2))) _ _ =
    c⁻¹ • fderivWithin ℝ (F ∘ J) S p (1,0) at he
  rw [hh,hd.fderivWithin hU] at he
  change derivWithin (f p.2 x) _ _ =
    c⁻¹ * fderivWithin ℝ F (univ ×ˢ S) (x,p) (0,(1,0)) at he
  unfold fastDeriv fastMap
  rw [← hc,he]
  change _ = c * (c⁻¹ * _)
  rw [← mul_assoc,mul_inv_cancel₀ hc₀.ne',one_mul]
  rfl

theorem parameter_unique {T : ℝ} (hT : 0 ≤ T) {K : Set P}
    (h : UniqueDiffOn ℝ (Icc 0 T ×ˢ K)) : UniqueDiffOn ℝ K := by
  intro q hq
  have H := h (0,q) ⟨⟨le_rfl,hT⟩,hq⟩
  rw [uniqueDiffWithinAt_iff] at H ⊢
  refine ⟨?_,subset_closure hq⟩
  intro u
  let S := tangentConeAt ℝ (Icc (0:ℝ) T ×ˢ K) (0,q)
  let A := LinearMap.snd ℝ ℝ P
  have hA : MapsTo A S (tangentConeAt ℝ K q) := by
    intro z hz
    obtain ⟨ι,l,hl,c,d,hd,hm,hc⟩ := exists_fun_of_mem_tangentConeAt hz
    have : NeBot l := hl
    exact mem_tangentConeAt_of_seq l c (fun n ↦ (d n).2) hd.snd_nhds
      (hm.mono fun n hn ↦ hn.2) hc.snd_nhds
  have H' : (0,u) ∈ closure (↑(Submodule.span ℝ S) : Set (ℝ × P)) := H.1 (0,u)
  have hc : u ∈ closure ((Prod.snd : ℝ × P → P) '' (↑(Submodule.span ℝ S) : Set (ℝ × P))) :=
    mem_closure_image (continuous_snd.continuousAt (x := (0,u))) H'
  refine closure_mono ?_ hc
  change A '' (↑(Submodule.span ℝ S) : Set (ℝ × P)) ⊆ _
  rw [← Submodule.map_coe,Submodule.map_span]
  exact Submodule.span_mono hA.image_subset

theorem parameter_convex {T : ℝ} (hT : 0 ≤ T) {K : Set P}
    (h : Convex ℝ (Icc 0 T ×ˢ K)) : Convex ℝ K := by
  have H := h.linear_image (LinearMap.snd ℝ ℝ P)
  have he : (LinearMap.snd ℝ ℝ P) '' (Icc 0 T ×ˢ K) = K := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.2
    · intro hq
      exact ⟨(0,q),⟨⟨le_rfl,hT⟩,hq⟩,rfl⟩
  rwa [he] at H

end GPFilament.WaveResidual
