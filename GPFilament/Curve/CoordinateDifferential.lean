/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coordinates

/-! # Differentiation of the coefficient maps in the sup norm -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology

namespace GPFilament.Coordinate

variable {L T : ℝ} [Fact (0 < L)]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform continuity of the pointwise derivative on one period gives the derivative in the sup norm. -/
theorem hasDerivWithinAt_of_evaluations {u v : ℝ → C(AddCircle L, E)} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hv : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 (p.2 : AddCircle L)) (Icc 0 T ×ˢ Icc 0 L))
    (h : ∀ (s τ : ℝ), τ ∈ Icc 0 T → HasDerivWithinAt (fun x ↦ u x (s : AddCircle L))
      (v τ (s : AddCircle L)) (Icc 0 T) τ) :
    HasDerivWithinAt u (v t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hv) ε hε
  have hn : Metric.ball t d ∈ 𝓝[Icc 0 T] t :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd)
  filter_upwards [hn,self_mem_nhdsWithin] with τ hτ hτ'
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun x ↦ ?_
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico x
  have hs' := Ico_subset_Icc_self hs
  let D := Icc 0 T ∩ Metric.ball t d
  let g (a : ℝ) := u a (s : AddCircle L) - u t (s : AddCircle L) - (a - t) • v t (s : AddCircle L)
  have hD : Convex ℝ D := (convex_Icc _ _).inter (convex_ball _ _)
  have hg (a : ℝ) (ha : a ∈ D) :
      HasDerivWithinAt g (v a (s : AddCircle L) - v t (s : AddCircle L)) D a := by
    have hlin : HasDerivWithinAt (fun x ↦ (x - t) • v t (s : AddCircle L)) (v t (s : AddCircle L)) D a := by
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id a).sub_const t).smul_const (v t (s : AddCircle L))).hasDerivWithinAt (s := D)
    rw [show g = (fun x ↦ u x (s : AddCircle L) - u t (s : AddCircle L)) -
      (fun x ↦ (x - t) • v t (s : AddCircle L)) from rfl]
    exact (((h s a ha.1).mono inter_subset_left).sub_const (u t (s : AddCircle L))).sub hlin
  have hbound (a : ℝ) (ha : a ∈ D) : ‖v a (s : AddCircle L) - v t (s : AddCircle L)‖ ≤ ε := by
    have hh := hδ (x := (a,s)) ⟨ha.1,hs'⟩ (y := (t,s)) ⟨ht,hs'⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using Metric.mem_ball.mp ha.2)
    exact (by simpa only [dist_eq_norm] using hh.le)
  have he := hD.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
    ⟨ht,Metric.mem_ball_self hd⟩ ⟨hτ',hτ⟩
  simpa [g, sub_apply, smul_apply] using he

/-- The derivative of a translation-equivariant map intertwines the translated inputs and outputs. -/
theorem fderiv_translate {U : Set C(AddCircle L, E)} (hU : IsOpen U)
    {G : C(AddCircle L, E) → C(AddCircle L, F)} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) (a : ℝ) {u : C(AddCircle L, E)} (hu : u ∈ U) (v : C(AddCircle L, E)) :
    fderiv ℝ G (translateCircle a u) (translateCircle a v) = translateCircle a (fderiv ℝ G u v) := by
  let τ : C(AddCircle L, E) →L[ℝ] C(AddCircle L, E) :=
    ContinuousMap.compCLM ℝ E ⟨fun x ↦ x + (a : AddCircle L), by fun_prop⟩
  let σ : C(AddCircle L, F) →L[ℝ] C(AddCircle L, F) :=
    ContinuousMap.compCLM ℝ F ⟨fun x ↦ x + (a : AddCircle L), by fun_prop⟩
  have hd {p : C(AddCircle L, E)} (hp : p ∈ U) : HasFDerivAt G (fderiv ℝ G p) p :=
    ((hG.differentiableOn (by simp) _ hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hτ : τ u ∈ U := (he a u hu).1
  have h₁ := (hd hτ).comp u τ.hasFDerivAt
  have h₂ := σ.hasFDerivAt.comp u (hd hu)
  have hh : (G ∘ τ) =ᶠ[𝓝 u] (σ ∘ G) := by
    filter_upwards [hU.mem_nhds hu] with p hp
    exact (he a p hp).2
  exact DFunLike.congr_fun ((h₁.congr_of_eventuallyEq hh.symm).unique h₂) v

/-- A smooth periodic function gives a differentiable curve of translates in the sup norm. -/
theorem hasDerivAt_translate_zero {f : ℝ → E} (hf : IsSmoothPeriodic L f) :
    HasDerivAt (fun a ↦ translateCircle a (toCircle L f)) (toCircle L (deriv f)) 0 := by
  let u (t : ℝ) := translateCircle (t - 1) (toCircle L f)
  let v (t : ℝ) := translateCircle (t - 1) (toCircle L (deriv f))
  have hu (t s : ℝ) : u t (s : AddCircle L) = f (s + (t - 1)) := by
    change translateCircle (t - 1) _ _ = _
    rw [translateCircle_apply, ← AddCircle.coe_add, toCircle_apply hf.smooth.continuous hf.periodic]
  have hv (t s : ℝ) : v t (s : AddCircle L) = deriv f (s + (t - 1)) := by
    change translateCircle (t - 1) _ _ = _
    rw [translateCircle_apply, ← AddCircle.coe_add, toCircle_apply hf.deriv.smooth.continuous hf.deriv.periodic]
  have hvcont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 (p.2 : AddCircle L)) (Icc 0 2 ×ˢ Icc 0 L) := by
    simp_rw [hv]
    exact (hf.deriv.smooth.continuous.comp (by fun_prop)).continuousOn
  have hh : HasDerivAt u (v 1) 1 := by
    apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds (by norm_num) (by norm_num) : Icc (0 : ℝ) 2 ∈ 𝓝 1)
    refine hasDerivWithinAt_of_evaluations (by norm_num) hvcont fun s t _ ↦ ?_
    simp_rw [hu,hv]
    have hτ : HasDerivAt (fun a : ℝ ↦ s + (a - 1)) 1 t := ((hasDerivAt_id t).sub_const 1).const_add s
    have hDf := ((hf.smooth.differentiable (by simp) (s + (t - 1))).hasDerivAt).scomp t hτ
    simpa only [Function.comp_def, one_smul] using hDf.hasDerivWithinAt (s := Icc 0 2)
  have hi : HasDerivAt (fun a : ℝ ↦ a + 1) 1 0 := (hasDerivAt_id _).add_const _
  have hh' : HasDerivAt u (v 1) ((fun a : ℝ ↦ a + 1) 0) := by simpa using hh
  have hcomp := hh'.scomp 0 hi
  have huf : (u ∘ (fun a : ℝ ↦ a + 1)) = fun a ↦ translateCircle a (toCircle L f) := by
    funext a
    change translateCircle (a + 1 - 1) _ = _
    rw [add_sub_cancel_right]
  have hvf : v 1 = toCircle L (deriv f) := by
    ext x
    simp [v]
  rw [huf,hvf,one_smul] at hcomp
  exact hcomp

/-- The spatial derivative of a translating circle field is the translate of its derivative. -/
theorem hasDerivAt_translate {f : ℝ → E} (hf : IsSmoothPeriodic L f) (s : ℝ) :
    HasDerivAt (fun a ↦ translateCircle a (toCircle L f)) (translateCircle s (toCircle L (deriv f))) s := by
  have hτ : HasDerivAt (fun a : ℝ ↦ a-s) 1 s := (hasDerivAt_id s).sub_const _
  let τ : C(AddCircle L, E) →L[ℝ] C(AddCircle L, E) :=
    ContinuousMap.compCLM ℝ E ⟨fun x ↦ x + (s : AddCircle L),by fun_prop⟩
  have hD := τ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_translate_zero hf)
  have hcomp := hD.scomp_of_eq s hτ (sub_self s).symm
  have he : (τ ∘ fun a ↦ translateCircle a (toCircle L f)) ∘ (fun a : ℝ ↦ a-s) =
      fun a ↦ translateCircle a (toCircle L f) := by
    funext a
    apply ContinuousMap.ext
    intro x
    change toCircle L f (x + (s : AddCircle L) + ((a-s : ℝ) : AddCircle L)) =
      toCircle L f (x + (a : AddCircle L))
    rw [add_assoc, ← AddCircle.coe_add,show s + (a-s) = a by ring]
  rw [he,one_smul] at hcomp
  exact hcomp

/-- A smooth periodic slice gives a smooth path of circle translations in the sup norm. -/
theorem translateCircle_smooth {f : ℝ → E} (hf : IsSmoothPeriodic L f) :
    ContDiff ℝ ∞ (fun a ↦ translateCircle a (toCircle L f)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_translate hf x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_translate hf x).differentiableAt,by simp,?_⟩
    rw [funext fun s ↦ (hasDerivAt_translate hf s).deriv]
    exact ih hf.deriv

/-- Smooth translation-equivariant maps take smooth periodic slices to smooth periodic slices. -/
theorem smooth_periodic_evaluation {U : Set C(AddCircle L, E)}
    {G : C(AddCircle L, E) → C(AddCircle L, F)} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) {f : ℝ → E} (hf : IsSmoothPeriodic L f) (hu : toCircle L f ∈ U) :
    IsSmoothPeriodic L (fun s : ℝ ↦ G (toCircle L f) (s : AddCircle L)) := by
  let ev : C(AddCircle L, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ 0
  have hS : ContDiff ℝ ∞ (fun s ↦ ev (G (translateCircle s (toCircle L f)))) :=
    ev.contDiff.comp (hG.comp_contDiff (translateCircle_smooth hf) fun s ↦ (he s _ hu).1)
  have hh (s : ℝ) : ev (G (translateCircle s (toCircle L f))) = G (toCircle L f) (s : AddCircle L) := by
    change G (translateCircle s (toCircle L f)) 0 = _
    rw [(he s _ hu).2,translateCircle_apply,zero_add]
  exact ⟨(funext hh) ▸ hS,fun s ↦ by rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]⟩

/-- Evaluate the spatial derivative of a translation-equivariant map by differentiating it on circle jets. -/
theorem hasDerivAt_evaluation {U : Set C(AddCircle L, E)} (hU : IsOpen U)
    {G : C(AddCircle L, E) → C(AddCircle L, F)} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) {f : ℝ → E} (hf : IsSmoothPeriodic L f) (hu : toCircle L f ∈ U) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ G (toCircle L f) (x : AddCircle L))
      (fderiv ℝ G (toCircle L f) (toCircle L (deriv f)) (s : AddCircle L)) s := by
  have hd := ((hG.differentiableOn (by simp) _ hu).differentiableAt (hU.mem_nhds hu)).hasFDerivAt
  have hzero : translateCircle 0 (toCircle L f) = toCircle L f := by ext x; simp
  have hd' := hzero ▸ hd
  have ht := hd'.comp_hasDerivAt 0 (hasDerivAt_translate_zero hf)
  let ev : C(AddCircle L, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ (s : AddCircle L)
  have heval := ev.hasFDerivAt.comp_hasDerivAt 0 ht
  have hfun : (fun a ↦ ev (G (translateCircle a (toCircle L f)))) =
      fun a : ℝ ↦ G (toCircle L f) ((s + a : ℝ) : AddCircle L) := by
    funext a
    change G (translateCircle a (toCircle L f)) (s : AddCircle L) = _
    rw [(he a _ hu).2, translateCircle_apply, ← AddCircle.coe_add]
  change HasDerivAt (fun a ↦ ev (G (translateCircle a (toCircle L f)))) _ 0 at heval
  rw [hfun,hzero] at heval
  have hi : HasDerivAt (fun a : ℝ ↦ a - s) 1 s := (hasDerivAt_id _).sub_const _
  have he' := heval.scomp_of_eq s hi (by simp)
  have hfun' : (fun a : ℝ ↦ G (toCircle L f) ((s + a : ℝ) : AddCircle L)) ∘ (fun a ↦ a - s) =
      fun x : ℝ ↦ G (toCircle L f) (x : AddCircle L) := by
    funext x
    change G (toCircle L f) ((s + (x - s) : ℝ) : AddCircle L) = _
    rw [show s + (x - s) = x by ring]
  rw [hfun',one_smul] at he'
  exact he'

/-- Take the value of a coefficient map and its derivative in the supplied jet direction. -/
def coefficientJet (G : C(AddCircle L, E) → C(AddCircle L, F))
    (u v : C(AddCircle L, E)) : C(AddCircle L, F × F) :=
  (G u).prodMk (fderiv ℝ G u v)

theorem coefficientJet_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}
    {U : Set C(AddCircle L, E)} (hU : IsOpen U) {G : C(AddCircle L, E) → C(AddCircle L, F)}
    (hG : ContDiffOn ℝ ∞ G U) {u v : X → C(AddCircle L, E)}
    (hu : ContDiffOn ℝ ∞ u D) (hv : ContDiffOn ℝ ∞ v D) (hmap : MapsTo u D U) :
    ContDiffOn ℝ ∞ (fun x ↦ coefficientJet G (u x) (v x)) D := by
  let P : C(AddCircle L, F) × C(AddCircle L, F) →L[ℝ] C(AddCircle L, F × F) := ChartPrimitive.pair
  exact P.contDiff.comp_contDiffOn ((hG.comp hu hmap).prodMk
    (((hG.fderiv_of_isOpen hU (by simp)).comp hu hmap).clm_apply hv))

theorem coefficientJet_translate {U : Set C(AddCircle L, E)} (hU : IsOpen U)
    {G : C(AddCircle L, E) → C(AddCircle L, F)} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) (a : ℝ) {u : C(AddCircle L, E)} (hu : u ∈ U) (v : C(AddCircle L, E)) :
    coefficientJet G (translateCircle a u) (translateCircle a v) = translateCircle a (coefficientJet G u v) := by
  apply ContinuousMap.ext
  intro x
  simp only [coefficientJet, ContinuousMap.prod_eval, (he a u hu).2,
    fderiv_translate hU hG he a hu, translateCircle_apply]

theorem coefficientJet_actual {U : Set C(AddCircle L, E)} (hU : IsOpen U)
    {G : C(AddCircle L, E) → C(AddCircle L, F)} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) {f : ℝ → E} (hf : IsSmoothPeriodic L f) (hu : toCircle L f ∈ U)
    {g : ℝ → F} (hg : ∀ s : ℝ, G (toCircle L f) (s : AddCircle L) = g s) :
    coefficientJet G (toCircle L f) (toCircle L (deriv f)) = toCircle L fun s ↦ (g s, deriv g s) := by
  symm
  apply toCircle_of_pointwise
  intro s
  have hd := hasDerivAt_evaluation hU hG he hf hu s
  rw [funext hg] at hd
  exact Prod.ext (hg s) hd.deriv.symm

end GPFilament.Coordinate
