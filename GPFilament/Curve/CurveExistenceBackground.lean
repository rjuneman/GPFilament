/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapField
public import GPFilament.Curve.Field
public import GPFilament.Geometry.Frames
public import GPFilament.Geometry.NormalConnection
public import GPFilament.Geometry.FrameConstruction
import all GPFilament.Curve.Frame

/-! # Backgrounds adapted to a prescribed binormal flow -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

section TimeDerivatives

variable {L T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use the given path on the time interval and its zero extension outside the interval. -/
def restrictPath (f : ℝ → ℝ → E) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) : pathSpace L T E := by
  let g (s t : ℝ) := if t ∈ Icc 0 T then f s t else 0
  refine ⟨g, ⟨hf.congr (fun p hp' ↦ ?_), fun t ↦ ?_, fun t ht s ↦ ?_⟩⟩
  · change (if p.2 ∈ Icc 0 T then f p.1 p.2 else 0) = f p.1 p.2
    exact ite_eq_left hp'.2
  · by_cases ht : t ∈ Icc 0 T
    · simpa only [g,ite_eq_left ht] using hp t ht
    · intro s
      change (if t ∈ Icc 0 T then f (s+L) t else 0) = if t ∈ Icc 0 T then f s t else 0
      simp only [ite_eq_right ht]
  · exact ite_eq_right ht

theorem restrictPath_eq {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (restrictPath f hf hp : ℝ → ℝ → E) s t = f s t := by
  change (if t ∈ Icc 0 T then f s t else 0) = _
  exact ite_eq_left ht

theorem restrictPath_derivWithin {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    derivWithin ((restrictPath f hf hp : ℝ → ℝ → E) s) (Icc 0 T) t = derivWithin (f s) (Icc 0 T) t :=
  derivWithin_congr (fun _ hx ↦ restrictPath_eq hf hp hx s) (restrictPath_eq hf hp ht s)

theorem spatialSlice_time_derivative (hT : 0 < T) {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) (i : ℕ) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ iteratedDeriv i (f · τ) s)
      (iteratedDeriv i (fun x ↦ derivWithin (f x) (Icc 0 T) t) s) (Icc 0 T) t := by
  let z := restrictPath f hf hp
  let Z : pathSpace L T E := ⟨mixedDeriv T 0 i z, mixedDeriv_path hT 0 i z⟩
  have he (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      (Z : ℝ → ℝ → E) s τ = iteratedDeriv i (f · τ) s := by
    change mixedDeriv T 0 i _ s τ = _
    rw [mixedDeriv,iteratedDerivWithin_zero]
    exact congrArg (fun w : ℝ → E ↦ iteratedDeriv i w s) (funext (restrictPath_eq hf hp hτ))
  have hD : HasDerivWithinAt ((Z : ℝ → ℝ → E) s)
      (mixedDeriv T 1 i (z : ℝ → ℝ → E) s t) (Icc 0 T) t := by
    have h := (pathSpace.smooth_time Z s t ht).differentiableWithinAt (by simp)
    rw [mixedDeriv_succ_time 0 i]
    exact h.hasDerivWithinAt
  have h' := hD.congr_of_mem (fun τ hτ ↦ (he τ hτ).symm) ht
  rw [mixedDeriv_commute hT 1, show (fun x ↦ iteratedDerivWithin 1 ((z : ℝ → ℝ → E) x) (Icc 0 T) t) =
    fun x ↦ derivWithin (f x) (Icc 0 T) t from funext fun x ↦ by
      rw [iteratedDerivWithin_one,restrictPath_derivWithin hf hp ht] ] at h'
  exact h'

theorem timeSlice_derivative_smooth (hT : 0 < T) {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSmoothPeriodic L (fun s ↦ derivWithin (f s) (Icc 0 T) t) := by
  have h := pathSpace.smooth_space (pathSpace.derivTime hT (restrictPath f hf hp)) t
  simpa only [pathSpace.derivTime_apply,restrictPath_derivWithin hf hp ht] using h

end TimeDerivatives

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

variable {L T : ℝ} [Fact (0 < L)]

/-- Evaluating a smooth equivariant circle map preserves joint smoothness on the time slab. -/
theorem smooth_eval_circle {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hT : 0 < T)
    {z : pathSpace L T E} {U : Set C(AddCircle L,E)}
    {A : C(AddCircle L,E) → C(AddCircle L,Y)} (hA : ContDiffOn ℝ ∞ A U)
    (he : TranslationEquivariant U A) (hz : ∀ t ∈ Icc 0 T, CurveMap.circleAt z t ∈ U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ A (CurveMap.circleAt z p.2) (p.1 : AddCircle L))
      (timeSlab T) := by
  let E₀ : C(AddCircle L,Y) →L[ℝ] Y := ContinuousMap.evalCLM ℝ 0
  have hm : MapsTo (translatedPath z) (timeSlab T) U := fun p hp ↦
    (he p.1 _ (hz p.2 hp.2)).1
  refine (E₀.contDiff.comp_contDiffOn (hA.comp (contDiffOn_translatedPath hT z) hm)).congr ?_
  intro p hp
  change _ = A (translateCircle p.1 (CurveMap.circleAt z p.2)) 0
  rw [(he p.1 _ (hz p.2 hp.2)).2,translateCircle_apply,zero_add]

theorem smooth_meanPrimitive (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ meanPrimitive L (f · p.2) p.1) (timeSlab T) := by
  let z : pathSpace L T ℝ := CurveMap.cutPath f hf hp
  have H := smooth_eval_circle (z := z) hT (U := univ)
    (ChartPrimitive.primitive (L := L)).contDiff.contDiffOn
    (fun a v _ ↦ ⟨mem_univ _,ChartPrimitive.primitive_translateCircle v a⟩)
    (fun _ _ ↦ mem_univ _)
  refine H.congr fun p hp' ↦ ?_
  rw [ChartPrimitive.primitive_apply]
  congr 1
  funext s
  rw [CurveMap.circleAt_apply,CurveMap.cutPath_apply,ite_eq_left hp'.2]

omit [Fact (0 < L)] in
theorem contDiffOn_spaceJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hT : 0 < T) (hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T)) (j : ℕ) :
    ContDiffOn ℝ ∞ (uncurry fun s t ↦ iteratedDeriv j (f · t) s) (timeSlab T) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    have H := contDiffOn_deriv hT (f := fun s t ↦ iteratedDeriv j (f · t) s) ih
    refine H.congr fun p _ ↦ ?_
    rfl

omit [Fact (0 < L)] in
theorem periodic_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : Periodic f L) (j : ℕ) : Periodic (iteratedDeriv j f) L := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro s
    exact (deriv_comp_add_const _ L s).symm.trans (congrArg (fun g : ℝ → E ↦ deriv g s) (funext ih))

omit [Fact (0 < L)] in
theorem background_connection_constant {γ : ℝ → ℝ → ℝ³}
    (hγ : IsAdmissibleFlow L T γ) {e₁ e₂ : ℝ → ℝ → ℝ³}
    (he : Prelim.IsNormalFrame L T (fun t s ↦ γ s t) e₁ e₂) :
    ∀ t ∈ Icc 0 T, circleMean L (frameConnection (e₁ t) (e₂ t)) =
      circleMean L (frameConnection (e₁ 0) (e₂ 0)) := by
  let q (t : ℝ) := Prelim.normalConnection L (e₁ t) (e₂ t)
  have hder : ∀ t ∈ Icc 0 T, HasDerivWithinAt q 0 (Icc 0 T) t := by
    intro t ht
    let B := Prelim.curvatureBinormal (fun s ↦ γ s t)
    have hB (s : ℝ) : B s = derivWithin (γ s) (Icc 0 T) t := by
      rw [hγ.binormal t ht s]
      simp [B,Prelim.curvatureBinormal,Prelim.binormal,
        hγ.unit_speed t ht s,Prelim.cross]
    have hB' : Differentiable ℝ B := by
      have hh : ContDiff ℝ ∞ (γ · t) := contDiff_slice hγ.embedded.smooth ht
      have e : B = fun s ↦ Field.cross (deriv (γ · t) s) (deriv (deriv (γ · t)) s) := by
        funext s
        simp [B,Prelim.curvatureBinormal,Prelim.binormal,
          hγ.unit_speed t ht s,Prelim.cross]
      rw [e]
      exact ((Field.cross.contDiff.comp (Field.smooth_deriv hh)).clm_apply
        (Field.smooth_deriv (Field.smooth_deriv hh))).differentiable (by simp)
    have hp : Periodic B L := by
      intro s
      rw [hB,hB]
      exact derivWithin_congr (fun τ hτ ↦ hγ.embedded.periodic τ hτ s) (hγ.embedded.periodic t ht s)
    have H := he.hasDerivWithinAt_normalConnection hγ.embedded.toTimeFirst hγ.length_pos hγ.time_pos t ht
    change HasDerivWithinAt q (-∫ s in (0:ℝ)..L, ⟪deriv B s,derivWithin (γ s) (Icc 0 T) t⟫_ℝ) (Icc 0 T) t at H
    have H₀ (s : ℝ) : HasDerivAt (fun x ↦ ⟪B x, B x⟫_ℝ / 2) ⟪deriv B s,B s⟫_ℝ s := by
      convert (((hB' s).hasDerivAt.inner ℝ (hB' s).hasDerivAt).div_const 2) using 1
      rw [real_inner_comm (B s)]
      ring
    have hc : Continuous (fun s ↦ ⟪deriv B s,B s⟫_ℝ) := by
      have hy := (timeSlice_derivative_smooth hγ.time_pos hγ.embedded.smooth
        hγ.embedded.periodic ht).smooth
      rw [show B = (fun s ↦ derivWithin (γ s) (Icc 0 T) t) from funext hB]
      exact (Field.smooth_deriv hy).continuous.inner hy.continuous
    have hz : (∫ s in (0:ℝ)..L, ⟪deriv B s,B s⟫_ℝ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ H₀ s) (hc.intervalIntegrable _ _),
        show B L = B 0 by simpa only [zero_add] using hp 0,sub_self]
    simp only [← hB,hz,neg_zero] at H
    exact H
  intro t ht
  have hq : q t = q 0 := by
    apply eq_of_derivWithin_eq
      (fun x hx ↦ (hder x hx).differentiableWithinAt) (differentiableOn_const (c := q 0)) ?_ rfl t ht
    intro x hx
    rw [(hder x (Ico_subset_Icc_self hx)).derivWithin (uniqueDiffOn_Icc hγ.time_pos x (Ico_subset_Icc_self hx)),
      derivWithin_fun_const]
  exact congrArg (L⁻¹ * ·) hq

/-- A periodic normal frame whose connection is constant along the curve and in time. -/
theorem adapted_frame {γ : ℝ → ℝ → ℝ³} (hγ : IsAdmissibleFlow L T γ) :
    ∃ e₁ e₂ 𝔞, IsOrientedNormalFrame L T γ e₁ e₂ ∧
      ∀ t ∈ Icc 0 T, ∀ s, frameConnection (e₁ · t) (e₂ · t) s = 𝔞 := by
  obtain ⟨u,v,he⟩ := hγ.embedded.toTimeFirst.exists_isNormalFrame hγ.length_pos hγ.time_pos
  let X (s t : ℝ) := deriv (γ · t) s
  let C (s t : ℝ) := frameConnection (u t) (v t) s
  have hX : ContDiffOn ℝ ∞ (uncurry X) (timeSlab T) := contDiffOn_deriv hγ.time_pos hγ.embedded.smooth
  have hu := contDiffOn_time_last he.contDiffOn_fst
  have hv := contDiffOn_time_last he.contDiffOn_snd
  have hc : ContDiffOn ℝ ∞ (uncurry C) (timeSlab T) := (contDiffOn_deriv hγ.time_pos hu).inner ℝ hv
  have hcp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (C · t) L := by
    intro s
    change ⟪deriv (u t) (s+L), v t (s+L)⟫_ℝ = _
    rw [show deriv (u t) (s+L) = deriv (u t) s from
      (deriv_comp_add_const (u t) L s).symm.trans (congrArg (fun f ↦ deriv f s) (funext (he.periodic_fst t ht))),
      he.periodic_snd t ht s]
    rfl
  let a (s t : ℝ) := meanPrimitive L (C · t) s
  have ha := smooth_meanPrimitive hγ.time_pos hc hcp
  let e (s t : ℝ) := Real.cos (a s t) • u t s - Real.sin (a s t) • v t s
  let n (s t : ℝ) := X s t ×ₑ e s t
  have hEs : ContDiffOn ℝ ∞ (uncurry e) (timeSlab T) := (ha.cos.smul hu).sub (ha.sin.smul hv)
  have hNs : ContDiffOn ℝ ∞ (uncurry n) (timeSlab T) :=
    (Field.cross.contDiff.comp_contDiffOn hX).clm_apply hEs
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : u t s ×ₑ v t s = X s t := by
    simpa [Prelim.cross,Prelim.unitTangent,hγ.unit_speed t ht s,X] using he.cross_eq t ht s
  have huX (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : ⟪X s t,u t s⟫_ℝ = 0 := by
    rw [← heq t ht s,real_inner_comm]
    exact inner_cross_left _ _
  have hxv (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : X s t ×ₑ u t s = v t s := by
    rw [← heq t ht s,show (u t s ×ₑ v t s) ×ₑ u t s = -(u t s ×ₑ (u t s ×ₑ v t s)) from Field.cross_flip _ _,
      cross_cross,he.inner_eq_zero t ht s,real_inner_self_eq_norm_sq,he.norm_fst t ht s]
    simp
  have hnPart (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun s ↦ normalPart (X s t) (u t s)) = u t := by
    funext s
    simp [normalPart,huX t ht s,he.norm_fst t ht s]
  have hpc (t : ℝ) (ht : t ∈ Icc 0 T) : projectedConnection (X · t) (u t) = (C · t) := by
    funext s
    have H := congrFun (hnPart t ht) s
    simp only [projectedConnection,hnPart t ht,H,hxv t ht,C,frameConnection]
  have he₁ (t : ℝ) (ht : t ∈ Icc 0 T) : (e · t) = periodicFrame₁ L (X · t) (u t) := by
    funext s
    have H := congrFun (hnPart t ht) s
    simp only [e,a,periodicFrame₁,hpc t ht,H,hxv t ht]
  have he₂ (t : ℝ) (ht : t ∈ Icc 0 T) : (n · t) = periodicFrame₂ L (X · t) (u t) := by
    funext s
    exact congrArg (fun x ↦ X s t ×ₑ x) (congrFun (he₁ t ht) s)
  have hsX (t : ℝ) (ht : t ∈ Icc 0 T) : IsSmoothPeriodic L (X · t) :=
    (show IsSmoothPeriodic L (γ · t) from ⟨contDiff_slice hγ.embedded.smooth ht,hγ.embedded.periodic t ht⟩).deriv
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) : IsSmoothPeriodic L (u t) :=
    ⟨contDiff_slice hu ht,he.periodic_fst t ht⟩
  have hspec (t : ℝ) (ht : t ∈ Icc 0 T) :=
    periodicFrame_spec hγ.length_pos (hsX t ht) (hr t ht) (hγ.unit_speed t ht)
      (fun s ↦ by rw [hxv t ht s]; exact norm_ne_zero_iff.mp (by rw [he.norm_snd t ht s]; exact one_ne_zero))
  refine ⟨e, n, circleMean L (C · 0), ⟨⟨hEs,hNs⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [he₁ t ht,he₂ t ht]
    exact ⟨(hspec t ht).1.periodic,(hspec t ht).2.1.periodic⟩
  · intro t ht s
    rw [orthonormal_iff_ite]
    intro i j
    have hh := orthonormal_iff_ite.mp ((hspec t ht).2.2.1 s)
    have hu' := congrFun (he₁ t ht) s
    have hv' := congrFun (he₂ t ht) s
    fin_cases i <;> fin_cases j <;> simp only [hu',hv'] <;>
      first | exact hh 1 1 | exact hh 1 2 | exact hh 2 1 | exact hh 2 2
  · intro t ht s
    rw [congrFun (he₁ t ht) s,congrFun (he₂ t ht) s,(hspec t ht).2.2.2.1 s,
      hγ.unit_speed t ht s,inv_one,one_smul]
  · intro t ht s
    have hh := (hspec t ht).2.2.2.2.1 s
    rw [← he₁ t ht,← he₂ t ht,hpc t ht] at hh
    exact hh.trans (background_connection_constant hγ he t ht)

end GPFilament.CurveExistence

end
