/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.ODE.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Smooth dependence of linear propagators on their coefficients -/

@[expose] public section

open Set Function Filter MeasureTheory

noncomputable section

namespace GPFilament.Prelim

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem continuous_extend {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, E)) :
    Continuous (IccExtend hab f) :=
  (continuous_IccExtend_iff (h := hab)).mpr f.continuous

private def intervalPrimitive [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t => ∫ τ in a..t, IccExtend hab f τ,
    ((intervalIntegral.differentiable_integral_of_continuous
      (a := a) (continuous_extend hab f)).continuous).comp continuous_subtypeVal⟩

private def intervalPrimitiveCLM [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) :
    C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := intervalPrimitive hab
      map_add' := by
        intro f g
        ext t
        change (∫ τ in a..t, IccExtend hab f τ + IccExtend hab g τ) =
          (∫ τ in a..t, IccExtend hab f τ) + ∫ τ in a..t, IccExtend hab g τ
        exact intervalIntegral.integral_add ((continuous_extend hab f).intervalIntegrable _ _)
          ((continuous_extend hab g).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        ext t
        exact intervalIntegral.integral_smul r (IccExtend hab f) }
    (b - a) (by
      intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).2
      intro t
      change ‖∫ τ in a..t, IccExtend hab f τ‖ ≤ _
      calc
        _ ≤ ‖f‖ * |(t : ℝ) - a| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro τ hτ
          rw [uIoc_of_le t.property.1] at hτ
          have hτ' : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.trans t.property.2⟩
          rw [IccExtend_of_mem _ _ hτ']
          exact f.norm_coe_le_norm _
        _ ≤ _ := by
          rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_comm (b - a)]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) (norm_nonneg _))

private abbrev Paths (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(Icc a b, E →L[ℝ] E)

-- Select the sup norm before asking for normed-space instances on endomorphisms.
local instance pathNormable {a b : ℝ} : IsNormableSpace ℝ C(Icc a b, E →L[ℝ] E) := by
  let : NormedAddCommGroup C(Icc a b, E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ C(Icc a b, E →L[ℝ] E) := inferInstance
  infer_instance

local instance pathOperatorNormed {a b : ℝ} :
    NormedAddCommGroup (C(Icc a b, E →L[ℝ] E) →L[ℝ] C(Icc a b, E →L[ℝ] E)) := by
  let : NormedAddCommGroup C(Icc a b, E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ C(Icc a b, E →L[ℝ] E) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

private def volterra [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) :
    Paths a b E →L[ℝ] Paths a b E →L[ℝ] Paths a b E :=
  ((ContinuousLinearMap.compL ℝ (Paths a b E) (Paths a b E) (Paths a b E))
    (intervalPrimitiveCLM hab)).comp (ContinuousLinearMap.mul ℝ (Paths a b E))

private def volterraComplement [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A : Paths a b E) : Paths a b E →L[ℝ] Paths a b E :=
  1 - volterra hab A

private theorem volterra_apply [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A f : C(Icc a b, E →L[ℝ] E)) (t : Icc a b) :
    volterra hab A f t = ∫ τ in a..t, IccExtend hab A τ * IccExtend hab f τ := rfl

private theorem integral_of_derivative [CompleteSpace E] {a b t : ℝ} {u f : ℝ → E}
    (ht : t ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (f x) (Icc a b) x) :
    (∫ x in a..t, f x) = u t - u a := by
  have hm : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
  · exact fun x hx => ((hu x (hm hx)).mono hm).continuousWithinAt
  · intro x hx
    exact (hu x (hm (Ioo_subset_Icc_self hx))).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Ioo_subset_Icc_self.trans hm))
  · exact (hf.mono hm).intervalIntegrable_of_Icc ht.1

private theorem integral_derivative [CompleteSpace E] {a x : ℝ} {f : ℝ → E}
    (hf : Continuous f) : HasDerivAt (fun t => ∫ τ in a..t, f τ) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem volterra_injective [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A : C(Icc a b, E →L[ℝ] E)) : Injective (volterraComplement hab A) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  let G (t : ℝ) := IccExtend hab A t * IccExtend hab f t
  have hG : Continuous G := (continuous_extend hab A).mul (continuous_extend hab f)
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      IccExtend hab f t = ∫ τ in a..t, G τ := by
    have hh := DFunLike.congr_fun hf ⟨t, ht⟩
    change f ⟨t, ht⟩ - volterra hab A f ⟨t, ht⟩ = 0 at hh
    rw [IccExtend_of_mem _ _ ht]
    exact (sub_eq_zero.mp hh).trans (volterra_apply hab A f ⟨t, ht⟩)
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (IccExtend hab f) (G t) (Icc a b) t :=
    (integral_derivative hG).hasDerivWithinAt.congr_of_mem he ht
  have ha : IccExtend hab f a = 0 := by simpa using he a ⟨le_rfl, hab⟩
  have hbound := norm_le_exp_integral_mul (u := IccExtend hab f) (g := 0)
    (continuous_extend hab A).norm.continuousOn continuousOn_const
    (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl) hderiv
    (by
      intro t _
      simpa only [G, Pi.zero_apply, add_zero] using
        norm_mul_le (IccExtend hab A t) (IccExtend hab f t))
  apply ContinuousMap.ext
  intro t
  have ht := hbound t t.property
  rw [ha] at ht
  simpa [IccExtend_of_mem _ _ t.property] using ht

private theorem affine_solution [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → E →L[ℝ] E} {g : ℝ → E} (hA : Continuous A) (hg : Continuous g) :
    ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧ v a = 0 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt v (A t (v t) + g t) (Icc a b) t := by
  let fst := ContinuousLinearMap.fst ℝ E ℝ
  let snd := ContinuousLinearMap.snd ℝ E ℝ
  let inl := ContinuousLinearMap.inl ℝ E ℝ
  let B (t : ℝ) : E × ℝ →L[ℝ] E × ℝ :=
    inl.comp ((A t).comp fst + snd.smulRight (g t))
  have hB : Continuous B := by
    have hg' : Continuous (fun t => snd.smulRight (g t)) :=
      ((StrongDual.smulRightL ℝ (E × ℝ) E) snd).continuous.comp hg
    exact ((hA.clm_comp_const fst).add hg').const_clm_comp inl
  obtain ⟨U, hU⟩ := exists_isPropagator hB.continuousOn
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  let z (x : ℝ) := U x a (0, 1)
  have hz : z a = (0, 1) := by
    dsimp [z]
    rw [hU.self a ha]
    rfl
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt z (B t (z t)) (Icc a b) t :=
    (hU.hasDerivWithinAt a ha t ht).clm_apply (hasDerivWithinAt_const t _ (0, 1)) |>.congr_deriv
      (by simp [z])
  have hsecond (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun x => (z x).2) 0 (Icc a b) t :=
    snd.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have hconst (t : ℝ) (ht : t ∈ Icc a b) : (z t).2 = 1 := by
    have hi := integral_of_derivative ht (continuousOn_const (c := (0 : ℝ))) hsecond
    have hh : (z t).2 - 1 = 0 := by simpa [hz] using hi.symm
    exact sub_eq_zero.mp hh
  have hfirst (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun x => (z x).1) (A t (z t).1 + g t) (Icc a b) t := by
    have hh := fst.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
    apply hh.congr_deriv
    change A t (z t).1 + (z t).2 • g t = _
    rw [hconst t ht, one_smul]
  exact ⟨fun x => (z x).1, fun t ht => (hfirst t ht).continuousWithinAt,
    congrArg Prod.fst hz, hfirst⟩

private theorem volterra_surjective [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A : Paths a b E) : Surjective (volterraComplement hab A) := by
  intro g
  let A₀ := IccExtend hab A
  let g₀ := IccExtend hab g
  let B (x : ℝ) := ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A₀ x)
  have hA₀ : Continuous A₀ := continuous_extend hab A
  have hg₀ : Continuous g₀ := continuous_extend hab g
  have hB : Continuous B := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous.comp hA₀
  obtain ⟨v, hvc, hva, hv⟩ := affine_solution hab hB (hA₀.mul hg₀)
  let f : Paths a b E := ⟨fun t => v t + g t, hvc.domRestrict.add g.continuous⟩
  refine ⟨f, ?_⟩
  apply ContinuousMap.ext
  intro t
  change f t - volterra hab A f t = g t
  have he (x : ℝ) (hx : x ∈ Icc a b) : v x + g₀ x = IccExtend hab f x := by
    dsimp only [g₀]
    rw [IccExtend_of_mem _ _ hx, IccExtend_of_mem _ _ hx]
    rfl
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt v (A₀ x * IccExtend hab f x) (Icc a b) x := by
    rw [← he x hx, mul_add]
    exact hv x hx
  have hi := integral_of_derivative t.property
    (hA₀.mul (continuous_extend hab f)).continuousOn hd
  change (∫ τ in a..t, IccExtend hab A τ * IccExtend hab f τ) = v t - v a at hi
  rw [hva, sub_zero] at hi
  rw [volterra_apply hab, hi]
  change v t + g t - v t = g t
  abel

private theorem volterra_isUnit [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A : Paths a b E) : IsUnit (volterraComplement hab A) :=
  by
    let : NormedAddCommGroup (Paths a b E) := inferInstance
    let : NormedSpace ℝ (Paths a b E) := inferInstance
    let : CompleteSpace (Paths a b E) := inferInstance
    exact (ContinuousLinearMap.isUnit_iff_bijective (f := volterraComplement hab A)).mpr
      ⟨volterra_injective hab A, volterra_surjective hab A⟩

private theorem propagator_integral_eq [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A : Paths a b E) {U : ℝ → ℝ → E →L[ℝ] E}
    (hU : IsPropagator (IccExtend hab A) a b U) (t : Icc a b) :
    U t a = 1 + ∫ τ in a..t, IccExtend hab A τ * U τ a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hc : ContinuousOn (fun x => U x a) (Icc a b) :=
    fun x hx => (hU.hasDerivWithinAt a ha x hx).continuousWithinAt
  have hi := integral_of_derivative t.property ((continuous_extend hab A).continuousOn.mul hc)
    (hU.hasDerivWithinAt a ha)
  change (∫ τ in a..t, IccExtend hab A τ * U τ a) = U t a - U a a at hi
  rw [hi, hU.self a ha]
  abel

/-- Evolution from the left endpoint depends smoothly on the coefficient in the sup norm. -/
theorem exists_contDiff_propagator [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) :
    ∃ Φ : C(Icc a b, E →L[ℝ] E) → C(Icc a b, E →L[ℝ] E), ContDiff ℝ ⊤ Φ ∧
      ∀ (A : C(Icc a b, E →L[ℝ] E)) U, IsPropagator (IccExtend hab A) a b U →
        ∀ t : Icc a b, Φ A t = U t a := by
  let Φ (A : Paths a b E) := Ring.inverse (volterraComplement hab A) (1 : Paths a b E)
  refine ⟨Φ, ?_, ?_⟩
  · let : NormedAddCommGroup (Paths a b E) := inferInstance
    let : NormedSpace ℝ (Paths a b E) := inferInstance
    let : CompleteSpace (Paths a b E) := inferInstance
    have hC : ContDiff ℝ ⊤ (volterraComplement (E := E) hab) :=
      (contDiff_const (c := (1 : Paths a b E →L[ℝ] Paths a b E))).sub
        (volterra (E := E) hab).contDiff
    have hI : ContDiff ℝ ⊤ (fun A : Paths a b E => Ring.inverse (volterraComplement hab A)) := by
      rw [contDiff_iff_contDiffAt]
      intro A
      obtain ⟨u, hu⟩ := volterra_isUnit hab A
      have hh := contDiffAt_ringInverse ℝ (n := (⊤ : WithTop ℕ∞)) u
      rw [hu] at hh
      exact hh.comp A hC.contDiffAt
    exact (ContinuousLinearMap.apply ℝ (Paths a b E) 1).contDiff.comp hI
  · intro A U hU t
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    let f : Paths a b E := ⟨fun x => U x a,
      (show ContinuousOn (fun x => U x a) (Icc a b) from
        fun x hx => (hU.hasDerivWithinAt a ha x hx).continuousWithinAt).domRestrict⟩
    have hf : volterraComplement hab A f = 1 := by
      apply ContinuousMap.ext
      intro x
      change f x - volterra hab A f x = 1
      rw [volterra_apply hab, sub_eq_iff_eq_add]
      change U x a = _
      rw [propagator_integral_eq hab A hU x]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      have hτ' : τ ∈ Icc a b := uIcc_subset_Icc ha x.property hτ
      change IccExtend hab A τ * U τ a = IccExtend hab A τ * IccExtend hab f τ
      rw [IccExtend_of_mem hab f hτ']
      rfl
    have he : Φ A = f := by
      change Ring.inverse (volterraComplement hab A) 1 = f
      rw [← hf]
      change (Ring.inverse (volterraComplement hab A) * volterraComplement hab A) f = f
      rw [Ring.inverse_mul_cancel _ (volterra_isUnit hab A)]
      rfl
    rw [he]
    rfl

/-- Evolution between fixed times is as smooth in the parameters as the coefficient. -/
theorem IsPropagator.contDiffOn_param [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {k : WithTop ℕ∞} {V : Set F} {A : F → C(Icc a b, E →L[ℝ] E)} (hA : ContDiffOn ℝ k A V)
    {U : F → ℝ → ℝ → E →L[ℝ] E}
    (hU : ∀ q ∈ V, IsPropagator (IccExtend hab (A q)) a b (U q)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ContDiffOn ℝ k (fun q => U q t s) V := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_contDiff_propagator (E := E) hab
  have hcomp : ContDiffOn ℝ k (Φ ∘ A) V := ((hΦ.of_le le_top).comp_contDiffOn hA)
  let v (x : Icc a b) (q : F) := Φ (A q) x
  have hv (x : Icc a b) : ContDiffOn ℝ k (v x) V := by
    let l : Paths a b E →L[ℝ] E →L[ℝ] E := ContinuousMap.evalCLM ℝ x
    change ContDiffOn ℝ k (l ∘ Φ ∘ A) V
    exact l.contDiff.comp_contDiffOn hcomp
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hunit (q : F) (hq : q ∈ V) :
      ∃ u : (E →L[ℝ] E)ˣ, (u : E →L[ℝ] E) = v ⟨s, hs⟩ q ∧
        (↑u⁻¹ : E →L[ℝ] E) = U q a s := by
    have hAc : ContinuousOn (IccExtend hab (A q)) (Icc a b) :=
      (continuous_extend hab (A q)).continuousOn
    let u : (E →L[ℝ] E)ˣ :=
      ⟨U q s a, U q a s, ((hU q hq).mul_eq hAc hs ha hs).trans ((hU q hq).self s hs),
        ((hU q hq).mul_eq hAc ha hs ha).trans ((hU q hq).self a ha)⟩
    exact ⟨u, (hΦeq (A q) (U q) (hU q hq) ⟨s, hs⟩).symm, rfl⟩
  have hinv : ContDiffOn ℝ k (fun q => Ring.inverse (v ⟨s, hs⟩ q)) V := by
    intro q hq
    obtain ⟨u, hu, _⟩ := hunit q hq
    exact (contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt_of_eq q
      (hv ⟨s, hs⟩ q hq) hu.symm
  refine ((hv ⟨t, ht⟩).mul hinv).congr ?_
  intro q hq
  obtain ⟨u, hu, hui⟩ := hunit q hq
  change U q t s = v ⟨t, ht⟩ q * Ring.inverse (v ⟨s, hs⟩ q)
  rw [← hu, Ring.inverse_unit, hui]
  change U q t s = Φ (A q) ⟨t, ht⟩ * U q a s
  rw [hΦeq (A q) (U q) (hU q hq) ⟨t, ht⟩]
  exact ((hU q hq).mul_eq (continuous_extend hab (A q)).continuousOn hs ha ht).symm

end GPFilament.Prelim
