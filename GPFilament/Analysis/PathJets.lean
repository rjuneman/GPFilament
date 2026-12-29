/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Paths
public import GPFilament.Analysis.Averages
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Averages of smooth paths

Auxiliary to node S3 of `BLUEPRINT.md`: jets of paths on open strips, their one-sided averages in time and averages in space, and the bounds of
these averages in `L²` of the circle. The file is used only by `GPFilament/Analysis/Smoothing.lean`.
-/

@[expose] public section

open Function Set Filter MeasureTheory
open scoped ContDiff Interval Topology

noncomputable section

namespace GPFilament

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L T : ℝ}

section Construction

variable [CompleteSpace E]

private abbrev Plane := ℝ × ℝ
private def strip (I : Set ℝ) : Set Plane := univ ×ˢ I

private structure PathJet (U : Set Plane) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  value : ℕ → ℕ → Plane → E
  smooth : ∀ j q, ContDiffOn ℝ ∞ (value j q) U
  deriv : ∀ j q x, x ∈ U → HasFDerivAt (value j q)
    (pathDifferential (value j (q + 1) x, value (j + 1) q x)) x

omit [CompleteSpace E] in
private theorem pathDifferential_eq {A : Plane →L[ℝ] E} {u v : E}
    (hs : A (1, 0) = u) (ht : A (0, 1) = v) : A = pathDifferential (u, v) := by
  apply ContinuousLinearMap.ext
  intro x
  have he : x.1 • ((1, 0) : Plane) + x.2 • (0, 1) = x := by ext <;> simp
  rw [← he, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hs, ht]
  simp [pathDifferential]

private def PathJet.add {U : Set Plane} (A B : PathJet U E) : PathJet U E where
  value j q := A.value j q + B.value j q
  smooth j q := (A.smooth j q).add (B.smooth j q)
  deriv j q x hx := by
    simpa only [Pi.add_apply, ← Prod.mk_add_mk, map_add] using (A.deriv j q x hx).add (B.deriv j q x hx)

private def PathJet.average {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V) (J : PathJet V E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (d : Plane)
    (hUV : ∀ x ∈ U, ∀ z ∈ tsupport w, x + z • d ∈ V) : PathJet U E where
  value j q := shiftAverage w d (J.value j q)
  smooth j q := contDiffOn_shiftAverage hU hV (J.smooth j q) hw d hUV
  deriv j q x hx := by
    have hd := hasFDerivAt_shiftAverage hU hV (J.smooth j q) hw d hUV hx
    have he (v : Plane) : shiftAverage w d (fderiv ℝ (J.value j q)) x v =
        shiftAverage w d (fun y => fderiv ℝ (J.value j q) y v) x := by
      exact ((ContinuousLinearMap.apply ℝ E v).intervalIntegral_comp_comm
        (intervalIntegrable_shiftAverage hV ((J.smooth j q).fderiv_of_isOpen hV (by simp)) hw d hUV hx)).symm
    apply hd.congr_fderiv (pathDifferential_eq ?_ ?_)
    · rw [he]
      apply intervalIntegral.integral_congr
      intro z _
      by_cases hz : z ∈ tsupport w
      · simp only []
        rw [(J.deriv j q _ (hUV x hx z hz)).fderiv]
        simp [pathDifferential]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · rw [he]
      apply intervalIntegral.integral_congr
      intro z _
      by_cases hz : z ∈ tsupport w
      · simp only []
        rw [(J.deriv j q _ (hUV x hx z hz)).fderiv]
        simp [pathDifferential]
      · simp [image_eq_zero_of_notMem_tsupport hz]

private def weightPath {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : pathSpace L T E →ₗ[ℝ] pathSpace L T E where
  toFun f := ⟨fun s t => w t • (f : ℝ → ℝ → E) s t,
    (hw.comp contDiff_snd).contDiffOn.smul (pathSpace.smooth f),
    fun t s => congrArg (w t • ·) (pathSpace.periodic f t s),
    fun t ht s => by simp [pathSpace.zero_outside f ht s]⟩
  map_add' f g := by apply Subtype.ext; funext s t; exact smul_add _ _ _
  map_smul' c f := by apply Subtype.ext; funext s t; exact smul_comm _ _ _

omit [CompleteSpace E] in
private theorem weightedJet (hT : 0 < T) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (j q : ℕ) (f : pathSpace L T E) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    mixedDeriv T j q (weightPath hw f : ℝ → ℝ → E) s t = ∑ i ∈ Finset.range (j + 1),
      (j.choose i • iteratedDeriv i w t) • mixedDeriv T (j - i) q (f : ℝ → ℝ → E) s t := by
  have he τ : iteratedDeriv q ((weightPath hw f : ℝ → ℝ → E) · τ) s =
      w τ • iteratedDeriv q ((f : ℝ → ℝ → E) · τ) s :=
    iteratedDeriv_const_smul ((pathSpace.smooth_space f τ).smooth.contDiffAt.of_le (by simp)) _
  unfold mixedDeriv
  rw [funext he]
  have hs := pathSpace.smooth_time ((pathSpace.derivSpace hT)^[q] f) s
  have he' : (fun τ => iteratedDeriv q ((f : ℝ → ℝ → E) · τ) s) =
      (((pathSpace.derivSpace hT)^[q] f : pathSpace L T E) : ℝ → ℝ → E) s := by
    funext τ
    simpa [mixedDeriv] using congrFun (congrFun (mixedDeriv_eq_iterate hT 0 q f) s) τ
  change iteratedDerivWithin j (w • (fun τ => iteratedDeriv q ((f : ℝ → ℝ → E) · τ) s))
    (Icc 0 T) t = _
  rw [iteratedDerivWithin_smul ht (uniqueDiffOn_Icc hT)
    (hw.contDiffWithinAt.of_le (by simp)) (he'.symm ▸ (hs t ht).of_le (by simp))]
  simp only [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) (hw.contDiffAt.of_le (by simp)) ht, smul_assoc]

omit [CompleteSpace E] in
private theorem mixedDeriv_zero_on_open {I : Set ℝ} (hI : IsOpen I)
    (f : pathSpace L T E) (hz : ∀ t ∈ I, ∀ s, (f : ℝ → ℝ → E) s t = 0)
    (j q : ℕ) {s t : ℝ} (ht : t ∈ I) : mixedDeriv T j q (f : ℝ → ℝ → E) s t = 0 := by
  have he : (fun τ => iteratedDeriv q ((f : ℝ → ℝ → E) · τ) s) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [hI.mem_nhds ht] with τ hτ
    rw [show ((f : ℝ → ℝ → E) · τ) = fun _ => 0 from funext (hz τ hτ)]
    simp
  rw [mixedDeriv, (he.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq he.self_of_nhds]
  simp

private def pathJetOf (hT : 0 < T) (f : pathSpace L T E) {I Z : Set ℝ} (hZ : IsOpen Z)
    (hI : I ⊆ Ioo 0 T ∪ Z) (hz : ∀ t ∈ Z, ∀ s, (f : ℝ → ℝ → E) s t = 0) : PathJet (strip I) E where
  value j q := uncurry (mixedDeriv T j q (f : ℝ → ℝ → E))
  smooth j q x hx := by
    rcases hI hx.2 with hi | hzero
    · have hmem : (univ ×ˢ Icc 0 T) ∈ 𝓝 x := mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show x ∈ univ ×ˢ Ioo 0 T from ⟨mem_univ _, hi⟩)) (prod_mono_right Ioo_subset_Icc_self)
      exact ((mixedDeriv_smooth hT j q f) x ⟨mem_univ _, Ioo_subset_Icc_self hi⟩).contDiffAt hmem |>.contDiffWithinAt
    · have he : uncurry (mixedDeriv T j q (f : ℝ → ℝ → E)) =ᶠ[𝓝 x] fun _ => 0 :=
        ((continuous_snd.continuousAt.tendsto.eventually (hZ.mem_nhds hzero))).mono
          (fun y hy => mixedDeriv_zero_on_open hZ f hz j q hy)
      exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq he |>.contDiffWithinAt
  deriv j q x hx := by
    rcases hI hx.2 with hi | hzero
    · have hmem : (univ ×ˢ Icc 0 T) ∈ 𝓝 x := mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show x ∈ univ ×ˢ Ioo 0 T from ⟨mem_univ _, hi⟩)) (prod_mono_right Ioo_subset_Icc_self)
      have hd := path_hasFDeriv hT (s := x.1) (⟨_, mixedDeriv_path hT j q f⟩ : pathSpace L T E)
        (Ioo_subset_Icc_self hi)
      simp only [pathSpace.derivSpace_apply, pathSpace.derivTime_apply,
        ← mixedDeriv_succ_space hT, ← mixedDeriv_succ_time] at hd
      exact hd.hasFDerivAt hmem
    · have he : uncurry (mixedDeriv T j q (f : ℝ → ℝ → E)) =ᶠ[𝓝 x] fun _ => 0 :=
        (continuous_snd.continuousAt.tendsto.eventually (hZ.mem_nhds hzero)).mono
          (fun y hy => mixedDeriv_zero_on_open hZ f hz j q hy)
      simpa only [uncurry, mixedDeriv_zero_on_open hZ f hz _ _ hzero, ← Prod.zero_eq_mk, map_zero] using
        (hasFDerivAt_const (c := (0 : E)) x).congr_of_eventuallyEq he

private def timeCut (T t : ℝ) : ℝ := Real.smoothTransition (2 - 3 * t / T)

private theorem smooth_timeCut (T : ℝ) : ContDiff ℝ ∞ (timeCut T) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem timeCut_zero (hT : 0 < T) {t : ℝ} (ht : 2 * T / 3 < t) : timeCut T t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hT]; linarith)

private theorem timeCut_one (hT : 0 < T) {t : ℝ} (ht : t < T / 3) : timeCut T t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have he : t * 3 / T < 1 := (div_lt_one hT).mpr (by linarith)
    linarith [show 3 * t / T = t * 3 / T by ring])

private def timeWeight (T : ℝ) (forward : Bool) : ℝ → ℝ :=
  if forward then timeCut T else fun t => 1 - timeCut T t

private theorem smooth_timeWeight (T : ℝ) (forward : Bool) : ContDiff ℝ ∞ (timeWeight T forward) := by
  cases forward
  · exact contDiff_const.sub (smooth_timeCut T)
  · exact smooth_timeCut T

private def halfTime (T : ℝ) (forward : Bool) : Set ℝ := if forward then Ioi 0 else Iio T
private def outerTime (T : ℝ) (forward : Bool) : Set ℝ := if forward then Ioi (2 * T / 3) else Iio (T / 3)

private theorem isOpen_halfTime (T : ℝ) (forward : Bool) : IsOpen (halfTime T forward) := by
  cases forward <;> first | exact isOpen_Ioi | exact isOpen_Iio

private theorem isOpen_outerTime (T : ℝ) (forward : Bool) : IsOpen (outerTime T forward) := by
  cases forward <;> first | exact isOpen_Ioi | exact isOpen_Iio

private def signedTime (h : ℝ) (forward : Bool) : ℝ := if forward then h else -h
private def timeStrip (T h : ℝ) : Set Plane := strip (Ioo (-h / 4) (T + h / 4))

private theorem timeStrip_mem (h : ℝ) (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (s, t) ∈ timeStrip T h := ⟨mem_univ _, by constructor <;> linarith [ht.1, ht.2]⟩

private theorem timeShift_mem {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (forward : Bool) (x : Plane) (hx : x ∈ timeStrip T h) (z : ℝ) (hz : z ∈ tsupport K.toFun) :
    x + z • (0, signedTime h forward) ∈ strip (halfTime T forward) := by
  have hz' := K.support_sub_closed hz
  have hx' : -h / 4 < x.2 ∧ x.2 < T + h / 4 := hx.2
  refine ⟨mem_univ _, ?_⟩
  cases forward
  · change x.2 + z * -h < T
    nlinarith [mul_le_mul_of_nonneg_right hz'.1 hh.le, hx'.2]
  · change 0 < x.2 + z * h
    nlinarith [mul_le_mul_of_nonneg_right hz'.1 hh.le, hx'.1]

omit [CompleteSpace E] in
private theorem weighted_zero (hT : 0 < T) (forward : Bool) (f : pathSpace L T E)
    (t : ℝ) (ht : t ∈ outerTime T forward) (s : ℝ) :
    (weightPath (smooth_timeWeight T forward) f : ℝ → ℝ → E) s t = 0 := by
  change timeWeight T forward t • (f : ℝ → ℝ → E) s t = _
  cases forward
  · change (1 - timeCut T t) • (f : ℝ → ℝ → E) s t = 0
    rw [timeCut_one hT ht, sub_self, zero_smul]
  · change timeCut T t • (f : ℝ → ℝ → E) s t = 0
    rw [timeCut_zero hT ht, zero_smul]

private def weightedPathJet (hT : 0 < T) (forward : Bool) (f : pathSpace L T E) :
    PathJet (strip (halfTime T forward)) E :=
  pathJetOf hT (weightPath (smooth_timeWeight T forward) f) (isOpen_outerTime T forward)
    (fun t ht => by cases forward <;> change _ at ht ⊢ <;>
      simp only [halfTime, outerTime, Bool.false_eq_true, ↓reduceIte, mem_union, mem_Ioo, mem_Iio, mem_Ioi] at * <;>
      rcases lt_or_ge t T with ht' | ht' <;> by_cases ht0 : 0 < t <;> first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr (by linarith))
    (weighted_zero hT forward f)

private def smoothedTimeJet (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (forward : Bool) (f : pathSpace L T E) : PathJet (timeStrip T h) E :=
  PathJet.average (isOpen_univ.prod isOpen_Ioo) (isOpen_univ.prod (isOpen_halfTime T forward))
    (weightedPathJet hT forward f) K.smooth (0, signedTime h forward) (timeShift_mem K hh forward)

private def smoothedJet (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (f : pathSpace L T E) : PathJet (timeStrip T h) E :=
  PathJet.average (isOpen_univ.prod isOpen_Ioo) (isOpen_univ.prod isOpen_Ioo)
    ((smoothedTimeJet hT K hh true f).add (smoothedTimeJet hT K hh false f)) K.smooth (δ, 0)
    (fun x hx z _ => ⟨mem_univ _, by simpa [timeStrip, strip] using hx.2⟩)

private def evaluatePath (x : Plane) : pathSpace L T E →ₗ[ℝ] E where
  toFun f := (f : ℝ → ℝ → E) x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def timeAverageLinear (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (forward : Bool) (x : Plane) (hx : x ∈ timeStrip T h) : pathSpace L T E →ₗ[ℝ] E :=
  averageLinear (fun z => K.toFun z • (evaluatePath (x + z • (0, signedTime h forward))).comp
    (weightPath (smooth_timeWeight T forward))) fun f => by
    simpa only [weightedPathJet, pathJetOf, mixedDeriv_zero_zero, LinearMap.smul_apply,
      LinearMap.comp_apply, evaluatePath, LinearMap.coe_mk, AddHom.coe_mk, uncurry] using
      intervalIntegrable_shiftAverage (isOpen_univ.prod (isOpen_halfTime T forward))
        ((weightedPathJet hT forward f).smooth 0 0) K.smooth (0, signedTime h forward) (timeShift_mem K hh forward) hx

private theorem timeAverageLinear_apply (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (forward : Bool) (x : Plane) (hx : x ∈ timeStrip T h) (f : pathSpace L T E) :
    timeAverageLinear hT K hh forward x hx f = (smoothedTimeJet hT K hh forward f).value 0 0 x := by
  simp [timeAverageLinear, smoothedTimeJet, PathJet.average, shiftAverage, intervalAverage,
    weightedPathJet, pathJetOf, evaluatePath, uncurry, Prod.smul_mk]

private def smoothAtPoint (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (x : Plane) (hx : x ∈ timeStrip T h) : pathSpace L T E →ₗ[ℝ] E :=
  averageLinear (fun z => K.toFun z • (timeAverageLinear hT K hh true (x + z • (δ, 0))
    ⟨mem_univ _, by simpa [timeStrip, strip] using hx.2⟩ + timeAverageLinear hT K hh false (x + z • (δ, 0))
    ⟨mem_univ _, by simpa [timeStrip, strip] using hx.2⟩)) fun f => by
      simp only [LinearMap.smul_apply, LinearMap.add_apply]
      exact intervalIntegrable_shiftAverage (isOpen_univ.prod isOpen_Ioo)
        (((smoothedTimeJet hT K hh true f).add (smoothedTimeJet hT K hh false f)).smooth 0 0)
        K.smooth (δ, 0) (fun y hy z _ => ⟨mem_univ _, by simpa [timeStrip, strip] using hy.2⟩) hx

private theorem smoothAtPoint_apply (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (x : Plane) (hx : x ∈ timeStrip T h) (f : pathSpace L T E) :
    smoothAtPoint hT K hh δ x hx f = (smoothedJet hT K hh δ f).value 0 0 x := by
  simp [smoothAtPoint, timeAverageLinear_apply, smoothedJet, PathJet.average, PathJet.add, shiftAverage, intervalAverage]

private theorem smoothAtPoint_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (δ shift : ℝ) (f : pathSpace L T E) (ℓ : E →L[ℝ] F) {s t : ℝ}
    (hx : (s, t) ∈ timeStrip T h)
    (he : ∀ x τ, ℓ ((f : ℝ → ℝ → E) (x + shift) τ) = ℓ ((f : ℝ → ℝ → E) x τ)) :
    ℓ (smoothAtPoint hT K hh δ (s + shift, t) ⟨mem_univ _, hx.2⟩ f) =
      ℓ (smoothAtPoint hT K hh δ (s, t) hx f) := by
  have htEq (side : Bool) (y τ : ℝ) (hy : (y, τ) ∈ timeStrip T h) :
      ℓ (timeAverageLinear hT K hh side (y + shift, τ) ⟨mem_univ _, hy.2⟩ f) =
        ℓ (timeAverageLinear hT K hh side (y, τ) hy f) := by
    unfold timeAverageLinear
    simp only [averageLinear_apply]
    rw [← ℓ.intervalIntegral_comp_comm, ← ℓ.intervalIntegral_comp_comm]
    · exact intervalIntegral.integral_congr fun z _ => by
        simp [evaluatePath, weightPath, he, Prod.smul_mk, Prod.mk_add_mk]
    all_goals
      apply intervalIntegrable_shiftAverage (X := Plane) (V := strip (halfTime T side))
        (U := timeStrip T h) (isOpen_univ.prod (isOpen_halfTime T side))
        (f := uncurry (weightPath (smooth_timeWeight T side) f : ℝ → ℝ → E))
        (by simpa only [weightedPathJet, pathJetOf, mixedDeriv_zero_zero] using (weightedPathJet hT side f).smooth 0 0)
        K.smooth (0, signedTime h side) (timeShift_mem K hh side)
      exact hy
  have htJet (side : Bool) (y : ℝ) :
      ℓ ((smoothedTimeJet hT K hh side f).value 0 0 (y + shift, t)) =
        ℓ ((smoothedTimeJet hT K hh side f).value 0 0 (y, t)) := by
    have h₁ := timeAverageLinear_apply hT K hh side (y + shift, t) ⟨mem_univ _, hx.2⟩ f
    have h₂ := timeAverageLinear_apply hT K hh side (y, t) ⟨mem_univ _, hx.2⟩ f
    exact (congrArg ℓ h₁.symm).trans ((htEq side y t ⟨mem_univ _, hx.2⟩).trans (congrArg ℓ h₂))
  have hxs : (s + shift, t) ∈ timeStrip T h := ⟨mem_univ _, hx.2⟩
  rw [smoothAtPoint_apply hT K hh δ (s + shift, t) hxs f, smoothAtPoint_apply hT K hh δ (s, t) hx f]
  let J := (smoothedTimeJet hT K hh true f).add (smoothedTimeJet hT K hh false f)
  have hi (y : ℝ) := intervalIntegrable_shiftAverage (U := timeStrip T h)
    (isOpen_univ.prod isOpen_Ioo) (J.smooth 0 0) K.smooth (δ, 0)
    (fun p hp z _ => ⟨mem_univ _, by simpa [timeStrip, strip] using hp.2⟩)
    (x := (y, t)) (show (y, t) ∈ timeStrip T h from ⟨mem_univ _, hx.2⟩)
  change ℓ (∫ z in (0 : ℝ)..1, K.toFun z • J.value 0 0 ((s + shift, t) + z • (δ, 0))) =
    ℓ (∫ z in (0 : ℝ)..1, K.toFun z • J.value 0 0 ((s, t) + z • (δ, 0)))
  rw [← ℓ.intervalIntegral_comp_comm (hi (s + shift)), ← ℓ.intervalIntegral_comp_comm (hi s)]
  exact intervalIntegral.integral_congr fun z _ => by
    simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, map_smul, Pi.add_apply,
      map_add, add_right_comm s shift, J, PathJet.add, Pi.add_apply, htJet]

private def smoothPath (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) : pathSpace L T E →ₗ[ℝ] pathSpace L T E where
  toFun f := ⟨fun s t => if ht : t ∈ Icc 0 T then smoothAtPoint hT K hh δ (s, t)
      (timeStrip_mem h hh ht s) f else 0, by
    refine ⟨?_, fun t s => ?_, fun t ht s => ?_⟩
    · have hm : strip (Icc 0 T) ⊆ timeStrip T h := fun x hx => timeStrip_mem h hh hx.2 x.1
      refine (((smoothedJet hT K hh δ f).smooth 0 0).mono hm).congr fun x hx => ?_
      simp only [uncurry, dite_eq_left hx.2, smoothAtPoint_apply]
    · by_cases ht : t ∈ Icc 0 T
      · simpa only [dite_eq_left ht, ContinuousLinearMap.id_apply] using smoothAtPoint_shift hT K hh
          δ L f (ContinuousLinearMap.id ℝ E) (timeStrip_mem h hh ht s) (fun x τ => pathSpace.periodic f τ x)
      · simp [ht]
    · simp [ht]⟩
  map_add' f g := by
    apply Subtype.ext; funext s t
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs with ht
    · exact map_add _ _ _
    · exact (add_zero 0).symm
  map_smul' c f := by
    apply Subtype.ext; funext s t
    simp only [Submodule.coe_smul, Pi.smul_apply]
    split_ifs with ht
    · exact map_smul _ _ _
    · exact (smul_zero c).symm

private theorem mixedDeriv_smoothPath (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (f : pathSpace L T E) (j q : ℕ) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    mixedDeriv T j q (smoothPath hT K hh δ f : ℝ → ℝ → E) s t = (smoothedJet hT K hh δ f).value j q (s, t) := by
  let J := smoothedJet hT K hh δ f
  have hx x τ (hτ : τ ∈ Icc 0 T) : (x, τ) ∈ timeStrip T h := timeStrip_mem _ hh hτ x
  have hs (q : ℕ) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
      iteratedDeriv q ((smoothPath hT K hh δ f : ℝ → ℝ → E) · τ) x = J.value 0 q (x, τ) := by
    induction q generalizing x with
    | zero => simp only [iteratedDeriv_zero, smoothPath, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hτ, smoothAtPoint_apply, J]
    | succ q ih =>
      rw [iteratedDeriv_succ, funext ih]
      simpa [pathDifferential, Function.comp_def, J] using ((J.deriv 0 q (x, τ) (hx x τ hτ)).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x τ))).deriv
  induction j generalizing t with
  | zero => rw [mixedDeriv, iteratedDerivWithin_zero]; exact hs q t ht s
  | succ j ih =>
    rw [mixedDeriv_succ_time, derivWithin_congr (fun τ hτ => ih hτ) (ih ht)]
    have he : HasDerivWithinAt (fun τ => (s, τ)) (0, 1) (Icc 0 T) t :=
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    simpa [pathDifferential, Function.comp_def, J] using ((J.deriv j q (s, t) (hx s t ht)).comp_hasDerivWithinAt t he).derivWithin
      (uniqueDiffOn_Icc hT _ ht)

private def closedHalfTime (T : ℝ) (forward : Bool) : Set ℝ := if forward then Ici 0 else Iic T

omit [CompleteSpace E] in
private theorem weightedJet_closed_deriv (hT : 0 < T) (side : Bool) (f : pathSpace L T E)
    (j q : ℕ) {x : Plane} (hx : x ∈ strip (closedHalfTime T side)) :
    HasFDerivWithinAt ((weightedPathJet hT side f).value j q)
      (pathDifferential ((weightedPathJet hT side f).value j (q + 1) x,
        (weightedPathJet hT side f).value (j + 1) q x)) (strip (closedHalfTime T side)) x := by
  by_cases hz : x.2 ∈ outerTime T side
  · have hm : x ∈ strip (halfTime T side) := ⟨mem_univ _, by
      cases side <;> change _ at hz ⊢ <;>
        simp only [outerTime, halfTime, Bool.false_eq_true, ↓reduceIte, mem_Ioi, mem_Iio] at * <;> linarith⟩
    exact ((weightedPathJet hT side f).deriv j q x hm).hasFDerivWithinAt
  · have hs : (strip (Icc 0 T)) ∈ 𝓝[strip (closedHalfTime T side)] x := by
      cases side
      · have hy : 0 < x.2 := by change ¬x.2 < T / 3 at hz; linarith
        exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds (show x ∈ strip (Ioi 0) from ⟨mem_univ _, hy⟩)))
          self_mem_nhdsWithin) fun y hy => ⟨mem_univ _, hy.1.2.le, hy.2.2⟩
      · have hy : x.2 < T := by change ¬2 * T / 3 < x.2 at hz; linarith
        exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
          ((isOpen_univ.prod isOpen_Iio).mem_nhds (show x ∈ strip (Iio T) from ⟨mem_univ _, hy⟩)))
          self_mem_nhdsWithin) fun y hy => ⟨mem_univ _, hy.2.2, hy.1.2.le⟩
    have ht : x.2 ∈ Icc 0 T := (mem_of_mem_nhdsWithin hx hs).2
    let v := weightPath (smooth_timeWeight T side) f
    have hd := path_hasFDeriv hT (s := x.1) (⟨_, mixedDeriv_path hT j q v⟩ : pathSpace L T E) ht
    apply HasFDerivWithinAt.mono_of_mem_nhdsWithin _ hs
    simpa only [weightedPathJet, pathJetOf, uncurry, pathSpace.derivSpace_apply,
      pathSpace.derivTime_apply, ← mixedDeriv_succ_space hT, ← mixedDeriv_succ_time, v, strip, Prod.mk.eta] using hd

private theorem shiftedTimeMaps {h : ℝ} (hh : 0 ≤ h) (side : Bool) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MapsTo (fun (x : Plane) => (x.1, t + x.2 * signedTime h side)) (univ ×ˢ Icc 0 1)
      (strip (closedHalfTime T side)) := by
  intro x hx
  refine ⟨mem_univ _, ?_⟩
  cases side
  · change t + x.2 * -h ≤ T
    nlinarith [mul_nonneg hx.2.1 hh, ht.2]
  · change 0 ≤ t + x.2 * h
    exact add_nonneg ht.1 (mul_nonneg hx.2.1 hh)

omit [CompleteSpace E] in
private theorem weightedJet_circleL2_bound (hL : 0 < L) (hT : 0 < T) (side : Bool) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ ∀ m j q, 2 * j + q ≤ m → ∀ (f : pathSpace L T E) t,
      circleL2 L (fun s => (weightedPathJet hT side f).value j q (s, t)) ≤ B m * pathSeminorm hL hT m f := by
  obtain ⟨B, hB, hBbound⟩ := exists_uniformOn_derivative_bound (a := 0) (b := T)
    (fun n => iteratedDeriv n (timeWeight T side)) (fun n => (smooth_iteratedDeriv (smooth_timeWeight T side) n).continuous)
  refine ⟨fun m => (m + 1 : ℝ) * (2 : ℝ) ^ m * B m, fun m => mul_nonneg (by positivity) (hB m), fun m j q hjq f t => ?_⟩
  let W := weightPath (smooth_timeWeight T side) f
  by_cases ht : t ∈ Icc 0 T
  · have he : (fun s => (weightedPathJet hT side f).value j q (s, t)) =
        ∑ i ∈ Finset.range (j + 1), (j.choose i • iteratedDeriv i (timeWeight T side) t) •
          (mixedDeriv T (j - i) q (f : ℝ → ℝ → E) · t) := by
      funext s
      simpa only [Finset.sum_apply, Pi.smul_apply, weightedPathJet, pathJetOf, uncurry] using weightedJet hT (smooth_timeWeight T side) j q f ht
    rw [he]
    refine (circleL2_finsetSum_le hL.le _ _ (fun i _ => ?_)).trans ?_
    · exact (pathSpace.smooth_space (⟨_, mixedDeriv_path hT (j - i) q f⟩ : pathSpace L T E) t).smooth.continuous.const_smul _
    · calc
        _ ≤ ∑ _i ∈ Finset.range (j + 1), (2 : ℝ)^m * B m * pathSeminorm hL hT m f := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [circleL2_const_smul, nsmul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hji : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hchoose : (j.choose i : ℝ) ≤ (2 : ℝ)^m :=
            (by exact_mod_cast Nat.choose_le_two_pow j i : (j.choose i : ℝ) ≤ (2 : ℝ)^j).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          exact mul_le_mul (mul_le_mul hchoose (hBbound m i (by omega) t ht) (abs_nonneg _) (by positivity))
            (circleL2_mixedDeriv_le_pathNorm hL hT (by omega) f ht) (circleL2_nonneg _ _)
            (mul_nonneg (by positivity) (hB m))
        _ = (j + 1 : ℝ) * ((2 : ℝ)^m * B m * pathSeminorm hL hT m f) := by simp
        _ ≤ _ := by
          rw [show (m + 1 : ℝ) * (2 : ℝ)^m * B m * pathSeminorm hL hT m f =
            (m + 1 : ℝ) * ((2 : ℝ)^m * B m * pathSeminorm hL hT m f) by ring]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ m + 1 by omega))
            (mul_nonneg (mul_nonneg (by positivity) (hB m)) (apply_nonneg _ _))
  · have hz : (fun s => (weightedPathJet hT side f).value j q (s, t)) = fun _ => 0 :=
      funext (pathSpace.zero_outside (⟨_, mixedDeriv_path hT j q W⟩ : pathSpace L T E) ht)
    rw [hz]
    simpa only [circleL2, norm_zero, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero,
      Real.sqrt_zero] using mul_nonneg (mul_nonneg (by positivity : 0 ≤ (m + 1 : ℝ) * (2 : ℝ)^m) (hB m))
        (apply_nonneg (pathSeminorm (E := E) hL hT m) f)

omit [CompleteSpace E] in
private theorem timeTrajectory (hT : 0 < T) {h : ℝ} (hh : 0 < h) (side : Bool)
    (f : pathSpace L T E) {t : ℝ} (ht : t ∈ Icc 0 T) (j q : ℕ) :
    let J := weightedPathJet hT side f
    let g i (s z : ℝ) := J.value (j + i) q (s, t + z * signedTime h side)
    (∀ i, ContinuousOn (uncurry (g i)) (univ ×ˢ Icc 0 1)) ∧ ∀ i s z, z ∈ Icc 0 1 →
      HasDerivWithinAt (g i s) (signedTime h side • g (i + 1) s z) (Icc 0 1) z := by
  dsimp only
  have hm := shiftedTimeMaps hh.le side ht
  refine ⟨fun i x hx => ?_, fun i s z hz => ?_⟩
  · have hc : Continuous (fun x : Plane => (x.1, t + x.2 * signedTime h side)) := by fun_prop
    exact ContinuousWithinAt.comp (f := fun x : Plane => (x.1, t + x.2 * signedTime h side))
      (weightedJet_closed_deriv hT side f (j + i) q (hm hx)).continuousWithinAt hc.continuousWithinAt hm
  · have hd : HasDerivWithinAt (fun z : ℝ => (s, t + z * signedTime h side))
        (0, signedTime h side) (Icc 0 1) z :=
      by simpa only [id_eq, one_mul] using
        ((hasDerivAt_const z s).prodMk ((hasDerivAt_id z).mul_const (signedTime h side) |>.const_add t)).hasDerivWithinAt
    have hc := (weightedJet_closed_deriv hT side f (j + i) q (hm (x := (s, z)) ⟨mem_univ _, hz⟩)).comp_hasDerivWithinAt z hd
      (fun y hy => hm (x := (s, y)) ⟨mem_univ _, hy⟩)
    simpa [pathDifferential, Function.comp_def, Nat.add_assoc] using hc

omit [CompleteSpace E] in
private theorem timeKernel_bound (hL : 0 < L) (hT : 0 < T) {h : ℝ} (hh : 0 < h) (side : Bool)
    (f : pathSpace L T E) {t : ℝ} (ht : t ∈ Icc 0 T) (j q : ℕ) {w : ℝ → ℝ} (hw : Continuous w)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : ∀ z ∈ Icc 0 1, |w z| ≤ A)
    (hF : ∀ τ, circleL2 L (fun s => (weightedPathJet hT side f).value j q (s, τ)) ≤ B) :
    circleL2 L (fun s => intervalAverage 0 1 w
      (fun z => (weightedPathJet hT side f).value j q (s, t + z * signedTime h side))) ≤ A * B :=
  circleL2_intervalAverage_le hL.le hA hB hw.continuousOn
    (((timeTrajectory hT hh side f ht j q).1 0).mono (prod_mono_left (subset_univ _)))
    (fun z hz => ⟨hW z hz, hF _⟩)

private theorem timeGain_bound (hL : 0 < L) (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (side : Bool) (f : pathSpace L T E) {t : ℝ} (ht : t ∈ Icc 0 T) (j q r : ℕ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : ∀ z ∈ Icc 0 1, |iteratedDeriv r K.toFun z| ≤ A)
    (hF : ∀ τ, circleL2 L (fun s => (weightedPathJet hT side f).value j q (s, τ)) ≤ B) :
    circleL2 L (fun s => (smoothedTimeJet hT K hh side f).value (j + r) q (s, t)) ≤ h⁻¹ ^ r * (A * B) := by
  have he (s : ℝ) := K.average_gain_eq (i := 0) r
    (h := signedTime h side) (by cases side <;> simp [signedTime, hh.ne'])
    (fun n z => (weightedPathJet hT side f).value (j + n) q (s, t + z * signedTime h side))
    (fun i => ((timeTrajectory hT hh side f ht j q).1 i).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨mem_univ s, hz⟩))
    (fun i => (timeTrajectory hT hh side f ht j q).2 i s)
  have he' : (fun s => (smoothedTimeJet hT K hh side f).value (j + r) q (s, t)) =
      (- (signedTime h side)⁻¹) ^ r • fun s => intervalAverage 0 1 (iteratedDeriv r K.toFun)
        (fun z => (weightedPathJet hT side f).value j q (s, t + z * signedTime h side)) := by
    funext s
    simpa [smoothedTimeJet, PathJet.average, shiftAverage, Prod.mk_add_mk, Prod.smul_mk] using he s
  rw [he', circleL2_const_smul, norm_pow]
  have hn : ‖-(signedTime h side)⁻¹‖ = h⁻¹ := by cases side <;> simp [signedTime, abs_of_pos hh]
  rw [hn]
  exact mul_le_mul_of_nonneg_left (timeKernel_bound hL hT hh side f ht j q
    (smooth_iteratedDeriv K.smooth r).continuous hA hB hW hF) (by positivity)

end Construction

end GPFilament
