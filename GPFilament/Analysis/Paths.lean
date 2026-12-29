/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Circle
public import GPFilament.NashMoser.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The space of smooth periodic paths

Auxiliary to node S3 of `BLUEPRINT.md`: smooth functions on `(ℝ / Lℤ) × [0, T]`, their mixed derivatives, the parabolic norms `pathNorm` and the
completeness of the space in its smooth grading.
-/

@[expose] public section

open Function Set Filter MeasureTheory
open scoped BigOperators ContDiff Interval Topology
noncomputable section

namespace GPFilament
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L T : ℝ}

/-- Smooth periodic paths on `[0,T]`, extended by zero as functions outside that interval. -/
def pathSpace (L T : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (ℝ → ℝ → E) where
  carrier := {f | ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T) ∧
    (∀ t, Periodic (f · t) L) ∧ ∀ t ∉ Icc 0 T, ∀ s, f s t = 0}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1,
    fun t s => by simp only [Pi.add_apply, hf.2.1 t s, hg.2.1 t s],
    fun t ht s => by simp only [Pi.add_apply, hf.2.2 t ht s, hg.2.2 t ht s, add_zero]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' a f hf := ⟨hf.1.const_smul a,
    fun t s => by simp only [Pi.smul_apply, hf.2.1 t s],
    fun t ht s => by simp only [Pi.smul_apply, hf.2.2 t ht s, smul_zero]⟩
namespace pathSpace

theorem smooth (f : pathSpace L T E) :
    ContDiffOn ℝ ∞ (uncurry (f : ℝ → ℝ → E)) (univ ×ˢ Icc 0 T) := f.property.1
theorem periodic (f : pathSpace L T E) (t : ℝ) : Periodic ((f : ℝ → ℝ → E) · t) L :=
  f.property.2.1 t
theorem zero_outside (f : pathSpace L T E) {t : ℝ} (ht : t ∉ Icc 0 T) (s : ℝ) :
    (f : ℝ → ℝ → E) s t = 0 := f.property.2.2 t ht s

theorem smooth_space (f : pathSpace L T E) (t : ℝ) : IsSmoothPeriodic L ((f : ℝ → ℝ → E) · t) := by
  refine ⟨?_, periodic f t⟩
  by_cases ht : t ∈ Icc 0 T
  · rw [← contDiffOn_univ]
    exact (smooth f).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ => ⟨mem_univ s, ht⟩)
  · rw [show ((f : ℝ → ℝ → E) · t) = fun _ => 0 from funext (zero_outside f ht)]
    exact contDiff_const
theorem smooth_time (f : pathSpace L T E) (s : ℝ) :
    ContDiffOn ℝ ∞ ((f : ℝ → ℝ → E) s) (Icc 0 T) := by
  exact (smooth f).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ s, ht⟩)
end pathSpace
private theorem uniqueDiffOn_slab (hT : 0 < T) : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc 0 T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
private theorem hasDerivAt_space (f : pathSpace L T E) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt ((f : ℝ → ℝ → E) · t)
      (fderivWithin ℝ (uncurry (f : ℝ → ℝ → E)) (univ ×ˢ Icc 0 T) (s, t) (1, 0)) s := by
  rw [← hasDerivWithinAt_univ]
  have hd := ((pathSpace.smooth f (s, t) ⟨mem_univ s, ht⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun x : ℝ => (x, t)) univ (univ ×ˢ Icc 0 T) :=
    fun x _ => ⟨mem_univ x, ht⟩
  exact hd.comp_hasDerivWithinAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).hasDerivWithinAt hm
private theorem hasDerivWithinAt_time (f : pathSpace L T E) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt ((f : ℝ → ℝ → E) s)
      (fderivWithin ℝ (uncurry (f : ℝ → ℝ → E)) (univ ×ˢ Icc 0 T) (s, t) (0, 1)) (Icc 0 T) t := by
  have hd := ((pathSpace.smooth f (s, t) ⟨mem_univ s, ht⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    (fun x hx => ⟨mem_univ s, hx⟩)
namespace pathSpace

/-- The spatial derivative of a smooth path. -/
def derivSpace (hT : 0 < T) (f : pathSpace L T E) : pathSpace L T E :=
  ⟨fun s t => deriv ((f : ℝ → ℝ → E) · t) s, by
    refine ⟨?_, fun t => (smooth_space f t).deriv.periodic, fun t ht s => ?_⟩
    · exact (((smooth f).fderivWithin (uniqueDiffOn_slab hT) (by simp)).clm_apply
        contDiffOn_const).congr (fun _ hp => (hasDerivAt_space f hp.2).deriv)
    · change deriv ((f : ℝ → ℝ → E) · t) s = 0
      rw [show ((f : ℝ → ℝ → E) · t) = fun _ => 0 from funext (zero_outside f ht)]
      simp⟩

/-- The time derivative of a smooth path, taken within the closed time interval. -/
def derivTime (hT : 0 < T) (f : pathSpace L T E) : pathSpace L T E :=
  ⟨fun s t => derivWithin ((f : ℝ → ℝ → E) s) (Icc 0 T) t, by
    refine ⟨?_, fun t s => ?_, fun t ht s => ?_⟩
    · exact (((smooth f).fderivWithin (uniqueDiffOn_slab hT) (by simp)).clm_apply
        contDiffOn_const).congr (fun _ hp =>
          (hasDerivWithinAt_time f hp.2).derivWithin (uniqueDiffOn_Icc hT _ hp.2))
    · change derivWithin ((f : ℝ → ℝ → E) (s + L)) (Icc 0 T) t =
        derivWithin ((f : ℝ → ℝ → E) s) (Icc 0 T) t
      rw [show (f : ℝ → ℝ → E) (s + L) = (f : ℝ → ℝ → E) s from
        funext fun τ => periodic f τ s]
    · exact derivWithin_zero_of_notMem_closure (by simpa using ht)⟩
@[simp] theorem derivSpace_apply (hT : 0 < T) (f : pathSpace L T E) (s t : ℝ) :
    (derivSpace hT f : ℝ → ℝ → E) s t = deriv ((f : ℝ → ℝ → E) · t) s := rfl
@[simp] theorem derivTime_apply (hT : 0 < T) (f : pathSpace L T E) (s t : ℝ) :
    (derivTime hT f : ℝ → ℝ → E) s t = derivWithin ((f : ℝ → ℝ → E) s) (Icc 0 T) t := rfl
end pathSpace

/-- The derivative `∂_t^j ∂_s^q f`, one-sided at the ends of `[0,T]`. -/
def mixedDeriv (T : ℝ) (j q : ℕ) (f : ℝ → ℝ → E) (s t : ℝ) : E :=
  iteratedDerivWithin j (fun t => iteratedDeriv q (f · t) s) (Icc 0 T) t

@[simp] theorem mixedDeriv_zero_zero (f : ℝ → ℝ → E) : mixedDeriv T 0 0 f = f := by
  funext s t
  simp [mixedDeriv]
private theorem iterate_derivSpace_apply (hT : 0 < T) (q : ℕ) (f : pathSpace L T E) (s t : ℝ) :
    ((pathSpace.derivSpace hT)^[q] f : ℝ → ℝ → E) s t = iteratedDeriv q ((f : ℝ → ℝ → E) · t) s := by
  induction q generalizing s with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply', pathSpace.derivSpace_apply, iteratedDeriv_succ, funext (fun x => ih x)]
private theorem iterate_derivTime_apply (hT : 0 < T) (j : ℕ) (f : pathSpace L T E) (s t : ℝ) :
    ((pathSpace.derivTime hT)^[j] f : ℝ → ℝ → E) s t = iteratedDerivWithin j ((f : ℝ → ℝ → E) s) (Icc 0 T) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', pathSpace.derivTime_apply, iteratedDerivWithin_succ,
      funext (fun x => ih x)]

theorem mixedDeriv_eq_iterate (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    mixedDeriv T j q (f : ℝ → ℝ → E) =
      ((pathSpace.derivTime hT)^[j] ((pathSpace.derivSpace hT)^[q] f) : ℝ → ℝ → E) := by
  funext s t
  rw [iterate_derivTime_apply, mixedDeriv, funext (fun x => iterate_derivSpace_apply hT q f s x)]

theorem mixedDeriv_path (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    mixedDeriv T j q (f : ℝ → ℝ → E) ∈ pathSpace L T E := by
  rw [mixedDeriv_eq_iterate hT]
  exact Subtype.property _
theorem mixedDeriv_smooth (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    ContDiffOn ℝ ∞ (uncurry (mixedDeriv T j q (f : ℝ → ℝ → E))) (univ ×ˢ Icc 0 T) :=
  (mixedDeriv_path hT j q f).1
theorem mixedDeriv_succ_time (j q : ℕ) (f : ℝ → ℝ → E) (s t : ℝ) :
    mixedDeriv T (j + 1) q f s t = derivWithin (mixedDeriv T j q f s) (Icc 0 T) t := by
  rw [mixedDeriv, iteratedDerivWithin_succ]; rfl

private theorem pathDeriv_commute (hT : 0 < T) :
    Function.Commute (pathSpace.derivTime (L := L) (E := E) hT) (pathSpace.derivSpace hT) := by
  intro f
  apply Subtype.ext
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · let U : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
    let F := uncurry (f : ℝ → ℝ → E)
    have hp : (s, t) ∈ U := ⟨mem_univ _, ht⟩
    have hu := uniqueDiffOn_slab hT
    have hF := pathSpace.smooth f
    have hs : (s, t) ∈ closure (interior U) := by
      simpa [U, interior_prod_eq, closure_prod_eq, closure_Ioo hT.ne] using hp
    have hsym := (hF _ hp).isSymmSndFDerivWithinAt (by simp) hu hs hp
    have he (d : ℝ × ℝ) : fderivWithin ℝ (fun x => fderivWithin ℝ F U x d) U (s, t) =
        (ContinuousLinearMap.apply ℝ E d).comp (fderivWithin ℝ (fderivWithin ℝ F U) U (s, t)) := by
      exact ((ContinuousLinearMap.apply ℝ E d).hasFDerivAt.comp_hasFDerivWithinAt _
        (((hF.fderivWithin (m := ∞) hu (by simp)) _ hp).differentiableWithinAt
          (by simp)).hasFDerivWithinAt).fderivWithin (hu _ hp)
    rw [pathSpace.derivTime_apply, pathSpace.derivSpace_apply,
      (hasDerivWithinAt_time (pathSpace.derivSpace hT f) ht).derivWithin (uniqueDiffOn_Icc hT _ ht),
      (hasDerivAt_space (pathSpace.derivTime hT f) ht).deriv]
    have eS : EqOn (uncurry (pathSpace.derivSpace hT f : ℝ → ℝ → E))
        (fun x => fderivWithin ℝ F U x (1, 0)) U := fun _ hx => (hasDerivAt_space f hx.2).deriv
    have eT : EqOn (uncurry (pathSpace.derivTime hT f : ℝ → ℝ → E))
        (fun x => fderivWithin ℝ F U x (0, 1)) U := fun _ hx =>
      (hasDerivWithinAt_time f hx.2).derivWithin (uniqueDiffOn_Icc hT _ hx.2)
    rw [fderivWithin_congr' eS hp, fderivWithin_congr' eT hp, he, he]
    exact hsym (0, 1) (1, 0)
  · rw [pathSpace.zero_outside _ ht, pathSpace.zero_outside _ ht]

theorem mixedDeriv_commute (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) (s t : ℝ) :
    mixedDeriv T j q (f : ℝ → ℝ → E) s t =
      iteratedDeriv q (fun x => iteratedDerivWithin j ((f : ℝ → ℝ → E) x) (Icc 0 T) t) s := by
  rw [mixedDeriv_eq_iterate hT, (pathDeriv_commute hT).iterate_iterate j q f,
    iterate_derivSpace_apply, funext (fun x => iterate_derivTime_apply hT j f x t)]

theorem mixedDeriv_succ_space (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) (s t : ℝ) :
    mixedDeriv T j (q + 1) (f : ℝ → ℝ → E) s t =
      deriv (mixedDeriv T j q (f : ℝ → ℝ → E) · t) s := by
  rw [mixedDeriv_commute hT, iteratedDeriv_succ,
    funext (fun x => (mixedDeriv_commute hT j q f x t).symm)]
theorem mixedDeriv_derivSpace (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    mixedDeriv T j q (pathSpace.derivSpace hT f : ℝ → ℝ → E) =
      mixedDeriv T j (q + 1) (f : ℝ → ℝ → E) := by
  rw [mixedDeriv_eq_iterate hT, mixedDeriv_eq_iterate hT, iterate_succ_apply]
theorem mixedDeriv_derivTime (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    mixedDeriv T j q (pathSpace.derivTime hT f : ℝ → ℝ → E) =
      mixedDeriv T (j + 1) q (f : ℝ → ℝ → E) := by
  rw [mixedDeriv_eq_iterate hT, mixedDeriv_eq_iterate hT,
    ((pathDeriv_commute hT).symm.iterate_left q) f, iterate_succ_apply]

theorem mixedDeriv_add (hT : 0 < T) (j q : ℕ) (f g : pathSpace L T E) :
    mixedDeriv T j q ((f + g : pathSpace L T E) : ℝ → ℝ → E) =
      mixedDeriv T j q (f : ℝ → ℝ → E) + mixedDeriv T j q (g : ℝ → ℝ → E) := by
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · let F := (pathSpace.derivSpace hT)^[q] f
    let G := (pathSpace.derivSpace hT)^[q] g
    have he : (pathSpace.derivSpace hT)^[q] (f + g) = F + G := by
      apply Subtype.ext
      funext x τ
      simpa only [F, G, Submodule.coe_add, Pi.add_apply, iterate_derivSpace_apply] using
        iteratedDeriv_fun_add (f := ((f : ℝ → ℝ → E) · τ)) (g := ((g : ℝ → ℝ → E) · τ))
          ((pathSpace.smooth_space f τ).smooth.contDiffAt.of_le (by simp))
          ((pathSpace.smooth_space g τ).smooth.contDiffAt.of_le (by simp)) (n := q) (x := x)
    simp only [mixedDeriv_eq_iterate hT, he, Pi.add_apply, iterate_derivTime_apply]
    exact iteratedDerivWithin_add ht (uniqueDiffOn_Icc hT)
      ((pathSpace.smooth_time F s t ht).of_le (by simp)) ((pathSpace.smooth_time G s t ht).of_le (by simp))
  · simp only [mixedDeriv_eq_iterate hT, Pi.add_apply, pathSpace.zero_outside _ ht, add_zero]

theorem mixedDeriv_smul (hT : 0 < T) (j q : ℕ) (a : ℝ) (f : pathSpace L T E) :
    mixedDeriv T j q ((a • f : pathSpace L T E) : ℝ → ℝ → E) = a • mixedDeriv T j q (f : ℝ → ℝ → E) := by
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · let F := (pathSpace.derivSpace hT)^[q] f
    have he : (pathSpace.derivSpace hT)^[q] (a • f) = a • F := by
      apply Subtype.ext
      funext x τ
      simpa only [F, Submodule.coe_smul, Pi.smul_apply, iterate_derivSpace_apply] using
        iteratedDeriv_fun_const_smul ((pathSpace.smooth_space f τ).smooth.contDiffAt.of_le
          (by simp)) (n := q) (x := x) a
    simp only [mixedDeriv_eq_iterate hT, he, Pi.smul_apply, iterate_derivTime_apply]
    exact iteratedDerivWithin_const_smul ht (uniqueDiffOn_Icc hT) a
      ((pathSpace.smooth_time F s t ht).of_le (by simp))
  · simp only [mixedDeriv_eq_iterate hT, Pi.smul_apply, pathSpace.zero_outside _ ht, smul_zero]

/-- The derivative indices of weighted order at most `m`. -/
def pathIndices (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter fun p => 2 * p.1 + p.2 ≤ m
@[simp] theorem mem_pathIndices {m : ℕ} {p : ℕ × ℕ} : p ∈ pathIndices m ↔ 2 * p.1 + p.2 ≤ m := by
  simp only [pathIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The norm `Σ_{2j+q ≤ m} sup_t ‖∂_t^j ∂_s^q f‖_{L²}`. -/
def pathNorm (L T : ℝ) (m : ℕ) (f : ℝ → ℝ → E) : ℝ :=
  ∑ p ∈ pathIndices m, ⨆ t : Icc 0 T, circleL2 L (mixedDeriv T p.1 p.2 f · t)

private theorem path_slice_bdd (hL : 0 < L) (f : pathSpace L T E) :
    BddAbove (range fun t : Icc 0 T => circleL2 L ((f : ℝ → ℝ → E) · t)) := by
  have hk : IsCompact (Icc 0 L ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn ((pathSpace.smooth f).continuousOn.mono
    (fun x hx => ⟨mem_univ _, hx.2⟩))
  exact ⟨max C 0 * √L, forall_mem_range.mpr fun t => circleL2_le_const hL.le
    (pathSpace.smooth_space f t).smooth.continuous (le_max_right _ _)
    (fun s hs => (hC (s, t) ⟨hs, t.property⟩).trans (le_max_left _ _))⟩
theorem path_mixed_bdd (hL : 0 < L) (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    BddAbove (range fun t : Icc 0 T => circleL2 L (mixedDeriv T j q (f : ℝ → ℝ → E) · t)) :=
  path_slice_bdd hL ⟨_, mixedDeriv_path hT j q f⟩
private theorem path_term_nonneg (hL : 0 < L) (hT : 0 < T) (j q : ℕ) (f : pathSpace L T E) :
    0 ≤ ⨆ t : Icc 0 T, circleL2 L (mixedDeriv T j q (f : ℝ → ℝ → E) · t) :=
  (circleL2_nonneg _ _).trans (le_ciSup (path_mixed_bdd hL hT j q f) ⟨0, le_rfl, hT.le⟩)

theorem iSup_circleL2_mixedDeriv_le_pathNorm (hL : 0 < L) (hT : 0 < T) {m j q : ℕ}
    (hm : 2 * j + q ≤ m) (f : pathSpace L T E) :
    (⨆ t : Icc 0 T, circleL2 L (mixedDeriv T j q (f : ℝ → ℝ → E) · t)) ≤ pathNorm L T m (f : ℝ → ℝ → E) :=
  Finset.single_le_sum (fun p _ => path_term_nonneg hL hT p.1 p.2 f) ((mem_pathIndices (p := (j, q))).mpr hm)

theorem circleL2_mixedDeriv_le_pathNorm (hL : 0 < L) (hT : 0 < T) {m j q : ℕ}
    (hm : 2 * j + q ≤ m) (f : pathSpace L T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleL2 L (mixedDeriv T j q (f : ℝ → ℝ → E) · t) ≤ pathNorm L T m (f : ℝ → ℝ → E) :=
  (le_ciSup (path_mixed_bdd hL hT j q f) ⟨t, ht⟩).trans (iSup_circleL2_mixedDeriv_le_pathNorm hL hT hm f)

theorem pathNorm_le_of_mixed_bound (hT : 0 < T) {m : ℕ} {B : ℝ} (f : ℝ → ℝ → E)
    (hB : ∀ j q, 2 * j + q ≤ m → ∀ t ∈ Icc 0 T, circleL2 L (mixedDeriv T j q f · t) ≤ B) :
    pathNorm L T m f ≤ (pathIndices m).card * B := by
  let : Nonempty (Icc 0 T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  calc
    _ ≤ ∑ _p ∈ pathIndices m, B := Finset.sum_le_sum (fun p hp =>
      ciSup_le fun (t : Icc 0 T) => hB p.1 p.2 (mem_pathIndices.mp hp) t t.property)
    _ = _ := by simp

/-- `pathNorm` as a seminorm on the space of paths. -/
def pathSeminorm (hL : 0 < L) (hT : 0 < T) (m : ℕ) : Seminorm ℝ (pathSpace L T E) := by
  letI : Nonempty (Icc 0 T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  refine Seminorm.of (fun f => pathNorm L T m (f : ℝ → ℝ → E)) (fun f g => ?_) (fun a f => ?_)
  · simp only [pathNorm, ← Finset.sum_add_distrib, mixedDeriv_add hT, Pi.add_apply]
    refine Finset.sum_le_sum fun p _ => ciSup_le fun t => ?_
    have hf := pathSpace.smooth_space (⟨_, mixedDeriv_path hT p.1 p.2 f⟩ : pathSpace L T E) t
    have hg := pathSpace.smooth_space (⟨_, mixedDeriv_path hT p.1 p.2 g⟩ : pathSpace L T E) t
    exact (circleL2_add_le hL.le hf.smooth.continuous hg.smooth.continuous).trans
      (add_le_add (le_ciSup (path_mixed_bdd hL hT p.1 p.2 f) t)
        (le_ciSup (path_mixed_bdd hL hT p.1 p.2 g) t))
  · simp only [pathNorm, Finset.mul_sum, mixedDeriv_smul hT]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
    congr 1
    funext t
    exact circleL2_const_smul a _
theorem pathSeminorm_apply (hL : 0 < L) (hT : 0 < T) (m : ℕ) (f : pathSpace L T E) :
    pathSeminorm hL hT m f = pathNorm L T m (f : ℝ → ℝ → E) := rfl

theorem isGraded_path (hL : 0 < L) (hT : 0 < T) :
    NashMoser.IsGraded fun m => pathSeminorm (E := E) hL hT m := by
  constructor
  · intro a b hab f
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_pathIndices.mpr ((mem_pathIndices.mp hp).trans hab))
      (fun p _ _ => path_term_nonneg hL hT p.1 p.2 f)
  · intro f hz
    apply Subtype.ext
    funext s t
    by_cases ht : t ∈ Icc 0 T
    · have h := circleL2_mixedDeriv_le_pathNorm hL hT (j := 0) (q := 0) (m := 0) le_rfl f ht
      rw [mixedDeriv_zero_zero, ← pathSeminorm_apply hL hT, hz] at h
      have he := (circleNorm_eq_zero_iff hL (pathSpace.smooth_space f t) 0).mp (by
        rw [circleNorm_eq hL.le, zero_add, Finset.sum_range_one, iteratedDeriv_zero,
          Real.sqrt_sq (circleL2_nonneg _ _)]
        exact le_antisymm h (circleL2_nonneg _ _))
      exact congrFun he s
    · exact pathSpace.zero_outside f ht s

theorem norm_mixedDeriv_le_pathNorm [CompleteSpace E] (hL : 0 < L) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ j q (f : pathSpace L T E) s t,
      ‖mixedDeriv T j q (f : ℝ → ℝ → E) s t‖ ≤ C * pathNorm L T (2 * j + q + 1) (f : ℝ → ℝ → E) := by
  obtain ⟨C, hC⟩ := norm_le_circleNorm hL
  have hCpos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * max 1 C, by positivity, fun j q f s t => ?_⟩
  let u : pathSpace L T E := ⟨_, mixedDeriv_path hT j q f⟩
  by_cases ht : t ∈ Icc 0 T
  · have hs := hC (pathSpace.smooth_space u t) s
    have h₀ := circleL2_mixedDeriv_le_pathNorm hL hT (show 2 * j + q ≤ 2 * j + q + 1 by omega) f ht
    have h₁ := circleL2_mixedDeriv_le_pathNorm hL hT (show 2 * j + (q + 1) ≤ 2 * j + q + 1 by omega) f ht
    have hd : deriv ((u : ℝ → ℝ → E) · t) = (mixedDeriv T j (q + 1) (f : ℝ → ℝ → E) · t) :=
      funext fun x => (mixedDeriv_succ_space hT j q f x t).symm
    calc
      _ ≤ C * circleNorm L 1 ((u : ℝ → ℝ → E) · t) := hs
      _ ≤ max 1 C * (2 * pathNorm L T (2 * j + q + 1) (f : ℝ → ℝ → E)) :=
        mul_le_mul (le_max_right _ _) ?_ (circleNorm_nonneg _ _ _) hCpos.le
      _ = _ := by ring
    rw [circleNorm_eq hL.le, Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_zero,
      iteratedDeriv_one, hd]
    let A := pathNorm L T (2 * j + q + 1) (f : ℝ → ℝ → E)
    have hA : 0 ≤ A := (circleL2_nonneg _ _).trans h₀
    apply (Real.sqrt_le_iff).mpr
    have h₀sq := pow_le_pow_left₀ (circleL2_nonneg _ _) h₀ 2
    have h₁sq := pow_le_pow_left₀ (circleL2_nonneg _ _) h₁ 2
    exact ⟨by positivity, by change _ ≤ (2 * A) ^ 2; nlinarith [sq_nonneg A]⟩
  · change ‖(u : ℝ → ℝ → E) s t‖ ≤ _
    rw [pathSpace.zero_outside u ht, norm_zero, ← pathSeminorm_apply hL hT]
    positivity
theorem mixedDeriv_sub (hT : 0 < T) (j q : ℕ) (f g : pathSpace L T E) :
    mixedDeriv T j q ((f - g : pathSpace L T E) : ℝ → ℝ → E) =
      mixedDeriv T j q (f : ℝ → ℝ → E) - mixedDeriv T j q (g : ℝ → ℝ → E) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, mixedDeriv_add hT, mixedDeriv_smul hT, neg_one_smul, ← sub_eq_add_neg]

private theorem hasFDerivWithinAt_uniform {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} (hD : Convex ℝ D) {u : ℕ → X → E} {u' : ℕ → X → X →L[ℝ] E}
    {f : X → E} {f' : X → X →L[ℝ] E} (hu : TendstoUniformlyOn u f atTop D)
    (hu' : TendstoUniformlyOn u' f' atTop D) (hc : ContinuousOn f' D)
    (hd : ∀ n x, x ∈ D → HasFDerivWithinAt (u n) (u' n x) D x) {x : X} (hx : x ∈ D) :
    HasFDerivWithinAt f (f' x) D x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hc x hx).eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  refine Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr))
    self_mem_nhdsWithin) fun y hy => ?_
  apply le_of_tendsto (( (hu.tendsto_at hy.2).sub (hu.tendsto_at hx)).sub tendsto_const_nhds).norm
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu' (ε / 2) (half_pos hε)] with n hn
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := Metric.ball x r ∩ D) (C := ε)
    (f := fun z => u n z - f' x z) (f' := fun z => u' n z - f' x)
    (fun z hz => ((hd n z hz.2).sub (f' x).hasFDerivWithinAt).mono inter_subset_right)
    (fun z hz => by
      rw [← dist_eq_norm]
      have h₁ := hn z hz.2
      have h₂ : dist (f' z) (f' x) < ε / 2 := hball hz
      exact (dist_triangle _ (f' z) _).trans (by rw [dist_comm (u' n z)]; linarith))
    ((convex_ball x r).inter hD) ⟨Metric.mem_ball_self hr, hx⟩ hy
  convert h using 2
  rw [map_sub]
  abel
def pathDifferential : (E × E) →L[ℝ] ((ℝ × ℝ) →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) E (ContinuousLinearMap.fst ℝ ℝ ℝ)).coprod
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) E (ContinuousLinearMap.snd ℝ ℝ ℝ))
theorem path_hasFDeriv (hT : 0 < T) (f : pathSpace L T E) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivWithinAt (uncurry (f : ℝ → ℝ → E))
      (pathDifferential ((pathSpace.derivSpace hT f : ℝ → ℝ → E) s t,
        (pathSpace.derivTime hT f : ℝ → ℝ → E) s t)) (univ ×ˢ Icc 0 T) (s, t) := by
  have hd := ((pathSpace.smooth f (s, t) ⟨mem_univ _, ht⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [pathDifferential, (hasDerivAt_space f (s := s) ht).deriv,
    (hasDerivWithinAt_time f (s := s) ht).derivWithin (uniqueDiffOn_Icc hT _ ht)]
  rw [← map_smul, ← map_smul, ← map_add, show z.1 • ((1, 0) : ℝ × ℝ) + z.2 • (0, 1) = z by ext <;> simp]

/-- The space of periodic paths is complete in its smooth grading. -/
theorem isGradedComplete_path [CompleteSpace E] (hL : 0 < L) (hT : 0 < T) :
    NashMoser.IsGradedComplete fun m => pathSeminorm (E := E) hL hT m := by
  intro u hu
  let F j q k := uncurry (mixedDeriv T j q (u k : ℝ → ℝ → E))
  obtain ⟨C, hC, hsup⟩ := norm_mixedDeriv_le_pathNorm (E := E) hL hT
  have hc j q : UniformCauchySeqOn (F j q) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (2 * j + q + 1) (ε / C) (div_pos hε hC)
    refine ⟨N, fun k hk l hl x _ => ?_⟩
    calc
      dist (F j q k x) (F j q l x) = ‖mixedDeriv T j q ((u k - u l : pathSpace L T E) : ℝ → ℝ → E) x.1 x.2‖ := by
        rw [mixedDeriv_sub hT, dist_eq_norm]; rfl
      _ ≤ C * pathSeminorm hL hT (2 * j + q + 1) (u k - u l) := hsup j q _ x.1 x.2
      _ < ε := (mul_lt_mul_of_pos_left (hN k hk l hl) hC).trans_eq (mul_div_cancel₀ _ hC.ne')
  have he j q (x : ℝ × ℝ) : ∃ a : E, Tendsto (fun k => F j q k x) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete ((hc j q).cauchySeq (mem_univ x))
  choose d hd using he
  have hU j q := (hc j q).tendstoUniformlyOn_of_tendsto fun x _ => hd j q x
  let D : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  have hcont j q : ContinuousOn (d j q) D := ((hU j q).mono (subset_univ _)).continuousOn
    (Frequently.of_forall fun k => (mixedDeriv_smooth hT j q (u k)).continuousOn)
  have hD j q x (hx : x ∈ D) : HasFDerivWithinAt (d j q)
      (pathDifferential (d j (q + 1) x, d (j + 1) q x)) D x := by
    have hp : TendstoUniformlyOn (fun k y => (F j (q + 1) k y, F (j + 1) q k y))
        (fun y => (d j (q + 1) y, d (j + 1) q y)) atTop D := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU j (q + 1)) ε hε,
        Metric.tendstoUniformlyOn_iff.mp (hU (j + 1) q) ε hε] with k hk hl y _
      exact max_lt (hk y (mem_univ _)) (hl y (mem_univ _))
    apply hasFDerivWithinAt_uniform (convex_univ.prod (convex_Icc _ _)) ((hU j q).mono (subset_univ _))
      (pathDifferential.uniformContinuous.comp_tendstoUniformlyOn hp)
      (pathDifferential.continuous.comp_continuousOn ((hcont j (q + 1)).prodMk (hcont (j + 1) q))) _ hx
    rintro k ⟨s, t⟩ hy
    have h := path_hasFDeriv hT (s := s) (⟨_, mixedDeriv_path hT j q (u k)⟩ : pathSpace L T E) hy.2
    simpa only [F, D, uncurry, Function.comp_apply, pathSpace.derivSpace_apply, pathSpace.derivTime_apply,
      ← mixedDeriv_succ_space hT, ← mixedDeriv_succ_time] using h
  have hs (n : ℕ) : ∀ j q, ContDiffOn ℝ n (d j q) D := by
    induction n with
    | zero => intro j q; simpa using hcont j q
    | succ n ih =>
      intro j q
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)]
      exact ⟨fun x hx => (hD j q x hx).differentiableWithinAt, by simp,
        (pathDifferential.contDiff.comp_contDiffOn ((ih j (q + 1)).prodMk (ih (j + 1) q))).congr
          (fun x hx => (hD j q x hx).fderivWithin (uniqueDiffOn_slab hT x hx))⟩
  let P (j q : ℕ) : pathSpace L T E := ⟨curry (d j q), contDiffOn_infty.mpr (fun n => hs n j q),
    fun t s => tendsto_nhds_unique (hd j q (s + L, t)) ((hd j q (s, t)).congr (fun k => by
      exact ((mixedDeriv_path hT j q (u k)).2.1 t s).symm)),
    fun t ht s => tendsto_nhds_unique (hd j q (s, t)) (tendsto_const_nhds.congr (fun k =>
      ((mixedDeriv_path hT j q (u k)).2.2 t ht s).symm))⟩
  have hP (j q : ℕ) : pathSpace.derivSpace hT (P j q) = P j (q + 1) ∧
      pathSpace.derivTime hT (P j q) = P (j + 1) q := by
    constructor <;> apply Subtype.ext <;> funext s t <;> by_cases ht : t ∈ Icc 0 T
    · rw [pathSpace.derivSpace_apply, (hasDerivAt_space (P j q) ht).deriv]
      change fderivWithin ℝ (d j q) D (s, t) (1, 0) = d j (q + 1) (s, t)
      rw [(hD j q (s, t) ⟨mem_univ _, ht⟩).fderivWithin (uniqueDiffOn_slab hT _ ⟨mem_univ _, ht⟩)]
      simp [pathDifferential]
    · rw [pathSpace.zero_outside _ ht, pathSpace.zero_outside _ ht]
    · rw [pathSpace.derivTime_apply, (hasDerivWithinAt_time (P j q) ht).derivWithin (uniqueDiffOn_Icc hT _ ht)]
      change fderivWithin ℝ (d j q) D (s, t) (0, 1) = d (j + 1) q (s, t)
      rw [(hD j q (s, t) ⟨mem_univ _, ht⟩).fderivWithin (uniqueDiffOn_slab hT _ ⟨mem_univ _, ht⟩)]
      simp [pathDifferential]
    · rw [pathSpace.zero_outside _ ht, pathSpace.zero_outside _ ht]
  have hS q : (pathSpace.derivSpace hT)^[q] (P 0 0) = P 0 q := by
    induction q with
    | zero => rfl
    | succ q ih => rw [iterate_succ_apply', ih, (hP 0 q).1]
  have hM j q : (pathSpace.derivTime hT)^[j] ((pathSpace.derivSpace hT)^[q] (P 0 0)) = P j q := by
    rw [hS]
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih, (hP j q).2]
  refine ⟨P 0 0, fun m => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let B := ((pathIndices m).card + 1 : ℝ) * (√L + 1)
  have hB : 0 < B := by positivity
  have hε' := div_pos hε hB
  have hv : ∀ᶠ k in atTop, ∀ p ∈ pathIndices m, ∀ x : ℝ × ℝ, ‖F p.1 p.2 k x - d p.1 p.2 x‖ < ε / B := by
    rw [Finset.eventually_all]
    intro p _
    exact (Metric.tendstoUniformlyOn_iff.mp (hU p.1 p.2) _ hε').mono fun k hk x => by
      simpa only [dist_eq_norm, norm_sub_rev] using hk x (mem_univ x)
  filter_upwards [hv] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _), pathSeminorm_apply]
  refine (pathNorm_le_of_mixed_bound hT _ (B := ε / B * √L) (fun j q hjq t _ => ?_)).trans_lt ?_
  · apply circleL2_le_const hL.le (pathSpace.smooth_space (⟨_, mixedDeriv_path hT j q (u k - P 0 0)⟩ :
      pathSpace L T E) t).smooth.continuous hε'.le
    intro s _
    change ‖mixedDeriv T j q ((u k - P 0 0 : pathSpace L T E) : ℝ → ℝ → E) s t‖ ≤ _
    rw [mixedDeriv_sub hT, mixedDeriv_eq_iterate hT j q (P 0 0), hM]
    exact (hk (j, q) (mem_pathIndices.mpr hjq) (s, t)).le
  · rw [show (pathIndices m).card * (ε / B * √L) = ((pathIndices m).card * √L * ε) / B by ring,
      div_lt_iff₀ hB, mul_comm ε]
    exact mul_lt_mul_of_pos_right (by dsimp [B]; nlinarith [Real.sqrt_nonneg L]) hε
end GPFilament
