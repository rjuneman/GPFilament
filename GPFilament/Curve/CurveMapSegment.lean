/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapInput
public import GPFilament.Phase.ParametricIntegral
import all GPFilament.Analysis.Equivariant

/-! # Tame bounds for polarized integrals of the reduced field along segments -/

@[expose] public noncomputable section

open Set Filter Function BigOperators MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix Interval NNReal

namespace GPFilament.CurveMap

variable {L T : ℝ} [Fact (0 < L)]

section Pack

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A tuple of values with its finite-dimensional Hilbert norm. -/
abbrev Pack (k : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin k ↦ E)

def packSlot {k : ℕ} (i : Fin k) : E →L[ℝ] Pack k E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ E)).symm.toContinuousLinearMap.comp
    (LinearMap.single ℝ (fun _ : Fin k ↦ E) i).toContinuousLinearMap

def packCoord {k : ℕ} (i : Fin k) : Pack k E →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ E)).toContinuousLinearMap

@[simp]
theorem packCoord_slot {k : ℕ} (i j : Fin k) (v : E) :
    packCoord i (packSlot j v) = if i = j then v else 0 := by
  by_cases h : i = j
  · subst j
    simp [packCoord,packSlot]
  · simp [packCoord,packSlot,h]

def packPath {k : ℕ} (f : Fin k → pathSpace L T E) : pathSpace L T (Pack k E) :=
  ∑ i, mapPath (packSlot i) (f i)

omit [Fact (0 < L)] in
theorem packPath_apply {k : ℕ} (f : Fin k → pathSpace L T E) (i : Fin k) (s t : ℝ) :
    packCoord i ((packPath f : ℝ → ℝ → Pack k E) s t) = (f i : ℝ → ℝ → E) s t := by
  simp [packPath,pathSum_apply,map_sum]

theorem packPath_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (f : Fin k → pathSpace L T E) (hT : 0 < T),
      pathSeminorm (E := Pack k E) (Fact.out : 0 < L) hT m (packPath f) ≤
        B * ∑ i, pathSeminorm (E := E) (Fact.out : 0 < L) hT m (f i) := by
  let c (i : Fin k) : ℝ := ‖packSlot (E := E) i‖
  let B : ℝ := ∑ i, c i
  have hc (i : Fin k) : 0 ≤ c i := norm_nonneg (packSlot (E := E) i)
  have hB (i : Fin k) : c i ≤ B :=
    Finset.single_le_sum (f := c) (fun j _ ↦ hc j) (Finset.mem_univ i)
  refine ⟨B,Finset.sum_nonneg (fun i _ ↦ hc i),fun m f hT ↦ ?_⟩
  let P : Seminorm ℝ (pathSpace L T (Pack k E)) := pathSeminorm Fact.out hT m
  let Q : Seminorm ℝ (pathSpace L T E) := pathSeminorm Fact.out hT m
  let a (i : Fin k) : pathSpace L T (Pack k E) := mapPath (packSlot i) (f i)
  have h₁ : P (∑ i, a i) ≤ ∑ i, P (a i) :=
    seminorm_sum_bound (X := pathSpace L T (Pack k E)) P Finset.univ a
  have h₂ (i : Fin k) : P (a i) ≤ B * Q (f i) :=
    (show P (a i) ≤ c i * Q (f i) from
      mapPath_bound (E := E) (F := Pack k E) Fact.out hT (packSlot i) m (f i)).trans
      (mul_le_mul_of_nonneg_right (hB i) (apply_nonneg Q (f i)))
  have h₃ : (∑ i, P (a i)) ≤ ∑ i, B * Q (f i) :=
    Finset.sum_le_sum fun i _ ↦ h₂ i
  change P (∑ i, a i) ≤ B * ∑ i, Q (f i)
  rw [Finset.mul_sum]
  exact h₁.trans h₃

/-- The spatial circle function defined by a time slice. -/
def circleAt (z : pathSpace L T E) (t : ℝ) : C(AddCircle L,E) :=
  toCircle L ((z : ℝ → ℝ → E) · t)

omit [Fact (0 < L)] [FiniteDimensional ℝ E] in
theorem circleAt_apply (z : pathSpace L T E) (s t : ℝ) :
    circleAt z t (s : AddCircle L) = (z : ℝ → ℝ → E) s t :=
  toCircle_apply (pathSpace.smooth_space z t).smooth.continuous (pathSpace.periodic z t) s

omit [Fact (0 < L)] [FiniteDimensional ℝ E] in
theorem circleAt_add (z v : pathSpace L T E) (t : ℝ) :
    circleAt (z+v) t = circleAt z t + circleAt v t := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H s => simp only [add_apply,circleAt_apply]; rfl

omit [Fact (0 < L)] [FiniteDimensional ℝ E] in
theorem circleAt_smul (a : ℝ) (z : pathSpace L T E) (t : ℝ) :
    circleAt (a • z) t = a • circleAt z t := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H s => simp only [smul_apply,circleAt_apply]; rfl

def circlePackCoord {k : ℕ} (i : Fin k) : C(AddCircle L,Pack k E) →L[ℝ] C(AddCircle L,E) :=
  (packCoord i).compLeftContinuous ℝ _

omit [Fact (0 < L)] in
theorem circlePackCoord_pack {k : ℕ} (f : Fin k → pathSpace L T E) (i : Fin k) (t : ℝ) :
    circlePackCoord i (circleAt (packPath f) t) = circleAt (f i) t := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    change packCoord i (circleAt (packPath f) t (s : AddCircle L)) = _
    rw [circleAt_apply,packPath_apply,circleAt_apply]

/-- Compactness of the spatial translates of all paths with bounded grade two. -/
theorem slices_lipschitz (hT : 0 < T) (B : ℝ) (hB : 0 ≤ B) :
    ∃ R : ℝ≥0, ∀ z : pathSpace L T E, pathSeminorm Fact.out hT 2 z ≤ B →
      ∀ a t, (∀ x, ‖translateCircle a (circleAt z t) x‖ ≤ R) ∧
        LipschitzWith R (translateCircle a (circleAt z t)) := by
  obtain ⟨C,hC,H⟩ := norm_mixedDeriv_le_pathNorm (E := E) (Fact.out : 0 < L) hT
  let R : ℝ≥0 := ⟨C*B,mul_nonneg hC.le hB⟩
  refine ⟨R,fun z hz a t ↦ ?_⟩
  have Hq (q : ℕ) (hq : q ≤ 1) (s : ℝ) :
      ‖iteratedDeriv q ((z : ℝ → ℝ → E) · t) s‖ ≤ R := by
    have H' := H 0 q z s t
    simp only [mul_zero,zero_add] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left
      (((isGraded_path Fact.out hT).mono (by omega : q+1 ≤ 2) z).trans hz) hC.le)
  refine ⟨?_,?_⟩
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      rw [translateCircle_apply,← AddCircle.coe_add,circleAt_apply]
      exact Hq 0 (by decide) (s+a)
  · let f := ((z : ℝ → ℝ → E) · t)
    have hs := pathSpace.smooth_space z t
    have hLip : LipschitzWith R f :=
      lipschitzWith_of_nnNorm_deriv_le (hs.smooth.differentiable (by simp)) fun s ↦ by
        show ‖deriv f s‖ ≤ (R : ℝ)
        simpa only [iteratedDeriv_one] using Hq 1 le_rfl s
    apply LipschitzWith.of_dist_le_mul
    intro x y
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      induction y using QuotientAddGroup.induction_on with
      | H r =>
        let k := round (L⁻¹*(s-r))
        have hd := hLip.dist_le_mul (s+a-(k:ℝ)*L) (r+a)
        rw [show f (s+a-(k:ℝ)*L) = f (s+a) from hs.periodic.sub_int_mul_eq k,Real.dist_eq,
          show s+a-(k:ℝ)*L-(r+a) = s-r-(k:ℝ)*L by ring] at hd
        simp only [translateCircle_apply,← AddCircle.coe_add,circleAt_apply,dist_eq_norm,
          ← AddCircle.coe_sub,AddCircle.norm_eq]
        simpa only [dist_eq_norm] using hd

end Pack

section Segment

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def segmentPoint {q : ℕ} (p : C(AddCircle L,Pack (q+2) E)) (τ : ℝ) : C(AddCircle L,E) :=
  (1-τ) • circlePackCoord 0 p + τ • circlePackCoord 1 p

def segmentDirections {q : ℕ} (p : C(AddCircle L,Pack (q+2) E)) : Fin q → C(AddCircle L,E) :=
  fun i ↦ circlePackCoord i.succ.succ p

omit [FiniteDimensional ℝ E] in
private theorem segmentPoint_smooth (q : ℕ) :
    ContDiff ℝ ∞ (fun p : C(AddCircle L,Pack (q+2) E) × ℝ ↦ segmentPoint p.1 p.2) := by
  let A (i : Fin (q+2)) : C(AddCircle L,Pack (q+2) E) →L[ℝ] C(AddCircle L,E) := circlePackCoord i
  have H (i : Fin (q+2)) : ContDiff ℝ ∞ (fun p : C(AddCircle L,Pack (q+2) E) × ℝ ↦ A i p.1) :=
    (A i).contDiff.comp contDiff_fst
  exact ((contDiff_const.sub contDiff_snd).smul (H 0)).add (contDiff_snd.smul (H 1))

def segmentDomain (q : ℕ) (U : Set C(AddCircle L,E)) : Set C(AddCircle L,Pack (q+2) E) :=
  {p | ∀ τ ∈ Icc (0:ℝ) 1, segmentPoint p τ ∈ U}

omit [FiniteDimensional ℝ E] in
theorem segmentDomain_open {U : Set C(AddCircle L,E)} (hU : IsOpen U) (q : ℕ) :
    IsOpen (segmentDomain q U) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have H₀ : IsOpen ((fun x : C(AddCircle L,Pack (q+2) E) × ℝ ↦ segmentPoint x.1 x.2) ⁻¹' U) :=
    hU.preimage (segmentPoint_smooth (L := L) (E := E) q).continuous
  have H₁ : {p} ×ˢ Icc (0:ℝ) 1 ⊆
      (fun x : C(AddCircle L,Pack (q+2) E) × ℝ ↦ segmentPoint x.1 x.2) ⁻¹' U :=
    fun x hx ↦ by
      change segmentPoint x.1 x.2 ∈ U
      rw [show x.1 = p from hx.1]
      exact hp x.2 hx.2
  obtain ⟨A,B,hA,_,hAp,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc H₀ H₁
  refine mem_of_superset (hA.mem_nhds (hAp rfl)) (fun v hv τ hτ ↦ ?_)
  exact hAB (show (v,τ) ∈ A ×ˢ B from ⟨hv,hB hτ⟩)

omit [FiniteDimensional ℝ E] in
theorem segmentDomain_closed {F : Set C(AddCircle L,E)} (hF : IsClosed F) (q : ℕ) :
    IsClosed (segmentDomain q F) := by
  simp only [segmentDomain,ofPred_forall]
  exact isClosed_iInter fun τ ↦ isClosed_iInter fun _ ↦ hF.preimage
    ((segmentPoint_smooth (L := L) (E := E) q).continuous.comp (continuous_id.prodMk continuous_const))

omit [Fact (0 < L)] [FiniteDimensional ℝ E] in
theorem circlePackCoord_translate {k : ℕ} (a : ℝ) (i : Fin k) (p : C(AddCircle L,Pack k E)) :
    circlePackCoord i (translateCircle a p) = translateCircle a (circlePackCoord i p) := by
  ext s
  rfl

omit [Fact (0 < L)] [FiniteDimensional ℝ E] in
theorem segmentPoint_translate {q : ℕ} (a : ℝ) (p : C(AddCircle L,Pack (q+2) E)) (τ : ℝ) :
    segmentPoint (translateCircle a p) τ = translateCircle a (segmentPoint p τ) := by
  ext s
  rfl

omit [Fact (0 < L)] [FiniteDimensional ℝ E] in
theorem segmentDirections_translate {q : ℕ} (a : ℝ) (p : C(AddCircle L,Pack (q+2) E)) :
    segmentDirections (translateCircle a p) = fun i ↦ translateCircle a (segmentDirections p i) :=
  funext fun _ ↦ circlePackCoord_translate _ _ _

/-- Integrate a polarized derivative of a circle map along the affine segment between two inputs. -/
def segmentMap (q : ℕ) (w : ℝ → ℝ) (H : C(AddCircle L,E) → C(AddCircle L,Y))
    (p : C(AddCircle L,Pack (q+2) E)) : C(AddCircle L,Y) :=
  ∫ τ in (0:ℝ)..1, w τ • iteratedFDeriv ℝ q H (segmentPoint p τ) (segmentDirections p)

omit [CompleteSpace Y] [FiniteDimensional ℝ E] in
theorem segmentIntegrand_smooth {q : ℕ} {U : Set C(AddCircle L,E)} (hU : IsOpen U)
    {H : C(AddCircle L,E) → C(AddCircle L,Y)} (hH : ContDiffOn ℝ ∞ H U)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun p : C(AddCircle L,Pack (q+2) E) × ℝ ↦
      w p.2 • iteratedFDeriv ℝ q H (segmentPoint p.1 p.2) (segmentDirections p.1))
      (segmentDomain q U ×ˢ Icc 0 1) := by
  have hd : ContDiff ℝ ∞ (segmentDirections (q := q) (L := L) (E := E)) :=
    contDiff_pi.mpr fun i ↦ (circlePackCoord (L := L) (E := E) i.succ.succ).contDiff
  have hm : MapsTo (fun p : C(AddCircle L,Pack (q+2) E) × ℝ ↦
      (segmentPoint p.1 p.2,segmentDirections p.1)) (segmentDomain q U ×ˢ Icc 0 1) (U ×ˢ univ) :=
    fun _ h ↦ ⟨h.1 _ h.2,mem_univ _⟩
  exact (hw.comp contDiff_snd).contDiffOn.smul
    ((contDiffOn_translateEvaluation hU hH q).comp
      ((segmentPoint_smooth (L := L) (E := E) q).prodMk (hd.comp contDiff_fst)).contDiffOn hm)

omit [CompleteSpace Y] [FiniteDimensional ℝ E] in
theorem segmentMap_smooth {q : ℕ} {U : Set C(AddCircle L,E)} (hU : IsOpen U)
    {H : C(AddCircle L,E) → C(AddCircle L,Y)} (hH : ContDiffOn ℝ ∞ H U)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (segmentMap q w H) (segmentDomain q U) := by
  have H' := PhaseKernel.interval_integral_contDiffOn convex_univ (segmentDomain_open hU q)
    (by rw [univ_inter]; exact (segmentDomain_open hU q).uniqueDiffOn)
    zero_lt_one (F := fun p τ ↦ w τ • iteratedFDeriv ℝ q H
      (segmentPoint p τ) (segmentDirections p))
    (by rw [univ_inter]; exact segmentIntegrand_smooth hU hH hw)
  rwa [univ_inter] at H'

omit [FiniteDimensional ℝ E] in
theorem segmentMap_equivariant {q : ℕ} {U : Set C(AddCircle L,E)} (hU : IsOpen U)
    {H : C(AddCircle L,E) → C(AddCircle L,Y)} (hH : ContDiffOn ℝ ∞ H U)
    (he : TranslationEquivariant U H) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    TranslationEquivariant (segmentDomain q U) (segmentMap q w H) := by
  intro a p hp
  refine ⟨fun τ hτ ↦ ?_,?_⟩
  · rw [segmentPoint_translate]
    exact (he a _ (hp τ hτ)).1
  let A := translateCLM (L := L) (A := Y) a
  change segmentMap q w H (translateCircle a p) = A (segmentMap q w H p)
  unfold segmentMap
  have hi : IntervalIntegrable (fun τ ↦ w τ • iteratedFDeriv ℝ q H
      (segmentPoint p τ) (segmentDirections p)) volume 0 1 :=
    ((segmentIntegrand_smooth hU hH hw).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun τ : ℝ ↦ (p,τ)) (Icc 0 1) (segmentDomain q U ×ˢ Icc 0 1) from
        fun _ hτ ↦ ⟨hp,hτ⟩)).intervalIntegrable_of_Icc zero_le_one
  rw [← A.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [uIcc_of_le zero_le_one] at hτ
  change w τ • iteratedFDeriv ℝ q H (segmentPoint (translateCircle a p) τ)
    (segmentDirections (translateCircle a p)) =
      A (w τ • iteratedFDeriv ℝ q H (segmentPoint p τ) (segmentDirections p))
  rw [segmentPoint_translate,segmentDirections_translate,
    translationEquivariant_iteratedFDeriv hU hH he a (hp τ hτ),map_smul]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
theorem derivative_translate {U : Set C(AddCircle L,E)} (hU : IsOpen U)
    {H : C(AddCircle L,E) → C(AddCircle L,Y)} (hH : ContDiffOn ℝ ∞ H U)
    (he : TranslationEquivariant U H) (a : ℝ) {p : C(AddCircle L,E)} (hp : p ∈ U)
    (q : ℕ) (v : Fin q → C(AddCircle L,E)) :
    iteratedFDeriv ℝ q H (translateCircle a p) (fun i ↦ translateCircle a (v i)) =
      translateCircle a (iteratedFDeriv ℝ q H p v) :=
  translationEquivariant_iteratedFDeriv hU hH he a hp q v

/-- A segment integral has a path bound linear in the high grades of all its input paths. -/
theorem segment_tame (hT : 0 < T) {q m : ℕ} (hm : Even m) {U F : Set C(AddCircle L,E)}
    (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ U)
    (hFt : ∀ a p, p ∈ F → translateCircle a p ∈ F)
    {H : C(AddCircle L,E) → C(AddCircle L,Y)} (hH : ContDiffOn ℝ ∞ H U)
    (he : TranslationEquivariant U H) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin (q+2) → pathSpace L T E,
      (∑ i, pathSeminorm Fact.out hT 2 (f i)) ≤ B →
      (∀ t ∈ Icc 0 T, circleAt (packPath f) t ∈ segmentDomain q F) →
      ∃ y : pathSpace L T Y,
        (∀ t ∈ Icc 0 T, circleAt y t = segmentMap q w H (circleAt (packPath f) t)) ∧
        pathSeminorm Fact.out hT m y ≤ C * (1 + ∑ i, pathSeminorm Fact.out hT (m+2) (f i)) := by
  obtain ⟨D,hD,hpack⟩ := packPath_bound (L := L) (E := E) (q+2)
  obtain ⟨R,hR⟩ := slices_lipschitz (L := L) (E := Pack (q+2) E) hT (D*B) (by positivity)
  let K := {x : C(AddCircle L, Pack (q+2) E) | (∀ s, ‖x s‖ ≤ R) ∧ LipschitzWith R x} ∩ segmentDomain q F
  have hK : IsCompact K := (isCompact_lipschitz_ball R).inter_right (segmentDomain_closed hF q)
  have hKU : K ⊆ segmentDomain q U := fun _ h τ hτ ↦ hFU (h.2 τ hτ)
  obtain ⟨C,hC⟩ := equivariant_tame Fact.out hT (segmentDomain_open hU q)
    (segmentMap_smooth hU hH hw) (segmentMap_equivariant hU hH he hw) hK hKU 0 hm
  let C' := max C 0 * max 1 D
  refine ⟨C',by positivity,fun f hf hfF ↦ ?_⟩
  have hfB := (hpack 2 f hT).trans (mul_le_mul_of_nonneg_left hf hD)
  obtain ⟨y,hy,hbound⟩ := hC (packPath f) (Fin.elim0 : Fin 0 → pathSpace L T (Pack (q+2) E))
    (fun t ht a ↦ ⟨hR _ hfB a t,fun τ hτ ↦ by
      rw [segmentPoint_translate]
      exact hFt a _ (hfF t ht τ hτ)⟩)
  simp only [Fin.prod_univ_zero,Fin.sum_univ_zero,mul_one,add_zero] at hbound
  refine ⟨y,fun t ht ↦ ?_,?_⟩
  · simpa only [circleAt,iteratedFDeriv_zero_apply] using hy t ht
  · have h := hpack (m+2) f hT
    have hz : 0 ≤ ∑ i, pathSeminorm Fact.out hT (m+2) (f i) := by positivity
    have hd := (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) h).trans
      (show 1+D*(∑ i, pathSeminorm Fact.out hT (m+2) (f i)) ≤
        max 1 D * (1+∑ i, pathSeminorm Fact.out hT (m+2) (f i)) by
        rw [mul_add,mul_one]
        exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hz))
    exact hbound.trans ((mul_le_mul_of_nonneg_right (le_max_left C (0:ℝ)) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hd (le_max_right C (0:ℝ))).trans_eq (by dsimp only [C']; ring)))

end Segment

end GPFilament.CurveMap

end
