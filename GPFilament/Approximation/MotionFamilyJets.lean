/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyPath
public import GPFilament.Approximation.MotionFamilyOperator
public import GPFilament.Planar.InverseCompactCurry
import GPFilament.Planar.InverseClosedRange
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Normed models of the fast-time path derivatives -/

@[expose] public noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel

abbrev X := ℝ × ℝ
abbrev slab (T μ : ℝ) : Set X := univ ×ˢ Icc 0 (μ*T)
abbrev period (L T μ : ℝ) : Set X := Icc 0 L ×ˢ Icc 0 (μ*T)

theorem slab_unique {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) : UniqueDiffOn ℝ (slab T μ) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (mul_pos hμ hT))

theorem period_unique {L T μ : ℝ} (hL : 0 < L) (hT : 0 < T) (hμ : 0 < μ) :
    UniqueDiffOn ℝ (period L T μ) :=
  (uniqueDiffOn_Icc hL).prod (uniqueDiffOn_Icc (mul_pos hμ hT))

instance (L T μ : ℝ) : CompactSpace (period L T μ) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

def slow (μ : ℝ) : X →L[ℝ] X := (fst ℝ ℝ ℝ).prod (μ⁻¹ • snd ℝ ℝ ℝ)

theorem slow_apply (μ : ℝ) (x : X) : slow μ x = (x.1,x.2/μ) := by
  change (x.1,μ⁻¹*x.2) = _
  rw [div_eq_mul_inv,mul_comm]

theorem slow_maps {T μ : ℝ} (hμ : 0 < μ) : MapsTo (slow μ) (slab T μ) (univ ×ˢ Icc 0 T) := by
  intro x hx
  rw [slow_apply]
  exact ⟨mem_univ _,div_nonneg hx.2.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm] using hx.2.2)⟩

theorem fast_mem {T μ t : ℝ} (hμ : 0 < μ) (ht : t ∈ Icc 0 T) (s : ℝ) :
    (s,μ*t) ∈ slab T μ :=
  ⟨mem_univ _,mul_nonneg hμ.le ht.1,mul_le_mul_of_nonneg_left ht.2 hμ.le⟩

def fastMixed {L T : ℝ} (μ : ℝ) (j a : ℕ) (w : graphSpace L T) (x : X) : StateValue :=
  (μ⁻¹)^j • mixedDeriv T j a (w : ℝ → ℝ → StateValue) x.1 (x.2/μ)

theorem fastMixed_smooth {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (j a : ℕ) (w : graphSpace L T) :
    ContDiffOn ℝ ∞ (fastMixed μ j a w) (slab T μ) :=
  ((mixedDeriv_smooth hT j a w.1).comp (slow μ).contDiff.contDiffOn (slow_maps hμ)).const_smul ((μ⁻¹)^j) |>.congr
    (fun x _ ↦ by simp only [fastMixed,comp_apply,slow_apply,uncurry])

theorem fastMixed_periodic {L T : ℝ} (hT : 0 < T) (μ : ℝ) (j a : ℕ) (w : graphSpace L T) (τ : ℝ) :
    Periodic (fun s ↦ fastMixed μ j a w (s,τ)) L :=
  fun s ↦ congrArg ((μ⁻¹)^j • ·) ((mixedDeriv_path hT j a w.1).2.1 (τ/μ) s)

theorem pathDifferential_apply (u v : StateValue) (x : X) :
    pathDifferential (u,v) x = x.1 • u + x.2 • v := rfl

theorem norm_pathDifferential : ‖(pathDifferential : (StateValue × StateValue) →L[ℝ] X →L[ℝ] StateValue)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [show w = (w.1,w.2) from rfl,pathDifferential_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have h₁ := norm_fst_le x
  have h₂ := norm_snd_le x
  have h₃ := norm_fst_le w
  have h₄ := norm_snd_le w
  calc
    _ ≤ ‖x‖*‖w‖ + ‖x‖*‖w‖ := add_le_add
      (mul_le_mul h₁ h₃ (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul h₂ h₄ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem fastMixed_deriv {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (j a : ℕ) (w : graphSpace L T)
    {x : X} (hx : x ∈ slab T μ) :
    HasFDerivWithinAt (fastMixed μ j a w)
      (pathDifferential (fastMixed μ j (a+1) w x, fastMixed μ (j+1) a w x)) (slab T μ) x := by
  let v : pathSpace L T StateValue := ⟨_,mixedDeriv_path hT j a w.1⟩
  have hd := path_hasFDeriv hT v (s := x.1) ((slow_maps hμ hx).2)
  have he := (hd.comp x (slow μ).hasFDerivAt.hasFDerivWithinAt (slow_maps hμ)).const_smul ((μ⁻¹)^j)
  have hf : ((μ⁻¹)^j • (uncurry (v : ℝ → ℝ → StateValue) ∘ slow μ)) = fastMixed μ j a w := by
    funext y
    rw [Pi.smul_apply,comp_apply,slow_apply]
    rfl
  rw [hf] at he
  refine he.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  change (μ⁻¹)^j • pathDifferential ((pathSpace.derivSpace hT v : ℝ → ℝ → StateValue) x.1 (slow μ x).2,
    (pathSpace.derivTime hT v : ℝ → ℝ → StateValue) x.1 (slow μ x).2) (slow μ z) =
    z.1 • fastMixed μ j (a+1) w x + z.2 • fastMixed μ (j+1) a w x
  simp only [slow_apply,pathDifferential_apply]
  symm
  change z.1 • (_ : StateValue) + z.2 • _ = (μ⁻¹)^j •
    (z.1 • deriv (fun s ↦ mixedDeriv T j a (w : ℝ → ℝ → StateValue) s (x.2/μ)) x.1 +
      (z.2/μ) • derivWithin (mixedDeriv T j a (w : ℝ → ℝ → StateValue) x.1) (Icc 0 T) (x.2/μ))
  rw [← mixedDeriv_succ_space hT j a w.1,← mixedDeriv_succ_time,fastMixed,fastMixed,pow_succ,
    smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 1 <;> (congr 1; ring)

theorem fastMixed_le {L T μ B : ℝ} {w : graphSpace L T} {n : ℕ} (hμ : 0 < μ)
    (h : Bounds μ n w B) {j a : ℕ} (hja : j+a ≤ n) {x : X} (hx : x ∈ slab T μ) :
    ‖fastMixed μ j a w x‖ ≤ B := by
  rw [fastMixed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ.le) _)]
  refine (mul_le_mul_of_nonneg_left (h j a hja x.1 (x.2/μ) (by simpa only [slow_apply] using (slow_maps hμ hx).2))
    (pow_nonneg (inv_nonneg.mpr hμ.le) _)).trans_eq ?_
  rw [← mul_left_comm,← mul_pow,inv_mul_cancel₀ hμ.ne',one_pow,mul_one]

theorem bounds_of_fastMixed {L T μ B : ℝ} {w : graphSpace L T} {n : ℕ} (hμ : 0 < μ)
    (h : ∀ j a, j+a ≤ n → ∀ x ∈ slab T μ, ‖fastMixed μ j a w x‖ ≤ B) :
    Bounds μ n w B := by
  intro j a hja s t ht
  have H := h j a hja (s,μ*t) (fast_mem hμ ht s)
  rw [fastMixed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ.le) _),
    show (μ*t)/μ = t by field_simp [hμ.ne']] at H
  have H' := mul_le_mul_of_nonneg_left H (pow_nonneg hμ.le j)
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hμ.ne',one_pow,one_mul] at H'
  simpa only [mul_comm] using H'

theorem fastMixed_jetBound {L T μ B : ℝ} {w : graphSpace L T} {n : ℕ} (hT : 0 < T) (hμ : 0 < μ)
    (h : Bounds μ n w B) {j a k : ℕ} (hja : j+a+k ≤ n) :
    JetBound k (slab T μ) (fastMixed μ j a w) (2^k*B) := by
  have hB := h.nonneg hT
  have hu := slab_unique hT hμ
  induction k generalizing j a with
  | zero =>
    refine ⟨by simpa using hB,fastMixed_smooth hT hμ j a w,?_⟩
    intro i hi x hx
    have H : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simpa only [norm_iteratedFDerivWithin_zero,pow_zero,one_mul] using fastMixed_le hμ h (by omega : j+a ≤ n) hx
  | succ k ih =>
    have h₁ := ih (j := j) (a := a+1) (by omega)
    have h₂ := ih (j := j+1) (a := a) (by omega)
    have hd := ((h₁.pair h₂ hu).clm pathDifferential hu).mono
      (mul_le_mul_of_nonneg_right norm_pathDifferential (by positivity))
    have he : EqOn (fderivWithin ℝ (fastMixed μ j a w) (slab T μ))
        (pathDifferential ∘ fun x ↦ (fastMixed μ j (a+1) w x,fastMixed μ (j+1) a w x)) (slab T μ) :=
      fun x hx ↦ (fastMixed_deriv hT hμ j a w hx).fderivWithin (hu x hx)
    refine ⟨by positivity,fastMixed_smooth hT hμ j a w,?_⟩
    intro i hi x hx
    cases i with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      exact (fastMixed_le hμ h (by omega : j+a ≤ n) hx).trans
        (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))
    | succ i =>
      rw [← norm_iteratedFDerivWithin_fderivWithin hu hx,he.iteratedFDerivWithin i hx]
      have H := hd.bound i (by omega) x hx
      rw [max_self] at H
      exact H.trans_eq (by rw [pow_succ]; ring)

def directional {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set H) (f : H → Y) (e : H) (x : H) : Y := fderivWithin ℝ f U x e

theorem JetBound.directional {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set H} {f : H → Y} {k : ℕ} {B : ℝ}
    (h : JetBound (k+1) U f B) (hU : UniqueDiffOn ℝ U) {e : H} (he : ‖e‖ ≤ 1) :
    JetBound k U (directional U f e) B := by
  let A := ContinuousLinearMap.apply ℝ Y e
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun f ↦
    (f.le_opNorm e).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans_eq (one_mul _).symm)
  have hD : JetBound k U (fderivWithin ℝ f U) B := by
    refine ⟨h.nonneg,h.smooth.fderivWithin hU (by simp),?_⟩
    intro i hi x hx
    rw [norm_iteratedFDerivWithin_fderivWithin hU hx]
    exact h.bound (i+1) (by omega) x hx
  exact (hD.clm A hU).mono (mul_le_of_le_one_left h.nonneg hA)

abbrev ambientJet (L T μ : ℝ) (n : ℕ) :=
  (j : Fin (n+1)) → C(period L T μ,X [×(j:ℕ)]→L[ℝ] StateValue)

def ambientJetMap {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) :
    graphSpace L T →ₗ[ℝ] ambientJet L T μ n where
  toFun w j :=
    ⟨fun x ↦ iteratedFDerivWithin ℝ (j:ℕ) (fastMixed μ 0 0 w) (slab T μ) x.val,
      (((fastMixed_smooth hT hμ 0 0 w).continuousOn_iteratedFDerivWithin (by simp) (slab_unique hT hμ)).mono
        (prod_mono_left (subset_univ _))).domRestrict⟩
  map_add' v w := by
    funext j
    apply ContinuousMap.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro e
    have hmem : (x.val : X) ∈ slab T μ := ⟨mem_univ _,x.property.2⟩
    have he : fastMixed μ 0 0 (v+w) = fastMixed μ 0 0 v + fastMixed μ 0 0 w := by
      funext y
      simp only [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,Pi.add_apply,Submodule.coe_add]
    change iteratedFDerivWithin ℝ (j:ℕ) (fastMixed μ 0 0 (v+w)) (slab T μ) x.val e = _
    rw [he,iteratedFDerivWithin_add_apply
      ((fastMixed_smooth hT hμ 0 0 v x.val hmem).of_le (by simp))
      ((fastMixed_smooth hT hμ 0 0 w x.val hmem).of_le (by simp)) (slab_unique hT hμ) hmem]
    rfl
  map_smul' c w := by
    funext j
    apply ContinuousMap.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro e
    have hmem : (x.val : X) ∈ slab T μ := ⟨mem_univ _,x.property.2⟩
    have he : fastMixed μ 0 0 (c • w) = c • fastMixed μ 0 0 w := by
      funext y
      simp only [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,Pi.smul_apply,Submodule.coe_smul]
    change iteratedFDerivWithin ℝ (j:ℕ) (fastMixed μ 0 0 (c • w)) (slab T μ) x.val e = _
    rw [he,iteratedFDerivWithin_const_smul_apply
      ((fastMixed_smooth hT hμ 0 0 w x.val hmem).of_le (by simp)) (slab_unique hT hμ) hmem]
    rfl

abbrev closedJet {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) :=
  (LinearMap.range (ambientJetMap (L := L) hT hμ n)).topologicalClosure

def jetMap {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) :
    graphSpace L T →ₗ[ℝ] closedJet (L := L) hT hμ n :=
  (ambientJetMap hT hμ n).codRestrict _ (fun w ↦ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w))

theorem dense_jetMap {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) :
    DenseRange (jetMap (L := L) hT hμ n) := by
  let J := LinearMap.range (ambientJetMap (L := L) hT hμ n)
  have h : DenseRange (Set.inclusion (Submodule.le_topologicalClosure J)) :=
    (denseRange_inclusion_iff (Submodule.le_topologicalClosure J)).2 (fun _ hx ↦ hx)
  exact h.comp (Set.rangeFactorization_surjective
    (f := ambientJetMap (L := L) hT hμ n)).denseRange (continuous_inclusion _)

theorem norm_jetMap_le {L T μ B : ℝ} (hT : 0 < T) (hμ : 0 < μ) {n : ℕ} {w : graphSpace L T}
    (hB : 0 ≤ B)
    (h : ∀ j ≤ n, ∀ x ∈ period L T μ, ‖iteratedFDerivWithin ℝ j (fastMixed μ 0 0 w) (slab T μ) x‖ ≤ B) :
    ‖jetMap hT hμ n w‖ ≤ B := by
  change ‖ambientJetMap hT hμ n w‖ ≤ B
  rw [pi_norm_le_iff_of_nonneg hB]
  intro j
  exact (ContinuousMap.norm_le _ hB).mpr fun x ↦ h j (Nat.le_of_lt_succ j.isLt) x.val x.property

theorem norm_jetMap_le_bounds {L T μ B : ℝ} (hT : 0 < T) (hμ : 0 < μ) {n : ℕ} {w : graphSpace L T}
    (h : Bounds μ n w B) : ‖jetMap hT hμ n w‖ ≤ 2^n*B :=
  norm_jetMap_le hT hμ (by positivity [h.nonneg hT]) fun j hj x hx ↦
    (fastMixed_jetBound (k := n) hT hμ h (by omega)).bound j hj x ⟨mem_univ _,hx.2⟩

theorem jetMap_component {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {n : ℕ} (w : graphSpace L T)
    (j : ℕ) (hj : j ≤ n) (x : X) (hx : x ∈ period L T μ) :
    ‖iteratedFDerivWithin ℝ j (fastMixed μ 0 0 w) (slab T μ) x‖ ≤ ‖jetMap hT hμ n w‖ := by
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact ((ambientJetMap hT hμ n w i).norm_coe_le_norm ⟨x,hx⟩).trans
    (norm_le_pi_norm (ambientJetMap hT hμ n w) i)

def curveScale {L T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) : Scale (graphSpace L T) where
  E n := closedJet hT hμ n
  normed _ := inferInstance
  space _ := inferInstance
  complete _ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  jet := jetMap hT hμ
  dense := dense_jetMap hT hμ
  lower hij := (jetMap hT hμ _).extendOfNorm (jetMap hT hμ _)
  lower_jet hij w := LinearMap.extendOfNorm_eq (dense_jetMap hT hμ _) ⟨1,fun v ↦ by
    rw [one_mul]
    exact norm_jetMap_le hT hμ (norm_nonneg _) fun d hd x hx ↦
      jetMap_component hT hμ v d (hd.trans hij) x hx⟩ w
  lower_norm hij := LinearMap.opNorm_extendOfNorm_le (dense_jetMap hT hμ _) zero_le_one (fun v ↦ by
    rw [one_mul]
    exact norm_jetMap_le hT hμ (norm_nonneg _) fun d hd x hx ↦
      jetMap_component hT hμ v d (hd.trans hij) x hx)

end GPFilament.MotionFamily

end
