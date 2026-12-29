/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyJets
public import GPFilament.Approximation.MotionFamilyLift
import GPFilament.Planar.InverseClosedRange
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Evaluation and lifting in the finite path models -/

@[expose] public noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set P}
variable {L T μ : ℝ} [Fact (0 < L)]

theorem jet_restrict {H V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S U : Set H} {f : H → V} {n : ℕ} {B : ℝ}
    (h : JetBound n U f B) (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffOn ℝ U) (hSU : S ⊆ U) : JetBound n S f B := by
  refine ⟨h.nonneg,h.smooth.mono hSU,?_⟩
  intro j hj x hx
  rw [iteratedFDerivWithin_subset hSU hS hU (h.smooth.of_le (by simp)) hx]
  exact h.bound j hj x (hSU hx)

def spatialSection (p : P) : X →ᴬ[ℝ] P × X :=
  (inr ℝ P X).toContinuousAffineMap +ᵥ ContinuousAffineMap.const ℝ X (p,(0 : X))

theorem spatialSection_apply (p : P) (x : X) : spatialSection p x = (p,x) := by
  change (0,x)+(p,0) = (p,x)
  simp

@[simp] theorem spatialSection_linear (p : P) : (spatialSection p).contLinear = inr ℝ P X := by
  simp [spatialSection]

theorem iterated_jet {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set H}
    (hu : UniqueDiffOn ℝ U) {f : H → F} {B : ℝ} {n j : ℕ} (h : JetBound (n+j) U f B) :
    JetBound n U (iteratedFDerivWithin ℝ j f U) B := by
  induction j generalizing n with
  | zero =>
    let A := (continuousMultilinearCurryFin0 ℝ H F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have H₀ := (h.of_le_order (by omega : n ≤ n+0)).clm A hu
    exact (H₀.mono (mul_le_of_le_one_left h.nonneg (A.opNorm_le_bound zero_le_one fun x ↦
      ((continuousMultilinearCurryFin0 ℝ H F).symm.norm_map x).le.trans_eq (one_mul _).symm))).congr
        (fun _ _ ↦ rfl)
  | succ j ih =>
    have H₀ := ih (n := n+1) (h.of_le_order (by omega : n+1+j ≤ n+(j+1)))
    have hd : JetBound n U (fderivWithin ℝ (iteratedFDerivWithin ℝ j f U) U) B := by
      refine ⟨h.nonneg,H₀.smooth.fderivWithin hu (by simp),?_⟩
      intro i hi x hx
      rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
      exact H₀.bound (i+1) (by omega) x hx
    let A := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ H) F).symm
    exact ((hd.clm A.toContinuousLinearEquiv.toContinuousLinearMap hu).mono
      (mul_le_of_le_one_left h.nonneg (A.toContinuousLinearEquiv.toContinuousLinearMap.opNorm_le_bound
        zero_le_one fun x ↦ (A.norm_map x).le.trans_eq (one_mul _).symm))).congr (fun _ _ ↦ rfl)

theorem section_jet {U : Set X} (hK : UniqueDiffOn ℝ K) (hU : UniqueDiffOn ℝ U)
    {G : P × X → F} {B : ℝ} {n j : ℕ} (h : JetBound (n+j) (K ×ˢ U) G B) :
    JetBound n (K ×ˢ U)
      (fun p ↦ iteratedFDerivWithin ℝ j (fun x ↦ G (p.1,x)) U p.2) B := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin j ↦ inr ℝ P X)
  have hA : ‖A‖ ≤ 1 := (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F _).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_inr_le_one ℝ P X))
  have hd := iterated_jet (hK.prod hU) h
  refine ((hd.clm A (hK.prod hU)).mono (mul_le_of_le_one_left h.nonneg hA)).congr ?_
  intro p hp
  have hm : MapsTo (spatialSection p.1) U (K ×ˢ U) := fun x hx ↦ by
    rw [spatialSection_apply]
    exact ⟨hp.1,hx⟩
  have he := affine_iterated (spatialSection p.1) (hK.prod hU) hU hm hp.2
    (h.smooth.of_le (by simp : (j:ℕ∞ω) ≤ ∞))
  simpa only [spatialSection_apply,comp_def,A,spatialSection_linear,ContinuousMultilinearMap.compContinuousLinearMapL_apply] using he

theorem jet_family {w : P → graphSpace L T} (hT : 0 < T) (hμ : 0 < μ)
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) {n k : ℕ} {B : ℝ}
    (h : JetBound (n+k) (K ×ˢ slab T μ) (fun p ↦ fastMixed μ 0 0 (w p.1) p.2) B) :
    JetBound n K (fun q ↦ jetMap hT hμ k (w q)) B := by
  have hL : 0 < L := Fact.out
  let U := slab T μ
  let V := period L T μ
  have hv := period_unique hL hT hμ
  have hvU : V ⊆ U := prod_mono_left (subset_univ _)
  let G (q : P) := ambientJetMap hT hμ k (w q)
  have hj (i : Fin (k+1)) : JetBound n K (fun q ↦ G q i) B := by
    have H := section_jet (j := (i:ℕ)) hu (slab_unique hT hμ)
      (h.of_le_order (by have := i.isLt; omega : n+(i:ℕ) ≤ n+k))
    have Hr := jet_restrict H (hu.prod hv) (hu.prod (slab_unique hT hμ)) (prod_mono_right hvU)
    refine (compactCurry_bound hK hu (isCompact_Icc.prod isCompact_Icc) hv Hr).congr ?_
    intro q hq
    ext x v
    rw [compactCurry_apply _ hq]
    rfl
  have hG : JetBound n K G B := by
    refine ⟨h.nonneg,contDiffOn_pi.mpr fun i ↦ (hj i).smooth,?_⟩
    intro j hd q hq
    refine ContinuousMultilinearMap.opNorm_le_bound h.nonneg fun v ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg h.nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))]
    intro i
    let A : ambientJet L T μ k →L[ℝ] _ := ContinuousLinearMap.proj i
    have H := A.iteratedFDerivWithin_comp_left
      ((contDiffOn_pi.mpr fun i ↦ (hj i).smooth : ContDiffOn ℝ ∞ G K) q hq)
      hu hq (by simp : (j:ℕ∞ω) ≤ ∞)
    have he := congrArg (fun M : P [×j]→L[ℝ] _ ↦ M v) H
    change iteratedFDerivWithin ℝ j (fun q ↦ G q i) K q v =
      (iteratedFDerivWithin ℝ j G K q v) i at he
    rw [← he]
    exact ContinuousMultilinearMap.le_of_opNorm_le ((hj i).bound j hd q hq) _
  let Y := closedJet (L := L) hT hμ k
  let g (q : P) := jetMap hT hμ k (w q)
  have hs : ContDiffOn ℝ ∞ g K := by
    rw [contDiffOn_infty]
    exact fun m ↦ contDiffOn_closedSubmodule Y isClosed_closure hu m (hG.smooth.of_le (by simp)) (fun _ _ ↦ rfl)
  let I : Y →L[ℝ] ambientJet L T μ k := Y.subtypeL
  refine ⟨h.nonneg,hs,?_⟩
  intro j hj q hq
  have H := I.iteratedFDerivWithin_comp_left (hs q hq) hu hq (by simp : (j:ℕ∞ω) ≤ ∞)
  change iteratedFDerivWithin ℝ j G K q = I.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j g K q) at H
  refine ContinuousMultilinearMap.opNorm_le_bound h.nonneg fun v ↦ ?_
  have he := congrArg (fun M : P [×j]→L[ℝ] ambientJet L T μ k ↦ ‖M v‖) H
  change ‖iteratedFDerivWithin ℝ j G K q v‖ = ‖iteratedFDerivWithin ℝ j g K q v‖ at he
  rw [← he]
  exact ContinuousMultilinearMap.le_of_opNorm_le (hG.bound j hj q hq) v

theorem jetMap_bounds (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) (w : graphSpace L T) :
    Bounds μ n w ‖jetMap hT hμ n w‖ := by
  have hL : 0 < L := Fact.out
  let V := period L T μ
  have hv := period_unique hL hT hμ
  have hs := slab_unique hT hμ
  let B := ‖jetMap hT hμ n w‖
  have hB : 0 ≤ B := norm_nonneg _
  have hbase : JetBound n V (fastMixed μ 0 0 w) B := by
    refine ⟨hB,(fastMixed_smooth hT hμ 0 0 w).mono (prod_mono_left (subset_univ _)),?_⟩
    intro j hj x hx
    rw [iteratedFDerivWithin_subset (prod_mono_left (subset_univ _) : V ⊆ slab T μ) hv hs
      ((fastMixed_smooth hT hμ 0 0 w).of_le (by simp)) hx]
    exact jetMap_component hT hμ w j hj x hx
  have hsucc (j a k : ℕ) (h : JetBound (k+1) V (fastMixed μ j a w) B) :
      JetBound k V (fastMixed μ (j+1) a w) B ∧ JetBound k V (fastMixed μ j (a+1) w) B := by
    have H (x : X) (hx : x ∈ V) : fderivWithin ℝ (fastMixed μ j a w) V x =
        pathDifferential (fastMixed μ j (a+1) w x, fastMixed μ (j+1) a w x) :=
      ((fastMixed_deriv hT hμ j a w ⟨mem_univ _,hx.2⟩).mono
      (prod_mono_left (subset_univ _) : V ⊆ slab T μ)).fderivWithin (hv x hx)
    constructor
    · refine (JetBound.directional h hv (e := (0,1)) (by simp [Prod.norm_def])).congr ?_
      intro x hx
      simp only [directional,H x hx,pathDifferential_apply,zero_smul,one_smul,zero_add]
    · refine (JetBound.directional h hv (e := (1,0)) (by simp [Prod.norm_def])).congr ?_
      intro x hx
      simp only [directional,H x hx,pathDifferential_apply,zero_smul,one_smul,add_zero]
  have hmix (j a k : ℕ) (hle : j+a+k ≤ n) : JetBound k V (fastMixed μ j a w) B := by
    induction j generalizing a k with
    | zero =>
      induction a generalizing k with
      | zero => exact hbase.of_le_order (by omega)
      | succ a ih => exact (hsucc 0 a k (ih (k+1) (by omega))).2
    | succ j ih => exact (hsucc j a k (ih a (k+1) (by omega))).1
  apply bounds_of_fastMixed hμ
  intro j a hja x hx
  let f (s : ℝ) := fastMixed μ j a w (s,x.2)
  have hf : Continuous f := by
    let v : pathSpace L T StateValue := ⟨_,mixedDeriv_path hT j a w.1⟩
    change Continuous ((μ⁻¹)^j • (fun s ↦ (v : ℝ → ℝ → StateValue) s (x.2/μ)))
    exact (pathSpace.smooth_space v (x.2/μ)).smooth.continuous.const_smul _
  have hp := fastMixed_periodic hT μ j a w x.2
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (x.1 : AddCircle L)
  have hef : f s = f x.1 := by rw [← toCircle_apply hf hp s,he,toCircle_apply hf hp]
  change ‖f x.1‖ ≤ B
  rw [← hef]
  simpa only [norm_iteratedFDerivWithin_zero] using
    (hmix j a 0 (by omega)).bound 0 le_rfl (s,x.2) ⟨Ico_subset_Icc_self hs,hx.2⟩

def evalPath (μ : ℝ) (x : X) : graphSpace L T →ₗ[ℝ] StateValue where
  toFun w := fastMixed μ 0 0 w x
  map_add' u v := by
    simp only [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,Submodule.coe_add,Pi.add_apply]
  map_smul' c w := by
    simp only [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,Submodule.coe_smul,Pi.smul_apply]
    rfl

theorem eval_on_model (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) :
    ∃ B : X → closedJet (L := L) hT hμ (n+2) →L[ℝ] StateValue,
      FiniteBound n (slab T μ) B (2^(n+2)) ∧ ∀ x ∈ slab T μ, ∀ w,
        B x (jetMap hT hμ (n+2) w) = fastMixed μ 0 0 w x := by
  refine lift_dense (jetMap hT hμ (n+2)) (dense_jetMap hT hμ _) (convex_univ.prod (convex_Icc _ _))
    (slab_unique hT hμ) (evalPath μ) (fun w ↦ fastMixed_smooth hT hμ 0 0 w) (by positivity) ?_
  intro j hj x hx w
  exact (fastMixed_jetBound (k := n+2) hT hμ (jetMap_bounds hT hμ _ w) (by omega)).bound j hj x hx

end GPFilament.MotionFamily

end
