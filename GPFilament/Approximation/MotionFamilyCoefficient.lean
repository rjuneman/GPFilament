/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyModel
public import GPFilament.Approximation.MotionFamilySolve
public import GPFilament.Approximation.MotionTaylorGeometry
public import GPFilament.Approximation.MotionTaylorRemainder

/-! # The translated linearised field on the fast-time scale -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel CurveMap MotionTaylor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {L T μ : ℝ} [Fact (0 < L)] {K : Set P} {hT : 0 < T}

abbrev familyDomain (T μ : ℝ) (K : Set P) : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 (μ*T) ×ˢ K)

def familyOrder (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (P × X) →L[ℝ] (ℝ × (ℝ × P)) :=
  (fst ℝ ℝ ℝ ∘L snd ℝ P X).prod ((snd ℝ ℝ ℝ ∘L snd ℝ P X).prod (fst ℝ P X))

theorem norm_familyOrder_le : ‖familyOrder P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change max ‖x.2.1‖ (max ‖x.2.2‖ ‖x.1‖) ≤ 1* max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
  rw [one_mul]
  exact le_of_eq (by ac_rfl)

def unorder (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (ℝ × (ℝ × P)) →L[ℝ] (P × X) :=
  (snd ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P)).prod
    ((fst ℝ ℝ (ℝ × P)).prod (fst ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P)))

theorem norm_unorder_le : ‖unorder P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change max ‖x.2.2‖ (max ‖x.1‖ ‖x.2.1‖) ≤ 1*max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
  rw [one_mul]
  exact le_of_eq (by ac_rfl)

theorem family_unique (hT : 0 < T) (hμ : 0 < μ) (hu : UniqueDiffOn ℝ K) :
    UniqueDiffOn ℝ (familyDomain T μ K) :=
  uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (mul_pos hμ hT)).prod hu)

abbrev InputCircle (L : ℝ) := C(AddCircle L, RawInput)
abbrev OutputCircle (L : ℝ) := C(AddCircle L, Value)

def translatedBase (S : Setup (L := L) hT) (δ 𝔠 μ : ℝ) (z : P → graphSpace L T)
    (x : ℝ × (ℝ × P)) : InputCircle L :=
  translateCircle x.1 (decodeCircle (circleAt (S.basePath δ 𝔠 (z x.2.2)) (x.2.1/μ)))

def translatedDirection (hT : 0 < T) (μ : ℝ) (w : graphSpace L T) (s τ : ℝ) : InputCircle L :=
  translateCircle s (decodeCircle (circleAt (directionPath hT w) (τ/μ)))

theorem translatedDirection_bound (hT : 0 < T) (hμ : 0 < μ) (n : ℕ) (w : graphSpace L T) :
    JetBound n (slab T μ) (uncurry (translatedDirection hT μ w))
      (‖split.toContinuousLinearMap‖*(2:ℝ)^(n+8)*‖jetMap hT hμ (n+8) w‖) := by
  let V := Icc 0 (μ*T)
  have hv := uniqueDiffOn_Icc (mul_pos hμ hT)
  have hs := slab_unique hT hμ
  let H (s τ : ℝ) := split (fastMixed μ 0 0 w (s,τ))
  let B := ‖split.toContinuousLinearMap‖*(2:ℝ)^(n+8)*‖jetMap hT hμ (n+8) w‖
  have hh : JetBound (n+8) (slab T μ) (uncurry H) B := by
    have H₀ := (fastMixed_jetBound (j := 0) (a := 0) (k := n+8) hT hμ
      (jetMap_bounds hT hμ (n+8) w) (by omega)).clm split.toContinuousLinearMap hs
    exact (H₀.mono (by dsimp only [B]; rw [mul_assoc])).congr (fun _ _ ↦ rfl)
  let d (p : X) : RawInput := (stateFamily H p,0)
  have hzero : JetBound n (slab T μ) (fun _ ↦ (0 : BackgroundJet)) 0 := by
    simpa only [norm_zero] using JetBound.const (N := n) (S := slab T μ) (0 : BackgroundJet)
  have hd : JetBound n (slab T μ) d B :=
    ((stateFamily_bound hv hh).pair hzero hs).mono (max_le le_rfl hh.nonneg)
  have hp : PeriodicFamily L V (uncurry H) :=
    fun τ hτ s ↦ congrArg split (fastMixed_periodic hT μ 0 0 w τ s)
  have hdp : PeriodicFamily L V d := fun τ hτ s ↦ Prod.ext (stateFamily_periodic hp τ hτ s) rfl
  refine (circleFamily_bound (convex_Icc _ _) hv hd hdp).congr ?_
  intro x hx
  change translatedDirection hT μ w x.1 x.2 = _
  rw [translatedDirection,circleFamily_translate hd.smooth hdp hx,directionCircle_decode hT w]
  congr 1
  unfold d stateFamily
  have he (s : ℝ) : H s x.2 = (graphOf w (x.2/μ) s,meanOf w (x.2/μ)) := by
    simpa only [H,fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero] using
      split_graph w s (x.2/μ)
  congr 1
  funext s
  change (jetOf w (x.2/μ) s,0) = (stateJet (fun a ↦ (H a x.2).1) (H s x.2).2 s,0)
  simp only [he,jetOf]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem translatedBase_closed (S : Setup (L := L) hT) {δ 𝔠 : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (hμ : 0 < μ) {z : P → graphSpace L T}
    (hz : ∀ q ∈ K, graphSeminorm Fact.out hT 0 (z q) ≤ S.r) {x : ℝ × (ℝ × P)}
    (hx : x ∈ familyDomain T μ K) :
    translatedBase S δ 𝔠 μ z x ∈ Classical.choose S.field.closed := by
  have ht : x.2.1/μ ∈ Icc 0 T := by
    simpa only [slow_apply] using (slow_maps hμ (x := (x.1,x.2.1)) ⟨mem_univ _,hx.2.1⟩).2
  exact (Classical.choose_spec S.field.closed).2.2.1 x.1 _
    (S.base_closed hδ h𝔠 ((hz _ hx.2.2).trans (by linarith [S.r_pos])) ht)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem gain_eval_translate (S : Setup (L := L) hT) {δ 𝔠 : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (hμ : 0 < μ) {z : P → graphSpace L T}
    (hz : ∀ q ∈ K, graphSeminorm Fact.out hT 0 (z q) ≤ S.r) {x : ℝ × (ℝ × P)}
    (hx : x ∈ familyDomain T μ K) (w : graphSpace L T) :
    fastMixed μ 0 0 (gain S hδ h𝔠 (hz x.2.2 hx.2.2) w) (x.1,x.2.1) =
      split.symm (fderiv ℝ S.G (translatedBase S δ 𝔠 μ z x)
        (translatedDirection hT μ w x.1 x.2.1) 0) := by
  have ht : x.2.1/μ ∈ Icc 0 T := by
    simpa only [slow_apply] using (slow_maps hμ (x := (x.1,x.2.1)) ⟨mem_univ _,hx.2.1⟩).2
  let p := decodeCircle (circleAt (S.basePath δ 𝔠 (z x.2.2)) (x.2.1/μ))
  let d := decodeCircle (circleAt (directionPath hT w) (x.2.1/μ))
  have hp : p ∈ S.U := S.closed_subset (S.base_closed hδ h𝔠
    ((hz _ hx.2.2).trans (by linarith [S.r_pos])) ht)
  rw [translatedBase,translatedDirection,equivariant_fderiv S.field.isOpen S.field.smooth S.field.equivariant
    x.1 hp]
  change fastMixed μ 0 0 (gain S hδ h𝔠 (hz x.2.2 hx.2.2) w) (x.1,x.2.1) =
    split.symm (fderiv ℝ S.G p d ((0:AddCircle L)+(x.1:AddCircle L)))
  rw [zero_add]
  have H := gain_circle S hδ h𝔠 (hz _ hx.2.2) w ht
  rw [← S.decode_base δ 𝔠 (z x.2.2) ht,← directionCircle_decode hT w (x.2.1/μ)] at H
  rw [← H,fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero]
  change _ = split.symm (split (circleAt (gain S hδ h𝔠 (hz x.2.2 hx.2.2) w).1 (x.2.1/μ) _))
  rw [split.symm_apply_apply,circleAt_apply]

def gainFamily (S : Setup (L := L) hT) {δ 𝔠 : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) {z : P → graphSpace L T}
    (hz : ∀ q ∈ K, graphSeminorm Fact.out hT 0 (z q) ≤ S.r) (q : P) :
    graphSpace L T →ₗ[ℝ] graphSpace L T := by
  classical
  exact if hq : q ∈ K then gain S hδ h𝔠 (hz q hq) else 0

def gainLoss (n k : ℕ) : ℕ := n+k+10

theorem gain_operators_at (S : Setup (L := L) hT) (hμ : 0 < μ)
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) {δ 𝔠 : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) {z : P → graphSpace L T}
    (hz : ∀ q ∈ K, graphSeminorm Fact.out hT 0 (z q) ≤ S.r)
    (n k : ℕ) {D : ℝ}
    (hB : JetBound (n+k+2) (familyDomain T μ K)
      (fun x ↦ fderiv ℝ S.G (translatedBase S δ 𝔠 μ z x)) D) :
    let J := curveScale (L := L) hT hμ
    ∃ B : P → J.E (gainLoss n k) →L[ℝ] J.E k,
      FiniteBound n K B (‖split.symm.toContinuousLinearMap‖ * (2:ℝ)^(n+k+2) * D *
        (‖split.toContinuousLinearMap‖ * (2:ℝ)^gainLoss n k)) ∧
      ∀ q ∈ K, J.Extends (gainFamily S hδ h𝔠 hz q) (B q) := by
  let J := curveScale (L := L) hT hμ
  let m := n+k+2
  let A := gainFamily S hδ h𝔠 hz
  let C := ‖split.symm.toContinuousLinearMap‖*(2:ℝ)^m*D*
    (‖split.toContinuousLinearMap‖*(2:ℝ)^gainLoss n k)
  let E₀ : OutputCircle L →L[ℝ] StateValue := split.symm.toContinuousLinearMap.comp (ContinuousMap.evalCLM ℝ 0)
  have hEval : ‖ContinuousMap.evalCLM ℝ (0 : AddCircle L) (M := Value)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
      (f.norm_coe_le_norm _).trans_eq (one_mul _).symm
  have hE₀ : ‖E₀‖ ≤ ‖split.symm.toContinuousLinearMap‖ :=
    (split.symm.toContinuousLinearMap.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) hEval)
  let tproj : (ℝ × (ℝ × P)) →L[ℝ] X :=
    (fst ℝ ℝ (ℝ × P)).prod (fst ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P))
  have htproj : ‖tproj‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change max ‖x.1‖ ‖x.2.1‖ ≤ 1*max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
    rw [one_mul]
    exact max_le_max le_rfl (le_max_left _ _)
  have hu' := family_unique hT hμ hu
  have hs := slab_unique hT hμ
  have hmap : MapsTo tproj (familyDomain T μ K) (slab T μ) :=
    fun _ hx ↦ ⟨mem_univ _,hx.2.1⟩
  have hF (w : graphSpace L T) :
      JetBound (n+2+k) (K ×ˢ slab T μ)
        (fun x ↦ fastMixed μ 0 0 (A x.1 w) x.2) (C*‖J.jet (gainLoss n k) w‖) := by
    have hdir := (translatedDirection_bound hT hμ m w).affine
      tproj.toContinuousAffineMap hs hu' hmap htproj
    have he : m+8 = gainLoss n k := rfl
    rw [he] at hdir
    have hf := jet_eval hB hdir hu'
    have h : JetBound m (familyDomain T μ K)
        (E₀ ∘ fun x ↦ fderiv ℝ S.G (translatedBase S δ 𝔠 μ z x)
          ((uncurry (translatedDirection hT μ w) ∘ tproj.toContinuousAffineMap) x))
        (C*‖J.jet (gainLoss n k) w‖) := by
      refine (hf.clm E₀ hu').mono ?_
      calc
        _ ≤ ‖split.symm.toContinuousLinearMap‖*((2:ℝ)^(n+k+2)*D*
            (‖split.toContinuousLinearMap‖*(2:ℝ)^gainLoss n k*‖J.jet (gainLoss n k) w‖)) :=
          mul_le_mul_of_nonneg_right hE₀ (by positivity [hB.nonneg])
        _ = _ := by dsimp only [C,m]; ring
    have horder : MapsTo (familyOrder P) (K ×ˢ slab T μ) (familyDomain T μ K) :=
      fun x hx ↦ ⟨mem_univ _,hx.2.2,hx.1⟩
    refine ((h.affine (familyOrder P).toContinuousAffineMap hu' (hu.prod hs) horder
      norm_familyOrder_le).of_le_order (by dsimp [m]; omega)).congr ?_
    intro x hx
    dsimp only [A,gainFamily]
    rw [dite_eq_left hx.1]
    exact gain_eval_translate S hδ h𝔠 hμ hz (horder hx) w
  let f (q : P) := (J.jet k).comp (A q)
  have H (w : graphSpace L T) : JetBound (n+2) K (fun q ↦ f q w) (C*‖J.jet (gainLoss n k) w‖) :=
    jet_family hT hμ hK hu (hF w)
  have hC : 0 ≤ C := by dsimp only [C]; positivity [hB.nonneg]
  exact lift_dense (J.jet (gainLoss n k)) (J.dense _) hK hu f (fun w ↦ (H w).smooth)
    hC (fun j hj q hq w ↦ (H w).bound j hj q hq)

end GPFilament.MotionFamily

end
