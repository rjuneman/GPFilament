/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurvePath
public import GPFilament.Approximation.MotionTaylorRemainder
import GPFilament.Curve.CurveMapTaylor

/-! # Partial derivatives and their remainders on a product domain -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff Interval

namespace GPFilament.SeedCurve

open PhaseKernel

variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set X} {V : Set P} {f : X × P → Y}

def partialLift {j : ℕ} (v : Fin j → P) : Fin j → X × P :=
  fun i ↦ (0,v i)

def partialJet (S : Set X) (V : Set P) (f : X × P → Y) (j : ℕ) (v : Fin j → P) (x : X × P) : Y :=
  iteratedFDerivWithin ℝ j f (S ×ˢ V) x (partialLift v)

theorem partialJet_smooth (hs : UniqueDiffOn ℝ S) (hv : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (j : ℕ) (v : Fin j → P) :
    ContDiffOn ℝ ∞ (partialJet S V f j v) (S ×ˢ V) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ X × P) Y (partialLift v)).contDiff.comp_contDiffOn
    (iterated_smooth (hs.prod hv) hf j)

theorem partialJet_eq_slice (hs : UniqueDiffOn ℝ S) (hv : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) {x : X} (hx : x ∈ S) {p : P} (hp : p ∈ V)
    (j : ℕ) (v : Fin j → P) :
    partialJet S V f j v (x,p) = iteratedFDerivWithin ℝ j (fun q ↦ f (x,q)) V p v := by
  let A := freezeLeft (J := P) x
  have H := affine_iterated A (hs.prod hv.uniqueDiffOn) hv.uniqueDiffOn
    (fun q hq ↦ ⟨hx,hq⟩) hp (hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
  exact (congrArg (fun D : P [×j]→L[ℝ] Y ↦ D v) H).symm

private theorem directional_jetBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → Y} {n : ℕ} {C : ℝ} (hu : UniqueDiffOn ℝ U)
    (hg : JetBound (n+1) U g C) (v : E) :
    JetBound n U (fun x ↦ fderivWithin ℝ g U x v) (‖v‖*C) := by
  let A := ContinuousLinearMap.apply ℝ Y v
  have hA : ‖A‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun D ↦ by
    simpa [A, mul_comm] using D.le_opNorm v
  have hJ : JetBound n U (fderivWithin ℝ g U) C := by
    refine ⟨hg.nonneg, hg.smooth.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞), ?_⟩
    intro i hi x hx
    rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
    exact hg.bound _ (by omega) x hx
  exact (hJ.clm A hu).mono (mul_le_mul_of_nonneg_right hA hg.nonneg)

theorem partialJet_bound (hs : UniqueDiffOn ℝ S) (hv : UniqueDiffOn ℝ V)
    {m j : ℕ} {C : ℝ} (hf : JetBound (m+j) (S ×ˢ V) f C) (v : Fin j → P) :
    JetBound m (S ×ˢ V) (partialJet S V f j v) (C * ∏ i, ‖v i‖) := by
  induction j generalizing m with
  | zero =>
    simp only [Fin.prod_univ_zero, mul_one]
    exact (hf.of_le_order (by omega : m ≤ m+0)).congr (fun x _ ↦ iteratedFDerivWithin_zero_apply ..)
  | succ j ih =>
    let U := S ×ˢ V
    let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ X × P) Y (partialLift (Fin.tail v))
    have hu := hs.prod hv
    have HI := ih (m := m+1) (hf.of_le_order (by omega : m+1+j ≤ m+(j+1))) (Fin.tail v)
    have HD := directional_jetBound hu HI ((0,v 0) : X × P)
    refine (HD.congr ?_).mono (le_of_eq ?_)
    · intro x hx
      change partialJet S V f (j+1) v x = fderivWithin ℝ
        (A ∘ iteratedFDerivWithin ℝ j f U) U x (0,v 0)
      have hD := ((iterated_smooth hu hf.smooth j x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
      rw [(A.hasFDerivAt.comp_hasFDerivWithinAt x hD).fderivWithin (hu x hx)]
      change _ = A ((fderivWithin ℝ (iteratedFDerivWithin ℝ j f U) U x) (0,v 0))
      rw [fderivWithin_iteratedFDerivWithin]
      change _ = (iteratedFDerivWithin ℝ (j+1) f U x) (Fin.cons (0,v 0) (partialLift (Fin.tail v)))
      rw [show Fin.cons ((0 : X),v 0) (partialLift (Fin.tail v)) = partialLift v from by
        funext i
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl]
      rfl
    · simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (v 0)),
        Fin.prod_univ_succ (n := j), Fin.tail]
      ring

theorem partialJet_slice_bound (hs : UniqueDiffOn ℝ S) (hv : UniqueDiffOn ℝ V)
    {m j : ℕ} {C : ℝ} (hf : JetBound (m+j) (S ×ˢ V) f C)
    (v : Fin j → P) {p : P} (hp : p ∈ V) :
    JetBound m S (fun x ↦ partialJet S V f j v (x,p)) (C * ∏ i, ‖v i‖) := by
  refine (partialJet_bound hs hv hf v).affine (freezeRight p) (hs.prod hv) hs
    (fun x hx ↦ ⟨hx,hp⟩) ?_
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x, (0 : P))‖ ≤ 1*‖x‖
  simp

theorem partialJet_remainder [CompleteSpace Y] (hS : Convex ℝ S) (hs : UniqueDiffOn ℝ S) (hV : Convex ℝ V)
    (hv : IsOpen V) {m j : ℕ} {C : ℝ} (hf : JetBound (m+(j+2)) (S ×ˢ V) f C)
    {p h : P} (hp : p ∈ V) (hh : p+h ∈ V) (v : Fin j → P) :
    JetBound m S (fun x ↦ partialJet S V f j v (x,p+h) - partialJet S V f j v (x,p) -
      partialJet S V f (j+1) (Fin.cons h v) (x,p)) ((2:ℝ)^m * C * ‖h‖^2 * ∏ i, ‖v i‖) := by
  let W := partialJet S V f (j+2) (Fin.cons h (Fin.cons h v))
  let G (x : X) (τ : ℝ) := (1-τ) • W (x,p+τ • h)
  have hseg (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : p+τ • h ∈ V := by
    have H := hV hp hh (a := 1-τ) (b := τ) (by linarith [hτ.2]) hτ.1 (by ring)
    rwa [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at H
  have hGs : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc (0:ℝ) 1) := by
    have hW := partialJet_smooth hs hv.uniqueDiffOn hf.smooth (j+2) (Fin.cons h (Fin.cons h v))
    refine (contDiff_const.sub contDiff_snd).contDiffOn.smul (hW.comp ?_ ?_)
    · exact (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))).contDiffOn
    · exact fun x hx ↦ ⟨hx.1,hseg x.2 hx.2⟩
  have hG (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      JetBound m S (G · τ) ((2:ℝ)^m * C * ‖h‖^2 * ∏ i, ‖v i‖) := by
    have H := partialJet_slice_bound hs hv.uniqueDiffOn hf (Fin.cons h (Fin.cons h v)) (hseg τ hτ)
    have hA : ‖(1-τ) • (ContinuousLinearMap.id ℝ Y)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      have e : 0 ≤ 1-τ := sub_nonneg.mpr hτ.2
      simpa only [smul_apply, id_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg e, one_mul] using
        mul_le_mul_of_nonneg_right (show 1-τ ≤ 1 by linarith [hτ.1]) (norm_nonneg y)
    refine ((H.clm ((1-τ) • ContinuousLinearMap.id ℝ Y) hs).mono ?_)
    simp only [Fin.prod_univ_succ (n := j+1), Fin.prod_univ_succ (n := j),
      Fin.cons_zero, Fin.cons_succ] at *
    calc
      _ ≤ 1 * (C * (‖h‖ * (‖h‖ * ∏ i, ‖v i‖))) :=
        mul_le_mul_of_nonneg_right hA H.nonneg
      _ ≤ _ := by
        have h₂ : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
        have hC := hf.nonneg
        simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right h₂
          (show 0 ≤ C * (‖h‖ * (‖h‖ * ∏ i, ‖v i‖)) by positivity)
  have gbound := MotionTaylor.interval_jetBound hS hs hGs hG
  refine gbound.congr ?_
  intro x hx
  have hF : ContDiffOn ℝ ∞ (fun q ↦ f (x,q)) V :=
    hf.smooth.comp (freezeLeft (J := P) x).contDiff.contDiffOn (fun q hq ↦ ⟨hx,hq⟩)
  have H := CurveMap.along_second (w := v) hv hF hseg
  simp only [CurveMap.along, one_smul, zero_smul, add_zero] at H
  simp_rw [partialJet_eq_slice hs hv hf.smooth hx hh, partialJet_eq_slice hs hv hf.smooth hx hp,
    iteratedFDerivWithin_of_isOpen _ hv hh, iteratedFDerivWithin_of_isOpen _ hv hp]
  rw [H]
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [uIcc_of_le zero_le_one] at hτ
  change _ = (1-τ) • partialJet S V f (j+2) (Fin.cons h (Fin.cons h v)) (x,p+τ • h)
  rw [partialJet_eq_slice hs hv hf.smooth hx (hseg τ hτ), iteratedFDerivWithin_of_isOpen _ hv (hseg τ hτ)]

end GPFilament.SeedCurve
