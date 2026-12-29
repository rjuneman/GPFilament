/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Jets
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # Taylor series in a single seminorm grade -/

@[expose] public noncomputable section

open Set Filter Asymptotics
open scoped Topology ContDiff

namespace GPFilament.SeedCurve

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- View the underlying module with one of its seminorms. -/
def PathGrade (_ : Seminorm ℝ X) := X

instance (p : Seminorm ℝ X) [h : Fact (∀ x, p x = 0 → x = 0)] :
    NormedAddCommGroup (PathGrade p) := by
  letI : SeminormedAddCommGroup (PathGrade p) := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact NormedAddCommGroup.ofSeparation (fun x hx ↦ h.out x hx)

instance (p : Seminorm ℝ X) [Fact (∀ x, p x = 0 → x = 0)] : Module ℝ (PathGrade p) :=
  show Module ℝ X from inferInstance

instance (p : Seminorm ℝ X) [Fact (∀ x, p x = 0 → x = 0)] : NormedSpace ℝ (PathGrade p) where
  norm_smul_le a x := le_of_eq (map_smul_eq_mul p a (x : X))

def intoGrade (p : Seminorm ℝ X) [Fact (∀ x, p x = 0 → x = 0)] : X →ₗ[ℝ] PathGrade p where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_intoGrade (p : Seminorm ℝ X) [Fact (∀ x, p x = 0 → x = 0)] (x : X) :
    ‖intoGrade p x‖ = p x := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {N : ℕ → Seminorm ℝ X} {V : Set P} {z : P → X} {J : NashMoser.JetSeq P X}

theorem hasFDerivWithinAt_of_quadratic {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y ∈ S, ‖f y - f x - A (y-x)‖ ≤ C * ‖y-x‖ ^ 2) :
    HasFDerivWithinAt f A S x := by
  apply HasFDerivWithinAt.of_isLittleO
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  have hball : Metric.ball x (ε/(C+1)) ∈ 𝓝[S] x :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (div_pos hε (by positivity)))
  filter_upwards [hball, self_mem_nhdsWithin] with y hy hyS
  have hh : C * ‖y-x‖ ≤ ε := by
    have H := (lt_div_iff₀ (by positivity : 0 < C+1)).mp
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
    nlinarith [norm_nonneg (y-x)]
  exact (h y hyS).trans (by simpa only [pow_two, mul_assoc] using
    (mul_le_mul_of_nonneg_right hh (norm_nonneg (y-x))))

/-- A bound for the Taylor remainder from a bound on the derivative's derivative. -/
theorem quadratic_of_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : Convex ℝ S) {f : E → F} {A : E → E →L[ℝ] F}
    {B : E → E →L[ℝ] (E →L[ℝ] F)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (A x) S x)
    (hA : ∀ x ∈ S, HasFDerivWithinAt A (B x) S x)
    (hb : ∀ x ∈ S, ‖B x‖ ≤ C) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - A x (y-x)‖ ≤ C * ‖y-x‖ ^ 2 := by
  let U := S ∩ Metric.closedBall x ‖y-x‖
  have hU : Convex ℝ U := hS.inter (convex_closedBall _ _)
  have hxU : x ∈ U := ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hyU : y ∈ U := ⟨hy, by simp [dist_eq_norm]⟩
  have hder (v : E) (hv : v ∈ U) :
      HasFDerivWithinAt (fun v ↦ f v - A x v) (A v - A x) U v :=
    ((hf v hv.1).mono inter_subset_left).sub (A x).hasFDerivWithinAt
  have hbd (v : E) (hv : v ∈ U) : ‖A v - A x‖ ≤ C * ‖y-x‖ :=
    (hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hA hb hx hv.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hv.2) hC)
  have H := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hxU hyU
  have he : f y - A x y - (f x - A x x) = f y - f x - A x (y-x) := by
    rw [map_sub]
    abel
  rw [he] at H
  simpa only [pow_two, mul_assoc] using H

variable (n : ℕ) [Fact (∀ x, N n x = 0 → x = 0)]

def gradeSeries (H : NashMoser.GradeJetOn N V z J) :
    P → FormalMultilinearSeries ℝ P (PathGrade (N n)) := by
  classical
  exact fun x j ↦ if hx : x ∈ V then
    let h := (H.2 n j x hx).1
    ((intoGrade (N n)).compMultilinearMap (J j x)).mkContinuous
      h.choose (fun v ↦ h.choose_spec.2 v)
  else 0

private theorem gradeSeries_apply (H : NashMoser.GradeJetOn N V z J)
    (j : ℕ) {x : P} (hx : x ∈ V) (v : Fin j → P) :
    gradeSeries n H x j v = intoGrade (N n) (J j x v) := by
  rw [gradeSeries, dite_eq_left hx]
  rfl

theorem gradeJet_taylor (H : NashMoser.GradeJetOn N V z J) :
    HasFTaylorSeriesUpToOn (𝕜 := ℝ) ∞ (intoGrade (N n) ∘ z) (gradeSeries n H) V := by
  have hd (j : ℕ) (x : P) (hx : x ∈ V) :
      HasFDerivWithinAt (fun y ↦ gradeSeries n H y j)
        (gradeSeries n H x (j+1)).curryLeft V x := by
    apply HasFDerivWithinAt.of_isLittleO
    refine isLittleO_iff.mpr fun ε hε ↦ ?_
    obtain ⟨t,ht,hr⟩ := (H.2 n j x hx).2 ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x ht), self_mem_nhdsWithin]
      with y hyt hy
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [sub_apply, ContinuousMultilinearMap.curryLeft_apply, gradeSeries_apply n H _ hy,
      gradeSeries_apply n H _ hx, ← map_sub, norm_intoGrade]
    have hxy : x + (y-x) = y := by abel
    have hmem : x + (y-x) ∈ V := by rwa [hxy]
    simpa only [hxy] using hr (y-x) (by simpa [dist_eq_norm] using hyt) hmem v
  refine ⟨?_, fun j _ x hx ↦ hd j x hx, fun j _ x hx ↦ (hd j x hx).continuousWithinAt⟩
  intro x hx
  change gradeSeries n H x 0 0 = intoGrade (N n) (z x)
  rw [show (0 : Fin 0 → P) = ![] from Subsingleton.elim _ _]
  rw [gradeSeries_apply n H 0 hx, H.1 x hx]

theorem gradeJet_contDiffOn (H : NashMoser.GradeJetOn N V z J) :
    ContDiffOn ℝ ∞ (intoGrade (N n) ∘ z) V :=
  (gradeJet_taylor n H).contDiffOn

theorem gradeJet_bound (H : NashMoser.GradeJetOn N V z J) (hV : UniqueDiffOn ℝ V)
    {l k : ℕ} (hn : n ≤ l) {B : ℝ} (hB : 0 ≤ B)
    (hb : NashMoser.JetBudget N V J l k B) {j : ℕ} (hj : j ≤ k) {p : P} (hp : p ∈ V) :
    ‖iteratedFDerivWithin ℝ j (intoGrade (N n) ∘ z) V p‖ ≤ B := by
  rw [← (gradeJet_taylor n H).eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hV hp]
  exact ContinuousMultilinearMap.opNorm_le_bound hB fun v ↦ by
    rw [gradeSeries_apply n H j hp, norm_intoGrade]
    exact hb n hn j hj p hp v

end GPFilament.SeedCurve
