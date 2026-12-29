/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.CircleMaps
public import GPFilament.Analysis.Paths
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Translates of a path in the sup norm -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

noncomputable section

namespace GPFilament

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L T : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
/-- The functions bounded by `R` with Lipschitz constant at most `R` form a compact set. -/
theorem isCompact_lipschitz_ball [FiniteDimensional ℝ E] [Fact (0 < L)] (R : NNReal) :
    IsCompact {u : C(AddCircle L, E) | (∀ x, ‖u x‖ ≤ R) ∧ LipschitzWith R u} := by
  let S : Set C(AddCircle L, E) := {u | (∀ x, ‖u x‖ ≤ R) ∧ LipschitzWith R u}
  refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
  · have he : ContinuousMap.toFun '' S =
        (Set.univ.pi fun _ : AddCircle L => Metric.closedBall (0 : E) R) ∩
          {u : AddCircle L → E | LipschitzWith R u} := by
      ext f
      constructor
      · rintro ⟨u, ⟨hu, hlu⟩, rfl⟩
        exact ⟨fun x _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hu x, hlu⟩
      · rintro ⟨hf, hlf⟩
        exact ⟨⟨f, hlf.continuous⟩, ⟨fun x => by
          simpa [Metric.mem_closedBall, dist_zero_right] using hf x (mem_univ x), hlf⟩, rfl⟩
    rw [he]
    exact (isCompact_univ_pi fun _ => isCompact_closedBall _ _).inter_right
      (isClosed_setOfPred_lipschitzWith R)
  · exact (LipschitzWith.uniformEquicontinuous (fun u : S => (u : C(AddCircle L, E))) R
      (fun u => u.property.2)).equicontinuous

/-- The curve of spatial translates of a path. -/
def translatedPath (z : pathSpace L T E) (x : ℝ × ℝ) : C(AddCircle L, E) :=
  translateCircle x.1 (toCircle L ((z : ℝ → ℝ → E) · x.2))

omit [Fact (0 < L)] in
theorem translatedPath_apply (z : pathSpace L T E) (x : ℝ × ℝ) (s : ℝ) :
    translatedPath z x (s : AddCircle L) = (z : ℝ → ℝ → E) (s + x.1) x.2 := by
  rw [translatedPath, translateCircle_apply, ← AddCircle.coe_add]
  exact toCircle_apply (pathSpace.smooth_space z x.2).smooth.continuous (pathSpace.periodic z x.2) _

theorem translatedPath_norm_le (z : pathSpace L T E) (x : ℝ × ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ s, ‖(z : ℝ → ℝ → E) s x.2‖ ≤ B) : ‖translatedPath z x‖ ≤ B := by
  refine (ContinuousMap.norm_le _ hB).mpr fun a => ?_
  obtain ⟨s, _, rfl⟩ := AddCircle.eq_coe_Ico a
  exact (translatedPath_apply z x s).symm ▸ hz (s + x.1)

/-- The two columns of the derivative of the curve of translates. -/
def translateDifferential : (C(AddCircle L, E) × C(AddCircle L, E)) →L[ℝ]
    ((ℝ × ℝ) →L[ℝ] C(AddCircle L, E)) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) C(AddCircle L, E)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).coprod
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) C(AddCircle L, E)
      (ContinuousLinearMap.snd ℝ ℝ ℝ))

omit [Fact (0 < L)] in
theorem translateDifferential_apply (u v : C(AddCircle L, E)) (d : ℝ × ℝ) :
    translateDifferential (u, v) d = d.1 • u + d.2 • v := rfl

omit [Fact (0 < L)] in
private theorem translate_remainder (hT : 0 < T) (z : pathSpace L T E)
    {x : ℝ × ℝ} (hx : x.2 ∈ Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {y : ℝ × ℝ}, y.2 ∈ Icc 0 T → ‖y - x‖ < r → ∀ s ∈ Icc 0 L,
      ‖(z : ℝ → ℝ → E) (s + y.1) y.2 - (z : ℝ → ℝ → E) (s + x.1) x.2 -
        pathDifferential ((pathSpace.derivSpace hT z : ℝ → ℝ → E) (s + x.1) x.2,
          (pathSpace.derivTime hT z : ℝ → ℝ → E) (s + x.1) x.2) (y - x)‖ ≤ ε * ‖y - x‖ := by
  let D : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  let B : Set (ℝ × ℝ) := Icc (x.1 - 1) (x.1 + L + 1) ×ˢ Icc 0 T
  let f := uncurry (z : ℝ → ℝ → E)
  let df := fderivWithin ℝ f D
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hBD : B ⊆ D := fun p hp => ⟨mem_univ _, hp.2⟩
  have hcont : ContinuousOn df B :=
    ((pathSpace.smooth z).continuousOn_fderivWithin hD (by simp)).mono hBD
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc : IsCompact B).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun {y} hy hxy s hs => ?_⟩
  let a := (s + x.1, x.2)
  let b := (s + y.1, y.2)
  have hab : b - a = y - x := by ext <;> simp [a, b]
  have ha : a ∈ B := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx⟩
  have hcoord : |y.1 - x.1| < 1 :=
    (le_max_left _ _ : ‖y.1 - x.1‖ ≤ ‖y - x‖).trans_lt (hxy.trans_le (min_le_left _ _))
  have hb : b ∈ B := by
    have hl := (abs_lt.mp hcoord).1
    have hr := (abs_lt.mp hcoord).2
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hy⟩
  have hc : Convex ℝ (B ∩ Metric.ball a δ) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_ball _ _)
  have hF p (hp : p ∈ B ∩ Metric.ball a δ) :
      HasFDerivWithinAt f (df p) (B ∩ Metric.ball a δ) p :=
    (((pathSpace.smooth z) p (hBD hp.1)).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono
      (inter_subset_left.trans hBD)
  have hbound p (hp : p ∈ B ∩ Metric.ball a δ) : ‖df p - df a‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hδ' p hp.1 a ha (Metric.mem_ball.mp hp.2)).le
  have hb' : b ∈ B ∩ Metric.ball a δ := ⟨hb, by
    rw [Metric.mem_ball, dist_eq_norm, hab]
    exact hxy.trans_le (min_le_right _ _)⟩
  have he := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hF hbound
    ⟨ha, Metric.mem_ball_self hδ⟩ hb'
  have hdf := (path_hasFDeriv hT z (s := s + x.1) hx).fderivWithin (hD a (hBD ha))
  change df a = _ at hdf
  rw [hdf, hab] at he
  exact he

theorem hasFDerivWithinAt_translatedPath (hT : 0 < T) (z : pathSpace L T E)
    {x : ℝ × ℝ} (hx : x.2 ∈ Icc 0 T) :
    HasFDerivWithinAt (translatedPath z)
      (translateDifferential (translatedPath (pathSpace.derivSpace hT z) x,
        translatedPath (pathSpace.derivTime hT z) x)) (univ ×ˢ Icc 0 T) x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := translate_remainder hT z hx hε
  have hM : Metric.ball x r ∈ 𝓝[univ ×ˢ Icc 0 T] x :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hM, self_mem_nhdsWithin] with y hy hy'
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun a => ?_
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico a
  simpa [sub_apply, translateDifferential_apply, add_apply, smul_apply, translatedPath_apply, pathDifferential] using
    h hy'.2 (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hy) s (Ico_subset_Icc_self hs)

/-- Translation of a smooth periodic path is smooth as a curve in the sup norm. -/
theorem contDiffOn_translatedPath (hT : 0 < T) (z : pathSpace L T E) :
    ContDiffOn ℝ ∞ (translatedPath z) (univ ×ˢ Icc 0 T) := by
  have hD : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc 0 T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  rw [contDiffOn_infty]
  suffices h : ∀ n : ℕ, ∀ z : pathSpace L T E, ContDiffOn ℝ n (translatedPath z) (univ ×ˢ Icc 0 T) by
    exact fun n => h n z
  intro n
  induction n with
  | zero =>
    intro z
    exact contDiffOn_zero.mpr fun _ hx => (hasFDerivWithinAt_translatedPath hT z hx.2).continuousWithinAt
  | succ n ih =>
    intro z
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hD]
    refine ⟨fun _ hx => (hasFDerivWithinAt_translatedPath hT z hx.2).differentiableWithinAt, by simp, ?_⟩
    exact ((translateDifferential :
      (C(AddCircle L, E) × C(AddCircle L, E)) →L[ℝ] (ℝ × ℝ →L[ℝ] C(AddCircle L, E))).contDiff.comp_contDiffOn
      ((ih (pathSpace.derivSpace hT z)).prodMk (ih (pathSpace.derivTime hT z)))).congr
      (fun x hx => by
        change fderivWithin ℝ (translatedPath z) _ x = _
        exact (hasFDerivWithinAt_translatedPath hT z hx.2).fderivWithin (hD x hx))

end GPFilament
