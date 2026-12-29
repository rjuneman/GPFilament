/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepLinear
public import GPFilament.Approximation.Modulation
import GPFilament.Approximation.MotionFamilyModel
import GPFilament.Curve.Corrected

/-! # Converting the forced curve solver to estimates on a slow slab -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveMap CurveStep MotionFamily ModulationTime PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "State" => ℝ² × ℝ

/-- The state of an element of the graph path space. -/
def state {L T : ℝ} (z : graphSpace L T) (s t : ℝ) : State :=
  split ((z.1 : ℝ → ℝ → StateValue) s t)

theorem state_split {L T : ℝ} (z : graphSpace L T) (s t : ℝ) :
    state z s t = (graphOf z t s,meanOf z t) := split_graph z s t

theorem state_smooth {L T : ℝ} (z : graphSpace L T) : SmoothState L T (state z) := by
  refine ⟨split.contDiff.comp_contDiffOn (pathSpace.smooth z.1),fun t _ ↦ ⟨?_,?_⟩⟩
  · intro s
    exact congrArg split ((pathSpace.smooth_space z.1 t).periodic s)
  · intro s
    simp only [state_split]

theorem state_sub {L T : ℝ} (z z' : graphSpace L T) :
    state (z-z') = state z - state z' := by
  funext s t
  exact map_sub split _ _

theorem state_rate {L T : ℝ} (hT : 0 < T) (z : graphSpace L T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (s : ℝ) :
    derivWithin (state z s) (Icc 0 T) t = rateOf z t s := by
  have H := ((time_slice (state_smooth z).smooth s).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have h₁ := (fst ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t H
  have h₂ := (snd ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t H
  have H₁ := (h₁.derivWithin (uniqueDiffOn_Icc hT t ht)).symm
  have H₂ := (h₂.derivWithin (uniqueDiffOn_Icc hT t ht)).symm
  change (derivWithin (state z s) (Icc 0 T) t).1 =
    derivWithin (fun x ↦ (state z s x).1) (Icc 0 T) t at H₁
  change (derivWithin (state z s) (Icc 0 T) t).2 =
    derivWithin (fun x ↦ (state z s x).2) (Icc 0 T) t at H₂
  exact Prod.ext (by simpa only [state_split,rateOf] using H₁)
    (by simpa only [state_split,rateOf] using H₂)

theorem state_jet_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n (z : graphSpace L T),
      JetBound n (Slab T) (uncurry (state z)) (C n * graphSeminorm (L := L) Fact.out hT n z) := by
  obtain ⟨A,hA,hMix⟩ := norm_mixedDeriv_le_pathNorm (E := StateValue) (L := L) Fact.out hT
  let C (n : ℕ) := ‖split.toContinuousLinearMap‖ * (2:ℝ)^n * A
  refine ⟨C,fun _ ↦ by unfold C; positivity,?_⟩
  intro n z
  have h : Bounds 1 n z (A * graphSeminorm Fact.out hT n z) := by
    intro i j hij s t _
    rw [one_pow,mul_one]
    exact (hMix i j z.1 s t).trans
      (mul_le_mul_of_nonneg_left ((isGraded_path Fact.out hT).mono (by omega) z.1) hA.le)
  have H := fastMixed_jetBound (j := 0) (a := 0) (k := n) hT zero_lt_one h (by omega)
  have H' := H.clm split.toContinuousLinearMap (slab_unique hT zero_lt_one)
  have hRate : ‖split.toContinuousLinearMap‖ * ((2:ℝ)^n * (A * graphSeminorm Fact.out hT n z)) =
      C n * graphSeminorm Fact.out hT n z := by dsimp [C]; ring
  rw [hRate] at H'
  have he : split.toContinuousLinearMap ∘ fastMixed 1 0 0 z = uncurry (state z) := by
    funext x
    change split (fastMixed 1 0 0 z x) = split ((z : ℝ → ℝ → StateValue) x.1 x.2)
    simp only [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,div_one]
  rw [he] at H'
  simpa only [slab,one_mul] using H'

theorem packed_seminorm_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) (n : ℕ) :
    ∃ C ≥ 0, ∀ {f : ℝ → ℝ → State} (hf : SmoothState L T f) {B : ℝ},
      JetBound (40+20*n) (Slab T) (uncurry f) B →
      graphSeminorm Fact.out hT n hf.packed ≤ C * B := by
  let D := ‖split.symm.toContinuousLinearMap‖
  let C := ((pathIndices (40+20*n)).card * √L) * D
  refine ⟨C,by dsimp [C,D]; positivity,?_⟩
  intro f hf B hF
  let z := hf.packed
  have H := hF.clm split.symm.toContinuousLinearMap (unique hT)
  have He : JetBound (40+20*n) (slab T 1) (fastMixed 1 0 0 z) (D * B) := by
    have H' := H.congr (g := fun x ↦ (z : ℝ → ℝ → StateValue) x.1 x.2)
      (fun x hx ↦ ofPath_apply (hs := hf.smooth) (hf := hf.periodic) x.1 hx.2)
    have he : fastMixed 1 0 0 z = fun x ↦ (z : ℝ → ℝ → StateValue) x.1 x.2 := by
      funext x
      simp only [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,div_one]
    rw [he]
    simpa only [slab,one_mul,D] using H' 
  have HJ : ‖jetMap hT zero_lt_one (40+20*n) z‖ ≤ D * B :=
    norm_jetMap_le hT zero_lt_one He.nonneg
      (fun k hk x hx ↦ He.bound k hk x ⟨mem_univ _,hx.2⟩)
  have hZ := (jetMap_bounds hT zero_lt_one (40+20*n) z).mono zero_le_one HJ
  exact ((Bounds.graph hT hZ).trans_eq (by dsimp [C]; ring))

theorem small_graph_of_jet {L T r B : ℝ} {u : ℝ → ℝ → State}
    (hT : 0 < T) (hu : SmoothState L T u) (hB : B < r)
    (hJ : JetBound 3 (Slab T) (uncurry u) B) :
    IsGraphFamily L r (Icc 0 T) u := by
  intro t ht
  refine ⟨(hu.periodic t ht).1,(hu.periodic t ht).2,fun s i hi ↦ ?_⟩
  exact (slice_bound (uniqueDiffOn_Icc hT) (family_of_jet hJ) ht hi s).trans_lt hB

theorem chartDefect_slow_eq {L T δ d : ℝ} [Fact (0 < L)] {b : ℝ → Background}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {Φ : graphSpace L T → graphSpace L T × initialSpace L} {r : ℝ} {hT : 0 < T}
    (hΦ : IsCurveMap hT 𝔾 δ d r b Φ) {z : graphSpace L T}
    (hz : graphSeminorm Fact.out hT 0 z ≤ r)
    (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    chartDefect L 1 δ d T 𝔾 b (state z) g lam 0 s t = state (Φ z).1 s t := by
  have hstate (z : graphSpace L T) :
      Continuous (state z · t) ∧ Periodic (state z · t) L :=
    ⟨split.continuous.comp (pathSpace.smooth_space z.1 t).smooth.continuous,
      (state_smooth z).periodic t ht |>.1⟩
  have hrate (x : ℝ) : state (graphRate hT z) x t = rateOf z t x := by
    rw [← state_rate hT z ht x]
    have H := ((pathSpace.smooth_time z.1 x).differentiableOn (by simp) _ ht).hasDerivWithinAt
    exact ((split.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t H).derivWithin
      (uniqueDiffOn_Icc hT t ht)).symm
  have hrate' : rateOf z t = (state (graphRate hT z) · t) := funext fun x ↦ (hrate x).symm
  have he : (fun x ↦ (graphOf (Φ z).1 t x,meanOf (Φ z).1 t)) =
      (state (Φ z).1 · t) := funext fun x ↦ (state_split (Φ z).1 x t).symm
  have hp := congrArg (fun f : C(AddCircle L, State) ↦ f (s : AddCircle L)) ((hΦ z hz).2 t ht)
  rw [hrate',he,add_apply,
    toCircle_apply (hstate (graphRate hT z)).1 (hstate (graphRate hT z)).2,
    toCircle_apply (hstate (Φ z).1).1 (hstate (Φ z).1).2, hrate] at hp
  have hF (Γ : ℝ → EuclideanSpace ℝ (Fin 3)) : chartForcing L (lam t) (b t) Γ 0 s = 0 := by
    have H : ∀ x, constantSpeedLift L (lam t) Γ 0 x = 0 := by
      intro x
      simp [constantSpeedLift,liftComponent,meanPrimitive,circleMean]
    simp [chartForcing,H,circleMean]
  have hgrad (x : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x = 0 := gradient_const x 0
  unfold chartDefect
  simp only [inv_one,one_smul,one_mul,Pi.zero_apply,mul_zero,phaseForcing,hgrad,inner_zero_left,
    zero_smul,sub_zero,state_split,state_rate hT z ht]
  rw [show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) = 0 from rfl, hF,sub_zero]
  apply sub_eq_of_eq_add
  simpa only [state_split,jetOf,add_comm] using hp

end GPFilament.SeedCurve
