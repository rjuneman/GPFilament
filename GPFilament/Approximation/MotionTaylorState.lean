/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionTaylorLift
public import GPFilament.Curve.FieldData
import GPFilament.Curve.FieldChart
import GPFilament.Curve.CoordinateCompactness

/-! # Bounds for the state and background in the space of circle fields -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff NNReal

namespace GPFilament.MotionTaylor

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P E : Type} {X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {L : ℝ} [Fact (0 < L)] {K : Set P}

theorem jet_pi {I : Type*} [Fintype I] {S : Set X} {n : ℕ} {B : ℝ} {f : I → X → E}
    (hu : UniqueDiffOn ℝ S) (hB : 0 ≤ B) (hf : ∀ i, JetBound n S (f i) B) :
    JetBound n S (fun x i ↦ f i x) B := by
  let F (x : X) (i : I) := f i x
  have hs : ContDiffOn ℝ ∞ F S := contDiffOn_pi.mpr fun i ↦ (hf i).smooth
  refine ⟨hB,hs,?_⟩
  intro j hj x hx
  refine ContinuousMultilinearMap.opNorm_le_bound hB (fun v ↦ ?_)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))]
  intro i
  let A : (I → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have H := A.iteratedFDerivWithin_comp_left (hs x hx) hu hx (by simp : (j:ℕ∞ω) ≤ ∞)
  have he := congrArg (fun M : X [×j]→L[ℝ] E ↦ M v) H
  change iteratedFDerivWithin ℝ j (f i) S x v = (iteratedFDerivWithin ℝ j (fun x i ↦ f i x) S x v) i at he
  rw [← he]
  exact ContinuousMultilinearMap.le_of_opNorm_le ((hf i).bound j hj x hx) _

theorem jet_clm {S : Set X} {f : X → E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {B : ℝ} (hu : UniqueDiffOn ℝ S) (h : JetBound n S f B)
    (A : E →L[ℝ] F) (hA : ‖A‖ ≤ 1) : JetBound n S (A ∘ f) B :=
  (h.clm A hu).mono (mul_le_of_le_one_left h.nonneg hA)

def stateFamily (f : ℝ → P → ℝ² × ℝ) (x : ℝ × P) : StateJet :=
  stateJet (fun t ↦ (f t x.2).1) (f x.1 x.2).2 x.1

theorem spatial_iterated {f : ℝ → P → E} {n i : ℕ} {B : ℝ}
    (hu : UniqueDiffOn ℝ K) (h : JetBound (n+i) (Domain K) (uncurry f) B) :
    JetBound n (Domain K) (uncurry fun s v ↦ iteratedDeriv i (f · v) s) B := by
  induction i generalizing n with
  | zero => simpa only [iteratedDeriv_zero,Nat.add_zero] using h
  | succ i ih =>
    rw [show n+(i+1)=n+1+i by omega] at h
    simpa only [iteratedDeriv_succ] using spatial_jetBound hu (ih (n := n+1) h)

theorem stateFamily_bound {f : ℝ → P → ℝ² × ℝ} {n : ℕ} {B : ℝ}
    (hu : UniqueDiffOn ℝ K) (h : JetBound (n+8) (Domain K) (uncurry f) B) :
    JetBound n (Domain K) (stateFamily f) B := by
  have hs : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hu
  let A := ContinuousLinearMap.fst ℝ ℝ² ℝ
  let D := ContinuousLinearMap.snd ℝ ℝ² ℝ
  have hfst : JetBound (n+8) (Domain K) (uncurry fun s v ↦ (f s v).1) B :=
    jet_clm hs h A (ContinuousLinearMap.norm_fst_le ℝ ℝ² ℝ)
  have hsnd : JetBound (n+8) (Domain K) (uncurry fun s v ↦ (f s v).2) B :=
    jet_clm hs h D (ContinuousLinearMap.norm_snd_le ℝ ℝ² ℝ)
  have hpi (i : Fin 9) := spatial_iterated (f := fun s v ↦ (f s v).1) (n := n) (i := (i:ℕ))
    hu (hfst.of_le_order (show n+(i:ℕ) ≤ n+8 by omega))
  exact ((jet_pi hs h.nonneg hpi).pair (hsnd.of_le_order (show n ≤ n+8 by omega)) hs).mono (max_le le_rfl le_rfl)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [Fact (0 < L)] in
theorem stateFamily_periodic {f : ℝ → P → ℝ² × ℝ}
    (hp : PeriodicFamily L K (uncurry f)) : PeriodicFamily L K (stateFamily f) := by
  intro v hv s
  change stateFamily f (s+L,v) = stateFamily f (s,v)
  apply Prod.ext
  · funext i
    exact FieldChart.iterated_periodic (fun t ↦ congrArg Prod.fst (hp v hv t)) i s
  · change (f (s+L) v).2 = (f s v).2
    exact congrArg Prod.snd (hp v hv s)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [Fact (0 < L)] in
theorem backgroundFamily_periodic {𝔞 δ c : ℝ} {b : P → Background}
    (hb : ∀ v ∈ K, (b v).IsSmooth L 𝔞) :
    PeriodicFamily L K (fun x ↦ backgroundJet (b x.2) δ c x.1) :=
  fun v hv s ↦ congrArg Prod.snd (FieldChart.input_periodic (hb v hv)
    (f := fun _ ↦ (0:ℝ²)) (fun _ ↦ rfl) 0 δ c s)

omit [Fact (0 < L)] in
theorem circleFamily_translate {f : ℝ × P → E} (hs : ContDiffOn ℝ ∞ f (Domain K)) (hp : PeriodicFamily L K f)
    {x : ℝ × P} (hx : x ∈ Domain K) :
    circleFamily L f x = translateCircle x.1 (toCircle L (fun t ↦ f (t,x.2))) := by
  rw [translateCircle_toCircle (slice_smooth hs hx.2).continuous (hp _ hx.2)]
  rfl

theorem circleFamily_compact {f : ℝ × P → E} {B : ℝ}
    (hu : UniqueDiffOn ℝ K) (h : JetBound 1 (Domain K) f B) (hp : PeriodicFamily L K f)
    {x : ℝ × P} (hx : x ∈ Domain K) :
    (∀ y : AddCircle L, ‖circleFamily L f x y‖ ≤ B) ∧
      LipschitzWith ⟨B,h.nonneg⟩ (circleFamily L f x) := by
  constructor
  · intro y
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico y
    rw [circleFamily_apply h.smooth.continuousOn hp hx]
    simpa only [norm_iteratedFDerivWithin_zero] using h.bound 0 (by decide) _ (shift_mem t hx)
  · let g (t : ℝ) := f (shift t x)
    have hB := spatial_jetBound (N := 0) hu (f := curry f) h
    have hg : IsSmoothPeriodic L g := by
      exact ⟨(slice_smooth h.smooth hx.2).comp (contDiff_id.add contDiff_const),
        fun s ↦ by simpa only [g,shift,add_right_comm] using hp x.2 hx.2 (s+x.1)⟩
    exact Coordinate.lipschitz_circle_of_deriv (B := ⟨B,h.nonneg⟩) hg (fun s ↦ by
      rw [show deriv g s = deriv (fun a ↦ f (a,x.2)) (s+x.1) from deriv_comp_add_const (fun a ↦ f (a,x.2)) x.1 s]
      change ‖deriv (fun a ↦ f (a,x.2)) (s+x.1)‖ ≤ B
      simpa only [norm_iteratedFDerivWithin_zero,uncurry,curry,shift] using hB.bound 0 le_rfl _ (shift_mem s hx))

theorem stateJet_add {f g : ℝ → ℝ²} {β γ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    stateJet (f+g) (β+γ) s = stateJet f β s + stateJet g γ s := by
  apply Prod.ext
  · funext i
    exact iteratedDeriv_add (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
  · rfl

theorem stateJet_smul {f : ℝ → ℝ²} {β : ℝ} (hf : ContDiff ℝ ∞ f) (r s : ℝ) :
    stateJet (r • f) (r*β) s = r • stateJet f β s := by
  apply Prod.ext
  · funext i
    exact iteratedDeriv_const_smul (hf.contDiffAt.of_le (by simp)) r
  · rfl

theorem state_small {f : ℝ → P → ℝ² × ℝ} (hs : ContDiffOn ℝ ∞ (uncurry f) (Domain K))
    {ρ : ℝ} (hf : ∀ v ∈ K, ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · v) s‖ < ρ) (r : ℝ)
    (hr : |r| ≤ 1) {v : P} (hv : v ∈ K) :
    (∀ s i, i ≤ 3 → ‖iteratedDeriv i (r • fun t ↦ (f t v).1) s‖ < ρ) ∧ |r*(f 0 v).2| < ρ := by
  have h₀ : ContDiff ℝ ∞ (f · v) := slice_smooth hs hv
  have hg : ContDiff ℝ ∞ (fun t ↦ (f t v).1) := contDiff_fst.comp h₀
  constructor
  · intro s i hi
    have H : iteratedDeriv i (fun t ↦ (f t v).1) s = (iteratedDeriv i (f · v) s).1 := by
      let A := ContinuousLinearMap.fst ℝ ℝ² ℝ
      change iteratedDeriv i (A ∘ (f · v)) s = A (iteratedDeriv i (f · v) s)
      unfold iteratedDeriv
      rw [A.iteratedFDeriv_comp_left (h₀.contDiffAt.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)) le_rfl]
      rfl
    rw [iteratedDeriv_const_smul (hg.contDiffAt.of_le (by simp)),H,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt
      ((norm_fst_le (iteratedDeriv i (f · v) s)).trans_lt (hf v hv s i hi))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans_lt
      ((norm_snd_le (f 0 v)).trans_lt (by simpa only [iteratedDeriv_zero] using hf v hv 0 0 (by decide)))

end GPFilament.MotionTaylor
