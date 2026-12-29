/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilySolveOperator

/-! # Admissible interpolation between data, with a uniform low-slice bound -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveStep PhaseKernel ModulationTime

local notation "State" => CurveStep.State

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set P} {L T a B : ℝ} {F : ℝ → ℝ × P → State} {g : ℝ → P → State}

/-- The endpoint of the interpolation after amplifying a family of size `B`. -/
def scaleEndpoint (a B : ℝ) : ℝ := min 1 (B/a)

theorem scaleEndpoint_mem (ha : 0 < a) (hB : 0 ≤ B) :
    scaleEndpoint a B ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg hB ha.le), min_le_left _ _⟩

theorem scaleEndpoint_le (a B : ℝ) : scaleEndpoint a B ≤ B/a := min_le_right _ _

theorem scaleEndpoint_pos (ha : 0 < a) (hB : 0 < B) : 0 < scaleEndpoint a B :=
  lt_min zero_lt_one (div_pos hB ha)

theorem scale_abs (hτ : a ∈ scaleInterval) : |a| ≤ 2 := by
  have h : -1 < a ∧ a < 2 := hτ
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem scale_joint (ha : 0 < a) (hB : 0 ≤ B) :
    |(scaleEndpoint a B)⁻¹| * B ≤ a+B := by
  rcases le_total (1 : ℝ) (B/a) with h | h
  · rw [scaleEndpoint,min_eq_left h,inv_one,abs_one,one_mul]
    linarith
  · rw [scaleEndpoint,min_eq_right h,abs_of_nonneg (inv_nonneg.mpr (div_nonneg hB ha.le))]
    by_cases hz : B = 0
    · simp [hz,ha.le]
    · rw [inv_div,div_mul_cancel₀ _ hz]
      linarith

theorem scale_low (ha : 0 < a) (hB : 0 ≤ B) :
    |(scaleEndpoint a B)⁻¹| * min a B ≤ a := by
  rcases le_total (1 : ℝ) (B/a) with h | h
  · rw [scaleEndpoint,min_eq_left h,inv_one,abs_one,one_mul]
    exact min_le_left _ _
  · rw [scaleEndpoint,min_eq_right h,abs_of_nonneg (inv_nonneg.mpr (div_nonneg hB ha.le)),
      min_eq_right ((div_le_iff₀ ha).mp h |>.trans_eq (one_mul a))]
    by_cases hz : B = 0
    · simp [hz,ha.le]
    · rw [inv_div,div_mul_cancel₀ _ hz]

private theorem scale_slice {f : ℝ × ℝ → State} {τ : ℝ} (hT : 0 < T)
    (ha : 0 < a) (hB : 0 ≤ B) (hτ : τ ∈ scaleInterval)
    (hfa : JetBound 520 (Slab T) f a) (hfB : JetBound 520 (Slab T) f B) :
    JetBound 520 (Slab T) (fun x ↦ (τ * (scaleEndpoint a B)⁻¹) • f x) (2*a) := by
  have h : JetBound 520 (Slab T) f (min a B) :=
    ⟨le_min ha.le hB, hfa.smooth, fun j hj x hx ↦ le_min (hfa.bound j hj x hx) (hfB.bound j hj x hx)⟩
  apply (jet_smul_const _ (unique hT) h).mono
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (scale_abs hτ) (scale_low ha hB) (by positivity) (by norm_num)

theorem initialFamily_zero (L T : ℝ) (V : Set P) {a : ℝ} (ha : 0 ≤ a) :
    InitialFamily L T a V 0 := by
  refine ⟨fun _ _ ↦ ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,
    fun n ↦ ⟨0,familyBound_zero V n⟩,fun p hp ↦ ?_⟩
  have h := JetBound.const (N := 520) (S := Slab T) (0 : State)
  exact h.mono (by simpa using ha)

theorem forcingFamily_zero (L T : ℝ) (V : Set P) {a : ℝ} (ha : 0 ≤ a) :
    ForcingFamily L T a V 0 := by
  refine ⟨fun _ _ _ _ ↦ ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,
    fun n ↦ ⟨0,familyBound_zero _ n⟩,fun p hp ↦ ?_⟩
  have h := JetBound.const (N := 520) (S := Slab T) (0 : State)
  exact h.mono (by simpa using ha)

theorem InitialFamily.enlarge (h : InitialFamily L T a V g) (ha : a ≤ B) :
    InitialFamily L T B V g :=
  ⟨h.periodic,h.bounded,fun p hp ↦ (h.small p hp).mono ha⟩

theorem ForcingFamily.enlarge (h : ForcingFamily L T a V F) (ha : a ≤ B) :
    ForcingFamily L T B V F :=
  ⟨h.periodic,h.bounded,fun p hp ↦ (h.small p hp).mono ha⟩

theorem InitialFamily.adjoin (hV : UniqueDiffOn ℝ V) (h : InitialFamily L T a V g) :
    InitialFamily L T a (V ×ˢ scaleInterval) (fun s q ↦ g s q.1) := by
  refine ⟨fun _ hp ↦ h.periodic _ hp.1,fun n ↦ ?_,fun _ hp ↦ h.small _ hp.1⟩
  obtain ⟨C,hC⟩ := h.bounded n
  exact ⟨max 0 C,familyBound_adjoin hV (le_max_left _ _) (familyBound_nonnegative hC)⟩

theorem make_initialFamily (hT : 0 < T) (ha : 0 ≤ a)
    (hp : ∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2)
    (hb : ∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) V g)
    (hs : ∀ p ∈ V, ∀ k ≤ 520, ∀ s, ‖iteratedDeriv k (g · p) s‖ ≤ a) :
    InitialFamily L T a V g := by
  refine ⟨hp,hb,fun p hp ↦ initial_slab_bound hT ha ?_ (hs p hp)⟩
  obtain ⟨_,h⟩ := hb 0
  rw [← contDiffOn_univ]
  exact h.smooth.comp (freezeRight p).contDiff.contDiffOn (fun s hs ↦ ⟨hs,hp⟩)

theorem InitialFamily.scale (hT : 0 < T) (hV : IsOpen V) (ha : 0 < a) (hB : 0 ≤ B)
    (h : InitialFamily L T a V g) (hg : IsBoundedFamily 520 (fun _ ↦ B) V g) :
    InitialFamily L T (2*a) (V ×ˢ scaleInterval)
      (fun s q ↦ (q.2 * (scaleEndpoint a B)⁻¹) • g s q.1) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨hper,hmean⟩ := h.periodic p.1 hp.1
    exact ⟨fun s ↦ congrArg (_ • ·) (hper s),fun s ↦ by
      change _ • (g s p.1).2 = _ • (g 0 p.1).2
      rw [hmean s]⟩
  · intro n
    obtain ⟨C,hC⟩ := h.bounded n
    exact ⟨_,familyBound_scale hV.uniqueDiffOn (le_max_left _ _) _ (familyBound_nonnegative hC)⟩
  · intro p hp
    refine scale_slice hT ha hB hp.2 (h.small p.1 hp.1)
      (initial_slab_bound (g := fun s ↦ g s p.1) (n := 520) hT hB ?_ ?_)
    · rw [← contDiffOn_univ]
      exact hg.smooth.comp (freezeRight p.1).contDiff.contDiffOn (fun s hs ↦ ⟨hs,hp.1⟩)
    · exact fun k hk s ↦ slice_bound hV.uniqueDiffOn hg hp.1 hk s

theorem ForcingFamily.scale (hT : 0 < T) (hV : IsOpen V) (ha : 0 < a) (hB : 0 ≤ B)
    (h : ForcingFamily L T a V F) (hF : IsBoundedFamily 520 (fun _ ↦ B) (Icc 0 T ×ˢ V) F) :
    ForcingFamily L T (2*a) (V ×ˢ scaleInterval)
      (fun s q ↦ (q.2.2 * (scaleEndpoint a B)⁻¹) • F s (q.1,q.2.1)) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp t ht
    obtain ⟨hper,hmean⟩ := h.periodic p.1 hp.1 t ht
    exact ⟨fun s ↦ congrArg (_ • ·) (hper s),fun s ↦ by
      change _ • (F s (t,p.1)).2 = _ • (F 0 (t,p.1)).2
      rw [hmean s]⟩
  · intro n
    obtain ⟨C,hC⟩ := h.bounded n
    exact ⟨_,slabFamily_scale hT hV.uniqueDiffOn (le_max_left _ _) _ (familyBound_nonnegative hC)⟩
  · intro p hp
    exact scale_slice hT ha hB hp.2 (h.small p.1 hp.1)
      (slabFamily_point hT hV.uniqueDiffOn hB hF hp.1)

theorem scale_endpoint_value {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : Set Q} {f : ℝ → Q → State} {n : ℕ} (ha : 0 < a) (hB : 0 ≤ B)
    (hf : IsBoundedFamily n (fun _ ↦ B) W f) {p : Q} (hp : p ∈ W) (s : ℝ) :
    (scaleEndpoint a B * (scaleEndpoint a B)⁻¹) • f s p = f s p := by
  rcases eq_or_lt_of_le hB with rfl | hB'
  · have H := hf.bound 0 (Nat.zero_le _) (s,p) ⟨mem_univ _,hp⟩
    rw [norm_iteratedFDerivWithin_zero] at H
    have H' : f s p = 0 := norm_le_zero_iff.mp H
    simp [H']
  · rw [mul_inv_cancel₀ (scaleEndpoint_pos ha hB').ne',one_smul]

end GPFilament.SeedCurve
