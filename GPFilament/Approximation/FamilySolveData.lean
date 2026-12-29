/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilySolveBounds

/-! # Pointwise smallness and equality for the data of slow graph families -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveMap CurveStep PhaseKernel ModulationTime MotionFamily

local notation "State" => CurveStep.State

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

omit [Fact (0 < L)] in
theorem family_data_ext {d e : graphSpace L T × initialSpace L}
    (hF : ∀ s t, t ∈ Icc 0 T → state d.1 s t = state e.1 s t)
    (hg : ∀ s, split ((d.2 : ℝ → StateValue) s) = split ((e.2 : ℝ → StateValue) s)) :
    d = e := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext s t
    by_cases ht : t ∈ Icc 0 T
    · exact split.injective (hF s t ht)
    · rw [pathSpace.zero_outside _ ht s,pathSpace.zero_outside _ ht s]
  · exact Subtype.ext (funext fun s ↦ split.injective (hg s))

omit [Fact (0 < L)] in
theorem family_data_zero (s t : ℝ) :
    state (0 : graphSpace L T) s t = 0 ∧ split (((0 : initialSpace L) : ℝ → StateValue) s) = 0 :=
  ⟨map_zero split, map_zero split⟩

/-- View the spatial initial graph as a function on the slab, constant in time. -/
theorem initial_slab_bound {g : ℝ → State} {n : ℕ} {B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hg : ContDiff ℝ ∞ g) (h : ∀ k ≤ n, ∀ s, ‖iteratedDeriv k g s‖ ≤ B) :
    JetBound n (Slab T) (fun x : ℝ × ℝ ↦ g x.1) B := by
  have H : JetBound n (univ : Set ℝ) g B := by
    refine ⟨hB,hg.contDiffOn,fun k hk s _ ↦ ?_⟩
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h k hk s
  exact H.affine (fst ℝ ℝ ℝ).toContinuousAffineMap uniqueDiffOn_univ (unique hT)
    (fun _ _ ↦ mem_univ _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)

/-- The low data grade is controlled by separate spatial and slab derivative bounds. -/
theorem family_data_low (hT : 0 < T) : ∃ K > 0,
    ∀ {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}, IsDataSeminorm Fact.out hT M →
    ∀ {d : graphSpace L T × initialSpace L} {F : ℝ → ℝ → State} {g : ℝ → State} {B : ℝ},
      (∀ s t, t ∈ Icc 0 T → state d.1 s t = F s t) →
      (∀ s, split ((d.2 : ℝ → StateValue) s) = g s) →
      (∀ t ∈ Icc 0 T, Periodic g L ∧ ∀ s, (g s).2 = (g 0).2) →
      JetBound 520 (Slab T) (uncurry F) B →
      JetBound 520 (Slab T) (fun x : ℝ × ℝ ↦ g x.1) B →
      M 24 d ≤ K * B := by
  obtain ⟨A,hA,hPack⟩ := packed_seminorm_bound (L := L) hT 24
  let R := √(order 24 + 1 : ℝ)
  let K := 1 + (1+R)*A
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro M hM d F g B heF heg hg hF hG
  let gTime : ℝ → ℝ → State := fun s _ ↦ g s
  let hgTime : SmoothState L T gTime := ⟨hG.smooth,hg⟩
  have htrace : initialTrace hgTime.packed = d.2 := by
    apply Subtype.ext
    funext s
    apply split.injective
    change state hgTime.packed s 0 = split ((d.2 : ℝ → StateValue) s)
    rw [packed_state_eq _ s ⟨le_rfl,hT.le⟩,heg]
  have h1 := hPack (state_smooth d.1) (hF.congr (fun x hx ↦ heF x.1 x.2 hx.2))
  have hEq : (state_smooth d.1).packed = d.1 := by
    have H := family_data_ext (L := L) (T := T)
      (d := ((state_smooth d.1).packed,d.2)) (e := d)
      (fun s t ht ↦ packed_state_eq (state_smooth d.1) s ht) (fun _ ↦ rfl)
    exact congrArg Prod.fst H
  rw [hEq] at h1
  have h2 := hPack hgTime hG
  rw [hM,← htrace]
  calc
    _ ≤ A*B + R*(A*B) := add_le_add h1
      ((initialTrace_bound Fact.out hT 24 _).trans (mul_le_mul_of_nonneg_left h2 hR))
    _ = ((1+R)*A)*B := by ring
    _ ≤ K*B := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hF.nonneg

omit [Fact (0 < L)] in
theorem state_ignoring_parameter {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : Set P} {f : ℝ → ℝ → State} {B : ℝ} {n : ℕ}
    (hT : 0 < T) (hV : IsOpen V) (hf : JetBound n (Slab T) (uncurry f) B) :
    IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) (fun s q ↦ f s q.1) := by
  let A := (LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ P).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ((LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ P).symm.norm_map x).le
  have h := (jet_extend_general (unique hT) hV.uniqueDiffOn hf).affine A.toContinuousAffineMap
    ((unique hT).prod hV.uniqueDiffOn) (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn))
    (fun x hx ↦ ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩) hA
  exact ⟨h.smooth,h.bound⟩

end GPFilament.SeedCurve
