/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathData
public import GPFilament.Analysis.Smoothing

/-! # The grades, initial trace, and smoothing of graph paths -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

namespace CurveMap

variable {L T : ℝ}

/-- The underlying spatial and temporal derivative order of a Nash–Moser grade. -/
def order (n : ℕ) : ℕ := 40 + 20 * n

theorem order_mono : Monotone order := fun _ _ h ↦ by unfold order; omega

theorem order_le_order_succ (n : ℕ) : order n + 20 = order (n+1) := by
  unfold order
  omega

theorem graph_graded (hL : 0 < L) (hT : 0 < T) :
    NashMoser.IsGraded (graphSeminorm hL hT) where
  mono := by
    intro a b h z
    exact (isGraded_path hL hT).mono (order_mono h) z.1
  separated z hz := by
    apply Subtype.ext
    apply (isGraded_path hL hT).separated
    exact le_antisymm ((isGraded_path hL hT).mono (Nat.zero_le 40) z.1 |>.trans_eq hz)
      (apply_nonneg _ _)

theorem graph_complete (hL : 0 < L) (hT : 0 < T) :
    NashMoser.IsGradedComplete (graphSeminorm hL hT) := by
  intro u hu
  obtain ⟨x,hx⟩ := isGradedComplete_path (E := StateValue) hL hT (fun k ↦ (u k).1) (by
    intro m ε hε
    obtain ⟨k,hk⟩ := hu m ε hε
    refine ⟨k,fun j hj l hl ↦ ?_⟩
    exact ((isGraded_path hL hT).mono (show m ≤ order m by unfold order; omega)
      ((u j).1-(u l).1)).trans_lt (hk j hj l hl))
  obtain ⟨C,hC,hbound⟩ := norm_mixedDeriv_le_pathNorm (E := StateValue) hL hT
  have he (s t : ℝ) :
      Tendsto (fun k ↦ ((u k).1 : ℝ → ℝ → StateValue) s t 2) atTop
        (𝓝 ((x : ℝ → ℝ → StateValue) s t 2)) := by
    have H :
        Tendsto (fun k ↦ ((u k).1 : ℝ → ℝ → StateValue) s t) atTop
          (𝓝 ((x : ℝ → ℝ → StateValue) s t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa only [mul_zero] using (hx 1).const_mul C)
      have hb := hbound 0 0 ((u k).1-x) s t
      rw [mixedDeriv_zero_zero] at hb
      exact hb
    exact (EuclideanSpace.proj 2 : StateValue →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp H
  have hxg : x ∈ graphSpace L T := by
    intro s s' t
    have H : (fun k ↦ ((u k).1 : ℝ → ℝ → StateValue) s t 2) =
        (fun k ↦ ((u k).1 : ℝ → ℝ → StateValue) s' t 2) := funext fun k ↦ (u k).2 s s' t
    exact tendsto_nhds_unique (he s t) (H ▸ he s' t)
  exact ⟨⟨x,hxg⟩,fun n ↦ hx (order n)⟩

def initialSeminorm (hL : 0 < L) (m : ℕ) : Seminorm ℝ (initialSpace L) :=
  Seminorm.of (fun y ↦ circleNorm L m (y : ℝ → StateValue))
    (fun y z ↦ circleNorm_add_le hL.le y.2.1 z.2.1 m)
    (fun a y ↦ circleNorm_smul y.2.1 m a)

def dataSeminorm (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Seminorm ℝ (graphSpace L T × initialSpace L) :=
  Seminorm.of (fun d : graphSpace L T × initialSpace L ↦
    graphSeminorm hL hT n d.1 + initialSeminorm hL (order n) d.2)
    (fun d e ↦ by
      have h := add_le_add (map_add_le_add (graphSeminorm hL hT n) d.1 e.1)
        (map_add_le_add (initialSeminorm hL (order n)) d.2 e.2)
      exact h.trans_eq (by abel))
    (fun a d ↦ by simp only [Prod.smul_fst,Prod.smul_snd,map_smul_eq_mul,mul_add])

theorem dataSeminorm_spec (hL : 0 < L) (hT : 0 < T) :
    IsDataSeminorm hL hT (dataSeminorm hL hT) :=
  fun _ _ ↦ rfl

theorem data_graded (hL : 0 < L) (hT : 0 < T) :
    NashMoser.IsGraded (X := graphSpace L T × initialSpace L) (dataSeminorm hL hT) where
  mono := by
    intro a b h d
    exact add_le_add ((graph_graded hL hT).mono h d.1)
      (circleNorm_mono hL.le (order_mono h))
  separated d hd := by
    have h₁ : 0 ≤ graphSeminorm hL hT 0 d.1 := apply_nonneg _ _
    have h₂ : 0 ≤ circleNorm L 40 (d.2 : ℝ → StateValue) := circleNorm_nonneg _ _ _
    change graphSeminorm hL hT 0 d.1 + circleNorm L 40 (d.2 : ℝ → StateValue) = 0 at hd
    refine Prod.ext ((graph_graded hL hT).separated _ (by linarith)) (Subtype.ext ?_)
    exact (circleNorm_eq_zero_iff hL d.2.2.1 40).mp (by linarith)

def initialTrace (z : graphSpace L T) : initialSpace L :=
  ⟨((z.1 : ℝ → ℝ → StateValue) · 0), pathSpace.smooth_space z.1 0, fun s s' ↦ z.2 s s' 0⟩

theorem initialTrace_bound (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : graphSpace L T) :
    circleNorm L (order n) (initialTrace z : ℝ → StateValue) ≤
      √(order n + 1 : ℝ) * graphSeminorm hL hT n z := by
  apply circleNorm_le_of_L2_bound hL.le (apply_nonneg _ _)
  intro q hq
  have h := circleL2_mixedDeriv_le_pathNorm hL hT (j := 0) (q := q)
    (m := order n) (by simpa only [mul_zero,zero_add] using hq) z.1 ⟨le_rfl,hT.le⟩
  exact h

def graphRate (hT : 0 < T) (z : graphSpace L T) : graphSpace L T :=
  ⟨pathSpace.derivTime hT z.1, by
    intro s s' t
    have e : (fun τ ↦ ((z.1 : ℝ → ℝ → StateValue) s τ) 2) =
        (fun τ ↦ ((z.1 : ℝ → ℝ → StateValue) s' τ) 2) :=
      funext fun τ ↦ z.2 s s' τ
    by_cases ht : t ∈ Icc 0 T
    · have deriv_eval (s : ℝ) : (derivWithin ((z.1 : ℝ → ℝ → StateValue) s) (Icc 0 T) t) 2 =
          derivWithin (fun τ ↦ ((z.1 : ℝ → ℝ → StateValue) s τ) 2) (Icc 0 T) t := by
        let P : StateValue →L[ℝ] ℝ := EuclideanSpace.proj 2
        have h := ((pathSpace.smooth_time z.1 s).differentiableOn (by simp) t ht).hasDerivWithinAt
        exact ((P.hasFDerivAt.comp_hasDerivWithinAt t h).derivWithin (uniqueDiffOn_Icc hT t ht)).symm
      change (derivWithin ((z.1 : ℝ → ℝ → StateValue) s) (Icc 0 T) t) 2 =
        (derivWithin ((z.1 : ℝ → ℝ → StateValue) s') (Icc 0 T) t) 2
      rw [deriv_eval s,deriv_eval s',e]
    · rw [pathSpace.zero_outside _ ht s,pathSpace.zero_outside _ ht s']⟩

theorem graphRate_bound (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : graphSpace L T) :
    graphSeminorm hL hT n (graphRate hT z) ≤
      (pathIndices (order n)).card * graphSeminorm hL hT (n+1) z := by
  change pathNorm L T (order n) _ ≤ _
  apply pathNorm_le_of_mixed_bound hT
  intro j q hjq t ht
  change circleL2 L (fun s ↦ mixedDeriv T j q
    (pathSpace.derivTime hT z.1 : ℝ → ℝ → StateValue) s t) ≤ _
  simp only [mixedDeriv_derivTime]
  exact circleL2_mixedDeriv_le_pathNorm hL hT (m := order (n+1))
    (by rw [← order_le_order_succ]; omega) z.1 ht

end CurveMap

/-- C15: the smoothing operators of S3 act on the space of the unknown. -/
theorem graph_smoothing {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ (S : ℝ → graphSpace L T → graphSpace L T) (C : ℕ → ℝ),
    ∀ θ a b v, 1 ≤ θ → a ≤ b → b ≤ a + 23 →
      graphSeminorm hL hT b (S θ v) ≤ C b * (θ ^ (b - a) * graphSeminorm hL hT a v) ∧
      θ ^ (b - a) * graphSeminorm hL hT a (S θ v - v) ≤ C b * graphSeminorm hL hT b v := by
  obtain ⟨S,C,H⟩ := smoothing_grades (E := StateValue) hL hT
  let S' (θ : ℝ) (v : graphSpace L T) : graphSpace L T :=
    if h : 1 ≤ θ then
      ⟨S θ v.1,(H θ 0 0 v.1 h le_rfl (by omega)).2.2
        (EuclideanSpace.proj 2) v.2⟩
    else 0
  refine ⟨S',C,fun θ a b v hθ hab hb ↦ ?_⟩
  have hS : (S' θ v).1 = S θ v.1 := by simp only [S',dite_eq_left hθ]
  change pathSeminorm hL hT (40 + 20 * b) (S' θ v).1 ≤
       C b * (θ ^ (b-a) * pathSeminorm hL hT (40 + 20 * a) v.1) ∧
    θ ^ (b-a) * pathSeminorm hL hT (40 + 20 * a) ((S' θ v).1-v.1) ≤
       C b * pathSeminorm hL hT (40 + 20 * b) v.1
  rw [hS]
  exact ⟨(H θ a b v.1 hθ hab hb).1,(H θ a b v.1 hθ hab hb).2.1⟩

end GPFilament

end
