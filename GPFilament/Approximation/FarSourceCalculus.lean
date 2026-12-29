/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceData
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import GPFilament.Approximation.TransferSourceTime
import GPFilament.Wave.Commute
import Mathlib.MeasureTheory.Integral.Pi

/-! # Bounds for derivatives and products on the fast-time slab -/

@[expose] public noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace GPFilament.FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

abbrev Field := ℝ³ → ℝ → ℝ
abbrev slab (T : ℝ) : Set P := univ ×ˢ Icc 0 T
abbrev Smooth (T : ℝ) (f : Field) := ContDiffOn ℝ ∞ (uncurry f) (slab T)
abbrev jet (T : ℝ) (f : Field) (n : ℕ) (x : ℝ³) (t : ℝ) :=
  ‖iteratedFDerivWithin ℝ n (uncurry f) (slab T) (x,t)‖

/-- A pointwise bound on each derivative by a spatial weight. -/
def Weighted (T : ℝ) (m : ℕ) (A : ℝ) (w : ℝ³ → ℝ) (f : Field) : Prop :=
  Smooth T f ∧ 0 ≤ A ∧ ∀ k ≤ m, ∀ x t, t ∈ Icc 0 T → jet T f k x t ≤ A*w x

abbrev Bounded (T : ℝ) (m : ℕ) (A : ℝ) (f : Field) := Weighted T m A 1 f
abbrev Cubic (T : ℝ) (m : ℕ) (A : ℝ) (f : Field) := Weighted T m A Wave.weight f

/-- A common square-integrable majorant for the finitely many slab derivatives. -/
def Square (T : ℝ) (m : ℕ) (A : ℝ) (f : Field) : Prop :=
  Smooth T f ∧ 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ∃ H : ℝ³ → ℝ,
    Integrable (fun x ↦ H x^2) ∧ (∫ x, H x^2) ≤ A^2 ∧
      ∀ k ≤ m, ∀ x, jet T f k x t ≤ H x

theorem weighted_of_slab {T : ℝ} {m : ℕ} {A : ℝ} {f : Field}
    (hf : Smooth T f) (h : HasSlabBound T m A f) : Bounded T m A f :=
  ⟨hf,h.1,fun k hk x t ht ↦ by simpa only [Pi.one_apply,mul_one] using h.2 k hk x t ht⟩

theorem Weighted.slabBound {T : ℝ} {m : ℕ} {A : ℝ} {f : Field} (h : Bounded T m A f) :
    HasSlabBound T m A f :=
  ⟨h.2.1,fun k hk x t ht ↦ by simpa only [Pi.one_apply,mul_one] using h.2.2 k hk x t ht⟩

theorem weighted_of_cubic {T : ℝ} (hT : 0 < T) {m : ℕ} {A : ℝ} {f : Field}
    (hf : Smooth T f) (h : HasCubicDecay T m A f) : Cubic T m A f :=
  ⟨hf, nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0 (Nat.zero_le m) 0 0 ⟨le_rfl,hT.le⟩))
    (inv_pos.mpr (pow_pos (Wave.bracket_pos 0) 3)), h⟩

theorem Weighted.mono {T A B : ℝ} {m n : ℕ} {f : Field} {w : ℝ³ → ℝ}
    (h : Weighted T m A w f) (hm : n ≤ m) (hAB : A ≤ B) (hw : ∀ x, 0 ≤ w x) :
    Weighted T n B w f :=
  ⟨h.1,h.2.1.trans hAB,fun k hk x t ht ↦ (h.2.2 k (hk.trans hm) x t ht).trans
    (mul_le_mul_of_nonneg_right hAB (hw x))⟩

theorem Weighted.weight_mono {T A : ℝ} {m : ℕ} {f : Field} {w v : ℝ³ → ℝ}
    (h : Weighted T m A w f) (hw : ∀ x, w x ≤ v x) : Weighted T m A v f :=
  ⟨h.1,h.2.1,fun k hk x t ht ↦ (h.2.2 k hk x t ht).trans (mul_le_mul_of_nonneg_left (hw x) h.2.1)⟩

theorem weight_le_one (x : ℝ³) : Wave.weight x ≤ 1 :=
  (Wave.weight_le_reciprocal x).trans (inv_le_one_of_one_le₀ (Wave.one_le_bracket x))

theorem Square.mono {T A B : ℝ} {m n : ℕ} {f : Field} (h : Square T m A f)
    (hm : n ≤ m) (hAB : A ≤ B) : Square T n B f := by
  refine ⟨h.1,h.2.1.trans hAB,fun t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := h.2.2 t ht
  exact ⟨H,hi,hb.trans (pow_le_pow_left₀ h.2.1 hAB 2),fun k hk ↦ hh k (hk.trans hm)⟩

theorem jet_measurable {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (fun x ↦ jet T f n x t) :=
  ((hf.continuousOn_iteratedFDerivWithin (by simp) (Wave.slab_uniqueDiff hT)).comp_continuous
    (continuous_id.prodMk continuous_const) (fun x ↦ ⟨mem_univ x,ht⟩)).norm

theorem Square.sobolevBound {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field} (h : Square T m A f) :
    HasSobolevBound T m A f := by
  refine ⟨h.2.1,fun k hk t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := h.2.2 t ht
  have he (x : ℝ³) : jet T f k x t ^ 2 ≤ H x^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hh k hk x) 2
  have hj := hi.mono' ((jet_measurable hT h.1 k ht).pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he x))
  exact ⟨hj,(integral_mono hj hi he).trans hb⟩

theorem square_of_sobolev {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field}
    (hf : Smooth T f) (h : HasSobolevBound T m A f) : Square T m ((m+1)*A) f := by
  refine ⟨hf,by positivity [h.1],fun t ht ↦ ?_⟩
  let J (k : ℕ) (x : ℝ³) := jet T f k x t
  let H (x : ℝ³) := ∑ k ∈ Finset.range (m+1), J k x
  have hi (k : ℕ) (hk : k ∈ Finset.range (m+1)) : Integrable (fun x ↦ J k x^2) :=
    (h.2 k (by simpa using hk) t ht).1
  have hmaj (x : ℝ³) : H x^2 ≤ (m+1)*∑ k ∈ Finset.range (m+1), J k x^2 := by
    simpa only [H,Finset.card_range,Nat.cast_add,Nat.cast_one] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (m+1)) (f := fun k ↦ J k x))
  have hi' := (integrable_finsetSum _ hi).const_mul ((m:ℝ)+1)
  have hc : Continuous H := continuous_finsetSum _ fun k _ ↦ jet_measurable hT hf k ht
  refine ⟨H,hi'.mono' (hc.pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hmaj x)),?_,?_⟩
  · have hh := integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hi' (.of_forall hmaj)
    rw [integral_const_mul,integral_finsetSum _ hi] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ A^2)
      (fun k hk ↦ (h.2 k (by simpa using hk) t ht).2)) (by positivity)).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  · exact fun k hk x ↦ Finset.single_le_sum (f := fun k ↦ J k x) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))

theorem weighted_add {T A B : ℝ} (hT : 0 < T) {m : ℕ} {f g : Field} {w : ℝ³ → ℝ}
    (hf : Weighted T m A w f) (hg : Weighted T m B w g) : Weighted T m (A+B) w (f+g) := by
  refine ⟨hf.1.add hg.1,add_nonneg hf.2.1 hg.2.1,fun k hk x t ht ↦ ?_⟩
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  refine (TransferSource.sum_jet (Wave.slab_uniqueDiff hT) hp (hf.1 _ hp) (hg.1 _ hp) k).trans ?_
  rw [add_mul]
  exact add_le_add (hf.2.2 k hk x t ht) (hg.2.2 k hk x t ht)

theorem weighted_scale {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field} {w : ℝ³ → ℝ} (c : ℝ)
    (hf : Weighted T m A w f) : Weighted T m (|c| * A) w (c • f) := by
  refine ⟨contDiffOn_const.mul hf.1,mul_nonneg (abs_nonneg _) hf.2.1,fun k hk x t ht ↦ ?_⟩
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  exact (TransferSource.scale_jet (Wave.slab_uniqueDiff hT) hp (hf.1 _ hp) c k).trans
    ((mul_le_mul_of_nonneg_left (hf.2.2 k hk x t ht) (abs_nonneg _)).trans_eq (by ring))

theorem jet_mul_bound {T : ℝ} (hT : 0 < T) {f g : Field} (hf : Smooth T f) (hg : Smooth T g)
    {k m : ℕ} (hk : k ≤ m) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : ∀ j ≤ m, jet T f j x t ≤ a) (hgb : ∀ j ≤ m, jet T g j x t ≤ b) :
    jet T (f*g) k x t ≤ (2:ℝ)^m*a*b := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg (Wave.slab_uniqueDiff hT) ⟨mem_univ _,ht⟩
    (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*(a*b) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfa j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk))
          (hgb (k-j) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _) ha) (by positivity)
    _ = (2:ℝ)^k*a*b := by rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hk) ha) hb

theorem weighted_mul {T A B : ℝ} (hT : 0 < T) {m : ℕ} {f g : Field} {w v : ℝ³ → ℝ}
    (hf : Weighted T m A w f) (hg : Weighted T m B v g)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) :
    Weighted T m ((2:ℝ)^m*A*B) (w*v) (f*g) := by
  refine ⟨hf.1.mul hg.1,by positivity [hf.2.1,hg.2.1],fun k hk x t ht ↦ ?_⟩
  exact (jet_mul_bound hT hf.1 hg.1 hk ht (mul_nonneg hf.2.1 (hw x)) (mul_nonneg hg.2.1 (hv x))
    (fun j hj ↦ hf.2.2 j hj x t ht) (fun j hj ↦ hg.2.2 j hj x t ht)).trans_eq (by change (2:ℝ)^m*(A*w x)*(B*v x) = _; simp only [Pi.mul_apply]; ring)

theorem square_scale {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field} (c : ℝ)
    (hf : Square T m A f) : Square T m (|c| * A) (c • f) := by
  refine ⟨contDiffOn_const.mul hf.1,mul_nonneg (abs_nonneg _) hf.2.1,fun t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := hf.2.2 t ht
  refine ⟨fun x ↦ |c| * H x,by simpa only [mul_pow] using hi.const_mul (|c|^2),?_,fun k hk x ↦ ?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  · have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    exact (TransferSource.scale_jet (Wave.slab_uniqueDiff hT) hp (hf.1 _ hp) c k).trans
      (mul_le_mul_of_nonneg_left (hh k hk x) (abs_nonneg _))

theorem square_add {T A B : ℝ} (hT : 0 < T) {m : ℕ} {f g : Field}
    (hf : Square T m A f) (hg : Square T m B g) : Square T m (2*(A+B)) (f+g) := by
  refine ⟨hf.1.add hg.1,by positivity [hf.2.1,hg.2.1],fun t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := hf.2.2 t ht
  obtain ⟨G,gi,gb,gh⟩ := hg.2.2 t ht
  have he (x : ℝ³) : (H x+G x)^2 ≤ 2*(H x^2+G x^2) := by nlinarith only [sq_nonneg (H x-G x)]
  have hiH : AEStronglyMeasurable H := by
    have Hn (x : ℝ³) : 0 ≤ H x := (norm_nonneg _).trans (hh 0 (Nat.zero_le m) x)
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (Hn x))
  have hiG : AEStronglyMeasurable G := by
    have Gn (x : ℝ³) : 0 ≤ G x := (norm_nonneg _).trans (gh 0 (Nat.zero_le m) x)
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable gi.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (Gn x))
  let J (x : ℝ³) := 2*(H x^2+G x^2)
  have ji : Integrable J := (hi.add gi).const_mul 2
  have iHG : Integrable (fun x ↦ (H x+G x)^2) := ji.mono'
    ((hiH.add hiG).pow 2) (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he x))
  refine ⟨fun x ↦ H x+G x,iHG,?_,fun k hk x ↦ ?_⟩
  · have hb' := integral_mono iHG ji he
    dsimp only [J] at hb'
    rw [integral_const_mul,integral_add hi gi] at hb'
    exact hb'.trans (by nlinarith only [hb,gb,sq_nonneg A,sq_nonneg B,mul_nonneg hf.2.1 hg.2.1])
  · have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    exact (TransferSource.sum_jet (Wave.slab_uniqueDiff hT) hp (hf.1 _ hp) (hg.1 _ hp) k).trans
      (add_le_add (hh k hk x) (gh k hk x))

theorem square_mul {T A B : ℝ} (hT : 0 < T) {m : ℕ} {f g : Field}
    (hf : Bounded T m A f) (hg : Square T m B g) : Square T m ((2:ℝ)^m*A*B) (f*g) := by
  let c := (2:ℝ)^m*A
  have hc : 0 ≤ c := by unfold c; positivity [hf.2.1]
  refine ⟨hf.1.mul hg.1,mul_nonneg hc hg.2.1,fun t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := hg.2.2 t ht
  refine ⟨fun x ↦ c*H x,by simpa only [mul_pow] using hi.const_mul (c^2),?_,fun k hk x ↦ ?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg c)).trans_eq (by unfold c; ring)
  · exact jet_mul_bound hT hf.1 hg.1 hk ht hf.2.1 ((norm_nonneg _).trans (hh 0 (Nat.zero_le m) x))
      (fun j hj ↦ by simpa only [Pi.one_apply,mul_one] using hf.2.2 j hj x t ht) (fun j hj ↦ hh j hj x)

theorem square_of_weighted {w : ℝ³ → ℝ} {K : ℝ} (hi : Integrable (fun x ↦ w x^2))
    (hK : 0 ≤ K) (hwi : (∫ x, w x^2) ≤ K^2) {T A : ℝ} {m : ℕ} {f : Field}
    (hf : Weighted T m A w f) : Square T m (A*K) f := by
  refine ⟨hf.1,mul_nonneg hf.2.1 hK,fun t ht ↦
    ⟨fun x ↦ A*w x,by simpa only [mul_pow] using hi.const_mul (A^2),?_,fun k hk x ↦ hf.2.2 k hk x t ht⟩⟩
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hwi (sq_nonneg _)

end GPFilament.FarSource
