/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceCalculus
public import GPFilament.Analysis.SobolevBasic
public import GPFilament.Phase.Quantitative
import GPFilament.Approximation.ChartForcingGradient
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Function.L2Space

/-! # Qualitative bounds for all slab derivatives -/

@[expose] public noncomputable section

open Set MeasureTheory Function Filter ContinuousLinearMap Metric
open scoped ContDiff

namespace GPFilament.StageRegular

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
abbrev Point := ℝ³ × ℝ
abbrev domain (W : Set ℝ³) (T : ℝ) : Set Point := W ×ˢ Icc 0 T

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

def Bounded (W : Set ℝ³) (T : ℝ) (f : Point → E) : Prop :=
  ∀ n : ℕ, ∃ C, JetBound n (domain W T) f C

def Square (W : Set ℝ³) (T : ℝ) (f : Point → E) : Prop :=
  ContDiffOn ℝ ∞ f (domain W T) ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T,
    ∃ h : ℝ³ → ℝ, IntegrableOn (fun x ↦ h x ^ 2) W ∧ ∫ x in W, h x ^ 2 ≤ C ∧
      ∀ k ≤ m, ∀ x ∈ W, ‖iteratedFDerivWithin ℝ k f (domain W T) (x,t)‖ ≤ h x

variable {W : Set ℝ³} {T : ℝ} {f g : Point → E}

theorem unique (hW : IsOpen W) (hT : 0 < T) : UniqueDiffOn ℝ (domain W T) :=
  hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)

theorem Bounded.smooth (hf : Bounded W T f) :
    ContDiffOn ℝ ∞ f (domain W T) := (hf 0).choose_spec.smooth

theorem Bounded.const (b : E) : Bounded W T fun _ ↦ b :=
  fun _ ↦ ⟨_,JetBound.const b⟩

theorem Bounded.congr (hf : Bounded W T f) (h : EqOn g f (domain W T)) : Bounded W T g :=
  fun n ↦ ⟨_,(hf n).choose_spec.congr h⟩

theorem Bounded.add (hu : UniqueDiffOn ℝ (domain W T))
    (hf : Bounded W T f) (hg : Bounded W T g) : Bounded W T (f+g) :=
  fun n ↦ ⟨_,(hf n).choose_spec.add (hg n).choose_spec hu⟩

theorem Bounded.clm (hu : UniqueDiffOn ℝ (domain W T)) (hf : Bounded W T f)
    (A : E →L[ℝ] F) : Bounded W T (A ∘ f) :=
  fun n ↦ ⟨_,(hf n).choose_spec.clm A hu⟩

theorem Bounded.bilinear (hu : UniqueDiffOn ℝ (domain W T)) (B : E →L[ℝ] F →L[ℝ] H)
    (hf : Bounded W T f) {g : Point → F} (hg : Bounded W T g) :
    Bounded W T (fun p ↦ B (f p) (g p)) :=
  fun n ↦ ⟨_,(hf n).choose_spec.bilinear B (hg n).choose_spec hu⟩

theorem Bounded.comp (hu : UniqueDiffOn ℝ (domain W T)) (hf : Bounded W T f)
    {G : E → F} (hG : ContDiff ℝ ∞ G) [FiniteDimensional ℝ E] : Bounded W T (G ∘ f) := by
  intro n
  obtain ⟨B,hB⟩ := hf n
  have hm : MapsTo f (domain W T) (Metric.closedBall 0 B) := fun p hp ↦ by
    exact mem_closedBall_zero_iff.mpr (by simpa only [norm_iteratedFDerivWithin_zero] using hB.bound 0 (Nat.zero_le n) p hp)
  obtain ⟨C,_,hC⟩ := compose_compact_model (H := Point) isOpen_univ
    (isCompact_closedBall (0:E) B) (subset_univ _) hG.contDiffOn n hB.nonneg
  exact ⟨C,hC hu hm hB⟩

def direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set ℝ³) (T : ℝ) (v : Point) (f : Point → E) (p : Point) : E :=
  fderivWithin ℝ f (domain W T) p v

theorem derivative_size (hu : UniqueDiffOn ℝ (domain W T))
    (hf : ContDiffOn ℝ ∞ f (domain W T)) {p : Point} (hp : p ∈ domain W T) (v : Point) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (direction W T v f) (domain W T) p‖ ≤
      ‖ContinuousLinearMap.apply ℝ E v‖ * ‖iteratedFDerivWithin ℝ (k+1) f (domain W T) p‖ := by
  let A := ContinuousLinearMap.apply ℝ E v
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f (domain W T)) (domain W T) :=
    hf.fderivWithin hu (by simp)
  have he := A.norm_iteratedFDerivWithin_comp_left (hd p hp) hu hp (by simp : (k : ℕ∞ω) ≤ ∞)
  change ‖iteratedFDerivWithin ℝ k (direction W T v f) (domain W T) p‖ ≤ _ at he
  rw [norm_iteratedFDerivWithin_fderivWithin hu hp] at he
  exact he

theorem Bounded.dir (hu : UniqueDiffOn ℝ (domain W T)) (hf : Bounded W T f)
    (v : Point) : Bounded W T (direction W T v f) := by
  intro n
  let A := ContinuousLinearMap.apply ℝ E v
  obtain ⟨B,hB⟩ := hf (n+1)
  exact ⟨‖A‖*B,⟨by positivity [hB.nonneg],
    A.contDiff.comp_contDiffOn (hf.smooth.fderivWithin hu (by simp)),
    fun k hk p hp ↦ (derivative_size hu hf.smooth hp v k).trans
      (mul_le_mul_of_nonneg_left (hB.bound _ (Nat.succ_le_succ hk) p hp) A.opNorm_nonneg)⟩⟩

theorem Square.congr (hf : Square W T f) (he : EqOn g f (domain W T)) : Square W T g :=
  ⟨hf.1.congr he,fun n ↦ by
    obtain ⟨C,hC⟩ := hf.2 n
    refine ⟨C,fun t ht ↦ ?_⟩
    obtain ⟨h,hi,hb,hh⟩ := hC t ht
    exact ⟨h,hi,hb,fun k hk x hx ↦ by rw [he.iteratedFDerivWithin k ⟨hx,ht⟩]; exact hh k hk x hx⟩⟩

theorem Square.scale_majorant {B C : ℝ} {h : ℝ³ → ℝ} (hi : IntegrableOn (fun x ↦ h x ^ 2) W)
    (hb : ∫ x in W, h x ^ 2 ≤ C) :
    IntegrableOn (fun x ↦ (B*h x)^2) W ∧ ∫ x in W, (B*h x)^2 ≤ B^2*C := by
  simp_rw [mul_pow,integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left hb (sq_nonneg _)⟩

theorem Square.clm (hu : UniqueDiffOn ℝ (domain W T)) (hf : Square W T f) (A : E →L[ℝ] F) :
    Square W T (A ∘ f) := by
  refine ⟨A.contDiff.comp_contDiffOn hf.1,fun n ↦ ?_⟩
  obtain ⟨C,hC⟩ := hf.2 n
  refine ⟨‖A‖^2*C,fun t ht ↦ ?_⟩
  obtain ⟨h,hi,hb,hh⟩ := hC t ht
  exact ⟨fun x ↦ ‖A‖*h x,Square.scale_majorant hi hb |>.1,Square.scale_majorant hi hb |>.2,
    fun k hk x hx ↦ (A.norm_iteratedFDerivWithin_comp_left (hf.1 (x,t) ⟨hx,ht⟩)
      hu ⟨hx,ht⟩ (by simp : (k : ℕ∞ω) ≤ ∞)).trans
        (mul_le_mul_of_nonneg_left (hh k hk x hx) (norm_nonneg _))⟩

theorem Square.dir (hu : UniqueDiffOn ℝ (domain W T)) (hf : Square W T f) (v : Point) :
    Square W T (direction W T v f) := by
  let A := ContinuousLinearMap.apply ℝ E v
  refine ⟨A.contDiff.comp_contDiffOn (hf.1.fderivWithin hu (by simp)),fun n ↦ ?_⟩
  obtain ⟨C,hC⟩ := hf.2 (n+1)
  refine ⟨‖A‖^2*C,fun t ht ↦ ?_⟩
  obtain ⟨h,hi,hb,hh⟩ := hC t ht
  exact ⟨fun x ↦ ‖A‖*h x,Square.scale_majorant hi hb |>.1,Square.scale_majorant hi hb |>.2,
    fun k hk x hx ↦ (derivative_size hu hf.1 ⟨hx,ht⟩ v k).trans
      (mul_le_mul_of_nonneg_left (hh (k+1) (Nat.succ_le_succ hk) x hx) A.opNorm_nonneg)⟩

theorem Square.add (hW : MeasurableSet W) (hu : UniqueDiffOn ℝ (domain W T)) (hf : Square W T f) (hg : Square W T g) :
    Square W T (f+g) := by
  refine ⟨hf.1.add hg.1,fun n ↦ ?_⟩
  obtain ⟨C,hC⟩ := hf.2 n
  obtain ⟨D,hD⟩ := hg.2 n
  refine ⟨2*(C+D),fun t ht ↦ ?_⟩
  obtain ⟨a,ha,ha',hfa⟩ := hC t ht
  obtain ⟨b,hb,hb',hgb⟩ := hD t ht
  have hcmp (x : ℝ³) : (a x+b x)^2 ≤ 2*(a x^2+b x^2) := by
    nlinarith only [sq_nonneg (a x-b x)]
  have hme (a : ℝ³ → ℝ) (ha : IntegrableOn (fun x ↦ a x^2) W)
      (hp : ∀ x ∈ W, 0 ≤ a x) : AEStronglyMeasurable a (volume.restrict W) := by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hW] with x hx
    exact Real.sqrt_sq (hp x hx)
  have ha0 (x : ℝ³) (hx : x ∈ W) := (norm_nonneg _).trans (hfa 0 (Nat.zero_le _) x hx)
  have hb0 (x : ℝ³) (hx : x ∈ W) := (norm_nonneg _).trans (hgb 0 (Nat.zero_le _) x hx)
  have hi := (ha.add hb).const_mul 2
  have hij := hi.mono' ((hme a ha ha0).add (hme b hb hb0) |>.pow 2)
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hcmp x))
  refine ⟨fun x ↦ a x+b x,hij,?_,fun k hk x hx ↦ ?_⟩
  · have H := integral_mono hij hi hcmp
    simp only [Pi.add_apply,Pi.pow_apply] at H
    rw [integral_const_mul,integral_add ha hb] at H
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by norm_num))
  · rw [iteratedFDerivWithin_add_apply ((hf.1 _ ⟨hx,ht⟩).of_le (by simp))
      ((hg.1 _ ⟨hx,ht⟩).of_le (by simp)) hu ⟨hx,ht⟩]
    exact (norm_add_le _ _).trans (add_le_add (hfa k hk x hx) (hgb k hk x hx))

theorem Square.bilinear (hu : UniqueDiffOn ℝ (domain W T)) (B : E →L[ℝ] F →L[ℝ] H)
    (hf : Bounded W T f) {g : Point → F} (hg : Square W T g) :
    Square W T (fun p ↦ B (f p) (g p)) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.1,fun n ↦ ?_⟩
  obtain ⟨C,hC⟩ := hf n
  obtain ⟨D,hD⟩ := hg.2 n
  let d := ‖B‖*(2:ℝ)^n*C
  refine ⟨d^2*D,fun t ht ↦ ?_⟩
  obtain ⟨a,ha,ha',hh⟩ := hD t ht
  refine ⟨fun x ↦ d*a x,Square.scale_majorant ha ha' |>.1,Square.scale_majorant ha ha' |>.2,
    fun k hk x hx ↦ ?_⟩
  have ha0 := (norm_nonneg _).trans (hh 0 (Nat.zero_le _) x hx)
  refine (bilinear_iterated_bound B hu ⟨hx,ht⟩ (hf.smooth.of_le (by simp))
    (hg.1.of_le (by simp)) hC.nonneg ha0 (fun j hj ↦ hC.bound j (hj.trans hk) _ ⟨hx,ht⟩)
    (fun j hj ↦ hh j (hj.trans hk) x hx)).trans ?_
  dsimp [d]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) B.opNorm_nonneg)
      hC.nonneg) ha0

end GPFilament.StageRegular
