/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.CircleMaps
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Mean and mean-zero primitive on the circle -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval

noncomputable section

namespace GPFilament

namespace ChartPrimitive

variable {L : ℝ} [Fact (0 < L)]

theorem mean_const (a : ℝ) : circleMean L (fun _ ↦ a) = a := by
  rw [circleMean, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Fact.out : 0 < L).ne', one_mul]

omit [Fact (0 < L)] in
theorem mean_add {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    circleMean L (fun s ↦ g s + h s) = circleMean L g + circleMean L h := by
  simp only [circleMean, intervalIntegral.integral_add (hg.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _), mul_add]

omit [Fact (0 < L)] in
theorem mean_mul (a : ℝ) (g : ℝ → ℝ) :
    circleMean L (fun s ↦ a * g s) = a * circleMean L g := by
  rw [circleMean, intervalIntegral.integral_const_mul, circleMean, mul_left_comm]

omit [Fact (0 < L)] in
theorem mean_sub {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    circleMean L (fun s ↦ g s - h s) = circleMean L g - circleMean L h := by
  unfold circleMean
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _), mul_sub]

theorem mean_le {g : ℝ → ℝ} {M : ℝ} (hg : ∀ s ∈ Ioc 0 L, |g s| ≤ M) :
    |circleMean L g| ≤ M := by
  have hL : 0 < L := Fact.out
  rw [circleMean, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL.le)]
  calc
    _ ≤ L⁻¹ * (M * L) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := g) (fun s hs ↦ hg s (uIoc_of_le hL.le ▸ hs))
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hL] using hh
    _ = _ := by field_simp

omit [Fact (0 < L)] in
theorem mean_translate {g : ℝ → ℝ} (hg : Periodic g L) (a : ℝ) :
    circleMean L (fun s ↦ g (s+a)) = circleMean L g := by
  rw [circleMean, intervalIntegral.integral_comp_add_right, zero_add, add_comm L a, circleMean]
  congr 1
  simpa only [zero_add] using hg.intervalIntegral_add_eq a 0

omit [Fact (0 < L)] in
theorem primitive_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (meanPrimitive L g) (g s - circleMean L g) s := by
  have h := hg.sub (continuous_const (y := circleMean L g))
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter volume _)
    h.continuousAt).sub_const _

omit [Fact (0 < L)] in
theorem primitive_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (meanPrimitive L g) :=
  continuous_iff_continuousAt.mpr fun s ↦ (primitive_hasDerivAt hg s).continuousAt

theorem primitive_mean {g : ℝ → ℝ} (hg : Continuous g) : circleMean L (meanPrimitive L g) = 0 := by
  let G (s : ℝ) := ∫ r in (0 : ℝ)..s, g r - circleMean L g
  have hG : Continuous G := by
    have hh := hg.sub (continuous_const (y := circleMean L g))
    exact continuous_iff_continuousAt.mpr fun s ↦
      (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
        (hh.stronglyMeasurableAtFilter volume _) hh.continuousAt).continuousAt
  change circleMean L (fun s ↦ G s - circleMean L G) = 0
  rw [mean_sub hG continuous_const, mean_const, sub_self]

theorem primitive_unique {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ s, HasDerivAt f (g s - circleMean L g) s)
    (hm : circleMean L f = 0) : f = meanPrimitive L g := by
  let d (s : ℝ) := f s - meanPrimitive L g s
  have hd (s : ℝ) : HasDerivAt d 0 s := by
    have hh := (hf s).sub (primitive_hasDerivAt (L := L) hg s)
    rw [sub_self] at hh
    exact hh
  have he (s : ℝ) : d s = d 0 := by
    exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) intervalIntegrable_const
        (a := 0) (b := s)).symm)
  have hh : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  have hz : circleMean L d = 0 := by
    dsimp [d]
    rw [mean_sub hh (primitive_continuous hg), hm, primitive_mean hg, sub_zero]
  have h0 : d 0 = 0 := by
    rw [show d = fun _ ↦ d 0 from funext he, mean_const] at hz
    exact hz
  funext s
  exact sub_eq_zero.mp ((he s).trans h0)

theorem primitive_periodic {g : ℝ → ℝ} (hg : Continuous g) (hp : Periodic g L) :
    Periodic (meanPrimitive L g) L := by
  let h (s : ℝ) := g s - circleMean L g
  have hh : Continuous h := hg.sub continuous_const
  have hper : Periodic h L := fun s ↦ by dsimp [h]; rw [hp s]
  have hz : (∫ s in (0 : ℝ)..L, h s) = 0 := by
    have hM : circleMean L h = 0 := by dsimp [h]; rw [mean_sub hg continuous_const, mean_const, sub_self]
    exact (mul_eq_zero.mp hM).resolve_left (inv_ne_zero (Fact.out : 0 < L).ne')
  intro s
  unfold meanPrimitive
  change (∫ r in (0 : ℝ)..s+L, h r) - _ = (∫ r in (0 : ℝ)..s, h r) - _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable 0 s)
    (hh.intervalIntegrable s (s+L)), hper.intervalIntegral_add_eq s 0, zero_add, hz, add_zero]

theorem primitive_translate {g : ℝ → ℝ} (hg : Continuous g) (hp : Periodic g L) (a : ℝ) :
    meanPrimitive L (fun s ↦ g (s+a)) = fun s ↦ meanPrimitive L g (s+a) := by
  symm
  refine primitive_unique (L := L) (hg.comp (by fun_prop)) (fun s ↦ ?_) ?_
  · rw [mean_translate hp]
    exact (primitive_hasDerivAt hg (s+a)).comp s ((hasDerivAt_id s).add_const a) |>.congr_deriv (mul_one _)
  · rw [mean_translate (primitive_periodic hg hp), primitive_mean hg]

omit [Fact (0 < L)] in
theorem primitive_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (meanPrimitive L g) := by
  apply (contDiff_infty_iff_deriv).mpr
  refine ⟨fun s ↦ (primitive_hasDerivAt hg.continuous s).differentiableAt, ?_⟩
  rw [show deriv (meanPrimitive L g) = fun s ↦ g s - circleMean L g from
    funext fun s ↦ (primitive_hasDerivAt hg.continuous s).deriv]
  exact hg.sub contDiff_const

omit [Fact (0 < L)] in
theorem coe_periodic {E : Type*} [NormedAddCommGroup E] (g : C(AddCircle L, E)) :
    Periodic (fun s : ℝ ↦ g (s : AddCircle L)) L := fun s ↦ by
      change g ((s+L : ℝ) : AddCircle L) = g (s : AddCircle L)
      rw [AddCircle.coe_add_period]

omit [Fact (0 < L)] in
theorem coe_continuous {E : Type*} [NormedAddCommGroup E] (g : C(AddCircle L, E)) :
    Continuous (fun s : ℝ ↦ g (s : AddCircle L)) := g.continuous.comp (AddCircle.continuous_mk' L)

/-- Averaging as a continuous linear map. -/
def mean : C(AddCircle L, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleMean L fun s ↦ g s
      map_add' := fun g h ↦ mean_add (coe_continuous g) (coe_continuous h)
      map_smul' := fun a g ↦ mean_mul a (fun s ↦ g s) } 1 fun g ↦ by
    change |circleMean L (fun s ↦ g s)| ≤ 1 * ‖g‖
    rw [one_mul]
    exact mean_le fun s _ ↦ g.norm_coe_le_norm _

@[simp] theorem mean_apply (g : C(AddCircle L, ℝ)) : mean g = circleMean L (fun s ↦ g s) := rfl

theorem mean_translateCircle (g : C(AddCircle L, ℝ)) (a : ℝ) :
    mean (translateCircle a g) = mean g := by
  simp only [mean_apply, translateCircle_apply, ← AddCircle.coe_add]
  exact mean_translate (coe_periodic g) a

def pmap (g : C(AddCircle L, ℝ)) : C(AddCircle L, ℝ) :=
  toCircle L (meanPrimitive L fun s ↦ g s)

private theorem pmap_apply (g : C(AddCircle L, ℝ)) (s : ℝ) :
    pmap g (s : AddCircle L) = meanPrimitive L (fun r ↦ g r) s :=
  toCircle_apply (primitive_continuous (coe_continuous g)) (primitive_periodic (coe_continuous g) (coe_periodic g)) s

private theorem pmap_norm (g : C(AddCircle L, ℝ)) : ‖pmap g‖ ≤ (4 * L) * ‖g‖ := by
  have hL : 0 < L := Fact.out
  let G (s : ℝ) := ∫ r in (0 : ℝ)..s, g r - mean g
  have hG (s : ℝ) (hs : s ∈ Ioc 0 L) : |G s| ≤ 2 * ‖g‖ * L := by
    have hM (r : ℝ) (_ : r ∈ uIoc (0 : ℝ) s) : ‖g r - mean g‖ ≤ 2 * ‖g‖ := by
      have hm : |mean g| ≤ ‖g‖ := mean_le fun x _ ↦ g.norm_coe_le_norm _
      exact (abs_sub _ _).trans (by linarith [show |g (r : AddCircle L)| ≤ ‖g‖ from g.norm_coe_le_norm _])
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hM
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ioc x
  rw [pmap_apply, Real.norm_eq_abs]
  change |G s - circleMean L G| ≤ 4 * L * ‖g‖
  exact (abs_sub _ _).trans (by linarith [hG s hs, mean_le hG])

/-- Mean-zero integration as a continuous linear map. -/
def primitive : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ) :=
  LinearMap.mkContinuous
    { toFun := pmap
      map_add' := fun g h ↦ by
        have hreal : (fun s : ℝ ↦ pmap g (s : AddCircle L) + pmap h (s : AddCircle L)) =
            meanPrimitive L (fun s ↦ (g+h) s) := by
          simp only [pmap_apply, add_apply]
          refine primitive_unique ((coe_continuous g).add (coe_continuous h)) (fun s ↦ ?_) ?_
          · rw [mean_add (coe_continuous g) (coe_continuous h)]
            convert (primitive_hasDerivAt (coe_continuous g) s).add
              (primitive_hasDerivAt (coe_continuous h) s) using 1
            ring
          · rw [mean_add (primitive_continuous (coe_continuous g)) (primitive_continuous (coe_continuous h)),
              primitive_mean (coe_continuous g), primitive_mean (coe_continuous h), add_zero]
        ext x
        induction x using QuotientAddGroup.induction_on with
        | H s => exact (pmap_apply (g+h) s).trans (congrFun hreal s).symm
      map_smul' := fun a g ↦ by
        have hreal : (fun s : ℝ ↦ a * pmap g (s : AddCircle L)) =
            meanPrimitive L (fun s ↦ (a • g) s) := by
          simp only [pmap_apply, smul_apply, smul_eq_mul]
          refine primitive_unique (continuous_const.mul (coe_continuous g)) (fun s ↦ ?_) ?_
          · rw [mean_mul]
            convert (primitive_hasDerivAt (coe_continuous g) s).const_mul a using 1
            ring
          · rw [mean_mul, primitive_mean (coe_continuous g), mul_zero]
        ext x
        induction x using QuotientAddGroup.induction_on with
        | H s => exact (pmap_apply (a • g) s).trans (congrFun hreal s).symm } (4 * L) (fun g ↦ by exact pmap_norm g)

theorem primitive_apply (g : C(AddCircle L, ℝ)) (s : ℝ) :
    primitive g (s : AddCircle L) = meanPrimitive L (fun r ↦ g r) s := pmap_apply g s

theorem primitive_translateCircle (g : C(AddCircle L, ℝ)) (a : ℝ) :
    primitive (translateCircle a g) = translateCircle a (primitive g) := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    rw [translateCircle_apply, ← AddCircle.coe_add, primitive_apply, primitive_apply]
    simp only [translateCircle_apply, ← AddCircle.coe_add]
    exact congrFun (primitive_translate (coe_continuous g) (coe_periodic g) a) s

theorem norm_primitive_le (g : C(AddCircle L, ℝ)) : ‖primitive g‖ ≤ (4 * L) * ‖g‖ := pmap_norm g

theorem norm_mean_le (g : C(AddCircle L, ℝ)) : ‖mean g‖ ≤ ‖g‖ :=
  mean_le fun s _ ↦ g.norm_coe_le_norm (s : AddCircle L)

/-- Pointwise pairing of continuous maps is continuous linear in the two functions. -/
def pair {K E F : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K,E) × C(K,F) →L[ℝ] C(K,E × F) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p.1.prodMk p.2
      map_add' := fun p q ↦ by apply ContinuousMap.ext; intro x; rfl
      map_smul' := fun a p ↦ by apply ContinuousMap.ext; intro x; rfl } 1 fun p ↦ by
    change ‖p.1.prodMk p.2‖ ≤ 1 * ‖p‖
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun x ↦ ?_
    exact max_le (p.1.norm_coe_le_norm x |>.trans (le_max_left _ _))
      (p.2.norm_coe_le_norm x |>.trans (le_max_right _ _))

@[simp] theorem pair_apply {K E F : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : C(K,E)) (v : C(K,F)) (x : K) : pair (u,v) x = (u x,v x) := rfl

end ChartPrimitive

end GPFilament

end
