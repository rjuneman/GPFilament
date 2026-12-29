/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Linear differential equations with continuous coefficients -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal

noncomputable section

namespace GPFilament.Prelim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem primitive_deriv [CompleteSpace E] {f : ℝ → E} {a b s t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x => ∫ τ in s..x, f τ) (f t) (Icc a b) t := by
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private theorem deriv_right {u : ℝ → E} {v : E} {a b t : ℝ}
    (h : HasDerivWithinAt u v (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt u v (Ici t) t := by
  apply h.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin (s := Ici t),
    (eventually_lt_nhds ht.2).filter_mono (nhdsWithin_le_nhds (s := Ici t))] with x hx hxb
  exact ⟨ht.1.trans hx, hxb.le⟩

/-- Grönwall's inequality with continuous nonnegative coefficients and forcing. -/
theorem norm_le_exp_integral_mul {u u' : ℝ → E} {k g : ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hk₀ : ∀ t ∈ Icc a b, 0 ≤ k t) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, ‖u' t‖ ≤ k t * ‖u t‖ + g t) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ Real.exp (∫ τ in a..t, k τ) * (‖u a‖ + ∫ τ in a..t, g τ) := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  let K (x : ℝ) := ∫ τ in a..x, k τ
  let G (x : ℝ) := ∫ τ in a..x, g τ
  let B (δ x : ℝ) := Real.exp (K x) * (‖u a‖ + G x + δ * (x - a))
  have hK x hx : HasDerivWithinAt K (k x) (Icc a b) x := primitive_deriv hk ha hx
  have hG x hx : HasDerivWithinAt G (g x) (Icc a b) x := primitive_deriv hg ha hx
  have hB (δ x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (B δ) (k x * B δ x + Real.exp (K x) * (g x + δ)) (Icc a b) x := by
    convert (hK x hx).exp.mul
      (((hG x hx).const_add ‖u a‖).add
        (((hasDerivWithinAt_id x (Icc a b)).sub_const a).const_mul δ)) using 1
    · rfl
    · simp [B]
      ring
  have bound (δ : ℝ) (hδ : 0 < δ) : ‖u t‖ ≤ B δ t := by
    apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
      (fun x hx => (hu x hx).continuousWithinAt)
      (fun x hx => deriv_right (hu x ⟨hx.1, hx.2.le⟩) hx)
      (B' := fun x => k x * B δ x + Real.exp (K x) * (g x + δ))
    · simp [B, K, G]
    · exact fun x hx => (hB δ x hx).continuousWithinAt
    · exact fun x hx => deriv_right (hB δ x ⟨hx.1, hx.2.le⟩) hx
    · intro x hx he
      have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
      have hK₀ : 0 ≤ K x := intervalIntegral.integral_nonneg hx.1
        (fun y hy => hk₀ y ⟨hy.1, hy.2.trans hx'.2⟩)
      have hexp : 1 ≤ Real.exp (K x) := Real.one_le_exp hK₀
      have hgain := mul_le_mul_of_nonneg_right hexp (add_nonneg (hg₀ x hx') hδ.le)
      have h' := h x hx'
      rw [he] at h'
      linarith
    · exact ht
  have hc : Continuous (fun δ => B δ t) := by unfold B; fun_prop
  have hlim : ‖u t‖ ≤ B 0 t :=
    ContinuousWithinAt.closure_le (f := fun _ => ‖u t‖) (g := fun δ => B δ t)
      (by simp : (0 : ℝ) ∈ closure (Ioi 0)) continuousWithinAt_const hc.continuousWithinAt
      (fun δ hδ => bound δ hδ)
  simpa [B, K, G] using hlim

/-- A two-time evolution operator for the equation (u'=A(t)u) on a closed interval. -/
structure IsPropagator (A : ℝ → E →L[ℝ] E) (a b : ℝ) (U : ℝ → ℝ → E →L[ℝ] E) : Prop where
  /-- Evolution from a time to itself is the identity. -/
  self : ∀ s ∈ Icc a b, U s s = 1
  /-- The first time variable solves the differential equation. -/
  hasDerivWithinAt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    HasDerivWithinAt (fun τ => U τ s) (A t * U t s) (Icc a b) t

private theorem integral_exp_weight (K s t : ℝ) :
    (∫ x in min s t..max s t, K * Real.exp (K * |x - s|)) =
      Real.exp (K * |t - s|) - 1 := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc
      _ = ∫ x in s..t, K * Real.exp (K * (x - s)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hst] at hx
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      _ = _ := by
        have hd (x : ℝ) : HasDerivAt (fun y => Real.exp (K * (y - s)))
            (K * Real.exp (K * (x - s))) x := by
          simpa [mul_comm] using (((hasDerivAt_id x).sub_const s).const_mul K).exp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((by fun_prop : Continuous (fun x => K * Real.exp (K * (x - s)))).intervalIntegrable _ _)]
        simp
  · rw [min_eq_right hts, max_eq_left hts, abs_of_nonpos (sub_nonpos.mpr hts)]
    calc
      _ = ∫ x in t..s, K * Real.exp (K * (s - x)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hts] at hx
        dsimp only
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
      _ = _ := by
        have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (K * (s - y)))
            (K * Real.exp (K * (s - x))) x := by
          convert (((hasDerivAt_id x).const_sub s).const_mul K).exp.neg using 1
          · rfl
          · simp [mul_comm]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((by fun_prop : Continuous (fun x => K * Real.exp (K * (s - x)))).intervalIntegrable _ _)]
        simp [neg_sub]
        ring

private theorem solution_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    (hA : ContinuousOn A (Icc a b)) (hs : s ∈ Icc a b) (v : E) :
    ∃ u : ℝ → E, u s = v ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (A t (u t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K := 2 * (max M 0 + 1)
  let w (x : ℝ) := Real.exp (K * |x - s|)
  have hw : Continuous w := by unfold w; fun_prop
  have hw₀ (x : ℝ) : 0 < w x := Real.exp_pos _
  let F (u : C(Icc a b, E)) (x : ℝ) := A x (w x • IccExtend (hs.1.trans hs.2) u x)
  have hF (u) : ContinuousOn (F u) (Icc a b) := by
    have hu := (continuous_IccExtend_iff (h := hs.1.trans hs.2)).mpr u.continuous
    exact hA.clm_apply (hw.continuousOn.smul hu.continuousOn)
  let T (u : C(Icc a b, E)) : C(Icc a b, E) :=
    ⟨fun x => (w x)⁻¹ • (v + ∫ τ in s..x, F u τ), by
      have hp : ContinuousOn (fun x => ∫ τ in s..x, F u τ) (Icc a b) :=
        fun x hx => (primitive_deriv (hF u) hs hx).continuousWithinAt
      exact ((hw.continuousOn.inv₀ (fun x _ => (hw₀ x).ne')).smul
        (continuousOn_const.add hp)).domRestrict⟩
  have hT (u z : C(Icc a b, E)) : ‖T u - T z‖ ≤ (1 / 2 : ℝ) * ‖u - z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have hi (y : C(Icc a b, E)) : IntervalIntegrable (F y) volume s x :=
      ((hF y).mono (uIcc_subset_Icc hs x.property)).intervalIntegrable
    have hd : (T u - T z) x =
        (w x)⁻¹ • ∫ τ in s..x, (F u τ - F z τ) := by
      change ((w x)⁻¹ • (v + ∫ τ in s..x, F u τ)) -
        ((w x)⁻¹ • (v + ∫ τ in s..x, F z τ)) = _
      rw [← smul_sub, intervalIntegral.integral_sub (hi u) (hi z), add_sub_add_left_eq_sub]
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw₀ x))]
    have hsub : uIcc s (x : ℝ) ⊆ Icc a b := uIcc_subset_Icc hs x.property
    have hint :
        ‖∫ τ in s..x, (F u τ - F z τ)‖ ≤ w x * ((1 / 2 : ℝ) * ‖u - z‖) := by
      calc
        _ ≤ ∫ τ in min s (x : ℝ)..max s (x : ℝ), ‖F u τ - F z τ‖ := by
          rw [intervalIntegral.integral_of_le (min_le_max)]
          exact intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ τ in min s (x : ℝ)..max s (x : ℝ), (‖u - z‖ / 2) * (K * w τ) := by
          apply intervalIntegral.integral_mono_on (min_le_max)
          · exact (((hF u).sub (hF z)).norm.mono hsub).intervalIntegrable_of_Icc
              (μ := volume) (min_le_max)
          · have hc : Continuous (fun τ => (‖u - z‖ / 2) * (K * w τ)) := by fun_prop
            exact hc.intervalIntegrable _ _
          · intro τ hτ
            have hτ' := hsub hτ
            have hclm : ‖A τ‖ ≤ K / 2 := by
              dsimp [K]
              linarith [hM τ hτ', le_max_left M 0]
            unfold F
            rw [← map_sub, ← smul_sub, IccExtend_of_mem _ _ hτ', IccExtend_of_mem _ _ hτ']
            calc
              _ ≤ ‖A τ‖ * ‖w τ • (u ⟨τ, hτ'⟩ - z ⟨τ, hτ'⟩)‖ :=
                (A τ).le_opNorm _
              _ ≤ (K / 2) * (w τ * ‖u - z‖) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw₀ τ)]
                exact mul_le_mul hclm
                  (mul_le_mul_of_nonneg_left ((u - z).norm_coe_le_norm ⟨τ, hτ'⟩) (hw₀ τ).le)
                  (by positivity) (by positivity)
              _ = _ := by ring
        _ = (‖u - z‖ / 2) * (w x - 1) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_weight K s x]
        _ ≤ _ := by nlinarith [norm_nonneg (u - z)]
    calc
      _ ≤ (w x)⁻¹ * (w x * ((1 / 2 : ℝ) * ‖u - z‖)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hw₀ x).ne', one_mul]
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u z => ?_⟩
    simpa [dist_eq_norm] using hT u z
  let z := hcontract.fixedPoint T
  have hz : T z = z := hcontract.fixedPoint_isFixedPt
  let u (x : ℝ) := w x • IccExtend (hs.1.trans hs.2) z x
  have he (t : ℝ) (ht : t ∈ Icc a b) : u t = v + ∫ τ in s..t, F z τ := by
    have hh := DFunLike.congr_fun hz ⟨t, ht⟩
    change (w t)⁻¹ • (v + ∫ τ in s..t, F z τ) = z ⟨t, ht⟩ at hh
    dsimp [u]
    rw [IccExtend_of_mem _ _ ht, ← hh, smul_inv_smul₀ (hw₀ t).ne']
  refine ⟨u, by simpa using he s hs, fun t ht => ?_⟩
  exact ((primitive_deriv (hF z) hs ht).const_add v).congr_of_mem he ht

/-- A continuous coefficient on a compact interval admits a two-time propagator. -/
theorem exists_isPropagator [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : ContinuousOn A (Icc a b)) : ∃ U, IsPropagator A a b U := by
  classical
  have h (s : Icc a b) := solution_exists
    (A := fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A t))
    ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous.comp_continuousOn hA)
    s.property (1 : E →L[ℝ] E)
  choose u hu hdu using h
  let U (t s : ℝ) := if hs : s ∈ Icc a b then u ⟨s, hs⟩ t else 1
  refine ⟨U, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩⟩
  · simpa only [U, dite_eq_left hs] using hu ⟨s, hs⟩
  · have hh := hdu ⟨s, hs⟩ t ht
    change HasDerivWithinAt (fun x => u ⟨s, hs⟩ x) (A t * u ⟨s, hs⟩ t) (Icc a b) t at hh
    simpa only [U, dite_eq_left hs] using hh

private theorem homogeneous_bound {u u' : ℝ → E} {k : ℝ → ℝ} {a b s t : ℝ}
    (hk : ContinuousOn k (Icc a b)) (hk₀ : ∀ x ∈ Icc a b, 0 ≤ k x)
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, ‖u' x‖ ≤ k x * ‖u x‖) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u t‖ ≤ Real.exp |∫ τ in s..t, k τ| * ‖u s‖ := by
  rcases le_total s t with hst | hts
  · have hm : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst (fun x hx => hk₀ x (hm hx)))]
    simpa using norm_le_exp_integral_mul (hk.mono hm) (g := 0) continuousOn_const
      (fun x hx => hk₀ x (hm hx)) (fun _ _ => le_rfl)
      (fun x hx => (hu x (hm hx)).mono hm) (fun x hx => by simpa using h x (hm hx))
      t ⟨hst, le_rfl⟩
  · have hm : MapsTo (fun x : ℝ => -x) (Icc (-s) (-t)) (Icc a b) :=
      fun x hx => ⟨ht.1.trans (le_neg.mp hx.2), (neg_le.mp hx.1).trans hs.2⟩
    have hd (x) (hx : x ∈ Icc (-s) (-t)) :
        HasDerivWithinAt (fun y => u (-y)) (-u' (-x)) (Icc (-s) (-t)) x := by
      have h' := (hu (-x) (hm hx)).scomp x (hasDerivAt_neg x).hasDerivWithinAt hm
      change HasDerivWithinAt (fun y => u (-y)) ((-1 : ℝ) • u' (-x)) (Icc (-s) (-t)) x at h'
      simpa only [neg_smul, one_smul] using h'
    have hh := norm_le_exp_integral_mul (u := fun x => u (-x)) (k := fun x => k (-x))
      (hk.comp continuous_neg.continuousOn hm) (g := 0) continuousOn_const
      (fun x hx => hk₀ _ (hm hx)) (fun _ _ => le_rfl) hd
      (fun x hx => by simpa using h _ (hm hx)) (-t) ⟨neg_le_neg hts, le_rfl⟩
    have hn := intervalIntegral.integral_nonneg (μ := volume) hts
      (fun x hx => hk₀ x (Icc_subset_Icc ht.1 hs.2 hx))
    rw [intervalIntegral.integral_symm t s, abs_neg, abs_of_nonneg hn]
    simpa [intervalIntegral.integral_comp_neg] using hh

namespace IsPropagator

variable {A : ℝ → E →L[ℝ] E} {a b : ℝ} {U : ℝ → ℝ → E →L[ℝ] E}

/-- Evolution through an intermediate time agrees with direct evolution. -/
theorem mul_eq (hU : IsPropagator A a b U) (hA : ContinuousOn A (Icc a b)) {r s t : ℝ}
    (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : U t s * U s r = U t r := by
  let v (x : ℝ) := U x s * U s r - U x r
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt v (A x * v x) (Icc a b) x := by
    have hh := ((hU.hasDerivWithinAt s hs x hx).mul_const (U s r)).sub
      (hU.hasDerivWithinAt r hr x hx)
    change HasDerivWithinAt v ((A x * U x s) * U s r - A x * U x r) (Icc a b) x at hh
    simpa only [v, mul_sub, mul_assoc] using hh
  have hz : v s = 0 := by simp [v, hU.self s hs]
  have hb := homogeneous_bound hA.norm (fun x _ => norm_nonneg (A x))
    hd (fun x _ => norm_mul_le (A x) (v x)) hs ht
  simpa [hz, v, sub_eq_zero] using hb

/-- The operator norm is bounded by the exponential of the integrated coefficient norm. -/
theorem norm_le (hU : IsPropagator A a b U) (hA : ContinuousOn A (Icc a b)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ‖U t s‖ ≤ Real.exp |∫ τ in s..t, ‖A τ‖| := by
  calc
    _ ≤ Real.exp |∫ τ in s..t, ‖A τ‖| * ‖U s s‖ :=
      homogeneous_bound (u := fun x => U x s) hA.norm
        (fun _ _ => norm_nonneg _) (hU.hasDerivWithinAt s hs)
        (fun x _ => norm_mul_le (A x) (U x s)) hs ht
    _ ≤ _ := by
      rw [hU.self s hs]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
        (Real.exp_pos _).le).trans_eq (mul_one _)

private theorem fixed_start_continuous (hU : IsPropagator A a b U) {s : ℝ}
    (hs : s ∈ Icc a b) : ContinuousOn (fun t => U t s) (Icc a b) :=
  fun t ht => (hU.hasDerivWithinAt s hs t ht).continuousWithinAt

private theorem fixed_end_continuous (hU : IsPropagator A a b U)
    (hA : ContinuousOn A (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    ContinuousOn (fun x => U s x) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hm := (norm_nonneg (A s)).trans (hM s hs)
  intro t ht
  change Tendsto (fun x => U s x) (𝓝[Icc a b] t) (𝓝 (U s t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x => ‖1 - U x t‖) (𝓝[Icc a b] t) (𝓝 0) := by
    have hh : ContinuousWithinAt (fun x => ‖1 - U x t‖) (Icc a b) t :=
      (continuousWithinAt_const.sub (hU.fixed_start_continuous ht t ht)).norm
    simpa only [ContinuousWithinAt, hU.self t ht, sub_self, norm_zero] using hh
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul (Real.exp ((b - a) * M)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hbound : ‖U s x‖ ≤ Real.exp ((b - a) * M) := by
    apply (hU.norm_le hA hx hs).trans
    apply Real.exp_le_exp.mpr
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · rw [mul_comm (b - a) M]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hs.1, hs.2, hx.1, hx.2],
          by linarith [hs.1, hs.2, hx.1, hx.2]⟩) hm
    · exact fun y hy => by
        rw [norm_norm]
        exact hM y ((uIcc_subset_Icc hx hs) (uIoc_subset_uIcc hy))
  calc
    _ = ‖U s x * (1 - U x t)‖ := by rw [mul_sub, mul_one, hU.mul_eq hA ht hx hs]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- The propagator is jointly continuous in its two times. -/
theorem continuousOn (hU : IsPropagator A a b U) (hA : ContinuousOn A (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc a b ×ˢ Icc a b) := by
  intro p hp
  have hs : p.2 ∈ Icc a b := hp.2
  have h₁ : ContinuousOn (fun q : ℝ × ℝ => U q.1 p.2) (Icc a b ×ˢ Icc a b) :=
    (hU.fixed_start_continuous hs).comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have h₂ : ContinuousOn (fun q : ℝ × ℝ => U p.2 q.2) (Icc a b ×ˢ Icc a b) :=
    (hU.fixed_end_continuous hA hs).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  exact ((h₁.mul h₂) p hp).congr_of_mem (fun q hq => (hU.mul_eq hA hq.2 hs hq.1).symm) hp

end IsPropagator

end GPFilament.Prelim
