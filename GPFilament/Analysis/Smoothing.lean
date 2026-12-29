/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Paths
public import GPFilament.Analysis.Averages
public import GPFilament.Analysis.PathJets
import all GPFilament.Analysis.PathJets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smoothing operators on the space of periodic paths

Node S3 of `BLUEPRINT.md`: finite-order smoothing in the even parabolic grades, the interpolation inequality that follows from it, and the operators
in the normalised grades of the Nash–Moser iteration.
-/

@[expose] public section

open Function Set Filter MeasureTheory
open scoped ContDiff Interval Topology

noncomputable section

namespace GPFilament

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L T : ℝ}

/-- The gain, approximation, and component-preservation estimates on even path grades. -/
abbrev HasPathSmoothing (hL : 0 < L) (hT : 0 < T) (G : ℕ)
    (S : ℝ → pathSpace L T E →ₗ[ℝ] pathSpace L T E) (C : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∀ a b : ℕ, Even a → Even b → a ≤ b → b ≤ a + G → ∀ v,
    pathSeminorm hL hT b (S κ v) ≤ C b * (κ ^ (b - a) * pathSeminorm hL hT a v) ∧
    κ ^ (b - a) * pathSeminorm hL hT a (S κ v - v) ≤ C b * pathSeminorm hL hT b v ∧
    ∀ ℓ : E →L[ℝ] ℝ, (∀ s s' t, ℓ ((v : ℝ → ℝ → E) s t) = ℓ ((v : ℝ → ℝ → E) s' t)) →
      ∀ s s' t, ℓ ((S κ v : ℝ → ℝ → E) s t) = ℓ ((S κ v : ℝ → ℝ → E) s' t)

theorem pathSeminorm_interpolate_of_smoothing (hL : 0 < L) (hT : 0 < T) {a b c : ℕ}
    (ha : Even a) (hb : Even b) (hc : Even c) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : ∃ S C, HasPathSmoothing (E := E) hL hT (c - a) S C) :
    ∃ C : ℝ, ∀ v : pathSpace L T E,
      pathSeminorm hL hT b v ^ (c - a) ≤ C *
        (pathSeminorm hL hT a v ^ (c - b) * pathSeminorm hL hT c v ^ (b - a)) := by
  obtain ⟨S, C, hS⟩ := hs
  by_cases hac : a = c
  · have hb' : b = c := by omega
    subst a; subst b
    exact ⟨1, fun _ => by simp⟩
  let C₀ := max 1 (C b + C c)
  refine ⟨C₀ ^ (c - a), fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, zero_pow (show c - a ≠ 0 by omega)]
    positivity
  let N := fun m => pathSeminorm (E := E) hL hT m
  have hN := isGraded_path (E := E) hL hT
  have hNa : 0 < N a v := lt_of_le_of_ne (apply_nonneg _ _) fun he => hv (hN.separated v
    (le_antisymm ((hN.mono (Nat.zero_le a) v).trans_eq he.symm) (apply_nonneg _ _)))
  let r := N c v / N a v
  have hr : 1 ≤ r := (one_le_div hNa).mpr (hN.mono (hab.trans hbc) v)
  let κ := r ^ ((c - a : ℕ) : ℝ)⁻¹
  have hκ : 1 ≤ κ := Real.one_le_rpow hr (by positivity)
  have hκpow : κ ^ (c - a) = r := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hr), inv_mul_cancel₀ (by exact_mod_cast
      (show c - a ≠ 0 by omega)), Real.rpow_one]
  have habc : c - b + (b - a) = c - a := by omega
  have hκ₁ : 0 < κ ^ (c - b) := pow_pos (zero_lt_one.trans_le hκ) _
  have hdiv : κ ^ (c - b) * (κ ^ (b - a) * N a v) = N c v := by
    rw [← mul_assoc, ← pow_add, habc, hκpow, div_mul_cancel₀ _ hNa.ne']
  have hgain := (hS κ hκ a b ha hb hab (by omega) v).1
  have herr := (hS κ hκ b c hb hc hbc (by omega) v).2.1
  have hsmall : N b (S κ v - v) ≤ C c * (κ ^ (b - a) * N a v) := by
    apply (mul_le_mul_iff_right₀ hκ₁).mp
    rw [mul_left_comm, hdiv]
    exact herr
  have hsum : N b v ≤ C₀ * (κ ^ (b - a) * N a v) := by
    calc
      _ = N b (S κ v - (S κ v - v)) := by rw [sub_sub_cancel]
      _ ≤ N b (S κ v) + N b (S κ v - v) := map_sub_le_add _ _ _
      _ ≤ C b * (κ ^ (b - a) * N a v) + C c * (κ ^ (b - a) * N a v) := add_le_add hgain hsmall
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc
    _ ≤ (C₀ * (κ ^ (b - a) * N a v)) ^ (c - a) := pow_le_pow_left₀ (apply_nonneg _ _) hsum _
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (b - a), pow_mul, hκpow, div_pow]
      change _ = C₀ ^ (c - a) * (N a v ^ (c - b) * N c v ^ (b - a))
      rw [show N a v ^ (c - a) = N a v ^ (c - b) * N a v ^ (b - a) by rw [← pow_add, habc] ]
      field_simp

theorem smoothing_grades_of_scale (hL : 0 < L) (hT : 0 < T)
    (hs : ∃ S C, HasPathSmoothing (E := E) hL hT 460 S C) :
    ∃ (S : ℝ → pathSpace L T E →ₗ[ℝ] pathSpace L T E) (C : ℕ → ℝ),
      ∀ θ : ℝ, ∀ a b : ℕ, ∀ v, 1 ≤ θ → a ≤ b → b ≤ a + 23 →
        pathSeminorm hL hT (40 + 20 * b) (S θ v) ≤ C b * (θ ^ (b - a) * pathSeminorm hL hT (40 + 20 * a) v) ∧
        θ ^ (b - a) * pathSeminorm hL hT (40 + 20 * a) (S θ v - v) ≤ C b * pathSeminorm hL hT (40 + 20 * b) v ∧
        ∀ ℓ : E →L[ℝ] ℝ, (∀ s s' t, ℓ ((v : ℝ → ℝ → E) s t) = ℓ ((v : ℝ → ℝ → E) s' t)) →
          ∀ s s' t, ℓ ((S θ v : ℝ → ℝ → E) s t) = ℓ ((S θ v : ℝ → ℝ → E) s' t) := by
  obtain ⟨S, C, hS⟩ := hs
  refine ⟨fun θ => S (θ ^ (1 / 20 : ℝ)), fun b => C (40 + 20 * b), fun θ a b v hθ hab hgap => ?_⟩
  have he (m : ℕ) : Even (40 + 20 * m) := ⟨20 + 10 * m, by omega⟩
  have h := hS (θ ^ (1 / 20 : ℝ)) (Real.one_le_rpow hθ (by norm_num))
    (40 + 20 * a) (40 + 20 * b) (he a) (he b) (by omega) (by omega) v
  have hp : (θ ^ (1 / 20 : ℝ)) ^ (40 + 20 * b - (40 + 20 * a)) = θ ^ (b - a) := by
    rw [show 40 + 20 * b - (40 + 20 * a) = 20 * (b - a) by omega, pow_mul,
      ← Real.rpow_mul_natCast (zero_le_one.trans hθ), show (1 / 20 : ℝ) * (20 : ℕ) = 1 by norm_num,
      Real.rpow_one]
  simpa only [hp] using h

section Construction

variable [CompleteSpace E]

private theorem timeError_bound (hL : 0 < L) (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (side : Bool) (f : pathSpace L T E) {t : ℝ} (ht : t ∈ Icc 0 T) (j q r : ℕ) (hr : 0 < r) (hG : r ≤ G + 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : ∀ z ∈ Icc 0 1, |K.primitive r z| ≤ A)
    (hF : ∀ τ, circleL2 L (fun s => (weightedPathJet hT side f).value (j + r) q (s, τ)) ≤ B) :
    circleL2 L (fun s => (smoothedTimeJet hT K hh side f).value j q (s, t) -
      (weightedPathJet hT side f).value j q (s, t)) ≤ h ^ r * (A * B) := by
  have he (s : ℝ) := K.average_sub_eq hr hG (h := signedTime h side)
    (fun n z => (weightedPathJet hT side f).value (j + n) q (s, t + z * signedTime h side))
    (fun i => ((timeTrajectory hT hh side f ht j q).1 i).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨mem_univ s, hz⟩))
    (fun i => (timeTrajectory hT hh side f ht j q).2 i s)
  have he' : (fun s => (smoothedTimeJet hT K hh side f).value j q (s, t) -
      (weightedPathJet hT side f).value j q (s, t)) =
      (- signedTime h side) ^ r • fun s => intervalAverage 0 1 (K.primitive r)
        (fun z => (weightedPathJet hT side f).value (j + r) q (s, t + z * signedTime h side)) := by
    funext s
    simpa [smoothedTimeJet, PathJet.average, shiftAverage, Prod.mk_add_mk, Prod.smul_mk] using he s
  rw [he', circleL2_const_smul, norm_pow]
  have hn : ‖-signedTime h side‖ = h := by cases side <;> simp [signedTime, abs_of_pos hh]
  rw [hn]
  exact mul_le_mul_of_nonneg_left (timeKernel_bound hL hT hh side f ht (j + r) q
    (K.continuous_primitive r) hA hB hW hF) (by positivity)

omit [CompleteSpace E] in
private theorem spaceKernel_bound (hL : 0 < L) {f : ℝ → E} (hf : Continuous f) (hp : Periodic f L)
    {w : ℝ → ℝ} (hw : Continuous w) (δ : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : ∀ z ∈ Icc 0 1, |w z| ≤ A) (hF : circleL2 L f ≤ B) :
    circleL2 L (fun s => intervalAverage 0 1 w (fun z => f (s + z * δ))) ≤ A * B := by
  have hc : Continuous (fun p : Plane => f (p.1 + p.2 * δ)) := hf.comp (by fun_prop)
  exact circleL2_intervalAverage_le hL.le hA hB hw.continuousOn (f := fun s z => f (s + z * δ))
    hc.continuousOn (fun z hz => ⟨hW z hz, (circleL2_translate hp (z * δ)).le.trans hF⟩)

private theorem spaceGain_bound (hL : 0 < L) {G : ℕ} (K : MomentKernel G) {U : Set Plane}
    (J : PathJet U E) {t : ℝ} (ht : ∀ s, (s, t) ∈ U) (j q r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : ∀ z ∈ Icc 0 1, |iteratedDeriv r K.toFun z| ≤ A)
    (hp : Periodic (fun s => J.value j q (s, t)) L) (hF : circleL2 L (fun s => J.value j q (s, t)) ≤ B) :
    circleL2 L (fun s => shiftAverage K.toFun (δ, 0) (J.value j (q + r)) (s, t)) ≤ δ⁻¹ ^ r * (A * B) := by
  have he (s : ℝ) := K.average_gain_eq (i := 0) r hδ.ne'
    (fun n z => J.value j (q + n) (s + z * δ, t))
    (fun i => ((J.smooth j (q + i)).continuousOn.comp_continuous (by fun_prop) (fun z => ht (s + z * δ))).continuousOn)
    (fun i z _ => by
      have hd : HasDerivAt (fun z : ℝ => (s + z * δ, t)) (δ, 0) z :=
        by simpa only [id_eq, one_mul] using
          (((hasDerivAt_id z).mul_const δ).const_add s).prodMk (hasDerivAt_const z t)
      simpa [pathDifferential, Function.comp_def, Nat.add_assoc] using
        ((J.deriv j (q + i) _ (ht (s + z * δ))).comp_hasDerivAt z hd).hasDerivWithinAt)
  have he' : (fun s => shiftAverage K.toFun (δ, 0) (J.value j (q + r)) (s, t)) =
      (-δ⁻¹) ^ r • fun s => shiftAverage (iteratedDeriv r K.toFun) (δ, 0) (J.value j q) (s, t) := by
    funext s
    simpa [shiftAverage, Prod.smul_mk] using he s
  rw [he', circleL2_const_smul, norm_pow, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc := (J.smooth j q).continuousOn.comp_continuous (continuous_id.prodMk continuous_const) ht
  exact mul_le_mul_of_nonneg_left (by
    simpa [shiftAverage, Prod.smul_mk] using spaceKernel_bound hL hc hp
      (smooth_iteratedDeriv K.smooth r).continuous δ hA hB hW hF) (by positivity)

private theorem timeJet_periodic (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (side : Bool) (f : pathSpace L T E) (j q : ℕ) (t : ℝ) :
    Periodic (fun s => (smoothedTimeJet hT K hh side f).value j q (s, t)) L := by
  intro s
  refine intervalIntegral.integral_congr fun z _ => congrArg (K.toFun z • ·) ?_
  simpa [weightedPathJet, pathJetOf, uncurry, Prod.smul_mk] using
    pathSpace.periodic (⟨_, mixedDeriv_path hT j q (weightPath (smooth_timeWeight T side) f)⟩ : pathSpace L T E)
      (t + z * signedTime h side) s

private theorem spaceError_bound (hL : 0 < L) (hT : 0 < T) {G : ℕ} (K : MomentKernel G) (f : pathSpace L T E)
    {t : ℝ} (j q r : ℕ) (hr : 0 < r) (hG : r ≤ G + 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : ∀ z ∈ Icc 0 1, |K.primitive r z| ≤ A)
    (hF : circleL2 L (mixedDeriv T j (q + r) (f : ℝ → ℝ → E) · t) ≤ B) :
    circleL2 L (fun s => shiftAverage K.toFun (δ, 0) (uncurry (mixedDeriv T j q (f : ℝ → ℝ → E))) (s, t) -
      mixedDeriv T j q (f : ℝ → ℝ → E) s t) ≤ δ ^ r * (A * B) := by
  let F n (s z : ℝ) := mixedDeriv T j (q + n) (f : ℝ → ℝ → E) (s + z * δ) t
  have hc n : Continuous (uncurry (F n)) :=
    (pathSpace.smooth_space (⟨_, mixedDeriv_path hT j (q + n) f⟩ : pathSpace L T E) t).smooth.continuous.comp (by fun_prop)
  have he (s : ℝ) := K.average_sub_eq hr hG (h := δ) (fun n => F n s)
    (fun i => ((hc i).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun i z _ => by
      let u := (⟨_, mixedDeriv_path hT j (q + i) f⟩ : pathSpace L T E)
      have hd := ((pathSpace.smooth_space u t).smooth.differentiable (by simp) (s + z * δ)).hasDerivAt
      have hz : HasDerivAt (fun z : ℝ => s + z * δ) δ z := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id z).mul_const δ).const_add s
      have hd' := hd.scomp z hz
      simpa [u, F, Function.comp_def, ← mixedDeriv_succ_space hT, Nat.add_assoc] using hd'.hasDerivWithinAt)
  have he' : (fun s => shiftAverage K.toFun (δ, 0) (uncurry (mixedDeriv T j q (f : ℝ → ℝ → E))) (s, t) -
      mixedDeriv T j q (f : ℝ → ℝ → E) s t) = (-δ) ^ r • fun s => intervalAverage 0 1 (K.primitive r) (F r s) := by
    funext s
    simpa [F, shiftAverage, Prod.smul_mk, uncurry] using he s
  rw [he', circleL2_const_smul, norm_pow, norm_neg, Real.norm_eq_abs, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (circleL2_intervalAverage_le hL.le hA hB
    (K.continuous_primitive r).continuousOn (hc r).continuousOn (fun z hz => ⟨hW z hz,
      (circleL2_translate (pathSpace.periodic (⟨_, mixedDeriv_path hT j (q + r) f⟩ : pathSpace L T E) t) _).le.trans hF⟩))
    (pow_nonneg hδ _)

private theorem allocate_gain {a b j q : ℕ} (ha : Even a) (hab : a ≤ b) (hb : 2 * j + q ≤ b) :
    ∃ i ≤ j, ∃ k ≤ q, 2 * (j - i) + (q - k) ≤ a ∧ 2 * i + k ≤ b - a := by
  obtain ⟨c, hc⟩ := ha
  let d := 2 * j + q - a
  let i := min j (d / 2)
  refine ⟨i, min_le_left _ _, d - 2 * i, ?_, ?_, ?_⟩ <;> dsimp only [i, d] <;> omega

omit [CompleteSpace E] in
private theorem weightPath_sum (f : pathSpace L T E) :
    weightPath (smooth_timeWeight T true) f + weightPath (smooth_timeWeight T false) f = f := by
  apply Subtype.ext; funext s t
  change timeCut T t • (f : ℝ → ℝ → E) s t + (1 - timeCut T t) • (f : ℝ → ℝ → E) s t = _
  rw [← add_smul, add_sub_cancel, one_smul]

private theorem timeJet_error_eq (hT : 0 < T) {G : ℕ} (K : MomentKernel G) {h : ℝ} (hh : 0 < h)
    (f : pathSpace L T E) (j q : ℕ) (s t : ℝ) :
    (smoothedTimeJet hT K hh true f).value j q (s, t) + (smoothedTimeJet hT K hh false f).value j q (s, t) -
      mixedDeriv T j q (f : ℝ → ℝ → E) s t =
    ((smoothedTimeJet hT K hh true f).value j q (s, t) - (weightedPathJet hT true f).value j q (s, t)) +
    ((smoothedTimeJet hT K hh false f).value j q (s, t) - (weightedPathJet hT false f).value j q (s, t)) := by
  have he := congrFun (congrFun (mixedDeriv_add hT j q (weightPath (smooth_timeWeight T true) f)
    (weightPath (smooth_timeWeight T false) f)) s) t
  rw [weightPath_sum] at he
  simp only [weightedPathJet, pathJetOf, uncurry, he, Pi.add_apply]
  abel

/-- Finite-order smoothing in the even parabolic grades. -/
theorem smoothing_scale (hL : 0 < L) (hT : 0 < T) (G : ℕ) :
    ∃ (S : ℝ → pathSpace L T E →ₗ[ℝ] pathSpace L T E) (C : ℕ → ℝ), HasPathSmoothing hL hT G S C := by
  obtain ⟨K⟩ := momentKernel_exists G
  obtain ⟨D₁, hD₁, hder⟩ := exists_uniformOn_derivative_bound (a := 0) (b := 1)
    (fun r => iteratedDeriv r K.toFun) (fun r => (smooth_iteratedDeriv K.smooth r).continuous)
  obtain ⟨D₂, hD₂, hprim⟩ := exists_uniformOn_derivative_bound (a := 0) (b := 1) K.primitive K.continuous_primitive
  obtain ⟨W₁, hW₁, hw₁⟩ := weightedJet_circleL2_bound (E := E) hL hT true
  obtain ⟨W₂, hW₂, hw₂⟩ := weightedJet_circleL2_bound (E := E) hL hT false
  let W m := ∑ n ∈ Finset.range (m + 1), (W₁ n + W₂ n)
  have hW m : 0 ≤ W m := Finset.sum_nonneg fun n _ => add_nonneg (hW₁ n) (hW₂ n)
  have hW' m n (hn : n ≤ m) : W₁ n + W₂ n ≤ W m :=
    Finset.single_le_sum (fun i _ => add_nonneg (hW₁ i) (hW₂ i)) (Finset.mem_range.mpr (by omega))
  let c := T / 3
  have hc : 0 < c := by positivity
  let δ (κ : ℝ) := (max 1 κ)⁻¹
  have hd κ : 0 < δ κ := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  let h κ := c * (δ κ)^2
  have hh κ : 0 < h κ := by dsimp [h]; positivity
  let M b := max 1 (max c c⁻¹) ^ b
  let R b := D₁ b ^ 2 * W b * M b
  let A b := (D₁ b * D₂ b * W b * M b + D₂ b)
  let C b := (pathIndices b).card * (R b + A b) + 1
  have hM b : 1 ≤ M b := one_le_pow₀ (le_max_left _ _)
  have hR b : 0 ≤ R b := mul_nonneg (mul_nonneg (sq_nonneg _) (hW b)) (zero_le_one.trans (hM b))
  have hA b : 0 ≤ A b := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hD₁ b) (hD₂ b))
    (hW b)) (zero_le_one.trans (hM b))) (hD₂ b)
  refine ⟨fun κ => smoothPath hT K (hh κ) (δ κ), C, fun κ hκ a b ha hb hab hgap f => ?_⟩
  have hδeq : δ κ = κ⁻¹ := by dsimp [δ]; rw [max_eq_right hκ]
  let S : pathSpace L T E →ₗ[ℝ] pathSpace L T E := smoothPath hT K (hh κ) (δ κ)
  let J₁ := smoothedTimeJet hT K (hh κ) true f
  let J₂ := smoothedTimeJet hT K (hh κ) false f
  let N := fun m => pathSeminorm (E := E) hL hT m
  have hN m : 0 ≤ N m f := apply_nonneg _ _
  have gain : N b (S f) ≤ (pathIndices b).card * R b * (κ ^ (b - a) * N a f) := by
    rw [pathSeminorm_apply]
    refine (pathNorm_le_of_mixed_bound hT _ (B := R b * (κ ^ (b - a) * N a f)) (fun j q hjq t ht => ?_)).trans_eq (by ring)
    obtain ⟨i, hi, k, hk, hlow, hcost⟩ := allocate_gain ha hab hjq
    have hb' : i ≤ b ∧ k ≤ b := by omega
    have hf₁ := timeGain_bound hL hT K (hh κ) true f ht (j - i) (q - k) i (hD₁ b)
      (mul_nonneg (hW₁ a) (hN a)) (hder b i hb'.1)
      (hw₁ a _ _ hlow f)
    have hf₂ := timeGain_bound hL hT K (hh κ) false f ht (j - i) (q - k) i (hD₁ b)
      (mul_nonneg (hW₂ a) (hN a)) (hder b i hb'.1)
      (hw₂ a _ _ hlow f)
    rw [Nat.sub_add_cancel hi] at hf₁ hf₂
    let J := J₁.add J₂
    have hB : circleL2 L (fun s => J.value j (q - k) (s, t)) ≤ (h κ)⁻¹ ^ i * (D₁ b * (W b * N a f)) := by
      have hs₁ := (J₁.smooth j (q - k)).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun s => timeStrip_mem _ (hh κ) ht s)
      have hs₂ := (J₂.smooth j (q - k)).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun s => timeStrip_mem _ (hh κ) ht s)
      calc
        _ ≤ _ := circleL2_add_le hL.le hs₁ hs₂
        _ ≤ _ := add_le_add hf₁ hf₂
        _ = (h κ)⁻¹ ^ i * (D₁ b * ((W₁ a + W₂ a) * N a f)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hW' b a hab) (hN a)) (hD₁ b)) (by positivity)
    have hs := spaceGain_bound hL K J (fun s => timeStrip_mem _ (hh κ) ht s) j (q - k) k (hd κ)
      (hD₁ b) (mul_nonneg (by positivity) (mul_nonneg (hD₁ b) (mul_nonneg (hW b) (hN a)))) (hder b k hb'.2)
      ((timeJet_periodic hT K (hh κ) true f j (q - k) t).add
        (timeJet_periodic hT K (hh κ) false f j (q - k) t)) hB
    rw [Nat.sub_add_cancel hk] at hs
    simp only [S, mixedDeriv_smoothPath hT K (hh κ) (δ κ) f j q ht]
    refine hs.trans ?_
    have hn : c⁻¹ ^ i ≤ M b := (pow_le_pow_left₀ (by positivity)
      (le_max_right c c⁻¹ |>.trans (le_max_right (1 : ℝ) _)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hb'.1)
    have hm : κ ^ (k + 2 * i) ≤ κ ^ (b - a) := pow_le_pow_right₀ hκ (by omega)
    calc
      _ = (D₁ b ^ 2 * W b * c⁻¹ ^ i) * (κ ^ (k + 2 * i) * N a f) := by
        simp only [h, hδeq, mul_inv, inv_pow, inv_inv, mul_pow, pow_add, pow_mul]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg _) (hW b)))
        (mul_le_mul_of_nonneg_right hm (hN a)) (mul_nonneg (by positivity) (hN a)) (hR b)
  have hCR : (pathIndices b).card * R b + 1 ≤ C b := by
    dsimp [C]; rw [mul_add]; linarith [mul_nonneg (Nat.cast_nonneg (pathIndices b).card) (hA b)]
  have gain' : N b (S f) ≤ C b * (κ ^ (b - a) * N a f) :=
    gain.trans (mul_le_mul_of_nonneg_right (hCR.trans' (le_add_of_nonneg_right zero_le_one))
      (mul_nonneg (pow_nonneg (zero_le_one.trans hκ) _) (hN a)))
  refine ⟨gain', ?_, fun ℓ hℓ s s' t => ?_⟩
  · by_cases he : a = b
    · subst a
      simp only [Nat.sub_self, pow_zero, one_mul] at gain ⊢
      calc
        _ ≤ _ := (map_sub_le_add _ _ _).trans (add_le_add gain le_rfl)
        _ = ((pathIndices b).card * R b + 1) * N b f := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCR (hN b)
    · have hp : 0 < b - a := by omega
      let r := (b - a) / 2
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      have hpar : 2 * r = b - a := by dsimp [r]; omega
      have hr : 0 < r := by omega
      have hrG : r ≤ G + 1 := by omega
      have hPG : b - a ≤ G + 1 := by omega
      have hErr : N a (S f - f) ≤ (pathIndices a).card * (A b * (κ⁻¹ ^ (b - a) * N b f)) := by
        rw [pathSeminorm_apply]
        refine pathNorm_le_of_mixed_bound hT _ fun j q hjq t ht => ?_
        let O : ℝ → E := fun s => mixedDeriv T j q (f : ℝ → ℝ → E) s t
        let V := fun s => J₁.value j q (s, t) + J₂.value j q (s, t)
        have hO : Continuous O := (pathSpace.smooth_space (⟨_, mixedDeriv_path hT j q f⟩ : pathSpace L T E) t).smooth.continuous
        have hJ (σ : Bool) : Continuous (fun s => (smoothedTimeJet hT K (hh κ) σ f).value j q (s, t)) :=
          ((smoothedTimeJet hT K (hh κ) σ f).smooth j q).continuousOn.comp_continuous
            (continuous_id.prodMk continuous_const) (fun s => timeStrip_mem _ (hh κ) ht s)
        have hV : Continuous V := (hJ true).add (hJ false)
        have hWj : 2 * (j + r) + q ≤ b := by omega
        have hB : circleL2 L (V - O) ≤ (h κ)^r * (D₂ b * (W b * N b f)) := by
          calc
            _ ≤ _ := by
              simp_rw [show V - O = (fun s => J₁.value j q (s, t) - (weightedPathJet hT true f).value j q (s, t)) +
                (fun s => J₂.value j q (s, t) - (weightedPathJet hT false f).value j q (s, t)) from
                  funext fun s => timeJet_error_eq hT K (hh κ) f j q s t]
              exact circleL2_add_le hL.le ((hJ true).sub (pathSpace.smooth_space
                (⟨_, mixedDeriv_path hT j q (weightPath (smooth_timeWeight T true) f)⟩ : pathSpace L T E) t).smooth.continuous)
                ((hJ false).sub (pathSpace.smooth_space
                (⟨_, mixedDeriv_path hT j q (weightPath (smooth_timeWeight T false) f)⟩ : pathSpace L T E) t).smooth.continuous)
            _ ≤ _ := add_le_add (timeError_bound hL hT K (hh κ) true f ht j q r hr hrG (hD₂ b)
              (mul_nonneg (hW₁ b) (hN b)) (hprim b r (by omega)) (hw₁ b _ _ hWj f))
              (timeError_bound hL hT K (hh κ) false f ht j q r hr hrG (hD₂ b)
              (mul_nonneg (hW₂ b) (hN b)) (hprim b r (by omega)) (hw₂ b _ _ hWj f))
            _ = (h κ)^r * (D₂ b * ((W₁ b + W₂ b) * N b f)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hW' b b le_rfl) (hN b)) (hD₂ b)) (by positivity)
        have hpO := pathSpace.periodic (⟨_, mixedDeriv_path hT j q f⟩ : pathSpace L T E) t
        have hpV := (timeJet_periodic hT K (hh κ) true f j q t).add (timeJet_periodic hT K (hh κ) false f j q t)
        let avg (g : ℝ → E) s := intervalAverage 0 1 K.toFun (fun z => g (s + z * δ κ))
        have havg (g : ℝ → E) (hg : Continuous g) : Continuous (avg g) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (by
            change Continuous (fun p : Plane => K.toFun p.2 • g (p.1 + p.2 * δ κ))
            exact (K.smooth.continuous.comp continuous_snd).smul (hg.comp (by fun_prop))) 0 1
        have hdif : ∀ s, avg (V - O) s = avg V s - avg O s := by
          intro s
          have hc : Continuous (fun z : ℝ => s + z * δ κ) := by fun_prop
          have hV' : IntervalIntegrable (fun z => K.toFun z • V (s + z * δ κ)) volume 0 1 :=
            (K.smooth.continuous.smul (hV.comp hc)).intervalIntegrable 0 1
          have hO' : IntervalIntegrable (fun z => K.toFun z • O (s + z * δ κ)) volume 0 1 :=
            (K.smooth.continuous.smul (hO.comp hc)).intervalIntegrable 0 1
          simpa only [avg, intervalAverage, Pi.sub_apply, smul_sub] using intervalIntegral.integral_sub hV' hO'
        have hdecomp : (mixedDeriv T j q ((S f - f : pathSpace L T E) : ℝ → ℝ → E) · t) =
            avg (V - O) + (avg O - O) := by
          rw [mixedDeriv_sub hT]
          funext s
          have heV : (smoothedJet hT K (hh κ) (δ κ) f).value j q (s, t) = avg V s := by
            simp only [smoothedJet, PathJet.average, shiftAverage, Prod.smul_mk, Prod.mk_add_mk,
              smul_eq_mul, mul_zero, add_zero, PathJet.add, Pi.add_apply, V, avg, J₁, J₂]
          rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, hdif, mixedDeriv_smoothPath hT K (hh κ) (δ κ) f j q ht, heV]
          change avg V s - O s = (avg V s - avg O s) + (avg O s - O s)
          abel
        rw [hdecomp]
        calc
          _ ≤ _ := circleL2_add_le hL.le (havg _ (hV.sub hO)) ((havg O hO).sub hO)
          _ ≤ (D₁ b * ((h κ)^r * (D₂ b * (W b * N b f)))) +
              (δ κ)^(b - a) * (D₂ b * N b f) := add_le_add
                (spaceKernel_bound hL (hV.sub hO) (hpV.sub hpO) K.smooth.continuous (δ κ)
                  (hD₁ b) (mul_nonneg (pow_nonneg (hh κ).le _) (mul_nonneg (hD₂ b) (mul_nonneg (hW b) (hN b))))
                  (hder b 0 (Nat.zero_le _)) hB)
                (by
                  change circleL2 L (fun s => avg O s - O s) ≤ _
                  simpa [avg, O, shiftAverage, Prod.smul_mk, uncurry] using
                    (spaceError_bound hL hT K f (t := t) j q (b - a) hp hPG (hd κ).le (hD₂ b)
                      (hN b) (hprim b _ (by omega))
                      (circleL2_mixedDeriv_le_pathNorm hL hT (by omega) f ht)))
          _ ≤ _ := by
            have hm : c ^ r ≤ M b := (pow_le_pow_left₀ hc.le (le_max_left c c⁻¹ |>.trans (le_max_right (1 : ℝ) _)) _).trans
              (pow_le_pow_right₀ (le_max_left _ _) (by omega))
            simp only [h, mul_pow, ← pow_mul, hpar, hδeq]
            calc
              _ = (D₁ b * D₂ b * W b * c ^ r + D₂ b) * (κ⁻¹ ^ (b - a) * N b f) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add
                (mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg (hD₁ b) (hD₂ b)) (hW b))) le_rfl)
                (mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hκ)) _) (hN b))
      calc
        _ ≤ κ ^ (b - a) * ((pathIndices a).card * (A b * (κ⁻¹ ^ (b - a) * N b f))) :=
          mul_le_mul_of_nonneg_left hErr (by positivity)
        _ = (pathIndices a).card * A b * N b f := by
          rw [inv_pow]
          field_simp
        _ ≤ _ := by
          have hcard : (pathIndices a).card ≤ (pathIndices b).card := Finset.card_le_card
            (fun p hp => mem_pathIndices.mpr ((mem_pathIndices.mp hp).trans hab))
          apply mul_le_mul_of_nonneg_right _ (hN b)
          dsimp [C]
          calc
            _ ≤ (pathIndices b).card * A b := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hA b)
            _ ≤ _ := by rw [mul_add]; linarith [mul_nonneg (Nat.cast_nonneg (pathIndices b).card) (hR b)]
  · by_cases ht : t ∈ Icc 0 T
    · change ℓ ((S f : ℝ → ℝ → E) s t) = ℓ ((S f : ℝ → ℝ → E) s' t)
      simp only [S, smoothPath, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ht]
      simpa only [add_sub_cancel] using (smoothAtPoint_shift hT K (hh κ) (δ κ) (s' - s) f ℓ
        (timeStrip_mem _ (hh κ) ht s) (fun x τ => hℓ (x + (s' - s)) x τ)).symm
    · rw [pathSpace.zero_outside _ ht, pathSpace.zero_outside _ ht]

end Construction

variable [CompleteSpace E]

theorem pathSeminorm_interpolate (hL : 0 < L) (hT : 0 < T) {a b c : ℕ} (ha : Even a) (hb : Even b)
    (hc : Even c) (hab : a ≤ b) (hbc : b ≤ c) : ∃ C : ℝ, ∀ v : pathSpace L T E,
      pathSeminorm hL hT b v ^ (c - a) ≤ C *
        (pathSeminorm hL hT a v ^ (c - b) * pathSeminorm hL hT c v ^ (b - a)) :=
  pathSeminorm_interpolate_of_smoothing hL hT ha hb hc hab hbc (smoothing_scale hL hT (c - a))

/-- The smoothing operators in the normalised grades `𝔛^{40 + 20 n}`. -/
theorem smoothing_grades (hL : 0 < L) (hT : 0 < T) :
    ∃ (S : ℝ → pathSpace L T E →ₗ[ℝ] pathSpace L T E) (C : ℕ → ℝ),
      ∀ θ : ℝ, ∀ a b : ℕ, ∀ v, 1 ≤ θ → a ≤ b → b ≤ a + 23 →
        pathSeminorm hL hT (40 + 20 * b) (S θ v) ≤ C b * (θ ^ (b - a) * pathSeminorm hL hT (40 + 20 * a) v) ∧
        θ ^ (b - a) * pathSeminorm hL hT (40 + 20 * a) (S θ v - v) ≤ C b * pathSeminorm hL hT (40 + 20 * b) v ∧
        ∀ ℓ : E →L[ℝ] ℝ, (∀ s s' t, ℓ ((v : ℝ → ℝ → E) s t) = ℓ ((v : ℝ → ℝ → E) s' t)) →
          ∀ s s' t, ℓ ((S θ v : ℝ → ℝ → E) s t) = ℓ ((S θ v : ℝ → ℝ → E) s' t) :=
  smoothing_grades_of_scale (E := E) hL hT (smoothing_scale hL hT 460)

end GPFilament
