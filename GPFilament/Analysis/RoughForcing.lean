/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughSmooth
import all GPFilament.Analysis.RoughDensity
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.Sobolev
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerJets

/-! # Rough forcings for the linear Schrödinger equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real Interval

namespace GPFilament

open Schrodinger Sobolev Rough

set_option maxHeartbeats 1500000

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "H¹" => H^{1}(ℝ³)
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ³)

private theorem interval_to_subinterval {F : ℝ → H¹} {t T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable F volume 0 t :=
  hF.mono_set (by
    simp only [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2)

private theorem abs_estimate_weight {T K t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Real.exp (K * (t-s)) ≤ Real.exp (|K| * T) := by
  refine Real.exp_le_exp.mpr ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (sub_nonneg.mpr hs.2)).trans
    (mul_le_mul_of_nonneg_left (by linarith [ht.2,hs.1]) (abs_nonneg _))

private theorem weighted_difference {T K t : ℝ} (ht : t ∈ Icc 0 T) {F G : ℝ → H¹}
    (hF : IntervalIntegrable F volume 0 T) (hG : IntervalIntegrable G volume 0 T) :
    (∫ s in 0..t, Real.exp (K * (t-s)) * ‖G s‖) ≤
      (∫ s in 0..t, Real.exp (K * (t-s)) * ‖F s‖) +
        Real.exp (|K| * T) * (∫ s in 0..T, ‖G s - F s‖) := by
  let e (s : ℝ) := Real.exp (K * (t-s))
  let C := Real.exp (|K| * T)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hD := (hG.sub hF).norm
  have hD' := (interval_to_subinterval (hG.sub hF) ht).norm.const_mul C
  have hFt := (interval_to_subinterval hF ht).norm
  have hGt := (interval_to_subinterval hG ht).norm
  have hiF : IntervalIntegrable (fun s ↦ e s * ‖F s‖) volume 0 t :=
    hFt.continuousOn_mul he.continuousOn
  have hiG : IntervalIntegrable (fun s ↦ e s * ‖G s‖) volume 0 t :=
    hGt.continuousOn_mul he.continuousOn
  calc
    _ ≤ ∫ s in 0..t, e s * ‖F s‖ + C * ‖G s - F s‖ := by
      apply intervalIntegral.integral_mono_on ht.1 hiG (hiF.add hD')
      intro s hs
      have hh := norm_le_norm_sub_add (G s) (F s)
      calc
        _ ≤ e s * (‖F s‖ + ‖G s - F s‖) :=
          mul_le_mul_of_nonneg_left (by simpa only [add_comm] using hh) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (abs_estimate_weight ht hs) (norm_nonneg _)) _
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hiF hD', intervalIntegral.integral_const_mul]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact intervalIntegral.integral_mono_interval (by exact le_rfl) ht.1 ht.2
        (ae_of_all _ fun _ ↦ norm_nonneg _) hD

private theorem solution_sub {T c : ℝ} (hT : 0 < T) {a b F G U V : ℝ³ → ℝ → ℂ}
    (hU : IsSlabSobolev T U) (hV : IsSlabSobolev T V)
    (hu : IsSchrodingerSolution c T a b F U) (hv : IsSchrodingerSolution c T a b G V) :
    IsSchrodingerSolution c T a b (F-G) (U-V) := by
  intro x t ht
  have hh := hu x t ht
  have hg := hv x t ht
  have hD : derivWithin ((U - V) x) (Icc 0 T) t =
      derivWithin (U x) (Icc 0 T) t - derivWithin (V x) (Icc 0 T) t := by
    exact derivWithin_sub ((time_hasDeriv hT hU.1 x ht).differentiableWithinAt)
      ((time_hasDeriv hT hV.1 x ht).differentiableWithinAt)
  have hL : (Δ ((U-V) · t)) x = (Δ (U · t)) x - (Δ (V · t)) x := by
    have hU' : ContDiffAt ℝ 2 (U · t) x := ((smooth_slab_slice hT hU ht).1.of_le (by simp)).contDiffAt
    have hV' : ContDiffAt ℝ 2 (V · t) x := ((smooth_slab_slice hT hV ht).1.of_le (by simp)).contDiffAt
    exact hU'.laplacian_sub hV' 
  rw [hD,hL]
  simp only [Pi.sub_apply, map_sub]
  linear_combination hh - hg

private theorem slabSobolev_difference {T : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) {s : ℝ} (hs : s ∈ Icc 0 T) :
    slabSobolev hT (slab_sub hT hF hG) s = slabSobolev hT hF s - slabSobolev hT hG s := by
  simp only [slabSobolev_apply hT _ hs]
  exact smoothSobolev_sub (smooth_slab_slice hT hF hs) (smooth_slab_slice hT hG hs)
    (smooth_slab_slice hT (slab_sub hT hF hG) hs)

private theorem estimated_smooth {c T A K : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    {a b F U : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) (hU : IsSlabSobolev T U)
    (hi : ∀ x, U x 0 = 0) (hs : IsSchrodingerSolution c T a b F U)
    (h : ∀ {G V : ℝ³ → ℝ → ℂ}, IsSlabSobolev T G → IsSlabSobolev T V → (∀ x, V x 0 = 0) →
      IsSchrodingerSolution c T a b G V →
        ∀ t ∈ Icc 0 T, hNorm 1 (V · t) ≤ A * ∫ s in 0..t, Real.exp (K * (t-s)) * hNorm 1 (G · s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖slabSobolev hT hU t‖ ≤ 2 * π * A *
      ∫ s in 0..t, Real.exp (K * (t-s)) * ‖slabSobolev hT hF s‖ := by
  rw [slabSobolev_apply hT hU ht]
  apply (norm_comparison_smooth (smooth_slab_slice hT hU ht)).1.trans
  apply (h hF hU hi hs t ht).trans
  have he : Continuous (fun s : ℝ ↦ Real.exp (K * (t-s))) := by fun_prop
  have hl := (((hNorm_continuous hT hF 1).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    ht.1 (μ := volume)).continuousOn_mul he.continuousOn
  have hr := ((interval_to_subinterval
    ((continuousOn_slabSobolev hT hF).intervalIntegrable_of_Icc hT.le (μ := volume)) ht).norm.const_mul
    (2 * π)).continuousOn_mul he.continuousOn
  have hle := intervalIntegral.integral_mono_on ht.1 hl hr fun s hs ↦
    mul_le_mul_of_nonneg_left ((norm_comparison_smooth
      (smooth_slab_slice hT hF ⟨hs.1,hs.2.trans ht.2⟩)).2.trans_eq (by
        rw [slabSobolev_apply hT hF ⟨hs.1,hs.2.trans ht.2⟩])) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left hle hA).trans_eq
  simp_rw [mul_left_comm (Real.exp _) (2 * π),intervalIntegral.integral_const_mul]
  ring

private theorem interval_norm_sub_triangle {T : ℝ} (hT : 0 < T) {F G H : ℝ → H¹}
    (hF : IntervalIntegrable F volume 0 T) (hG : IntervalIntegrable G volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) :
    (∫ s in 0..T, ‖G s - H s‖) ≤
      (∫ s in 0..T, ‖G s - F s‖) + (∫ s in 0..T, ‖H s - F s‖) := by
  rw [← intervalIntegral.integral_add (hG.sub hF).norm (hH.sub hF).norm]
  apply intervalIntegral.integral_mono_on hT.le (hG.sub hH).norm
    ((hG.sub hF).norm.add (hH.sub hF).norm)
  intro s _
  simpa only [norm_sub_rev (H s) (F s)] using norm_sub_le_norm_sub_add_norm_sub (G s) (F s) (H s)

private theorem duhamel_difference {c T t : ℝ} (ht : t ∈ Icc 0 T) {a b : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) {F G U V : ℝ → H¹}
    (hF : IntervalIntegrable F volume 0 T) (hG : IntervalIntegrable G volume 0 T)
    (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    {M A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (haB : ∀ x s, s ∈ Icc 0 T → ‖a x s‖ ≤ A)
    (hbB : ∀ x s, s ∈ Icc 0 T → ‖b x s‖ ≤ B)
    (hM : ∀ s ∈ Icc 0 T, ‖U s - V s‖ ≤ M) :
    let J (W H : ℝ → H¹) (s : ℝ) := schrodingerFlow c (t-s)
      ((Complex.I / c : ℂ) • (mulL2 (a · s) (sobolevToL2 (W s)) +
        mulL2 (b · s) (star (sobolevToL2 (W s))) - sobolevToL2 (H s)))
    ‖(∫ s in 0..t, J U F s) - (∫ s in 0..t, J V G s)‖ ≤
      ‖(Complex.I / c : ℂ)‖ * ((A+B) * M * t + ∫ s in 0..t, ‖F s - G s‖) := by
  intro J
  have hJU : IntervalIntegrable (J U F) volume 0 t := intervalIntegrable_L2_expr ha hb hF hU ht
  have hJV : IntervalIntegrable (J V G) volume 0 t := intervalIntegrable_L2_expr ha hb hG hV ht
  rw [← intervalIntegral.integral_sub hJU hJV]
  have hFi := (interval_to_subinterval (hF.sub hG) ht).norm
  have hi : IntervalIntegrable (fun s ↦ ‖(Complex.I / c : ℂ)‖ *
      ((A+B) * M + ‖F s - G s‖)) volume 0 t :=
    ((intervalIntegrable_const).add hFi).const_mul _
  have hh := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (f := fun s ↦ J U F s - J V G s) (ae_of_all _ fun s hs ↦ ?_) hi
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hFi,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
    simpa only [mul_comm t] using hh
  · have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have hma := (continuous_space_symbol ha hs').aestronglyMeasurable (μ := (volume : Measure ℝ³))
    have hmb := (continuous_space_symbol hb hs').aestronglyMeasurable (μ := (volume : Measure ℝ³))
    let P := mulL2CLM hma hA (ae_of_all _ fun x ↦ haB x s hs')
    let Q := mulL2CLM hmb hB (ae_of_all _ fun x ↦ hbB x s hs')
    let D := sobolevToL2 (U s - V s)
    let E := sobolevToL2 (F s - G s)
    have hD : sobolevToL2 (U s) - sobolevToL2 (V s) = D := by
      dsimp only [D]
      rw [← sobolevIncl_apply (U s - V s), map_sub, sobolevIncl_apply,sobolevIncl_apply]
    have hE : sobolevToL2 (F s) - sobolevToL2 (G s) = E := by
      dsimp only [E]
      rw [← sobolevIncl_apply (F s - G s), map_sub, sobolevIncl_apply,sobolevIncl_apply]
    dsimp only [J]
    simp only [← flowCLM_apply, ← map_sub, ← smul_sub]
    simp only [flowCLM_apply,norm_flow,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : P (sobolevToL2 (U s)) + Q (star (sobolevToL2 (U s))) - sobolevToL2 (F s) -
        (P (sobolevToL2 (V s)) + Q (star (sobolevToL2 (V s))) - sobolevToL2 (G s)) =
        P D + Q (star D) - E := by
      rw [← hD,← hE,star_sub_L2,map_sub,map_sub]
      abel
    change ‖P _ + Q _ - _ - (P _ + Q _ - _)‖ ≤ _
    rw [he,add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (sobolevToL2_norm_le _))
    · exact (norm_mulL2_le hma hA (ae_of_all _ fun x ↦ haB x s hs') D).trans
        (mul_le_mul_of_nonneg_left ((sobolevToL2_norm_le _).trans (hM s hs')) hA)
    · exact (norm_mulL2_le hmb hB (ae_of_all _ fun x ↦ hbB x s hs') (star D)).trans
        (by rw [norm_star_L2]; exact mul_le_mul_of_nonneg_left ((sobolevToL2_norm_le _).trans (hM s hs')) hB)

/-- The integrated estimate for smooth solutions extends to time-integrable Sobolev forcing. -/
theorem rough_forcing {c T A K : ℝ} (hc : 0 < c) (hT : 0 < T) (hA : 0 ≤ A)
    {a b : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a) (hb : IsSlabBounded T b)
    (h : ∀ {F Φ : ℝ³ → ℝ → ℂ}, IsSlabSobolev T F → IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) →
      IsSchrodingerSolution c T a b F Φ →
        ∀ t ∈ Icc 0 T, hNorm 1 (Φ · t) ≤ A * ∫ s in 0..t, Real.exp (K * (t-s)) * hNorm 1 (F · s))
    {F : ℝ → H^{1}(ℝ³)} (hF : IntervalIntegrable F volume 0 T) :
    ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧ IsMildSolution c T a b F Φ ∧
      (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ 2 * π * A * ∫ s in 0..t, Real.exp (K * (t-s)) * ‖F s‖) ∧
      ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) → IsMildSolution c T a b F Ψ → EqOn Ψ Φ (Icc 0 T) := by
  let δ (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  choose Fn hFn hApprox using fun n ↦ approximate_slabSobolev hT hF (hδ n)
  have hz : IsSobolevSmooth (0 : ℝ³ → ℂ) := ⟨contDiff_const,fun k ↦ by simp⟩
  choose W hW hW₀ hsol _ using fun n ↦ schrodinger_evolution hc hT ha hb (hFn n) hz
  let G (n : ℕ) := slabSobolev hT (hFn n)
  let U (n : ℕ) := slabSobolev hT (hW n)
  have hG (n : ℕ) : IntervalIntegrable (G n) volume 0 T :=
    (continuousOn_slabSobolev hT (hFn n)).intervalIntegrable_of_Icc hT.le
  let V (n : ℕ) : C(Icc 0 T,H¹) :=
    ⟨fun s ↦ U n s, continuousOn_iff_continuous_domRestrict.mp (continuousOn_slabSobolev hT (hW n))⟩
  let C := 2 * π * A * Real.exp (|K| * T)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdiff (n m : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖U n s - U m s‖ ≤ C * (δ n + δ m) := by
    have hh := estimated_smooth hT hA (slab_sub hT (hFn n) (hFn m))
      (slab_sub hT (hW n) (hW m)) (fun x ↦ by simp only [Pi.sub_apply,hW₀,Pi.zero_apply,sub_zero])
      (solution_sub hT (hW n) (hW m) (hsol n) (hsol m)) h hs
    rw [slabSobolev_difference hT (hW n) (hW m) hs] at hh
    refine hh.trans ?_
    have he := weighted_difference (K := K) hs (F := 0)
      (G := slabSobolev hT (slab_sub hT (hFn n) (hFn m))) IntervalIntegrable.zero
      ((continuousOn_slabSobolev hT _).intervalIntegrable_of_Icc hT.le (μ := volume))
    simp only [Pi.zero_apply,norm_zero,mul_zero,intervalIntegral.integral_zero,zero_add,sub_zero] at he
    have heq : (∫ r in 0..T, ‖slabSobolev hT (slab_sub hT (hFn n) (hFn m)) r‖) =
        ∫ r in 0..T, ‖G n r - G m r‖ := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hT.le] at hr
      dsimp only
      rw [slabSobolev_difference hT (hFn n) (hFn m) hr]
    rw [heq] at he
    have hD := interval_norm_sub_triangle hT hF (hG n) (hG m)
    have hD' := hD.trans (add_le_add (hApprox n).le (hApprox m).le)
    calc
      _ ≤ 2 * π * A * (Real.exp (|K| * T) * (δ n + δ m)) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hD' (Real.exp_pos _).le)) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hv : CauchySeq V := by
    apply Metric.cauchySeq_iff.mpr
    intro η hη
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδ₀).2
      (η / (4 * (1+C))) (by positivity))
    refine ⟨N,fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ hdiff n m s s.2) ?_
    have hηC : C * (η / (4 * (1+C)) + η / (4 * (1+C))) < η := by
      field_simp
      nlinarith
    exact (mul_le_mul_of_nonneg_left (add_le_add (hN n hn).le (hN m hm).le) hC).trans_lt hηC
  obtain ⟨v,hv'⟩ := cauchySeq_tendsto_of_complete hv
  let Φ (s : ℝ) := v (projIcc 0 T hT.le s)
  have hΦc : Continuous Φ := v.continuous.comp continuous_projIcc
  have hΦv {s : ℝ} (hs : s ∈ Icc 0 T) : Φ s = v ⟨s,hs⟩ := by
    dsimp only [Φ]
    rw [projIcc_of_mem hT.le hs]
  have hlim (s : ℝ) (hs : s ∈ Icc 0 T) :
      Tendsto (fun n ↦ U n s) atTop (𝓝 (Φ s)) := by
    rw [hΦv hs]
    have he : Continuous (fun w : C(Icc 0 T,H¹) ↦ w ⟨s,hs⟩) := continuous_eval_const _
    exact he.continuousAt.tendsto.comp hv'
  have hM (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖U n s - Φ s‖ ≤ ‖V n - v‖ := by
    rw [hΦv hs]
    exact (V n - v).norm_coe_le_norm ⟨s,hs⟩
  have hM₀ : Tendsto (fun n ↦ ‖V n - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv'
  have hsolΦ : IsMildSolution c T a b F Φ := by
    obtain ⟨A₀,hA₀,ha₀⟩ := symbol_bound ha
    obtain ⟨B₀,hB₀,hb₀⟩ := symbol_bound hb
    intro t ht
    let J (W H : ℝ → H¹) (s : ℝ) := schrodingerFlow c (t-s)
      ((Complex.I / c : ℂ) • (mulL2 (a · s) (sobolevToL2 (W s)) +
        mulL2 (b · s) (star (sobolevToL2 (W s))) - sobolevToL2 (H s)))
    change sobolevToL2 (Φ t) = ∫ s in 0..t, J Φ F s
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun n ↦ sobolevToL2 (U n t))
    · have hh := (sobolevIncl.continuous.tendsto _).comp (hlim t ht)
      have heq : sobolevIncl ∘ (fun n ↦ U n t) = (fun n ↦ sobolevToL2 (U n t)) :=
        funext fun n ↦ sobolevIncl_apply (U n t)
      rw [heq,sobolevIncl_apply] at hh
      exact hh
    · apply Tendsto.congr (fun n ↦ (smooth_mild hc hT ha hb (hFn n) (hW n) (hW₀ n) (hsol n) t ht).symm)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmajor : Tendsto (fun n ↦ ‖(Complex.I / c : ℂ)‖ *
          ((A₀+B₀) * ‖V n - v‖ * t + δ n)) atTop (𝓝 0) := by
        simpa only [mul_zero,zero_mul,add_zero] using
          ((((hM₀.const_mul (A₀+B₀)).mul_const t).add hδ₀).const_mul ‖(Complex.I / c : ℂ)‖)
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hmajor
      refine (duhamel_difference ht ha hb (hG n) hF (continuousOn_slabSobolev hT (hW n))
        hΦc.continuousOn hA₀ hB₀ ha₀ hb₀ (hM n)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply add_le_add_right
      exact (intervalIntegral.integral_mono_interval (a := 0) le_rfl ht.1 ht.2
        (ae_of_all _ fun _ ↦ norm_nonneg _) ((hG n).sub hF).norm).trans (hApprox n).le
  refine ⟨Φ,hΦc.continuousOn,hsolΦ,fun t ht ↦ ?_,fun Ψ hΨ he ↦
    mild_unique hT ha hb hF hΦc.continuousOn hΨ hsolΦ he⟩
  let D := 2 * π * A * ∫ s in 0..t, Real.exp (K * (t-s)) * ‖F s‖
  have hbound : ∀ n, ‖U n t‖ ≤ D + C * δ n := by
    intro n
    refine (estimated_smooth hT hA (hFn n) (hW n) (hW₀ n) (hsol n) h ht).trans ?_
    have hh := weighted_difference (K := K) ht hF (hG n)
    have hhs := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * π * A by positivity)
    dsimp only [D,C]
    rw [mul_add,← mul_assoc (2 * π * A)] at hhs
    exact hhs.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hApprox n).le (by positivity)) _)
  have hd : Tendsto (fun n ↦ D + C * δ n) atTop (𝓝 D) := by
    simpa only [mul_zero,add_zero] using (hδ₀.const_mul C).const_add D
  exact le_of_tendsto_of_tendsto' (hlim t ht).norm hd hbound

/-- The rough forcing estimate for essentially bounded Sobolev forcing. -/
theorem rough_forcing_sup {c T A K B : ℝ} (hc : 0 < c) (hT : 0 < T) (hA : 0 ≤ A) (hK : 0 ≤ K)
    {a b : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a) (hb : IsSlabBounded T b)
    (h : ∀ {F Φ : ℝ³ → ℝ → ℂ}, IsSlabSobolev T F → IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) →
      IsSchrodingerSolution c T a b F Φ →
        ∀ t ∈ Icc 0 T, hNorm 1 (Φ · t) ≤ A * ∫ s in 0..t, Real.exp (K * (t-s)) * hNorm 1 (F · s))
    {F : ℝ → H^{1}(ℝ³)} (hF : AEStronglyMeasurable F (volume.restrict (Icc 0 T)))
    (hB : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F t‖ ≤ B) :
    ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧ IsMildSolution c T a b F Φ ∧
      (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ 2 * π * A * T * Real.exp (K * T) * B) ∧
      ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) → IsMildSolution c T a b F Ψ → EqOn Ψ Φ (Icc 0 T) := by
  have hFi : IntervalIntegrable F volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact Integrable.mono' (integrable_const B) hF hB
  have hB₀ : 0 ≤ B := by
    have hμ : (volume : Measure ℝ) (Icc 0 T) ≠ 0 := by simp [Real.volume_Icc,hT]
    have hne : NeBot (ae ((volume : Measure ℝ).restrict (Icc 0 T))) :=
      ae_neBot.mpr fun hh ↦ hμ (Measure.restrict_eq_zero.mp hh)
    obtain ⟨s,hs⟩ := hB.exists
    exact (norm_nonneg (F s)).trans hs
  obtain ⟨Φ,hΦ,he,hE,huniq⟩ := rough_forcing hc hT hA ha hb h hFi
  refine ⟨Φ,hΦ,he,fun t ht ↦ (hE t ht).trans ?_,huniq⟩
  have hh : (∫ s in 0..t, Real.exp (K * (t-s)) * ‖F s‖) ≤
      t * (Real.exp (K * T) * B) := by
    have hB' := (ae_restrict_iff' measurableSet_Icc).mp hB
    rw [intervalIntegral.integral_of_le ht.1]
    have hi := (interval_to_subinterval hFi ht).norm.continuousOn_mul
      (show Continuous (fun s : ℝ ↦ Real.exp (K * (t-s))) by fun_prop).continuousOn
    have hcst : IntegrableOn (fun _ : ℝ ↦ Real.exp (K * T) * B) (Ioc 0 t) volume := integrable_const _
    calc
      _ ≤ ∫ s in Ioc 0 t, Real.exp (K*T) * B := by
        apply integral_mono_ae hi.1 hcst
        change ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc 0 t),
          Real.exp (K * (t-s)) * ‖F s‖ ≤ Real.exp (K*T) * B
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hB'] with s hs hst
        exact mul_le_mul ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [hst.1,ht.2]) hK))) (hs ⟨hst.1.le,hst.2.trans ht.2⟩)
          (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by simp [ht.1]
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right ht.2 (by positivity))) (by positivity : 0 ≤ 2 * π * A)).trans_eq ?_
  ring

end GPFilament

end
