/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Limits
public import GPFilament.Geometry.SphereArea
import GPFilament.Analysis.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Filter Set Metric GPFilament.SphereArea
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix Quaternion

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w')

private theorem line_kernel_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ s : ℝ, (√(ρ ^ 2 + s ^ 2) ^ 3)⁻¹) = 2 / ρ ^ 2 := by
  let g (s : ℝ) := s / √(ρ ^ 2 + s ^ 2)
  let k (s : ℝ) := (√(ρ ^ 2 + s ^ 2) ^ 3)⁻¹
  have hd (s : ℝ) : HasDerivAt g (ρ ^ 2 * k s) s := by
    have hpos : 0 < ρ ^ 2 + s ^ 2 := by positivity
    have hroot := Real.sq_sqrt hpos.le
    have hn : √(ρ ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h := (hasDerivAt_id s).div
      (((hasDerivAt_id s).pow 2).const_add (ρ ^ 2) |>.sqrt hpos.ne') hn
    convert h using 1
    · rfl
    · dsimp [k, id]
      field_simp [hn]
      ring_nf
      rw [hroot]
      ring
  have htop : Tendsto g atTop (𝓝 1) := by
    have hlim : Tendsto (fun s : ℝ ↦ ρ / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul ρ
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hlim.pow 2)).sqrt.inv₀ (by norm_num)
    refine (show Tendsto (fun s : ℝ ↦ (√(1 + (ρ / s) ^ 2))⁻¹) atTop (𝓝 1) by simpa using h).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hsqrt : √(ρ ^ 2 + s ^ 2) = s * √(1 + (ρ / s) ^ 2) := by
      calc
        _ = √(s ^ 2 * (1 + (ρ / s) ^ 2)) := by congr 1; field_simp; ring
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
    dsimp [g]
    rw [hsqrt]
    field_simp
  have hkpos (s : ℝ) : 0 ≤ ρ ^ 2 * k s := by dsimp [k]; positivity
  have hInt : IntegrableOn (fun s ↦ ρ ^ 2 * k s) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hd s) (fun s _ ↦ hkpos s) htop
  have hbot : Tendsto g atBot (𝓝 (-1)) := by
    have h := (htop.comp tendsto_neg_atBot_atTop).neg
    convert h using 1
    funext s
    simp [g, neg_div]
  have hneg (s : ℝ) : ρ ^ 2 * k (-s) = ρ ^ 2 * k s := by simp [k]
  have hInt' : Integrable (fun s ↦ ρ ^ 2 * k s) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hInt⟩
    have hh := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hInt
    apply (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp
    simpa only [Function.comp_def, hneg, neg_preimage, neg_Ioi, neg_zero] using hh
  have h := integral_of_hasDerivAt_of_tendsto hd hInt' hbot htop
  rw [integral_const_mul] at h
  change ρ ^ 2 * (∫ s : ℝ, k s) = _ at h
  change (∫ s : ℝ, k s) = _
  apply (eq_div_iff (pow_ne_zero 2 hρ.ne')).mpr
  linarith

private theorem inner_coordinates (u v : ℝ³) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem norm_coordinates (u : ℝ³) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The field of the straight line has circulation `2π` around it, with the sign of `biotSavart`. -/
theorem straight_line_circulation {T n : ℝ³} (hT : ‖T‖ = 1) (hn : ‖n‖ = 1) (hTn : ⟪T, n⟫_ℝ = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ θ : ℝ, (1 / 2 : ℝ) • ∫ s : ℝ, (‖ρ • (Real.cos θ • n + Real.sin θ • (T ×ₑ n)) - s • T‖ ^ 3)⁻¹ •
        (T ×ₑ (ρ • (Real.cos θ • n + Real.sin θ • (T ×ₑ n)) - s • T)) =
      ρ⁻¹ • (-Real.sin θ • n + Real.cos θ • (T ×ₑ n)) := by
  intro θ
  let m := T ×ₑ n
  let w := Real.cos θ • n + Real.sin θ • m
  let v := -Real.sin θ • n + Real.cos θ • m
  have hT₂ := norm_coordinates T
  have hn₂ := norm_coordinates n
  rw [hT] at hT₂
  rw [hn] at hn₂
  have hdot := inner_coordinates T n
  rw [hTn] at hdot
  have hm₂ : ‖m‖ ^ 2 = 1 := by
    rw [norm_coordinates]
    simp [m, cross_apply]
    linear_combination
      -(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * hT₂ - hn₂ +
        (T 0 * n 0 + T 1 * n 1 + T 2 * n 2) * hdot
  have hTm : ⟪T, m⟫_ℝ = 0 := by
    rw [inner_coordinates]
    simp [m, cross_apply]
    ring
  have hnm : ⟪n, m⟫_ℝ = 0 := by
    rw [inner_coordinates]
    simp [m, cross_apply]
    ring
  have hw₂ : ‖w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hn, mul_one, mul_pow, hm₂, mul_one,
      inner_smul_left, inner_smul_right, hnm]
    simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hTw : ⟪T, w⟫_ℝ = 0 := by
    simp [w, inner_add_right, inner_smul_right, hTn, hTm]
  have hnorm (s : ℝ) : ‖ρ • w - s • T‖ = √(ρ ^ 2 + s ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      hw₂, hT, inner_smul_left, inner_smul_right, real_inner_comm T w, hTw]
    simp [Real.norm_eq_abs, sq_abs]
  have hmCross : T ×ₑ m = -n := by
    ext j
    fin_cases j <;> simp [m, cross_apply] <;> ring_nf
    · linear_combination n 0 * hT₂ - T 0 * hdot
    · linear_combination n 1 * hT₂ - T 1 * hdot
    · linear_combination n 2 * hT₂ - T 2 * hdot
  have hcross (s : ℝ) : T ×ₑ (ρ • w - s • T) = ρ • v := by
    change Prelim.crossCLM T (ρ • w - s • T) = _
    have hself : Prelim.crossCLM T T = 0 := by
      change T ×ₑ T = 0
      simp [cross_self]
    rw [map_sub, map_smul, map_smul, hself, smul_zero, sub_zero]
    congr 1
    unfold w v
    rw [map_add, map_smul, map_smul]
    change Real.cos θ • m + Real.sin θ • (T ×ₑ m) = _
    rw [hmCross, smul_neg, neg_smul, add_comm]
  change (1 / 2 : ℝ) • (∫ s : ℝ, (‖ρ • w - s • T‖ ^ 3)⁻¹ • (T ×ₑ (ρ • w - s • T))) = ρ⁻¹ • v
  simp_rw [hnorm, hcross]
  rw [integral_smul_const, line_kernel_integral hρ, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The normalized difference-direction map of two disjoint curves. -/
def gaussDirection (c β : ℝ → ℝ³) (s v : ℝ) : ℝ³ :=
  ‖β v - c s‖⁻¹ • (β v - c s)

/-- The Gauss direction of two disjoint smooth curves is a smooth unit vector. -/
theorem gaussDirection_smooth_unit {c β : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hβ : ContDiff ℝ ∞ β)
    (hd : ∀ s v, β v ≠ c s) :
    ContDiff ℝ ∞ (Function.uncurry (gaussDirection c β)) ∧ ∀ s v, ‖gaussDirection c β s v‖ = 1 := by
  have hne (p : ℝ × ℝ) : β p.2 - c p.1 ≠ 0 := sub_ne_zero.mpr (hd _ _)
  have hn : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ‖β p.2 - c p.1‖) :=
    ContDiff.norm ℝ (by fun_prop) hne
  refine ⟨(hn.inv fun p ↦ norm_ne_zero_iff.mpr (hne p)).smul (by fun_prop), ?_⟩
  intro s v
  have hp := norm_pos_iff.mpr (hne (s, v))
  simp [gaussDirection, norm_smul, inv_mul_cancel₀ hp.ne']

/-- The normalized difference-direction map inherits each period of its respective curve. -/
theorem gaussDirection_periodic {c β : ℝ → ℝ³} {L K : ℝ}
    (hc : Function.Periodic c L) (hβ : Function.Periodic β K) :
    (∀ v, Function.Periodic (gaussDirection c β · v) L) ∧
      ∀ s, Function.Periodic (gaussDirection c β s) K :=
  ⟨fun v s ↦ by simp [gaussDirection, hc s], fun s v ↦ by simp [gaussDirection, hβ v]⟩

private theorem gauss_density {c β : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hβ : ContDiff ℝ ∞ β)
    (hd : ∀ s v, β v ≠ c s) (s v : ℝ) :
    ⟪deriv (gaussDirection c β · v) s ×ₑ deriv (gaussDirection c β s) v, gaussDirection c β s v⟫_ℝ =
      (‖β v - c s‖ ^ 3)⁻¹ * ⟪deriv c s ×ₑ (β v - c s), deriv β v⟫_ℝ := by
  let a := β v - c s
  let invS (r : ℝ) := ‖β v - c r‖⁻¹
  let invV (r : ℝ) := ‖β r - c s‖⁻¹
  have ha : a ≠ 0 := sub_ne_zero.mpr (hd s v)
  have ds : HasDerivAt (fun r ↦ β v - c r) (-deriv c s) s := by
    change HasDerivAt ((fun _ ↦ β v) - c) (-deriv c s) s
    simpa using (hasDerivAt_const s (β v)).sub (hc.differentiable (by simp) s).hasDerivAt
  have dv : HasDerivAt (fun r ↦ β r - c s) (deriv β v) v := by
    change HasDerivAt (β - fun _ ↦ c s) (deriv β v) v
    simpa using (hβ.differentiable (by simp) v).hasDerivAt.sub (hasDerivAt_const v (c s))
  have hrs : DifferentiableAt ℝ invS s :=
    (ds.differentiableAt.norm ℝ ha).inv (norm_ne_zero_iff.mpr ha)
  have hrv : DifferentiableAt ℝ invV v :=
    (dv.differentiableAt.norm ℝ ha).inv (norm_ne_zero_iff.mpr ha)
  have hs' : deriv (gaussDirection c β · v) s =
      invS s • (-deriv c s) + deriv invS s • a := (hrs.hasDerivAt.smul ds).deriv
  have hv' : deriv (gaussDirection c β s) v =
      invV v • deriv β v + deriv invV v • a := (hrv.hasDerivAt.smul dv).deriv
  rw [hs', hv']
  change ⟪(‖a‖⁻¹ • (-deriv c s) + deriv invS s • a) ×ₑ
      (‖a‖⁻¹ • deriv β v + deriv invV v • a), ‖a‖⁻¹ • a⟫_ℝ =
    (‖a‖ ^ 3)⁻¹ * ⟪deriv c s ×ₑ a, deriv β v⟫_ℝ
  rw [← inv_pow]
  simp [inner_coordinates, cross_apply, PiLp.smul_apply]
  ring

/-- The Biot–Savart circulation is half the signed area of the difference-direction map. -/
theorem biotSavart_circulation_eq_gauss_area {L K : ℝ} {c β : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hβ : ContDiff ℝ ∞ β) (hd : ∀ s v, β v ≠ c s) :
    (∫ v in (0 : ℝ)..K, ⟪biotSavart L (fun s _ ↦ c s) (β v) 0, deriv β v⟫_ℝ) =
      (1 / 2 : ℝ) * ∫ v in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L,
        ⟪deriv (gaussDirection c β · v) s ×ₑ deriv (gaussDirection c β s) v, gaussDirection c β s v⟫_ℝ := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  let f (s : ℝ) := (‖β v - c s‖ ^ 3)⁻¹ • (deriv c s ×ₑ (β v - c s))
  have hf : Continuous f := by
    have hc' : Continuous (deriv c) := hc.continuous_deriv (by simp)
    have hcross : Continuous (fun s ↦ Prelim.crossCLM (deriv c s) (β v - c s)) := by fun_prop
    have hn : Continuous (fun s ↦ ‖β v - c s‖ ^ 3) := by fun_prop
    exact (hn.inv₀ (fun s ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hd s v))))).smul hcross
  let J := (innerSL ℝ (deriv β v))
  change ⟪(1 / 2 : ℝ) • (∫ s in (0 : ℝ)..L, f s), deriv β v⟫_ℝ = _
  rw [inner_smul_left]
  change (1 / 2 : ℝ) * ⟪(∫ s in (0 : ℝ)..L, f s), deriv β v⟫_ℝ = _
  rw [real_inner_comm]
  change (1 / 2 : ℝ) * J (∫ s in (0 : ℝ)..L, f s) = _
  rw [← J.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [gauss_density hc hβ hd]
  symm
  change _ = ⟪deriv β v, f s⟫_ℝ
  rw [show f s = (‖β v - c s‖ ^ 3)⁻¹ • (deriv c s ×ₑ (β v - c s)) from rfl, inner_smul_right]
  congr 1
  exact real_inner_comm _ _

local notation "ℝ²p" => ℝ × ℝ
local notation "iQ" => ((Complex.I : ℂ) : ℍ)
local notation "ex" => ((1, 0) : ℝ²p)
local notation "ey" => ((0, 1) : ℝ²p)

private theorem swap_rectangle {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) {f : ℝ²p → ℝ}
    (hf : ContinuousOn f (Icc 0 L ×ˢ Icc 0 K)) :
    (∫ t in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L, f (s,t)) = ∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..K, f (s,t) := by
  simp_rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hK]
  apply (integral_integral_swap (μ := volume.restrict (Ioc 0 L)) (ν := volume.restrict (Ioc 0 K))
    (f := fun s t ↦ f (s,t)) ?_).symm
  rw [Measure.prod_restrict]
  exact ((hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

/-- The area density of a doubly periodic unit imaginary quaternion has integral in `4πℤ`. -/
theorem quaternion_area_period {L K : ℝ} (hL : 0 < L) (hK : 0 < K) {u : ℝ²p → ℍ}
    (hu : ContDiff ℝ ∞ u) (hn : ∀ p, ‖u p‖ = 1) (hr : ∀ p, (u p).re = 0)
    (hper₁ : ∀ t, Function.Periodic (fun s ↦ u (s,t)) L)
    (hper₂ : ∀ s, Function.Periodic (fun t ↦ u (s,t)) K) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L,
      -((u (s,t) * fderiv ℝ u (s,t) ex) * fderiv ℝ u (s,t) ey).re) = 4 * Real.pi * n := by
  let R := 1 + L + K
  have hbox (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 K) : (s,t) ∈ ball (0 : ℝ²p) R := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
    constructor <;> dsimp [R] <;> linarith [hs.2, ht.2]
  obtain ⟨q, hqm, hq, hqu⟩ := smoothLiftOnBall hu hn hr (R := R) (by dsimp [R]; positivity)
  have hc (d : ℝ²p) := conn_smooth hq d
  have hd (d e : ℝ²p) : ContinuousOn (fun p ↦ fderiv ℝ (conn q d) p e) (ball 0 R) :=
    fun p hp ↦ (((hc d p hp).contDiffAt (isOpen_ball.mem_nhds hp)).fderiv_right
      (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt.clm_apply continuousAt_const |>.continuousWithinAt
  have hca (d : ℝ²p) (p : ℝ²p) (hp : p ∈ ball (0 : ℝ²p) R) :=
    (hc d p hp).contDiffAt (isOpen_ball.mem_nhds hp)
  have hqa (p : ℝ²p) (hp : p ∈ ball (0 : ℝ²p) R) :=
    (hq p hp).contDiffAt (isOpen_ball.mem_nhds hp)
  have hm (d : ℝ²p) : Measurable (conn q d) :=
    partI.continuous.measurable.comp
      ((continuous_star.measurable.comp hqm).mul (measurable_fderiv_apply_const ℝ q d))
  have hline₁ (t : ℝ) : Continuous (fun s : ℝ ↦ (s,t)) := by fun_prop
  have hline₂ (s : ℝ) : Continuous (fun t : ℝ ↦ (s,t)) := by fun_prop
  let V (t : ℝ) := complexPart (star (q (0,t)) * q (L,t))
  let H (s : ℝ) := complexPart (star (q (s,0)) * q (s,K))
  let v (t : ℝ) := conn q ey (L,t) - conn q ey (0,t)
  let h (s : ℝ) := conn q ex (s,K) - conn q ex (s,0)
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have h0K : (0 : ℝ) ∈ Icc 0 K := ⟨le_rfl, hK.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hKK : K ∈ Icc 0 K := ⟨hK.le, le_rfl⟩
  have hVert : V K = Complex.exp (Complex.I * ((∫ t in (0 : ℝ)..K, v t : ℝ) : ℂ)) * V 0 := by
    apply edge_phase hK (u := fun t ↦ u (0,t)) (da := fun t ↦ fderiv ℝ q (0,t) ey)
      (db := fun t ↦ fderiv ℝ q (L,t) ey)
    · exact fun t ht ↦ deriv_vertical ((hqa _ (hbox 0 t h0L ht)).differentiableAt (by simp))
    · exact fun t ht ↦ deriv_vertical ((hqa _ (hbox L t hLL ht)).differentiableAt (by simp))
    · intro t ht
      filter_upwards [((continuous_const.prodMk continuous_id).tendsto t).eventually
        (isOpen_ball.mem_nhds (hbox 0 t h0L ht)),
        ((continuous_const.prodMk continuous_id).tendsto t).eventually
        (isOpen_ball.mem_nhds (hbox L t hLL ht))] with s h₀ h₁
      simpa only [zero_add] using ⟨(hqu _ h₀).1, (hqu _ h₁).1, (hqu _ h₀).2,
        (hqu _ h₁).2.trans (congrArg (· * q (L,s)) (by simpa using hper₁ s 0))⟩
    · exact ((hm ey).comp (by fun_prop)).sub ((hm ey).comp (by fun_prop))
    · exact fun t ht ↦ ((hca ey _ (hbox L t hLL ht)).continuousAt.comp (by fun_prop)).sub
        ((hca ey _ (hbox 0 t h0L ht)).continuousAt.comp (by fun_prop))
  have hHoriz : H L = Complex.exp (Complex.I * ((∫ s in (0 : ℝ)..L, h s : ℝ) : ℂ)) * H 0 := by
    apply edge_phase hL (u := fun s ↦ u (s,0)) (da := fun s ↦ fderiv ℝ q (s,0) ex)
      (db := fun s ↦ fderiv ℝ q (s,K) ex)
    · exact fun s hs ↦ deriv_horizontal ((hqa _ (hbox s 0 hs h0K)).differentiableAt (by simp))
    · exact fun s hs ↦ deriv_horizontal ((hqa _ (hbox s K hs hKK)).differentiableAt (by simp))
    · intro s hs
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto s).eventually
        (isOpen_ball.mem_nhds (hbox s 0 hs h0K)),
        ((continuous_id.prodMk continuous_const).tendsto s).eventually
        (isOpen_ball.mem_nhds (hbox s K hs hKK))] with t h₀ h₁
      exact ⟨(hqu _ h₀).1, (hqu _ h₁).1, (hqu _ h₀).2,
        (hqu _ h₁).2.trans (congrArg (· * q (t,K)) (by simpa using hper₂ t 0))⟩
    · exact ((hm ex).comp (by fun_prop)).sub ((hm ex).comp (by fun_prop))
    · intro s hs
      change ContinuousAt h s
      exact ((hca ex _ (hbox s K hs hKK)).continuousAt.comp (f := fun s : ℝ ↦ (s,K)) (hline₁ K).continuousAt).sub
        ((hca ex _ (hbox s 0 hs h0K)).continuousAt.comp (f := fun s : ℝ ↦ (s,0)) (hline₁ 0).continuousAt)
  have corner (a b U : ℍ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hai : a * iQ = U * a)
      (hbi : b * iQ = U * b) : a * (complexPart (star a * b) : ℍ) = b := by
    rw [(edge_ratio ha hb hai hbi).1, ← mul_assoc, qmul_star_one ha, one_mul]
  have hvzero : q (0,0) * (V 0 : ℍ) = q (L,0) :=
    corner _ _ _ (hqu _ (hbox 0 0 h0L h0K)).1 (hqu _ (hbox L 0 hLL h0K)).1
      (hqu _ (hbox 0 0 h0L h0K)).2 ((hqu _ (hbox L 0 hLL h0K)).2.trans
        (congrArg (· * q (L,0)) (by simpa using hper₁ 0 0)))
  have hvend : q (0,K) * (V K : ℍ) = q (L,K) :=
    corner _ _ _ (hqu _ (hbox 0 K h0L hKK)).1 (hqu _ (hbox L K hLL hKK)).1
      (hqu _ (hbox 0 K h0L hKK)).2 ((hqu _ (hbox L K hLL hKK)).2.trans
        (congrArg (· * q (L,K)) (by simpa using hper₁ K 0)))
  have hhzero : q (0,0) * (H 0 : ℍ) = q (0,K) :=
    corner _ _ _ (hqu _ (hbox 0 0 h0L h0K)).1 (hqu _ (hbox 0 K h0L hKK)).1
      (hqu _ (hbox 0 0 h0L h0K)).2 ((hqu _ (hbox 0 K h0L hKK)).2.trans
        (congrArg (· * q (0,K)) (by simpa using hper₂ 0 0)))
  have hhend : q (L,0) * (H L : ℍ) = q (L,K) :=
    corner _ _ _ (hqu _ (hbox L 0 hLL h0K)).1 (hqu _ (hbox L K hLL hKK)).1
      (hqu _ (hbox L 0 hLL h0K)).2 ((hqu _ (hbox L K hLL hKK)).2.trans
        (congrArg (· * q (L,K)) (by simpa using hper₂ L 0)))
  -- The two products transport the same corner value around the rectangle.
  have hcorner : H 0 * V K = V 0 * H L := by
    have hh : q (0,0) * ((H 0 * V K : ℂ) : ℍ) = q (0,0) * ((V 0 * H L : ℂ) : ℍ) := by
      rw [Quaternion.coeComplex_mul, Quaternion.coeComplex_mul, ← mul_assoc, ← mul_assoc,
        hhzero, hvzero, hvend, hhend]
    have hq0 := (hqu _ (hbox 0 0 h0L h0K)).1
    have he := congrArg (star (q (0,0)) * ·) hh
    simp only [← mul_assoc, qstar_one hq0, one_mul] at he
    exact Complex.ext (congrArg (fun z : ℍ ↦ z.re) he) (congrArg (fun z : ℍ ↦ z.imI) he)
  let IV := ∫ t in (0 : ℝ)..K, v t
  let IH := ∫ s in (0 : ℝ)..L, h s
  have hnV : V 0 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    change ‖complexPart (star (q (0,0)) * q (L,0))‖ ≠ 0
    rw [(edge_ratio (hqu _ (hbox 0 0 h0L h0K)).1 (hqu _ (hbox L 0 hLL h0K)).1
      (hqu _ (hbox 0 0 h0L h0K)).2 ((hqu _ (hbox L 0 hLL h0K)).2.trans
        (congrArg (· * q (L,0)) (by simpa using hper₁ 0 0)))).2]
    exact one_ne_zero
  have hnH : H 0 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    change ‖complexPart (star (q (0,0)) * q (0,K))‖ ≠ 0
    rw [(edge_ratio (hqu _ (hbox 0 0 h0L h0K)).1 (hqu _ (hbox 0 K h0L hKK)).1
      (hqu _ (hbox 0 0 h0L h0K)).2 ((hqu _ (hbox 0 K h0L hKK)).2.trans
        (congrArg (· * q (0,K)) (by simpa using hper₂ 0 0)))).2]
    exact one_ne_zero
  have hexp : Complex.exp (Complex.I * (IV : ℂ)) = Complex.exp (Complex.I * (IH : ℂ)) := by
    apply mul_right_cancel₀ (mul_ne_zero hnV hnH)
    rw [hVert, hHoriz] at hcorner
    linear_combination hcorner
  have hphase : Complex.exp (Complex.I * ((IV - IH : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hnphase⟩ := Complex.exp_eq_one_iff.mp hphase
  have hphaseR := congrArg Complex.im hnphase
  simp at hphaseR
  have hrect : ball (0 : ℝ²p) R ⊇ (Icc 0 L ×ˢ Icc 0 K) :=
    fun p hp ↦ hbox p.1 p.2 hp.1 hp.2
  -- Integrate the two connection derivatives using the fundamental theorem of calculus.
  have hvint (t : ℝ) (ht : t ∈ Icc 0 K) :
      (∫ s in (0 : ℝ)..L, fderiv ℝ (conn q ey) (s,t) ex) = v t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hL.le]
      exact fun s hs ↦ deriv_horizontal ((hca ey _ (hbox s t hs ht)).differentiableAt (by simp))
    · exact (continuousOn_of_forall_continuousAt fun s hs ↦
        ((hd ey ex _ (hbox s t hs ht)).continuousAt
          (isOpen_ball.mem_nhds (hbox s t hs ht))).comp (f := fun s : ℝ ↦ (s,t)) (hline₁ t).continuousAt).intervalIntegrable_of_Icc hL.le
  have hhint (s : ℝ) (hs : s ∈ Icc 0 L) :
      (∫ t in (0 : ℝ)..K, fderiv ℝ (conn q ex) (s,t) ey) = h s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hK.le]
      exact fun t ht ↦ deriv_vertical ((hca ex _ (hbox s t hs ht)).differentiableAt (by simp))
    · exact (continuousOn_of_forall_continuousAt fun t ht ↦
        ((hd ex ey _ (hbox s t hs ht)).continuousAt
          (isOpen_ball.mem_nhds (hbox s t hs ht))).comp (hline₂ s).continuousAt).intervalIntegrable_of_Icc hK.le
  refine ⟨-n, ?_⟩
  calc
    _ = -2 * (IV - IH) := by
      have hci₁ := (hd ey ex).mono hrect
      have hci₂ := (hd ex ey).mono hrect
      have hqi {f : ℝ²p → ℝ} (hf : ContinuousOn f (Icc 0 L ×ˢ Icc 0 K)) :
          Integrable f ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 K))) := by
        rw [Measure.prod_restrict]
        exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hi {f : ℝ²p → ℝ} (hf : ContinuousOn f (Icc 0 L ×ˢ Icc 0 K)) :
          IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..L, f (s,t)) volume 0 K := by
        simp_rw [intervalIntegral.integral_of_le hL.le]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mpr (hqi hf).integral_prod_right
      rw [← show (∫ t in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L, fderiv ℝ (conn q ey) (s,t) ex) = IV from
          intervalIntegral.integral_congr (fun t ht ↦ hvint t (by rwa [uIcc_of_le hK.le] at ht)),
        ← show (∫ t in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L, fderiv ℝ (conn q ex) (s,t) ey) = IH from by
          rw [swap_rectangle hL.le hK.le hci₂]
          exact intervalIntegral.integral_congr (fun s hs ↦ hhint s (by rwa [uIcc_of_le hL.le] at hs))]
      rw [← intervalIntegral.integral_sub (hi hci₁) (hi hci₂), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [uIcc_of_le hK.le] at ht
      have hint (d e : ℝ²p) : IntervalIntegrable (fun s ↦ fderiv ℝ (conn q d) (s,t) e) volume 0 L :=
        ((hd d e).comp (by fun_prop) (fun s hs ↦ hbox s t hs ht)).intervalIntegrable_of_Icc hL.le
      rw [← intervalIntegral.integral_sub (hint ey ex) (hint ex ey), ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs ↦
        SphereArea.curvature (hbox s t (by rwa [uIcc_of_le hL.le] at hs) ht) hu hq hqu
    _ = _ := by push_cast; linarith

private def imaginaryVector : ℝ³ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨0, x 0, x 1, x 2⟩
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp }

private theorem imaginary_norm (x : ℝ³) : ‖imaginaryVector x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', norm_coordinates]
  change 0 ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = _
  ring

private theorem imaginary_area (x y z : ℝ³) :
    -(imaginaryVector x * imaginaryVector y * imaginaryVector z).re = ⟪y ×ₑ z, x⟫_ℝ := by
  rw [inner_coordinates]
  simp [imaginaryVector, cross_apply]
  ring

/-- The circulation of the half-normalised Biot–Savart field of a closed curve `c` along a disjoint closed curve `β` is an
integer multiple of `2π`. -/
theorem integral_periods {L K : ℝ} (hL : 0 < L) (hK : 0 < K) {c β : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hcL : Function.Periodic c L) (hβ : ContDiff ℝ ∞ β) (hβK : Function.Periodic β K) (hd : ∀ s v, β v ≠ c s) :
    ∃ n : ℤ, ∫ v in (0 : ℝ)..K, ⟪biotSavart L (fun s _ ↦ c s) (β v) 0, deriv β v⟫_ℝ = 2 * Real.pi * n := by
  obtain ⟨hg, hgn⟩ := gaussDirection_smooth_unit hc hβ hd
  obtain ⟨hp₁, hp₂⟩ := gaussDirection_periodic hcL hβK
  let u := imaginaryVector ∘ Function.uncurry (gaussDirection c β)
  have hu : ContDiff ℝ ∞ u := imaginaryVector.contDiff.comp hg
  obtain ⟨n, harea⟩ := quaternion_area_period hL hK hu
    (fun p ↦ (imaginary_norm _).trans (hgn p.1 p.2)) (fun _ ↦ rfl)
    (fun t s ↦ congrArg imaginaryVector (hp₁ t s)) (fun s t ↦ congrArg imaginaryVector (hp₂ s t))
  refine ⟨n, ?_⟩
  rw [biotSavart_circulation_eq_gauss_area hc hβ hd]
  have hchange : (∫ t in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L,
      ⟪deriv (gaussDirection c β · t) s ×ₑ deriv (gaussDirection c β s) t, gaussDirection c β s t⟫_ℝ) =
      ∫ t in (0 : ℝ)..K, ∫ s in (0 : ℝ)..L, -((u (s,t) * fderiv ℝ u (s,t) ex) * fderiv ℝ u (s,t) ey).re := by
    apply intervalIntegral.integral_congr
    intro t _
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    have hgd := hg.differentiable (by simp) (s,t)
    have hdu := (imaginaryVector.hasFDerivAt.comp (s,t) hgd.hasFDerivAt).fderiv
    rw [hdu]
    change _ = -(imaginaryVector (gaussDirection c β s t) *
      imaginaryVector (fderiv ℝ (Function.uncurry (gaussDirection c β)) (s,t) ex) *
      imaginaryVector (fderiv ℝ (Function.uncurry (gaussDirection c β)) (s,t) ey)).re
    have hs := (deriv_horizontal hgd).deriv
    have ht := (deriv_vertical hgd).deriv
    change deriv (gaussDirection c β · t) s = _ at hs
    change deriv (gaussDirection c β s) t = _ at ht
    rw [imaginary_area, ← hs, ← ht]
  rw [hchange, harea]
  ring

end GPFilament

end
