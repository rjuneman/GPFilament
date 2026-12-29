/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartPrimitive
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

/-! # The pointwise speed constraint and uniform estimates at zero graph -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

noncomputable section

namespace GPFilament

/-- The five graph components and three background coefficients at one point. -/
abbrev ChartJet := EuclideanSpace ℝ (Fin 8)

/-- The normal components of the spatial derivative of the curve. -/
def chartNormal (u : ChartJet) (φ : ℝ) : ℝ × ℝ :=
  (u 2 - u 7 * u 1 + u 5 * φ, u 3 + u 7 * u 0 + u 6 * φ)

/-- The right side of the constant-speed constraint. -/
def chartSpeedRhs (u : ChartJet) (φ lam : ℝ) : ℝ :=
  u 5 * u 0 + u 6 * u 1 - 1 + √(lam ^ 2 - (chartNormal u φ).1 ^ 2 - (chartNormal u φ).2 ^ 2)

/-- The open uniform bounds on the graph and background jets. -/
def chartDomain (L ρ R : ℝ) : Set C(AddCircle L, ChartJet) :=
  {u | ∀ x, (∀ i : Fin 8, i.val < 5 → |u x i| < ρ) ∧ ∀ i : Fin 8, 5 ≤ i.val → |u x i| < R}

namespace ChartPoint

abbrev Point := ChartJet × (ℝ × ℝ)

def graphSq (p : Point) : ℝ := (chartNormal p.1 p.2.1).1 ^ 2 + (chartNormal p.1 p.2.1).2 ^ 2

def radicand (p : Point) : ℝ := (1+p.2.2)^2 - graphSq p

def safe : Set Point := {p | graphSq p < 1 / 4 ∧ |p.2.2| < 1 / 4}

theorem coord_smooth (i : Fin 8) : ContDiff ℝ ∞ fun u : ChartJet ↦ u i :=
  (EuclideanSpace.proj i : ChartJet →L[ℝ] ℝ).contDiff

theorem graphSq_smooth : ContDiff ℝ ∞ graphSq := by
  let c (i : Fin 8) := (coord_smooth i).comp (contDiff_fst (F := ℝ × ℝ))
  have a : ContDiff ℝ ∞ (fun p : Point ↦ p.2.1) := contDiff_snd.fst
  exact (((c 2).sub ((c 7).mul (c 1))).add ((c 5).mul a)).pow 2 |>.add
    ((((c 3).add ((c 7).mul (c 0))).add ((c 6).mul a)).pow 2)

theorem safe_open : IsOpen safe :=
  (isOpen_lt graphSq_smooth.continuous continuous_const).inter
    (isOpen_lt continuous_snd.snd.abs continuous_const)

theorem safe_radicand {p : Point} (hp : p ∈ safe) : 0 < radicand p := by
  have ha := (abs_lt.mp hp.2).1
  unfold radicand
  nlinarith [hp.1, sq_nonneg (p.2.2 + 1 / 4)]

/-- Subtracting the linear speed term leaves a correction with zero derivative in the unknowns at zero graph. -/
def correction (p : Point) : ℝ := p.1 5 * p.1 0 + p.1 6 * p.1 1 + (√(radicand p) - (1+p.2.2))

theorem correction_eq (u : ChartJet) (z : ℝ × ℝ) :
    chartSpeedRhs u z.1 (1+z.2) = correction (u,z) + z.2 := by
  have hh : radicand (u,z) = (1+z.2)^2 - (chartNormal u z.1).1^2 - (chartNormal u z.1).2^2 := by
    unfold radicand graphSq
    ring
  rw [correction, hh, chartSpeedRhs]
  ring

theorem correction_smooth : ContDiffOn ℝ ∞ correction safe := by
  let c (i : Fin 8) := ((coord_smooth i).comp (contDiff_fst (F := ℝ × ℝ))).contDiffOn (s := safe)
  have h : ContDiff ℝ ∞ (fun p : Point ↦ 1 + p.2.2) := contDiff_const.add contDiff_snd.snd
  have hr : ContDiffOn ℝ ∞ radicand safe := ((h.pow 2).sub graphSq_smooth).contDiffOn
  exact ((c 5).mul (c 0)).add ((c 6).mul (c 1)) |>.add
    ((hr.sqrt fun _ hp ↦ (safe_radicand hp).ne').sub h.contDiffOn)

def base (u : ChartJet) : ChartJet := WithLp.toLp 2 fun i ↦ if i.val < 5 then 0 else u i

@[simp] theorem base_apply (u : ChartJet) (i : Fin 8) : base u i = if i.val < 5 then 0 else u i := rfl

theorem base_small (u : ChartJet) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i : Fin 8, i.val < 5 → |u i| ≤ δ) : ‖u - base u‖ ≤ 3 * δ := by
  have hh (i : Fin 8) : ‖(u - base u) i‖ ^ 2 ≤ δ ^ 2 := by
    by_cases hi : i.val < 5
    · simpa only [PiLp.sub_apply, base_apply, ite_eq_left hi, sub_zero, Real.norm_eq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (hu i hi) 2
    · simp [PiLp.sub_apply, hi, sq_nonneg]
  have hsum : ∑ i : Fin 8, ‖(u-base u) i‖ ^ 2 ≤ 8 * δ ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  nlinarith

theorem base_norm (u : ChartJet) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i : Fin 8, 5 ≤ i.val → |u i| ≤ R) : ‖base u‖ ≤ 3 * R := by
  have h (i : Fin 8) : ‖base u i‖ ^ 2 ≤ R ^ 2 := by
    by_cases hi : i.val < 5
    · simp [hi, sq_nonneg]
    · simpa only [base_apply, ite_eq_right hi, Real.norm_eq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (hu i (not_lt.mp hi)) 2
  have hsum : ∑ i : Fin 8, ‖base u i‖ ^ 2 ≤ 8 * R ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  nlinarith

def background (R : ℝ) : Set Point :=
  {p | (∀ i : Fin 8, i.val < 5 → p.1 i = 0) ∧ p.2 = 0 ∧ ‖p.1‖ ≤ 3 * R}

theorem background_compact (R : ℝ) (hR : 0 ≤ R) : IsCompact (background R) := by
  apply (isCompact_closedBall (0 : Point) (3*R)).of_isClosed_subset
  · have hb : {p : Point | ∀ i : Fin 8, i.val < 5 → p.1 i = 0} =
        ⋂ i : {i : Fin 8 // i.val < 5}, {p : Point | p.1 i = 0} := by ext p; simp
    have hc : IsClosed {p : Point | ∀ i : Fin 8, i.val < 5 → p.1 i = 0} := by
      rw [hb]
      exact isClosed_iInter fun i ↦ isClosed_eq ((coord_smooth i).continuous.comp continuous_fst) continuous_const
    exact hc.inter ((isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_fst.norm continuous_const))
  · intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hp.2.2, by rw [hp.2.1, norm_zero]; positivity⟩

theorem base_mem (u : ChartJet) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i : Fin 8, 5 ≤ i.val → |u i| ≤ R) : (base u, 0) ∈ background R :=
  ⟨fun i hi ↦ by simp [hi], rfl, base_norm u hR hu⟩

theorem background_safe {R : ℝ} {p : Point} (hp : p ∈ background R) : p ∈ safe := by
  obtain ⟨h, hz, _⟩ := hp
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  change graphSq p < 1/4 ∧ |p.2.2| < 1/4
  simp [graphSq, chartNormal, h0, h1, h2, h3, hz]

theorem background_zero {R : ℝ} {p : Point} (hp : p ∈ background R) : correction p = 0 := by
  obtain ⟨h, hz, _⟩ := hp
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp [correction, radicand, graphSq, chartNormal, h0, h1, h2, h3, hz]

def unknownDerivative (p : Point) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ correction p).comp (ContinuousLinearMap.inr ℝ ChartJet (ℝ × ℝ))

theorem partial_continuous : ContinuousOn unknownDerivative safe :=
  (correction_smooth.continuousOn_fderiv_of_isOpen safe_open (by simp)).clm_comp continuousOn_const

theorem background_partial {R : ℝ} {p : Point} (hp : p ∈ background R) : unknownDerivative p = 0 := by
  obtain ⟨h, hz, hpB⟩ := hp
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let D := ContinuousLinearMap.snd ℝ ℝ ℝ
  let rad (z : ℝ × ℝ) := (1+z.2)^2 - (p.1 5 * z.1)^2 - (p.1 6 * z.1)^2
  have hd : HasFDerivAt rad ((2 : ℝ) • D) 0 := by
    have hd₀ := ((hasFDerivAt_const (1 : ℝ) (0 : ℝ × ℝ)).add D.hasFDerivAt).pow 2
    have ha₀ (k : ℝ) := (A.hasFDerivAt (x := (0 : ℝ × ℝ))).const_mul k |>.pow 2
    convert (hd₀.sub (ha₀ (p.1 5))).sub (ha₀ (p.1 6)) using 1
    · rfl
    · simp [A, D, two_smul, add_smul]
  have hroot : HasFDerivAt (fun z ↦ √(rad z)) D 0 := by
    have hx : rad 0 = 1 := by simp [rad]
    have hh := hd.sqrt (by rw [hx]; norm_num)
    rw [hx, Real.sqrt_one, mul_one, one_div, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hh
    exact hh
  have hcorr : HasFDerivAt (fun z : ℝ × ℝ ↦ correction (p.1,z)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hh := hroot.sub ((hasFDerivAt_const (1 : ℝ) (0 : ℝ × ℝ)).add D.hasFDerivAt)
    have he : (fun z : ℝ × ℝ ↦ correction (p.1,z)) =
        (fun z : ℝ × ℝ ↦ √(rad z)) - ((fun _ ↦ 1) + ⇑D) := by
      funext z
      simp [correction, radicand, graphSq, chartNormal, h0, h1, h2, h3, rad, D, sub_sub]
    rw [he]
    simpa only [zero_add, sub_self] using hh
  have hh := ((correction_smooth.differentiableOn (by simp) p
    (background_safe (show p ∈ background R from ⟨h,hz,hpB⟩))).differentiableAt
      (safe_open.mem_nhds (background_safe (show p ∈ background R from ⟨h,hz,hpB⟩)))).hasFDerivAt
  have he : (p.1, (0 : ℝ × ℝ)) = p := Prod.ext rfl hz.symm
  have hh' : HasFDerivAt correction (fderiv ℝ correction p) (p.1,0) := by
    rwa [he]
  have hcomp := hh'.comp (0 : ℝ × ℝ)
    ((hasFDerivAt_const p.1 (0 : ℝ × ℝ)).prodMk (hasFDerivAt_id (0 : ℝ × ℝ)))
  change HasFDerivAt (fun z : ℝ × ℝ ↦ correction (p.1,z)) (unknownDerivative p) 0 at hcomp
  exact hcomp.fderiv.symm.trans hcorr.fderiv

/-- Uniform control of the correction near the compact set of bounded backgrounds. -/
theorem uniform_control {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ r > 0, ∃ M > 0, ∀ {p : Point}, p ∈ background R →
      ∀ {q : Point}, ‖q - p‖ ≤ r → q ∈ safe ∧ ‖unknownDerivative q‖ ≤ ε ∧ ‖fderiv ℝ correction q‖ ≤ M := by
  have hK := background_compact R hR
  have hKs : background R ⊆ safe := fun _ h ↦ background_safe h
  have hF := correction_smooth.continuousOn_fderiv_of_isOpen safe_open (by simp)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hF.mono hKs)
  let M := max 1 (B+1)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let O := safe ∩ {q | ‖unknownDerivative q‖ < ε} ∩ {q | ‖fderiv ℝ correction q‖ < M}
  have hO : IsOpen O := by
    have h₁ := partial_continuous.norm.isOpen_inter_preimage safe_open (t := Iio ε) isOpen_Iio
    have h₂ := hF.norm.isOpen_inter_preimage safe_open (t := Iio M) isOpen_Iio
    convert h₁.inter h₂ using 1
    ext x
    simp [O, and_left_comm, and_assoc]
  have hKO : background R ⊆ O := fun p hp ↦
    ⟨⟨background_safe hp, by change ‖unknownDerivative p‖ < ε; rw [background_partial hp, norm_zero]; exact hε⟩,
      (hB p hp).trans_lt ((lt_add_one B).trans_le (le_max_right _ _))⟩
  obtain ⟨d,hd,hsub⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨d/2, by positivity, M,hM, ?_⟩
  intro p hp q hq
  have hqO : q ∈ O := hsub (Metric.mem_thickening_iff.mpr ⟨_, hp, by
    rw [dist_eq_norm]; exact hq.trans_lt (by linarith)⟩)
  exact ⟨hqO.1.1, hqO.1.2.le,hqO.2.le⟩

end ChartPoint

end GPFilament

end
