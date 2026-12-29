/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FarFieldKernel
public import GPFilament.Phase.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open Set Metric Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The vector kernel in the phase and the Biot–Savart law. -/
def inverseSquare (x : ℝ³) : ℝ³ := (‖x‖^3)⁻¹ • x

theorem inverseSquare_smooth : ContDiffOn ℝ ∞ inverseSquare ({0}ᶜ : Set ℝ³) := by
  have hn : ContDiffOn ℝ ∞ (norm : ℝ³ → ℝ) ({0}ᶜ : Set ℝ³) :=
    fun y hy ↦ (contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hy)).contDiffWithinAt
  refine ((hn.pow 3).inv ?_).smul contDiffOn_id
  exact fun x hx ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hx))

theorem inverseSquare_scale {r : ℝ} (hr : 0 < r) (y : ℝ³) :
    inverseSquare (r • y) = (r^2)⁻¹ • inverseSquare y := by
  unfold inverseSquare
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow,mul_inv_rev,smul_smul,smul_smul]
  congr 1
  field_simp [hr.ne']

/-- Smooth continuation through the origin, agreeing with the vector kernel
where the point has distance at least `ρ` from the curve. -/
def regularKernel (ρ : ℝ) (x : ℝ³) :=
  Real.smoothTransition ((4*‖x‖^2/ρ^2-1)/3) • inverseSquare x

theorem regularKernel_eq {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ³} (hx : ρ ≤ ‖x‖) :
    regularKernel ρ x = inverseSquare x := by
  have H := pow_le_pow_left₀ hρ.le hx 2
  have h : 1 ≤ (4*‖x‖^2/ρ^2-1)/3 := by
    have H' := (le_div_iff₀ (sq_pos_of_pos hρ)).mpr (show (4:ℝ)*ρ^2 ≤ 4*‖x‖^2 by linarith)
    linarith
  rw [regularKernel,Real.smoothTransition.one_of_one_le h,one_smul]

theorem regularKernel_smooth {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (regularKernel ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ³))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℝ³) (show 0 < ρ/2 by positivity)] with z hz
    have H := pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le 2
    have h : (4*‖z‖^2/ρ^2-1)/3 ≤ 0 := by
      have H' : 4*‖z‖^2/ρ^2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hρ)).mpr (by nlinarith)
      linarith
    simp [regularKernel,Real.smoothTransition.zero_of_nonpos h]
  · have H := inverseSquare_smooth x (mem_compl_singleton_iff.mpr hx)
    have hn : ContDiff ℝ ∞ (fun z : ℝ³ ↦ ‖z‖^2) := contDiff_norm_sq ℝ
    have hF : ContDiff ℝ ∞ (fun z : ℝ³ ↦ Real.smoothTransition ((4*‖z‖^2/ρ^2-1)/3)) :=
      Real.smoothTransition.contDiff.comp (((((contDiff_const (c := (4:ℝ))).mul hn).div_const _).sub contDiff_const).div_const _)
    exact hF.contDiffAt.smul (H.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx))

abbrev TailData := ℝ³ × ℝ × ℝ³

def tailDomain : Set TailData := {p | ‖p.2.1 • p.2.2‖ < ‖p.1‖}

theorem tailDomain_open : IsOpen tailDomain :=
  isOpen_lt (continuous_snd.fst.smul continuous_snd.snd).norm continuous_fst.norm

def segment (p : TailData) (t : ℝ) : ℝ³ := p.1-t • (p.2.1 • p.2.2)

theorem segment_ne_zero {p : TailData} (hp : p ∈ tailDomain) {t : ℝ} (ht : t ∈ Icc 0 1) :
    segment p t ≠ 0 := by
  intro H
  have E := sub_eq_zero.mp H
  have h : ‖t • (p.2.1 • p.2.2)‖ ≤ ‖p.2.1 • p.2.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [← E] at h
  exact (not_le_of_gt hp) h

def scaledTail (p : TailData) : ℝ³ :=
  ∫ t in (0:ℝ)..1, fderiv ℝ inverseSquare (segment p t) (-p.2.2)

theorem scaledTail_smooth : ContDiffOn ℝ ∞ scaledTail tailDomain := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ inverseSquare) ({0}ᶜ : Set ℝ³) :=
    inverseSquare_smooth.fderiv_of_isOpen isClosed_singleton.isOpen_compl (by simp)
  have hc : ContDiff ℝ ∞ (fun p : TailData × ℝ ↦ segment p.1 p.2) := by
    unfold segment
    fun_prop
  have hm : MapsTo (fun p : TailData × ℝ ↦ segment p.1 p.2) (tailDomain ×ˢ Icc 0 1) ({0}ᶜ : Set ℝ³) :=
    fun p hp ↦ mem_compl_singleton_iff.mpr (segment_ne_zero hp.1 hp.2)
  have hf : ContDiffOn ℝ ∞ (fun p : TailData × ℝ ↦ fderiv ℝ inverseSquare (segment p.1 p.2) (-p.1.2.2))
      (tailDomain ×ˢ Icc (0:ℝ) 1) :=
    (hD.comp hc.contDiffOn hm).clm_apply
      contDiff_fst.snd.snd.neg.contDiffOn
  have hf' : ContDiffOn ℝ ∞ (uncurry fun p t ↦ fderiv ℝ inverseSquare (segment p t) (-p.2.2))
      ((univ ∩ tailDomain) ×ˢ Icc (0:ℝ) 1) :=
    (hf.mono (prod_mono_left inter_subset_right)).congr (fun _ _ ↦ rfl)
  have H := interval_integral_contDiffOn (S := univ) convex_univ tailDomain_open
    (by simpa only [univ_inter] using tailDomain_open.uniqueDiffOn)
    zero_lt_one hf'
  exact (H.mono (fun _ hp ↦ ⟨mem_univ _,hp⟩)).congr (fun _ _ ↦ rfl)

theorem scaledTail_eq {p : TailData} (hp : p ∈ tailDomain) :
    inverseSquare (p.1-p.2.1 • p.2.2)-inverseSquare p.1 = p.2.1 • scaledTail p := by
  have H (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun t ↦ inverseSquare (segment p t))
        (fderiv ℝ inverseSquare (segment p t) (-(p.2.1 • p.2.2))) t := by
    have H := (inverseSquare_smooth _ (mem_compl_singleton_iff.mpr (segment_ne_zero hp ht))).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (segment_ne_zero hp ht))
    have hseg : HasDerivAt (segment p) (-(p.2.1 • p.2.2)) t := by
      simpa only [one_smul,id_eq,segment] using! ((hasDerivAt_id t).smul_const (p.2.1 • p.2.2)).const_sub p.1
    exact (H.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hseg
  have hc : ContinuousOn (fun t ↦ fderiv ℝ inverseSquare (segment p t) (-(p.2.1 • p.2.2))) (Icc 0 1) := by
    have hd := inverseSquare_smooth.fderiv_of_isOpen isClosed_singleton.isOpen_compl
      (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
    have hseg : Continuous (segment p) := continuous_const.sub (continuous_id.smul continuous_const)
    exact (hd.continuousOn.comp hseg.continuousOn (fun t ht ↦ segment_ne_zero hp ht)).clm_apply continuousOn_const
  have Hint := (show ContinuousOn _ (uIcc (0:ℝ) 1) by rw [uIcc_of_le zero_le_one]; exact hc).intervalIntegrable (μ := volume)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le zero_le_one]; exact H) Hint
  rw [segment,segment,one_smul,zero_smul,sub_zero] at E
  rw [← E,scaledTail,← intervalIntegral.integral_smul]
  congr 1
  funext t
  rw [← map_smul,smul_neg]

end GPFilament.FarPhase
