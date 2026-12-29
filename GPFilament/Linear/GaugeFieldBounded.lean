/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldPatch
import GPFilament.Approximation.FarPhaseDirections
import GPFilament.Linear.TerminalOuterJets

/-! # All-order slab bounds for the gauge and the velocity -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.GaugeField

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem bounded_tail {T : ℝ} (hT : 0 < T) {f g : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (hg : IsSlabBounded T g)
    {R : ℝ} (hEq : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → f x t = g x t) : IsSlabBounded T f := by
  refine ⟨hf,fun n ↦ ?_⟩
  let S := slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let A := closedBall (0:ℝ³) R ×ˢ Icc 0 T
  have hA : IsCompact A := (isCompact_closedBall _ _).prod isCompact_Icc
  have hSub : A ⊆ S := fun q hq ↦ ⟨mem_univ _,hq.2⟩
  let F (p : ℝ³ × ℝ) := iteratedFDerivWithin ℝ n (uncurry f) S p
  have hCont : ContinuousOn F S := hf.continuousOn_iteratedFDerivWithin (by simp) hS
  obtain ⟨C,hC⟩ := hA.bddAbove_image (hCont.norm.mono hSub)
  obtain ⟨D,hD⟩ := hg.2 n
  refine ⟨max C D,fun x t ht ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have H := hC ⟨(x,t),⟨mem_closedBall_zero_iff.mpr hx,ht⟩,rfl⟩
    exact H.trans (le_max_left _ _)
  · have hLoc : uncurry f =ᶠ[𝓝[S] (x,t)] uncurry g := by
      have hOpen : IsOpen {p : ℝ³ × ℝ | R < ‖p.1‖} := isOpen_lt continuous_const continuous_fst.norm
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds (lt_of_not_ge hx)),
        self_mem_nhdsWithin] with q hq hq' using hEq q.2 hq'.2 q.1 hq
    change ‖iteratedFDerivWithin ℝ n (uncurry f) S (x,t)‖ ≤ _
    rw [hLoc.iteratedFDerivWithin_eq (hEq t ht x (lt_of_not_ge hx))]
    exact (hD x t ht).trans (le_max_right _ _)

def safeNorm (z : ℂ) : ℝ :=
  ‖z‖^2 + Real.smoothTransition (1-Real.exp 2 * ‖z‖^2)

private theorem safeNorm_pos (z : ℂ) : 0 < safeNorm z := by
  by_cases hz : z = 0
  · simp [safeNorm,hz,Real.smoothTransition.one_of_one_le]
  · exact (pow_pos (norm_pos_iff.mpr hz) 2).trans_le
      (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))

private theorem safeNorm_eq {z : ℂ} (hz : Real.exp (-1) ≤ ‖z‖) : safeNorm z = ‖z‖^2 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hz 2
  have hexp : Real.exp (-1)^2 = Real.exp (-2) := by
    rw [pow_two,← Real.exp_add]
    norm_num
  rw [hexp] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos 2).le
  rw [← Real.exp_add,show (2:ℝ)+(-2)=0 by norm_num,Real.exp_zero] at hh
  rw [safeNorm,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh),add_zero]

def extendedAngular (p : ℂ × ℂ) : ℂ :=
  ((⟪Complex.I*p.1,p.2⟫_ℝ / safeNorm p.1 : ℝ) : ℂ)

private theorem extendedAngular_smooth : ContDiff ℝ ∞ extendedAngular := by
  have hN : ContDiff ℝ ∞ safeNorm := (contDiff_norm_sq ℝ).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))
  exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul contDiff_fst).inner ℝ contDiff_snd).div
    (hN.comp contDiff_fst) (fun p ↦ (safeNorm_pos p.1).ne'))

def extendedRate (T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  extendedAngular (V x t,derivWithin (V x) (Icc 0 T) t)

theorem extendedRate_eq {T : ℝ} {V : ℝ³ → ℝ → ℂ} {x : ℝ³} {t : ℝ}
    (hV : Real.exp (-1) ≤ ‖V x t‖) :
    extendedRate T V x t = (rate T V x t : ℂ) := by
  simp only [extendedRate,extendedAngular,safeNorm_eq hV,rate,angular]

theorem extendedRate_bounded {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    (hV : IsSlabBounded T V) : IsSlabBounded T (extendedRate T V) := by
  let S := slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let a (p : ℝ³ × ℝ) := (V p.1 p.2,derivWithin (V p.1) (Icc 0 T) p.2)
  have ha (n : ℕ) : ∃ C ≥ 0, JetBound n S a C := by
    choose b hb using hV.2
    let B := ∑ i ∈ Finset.range (n+2), |b i|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hV' : JetBound (n+1) S (uncurry V) B := by
      refine ⟨hB,hV.1,fun i hi p hp ↦ (hb i p.1 p.2 hp.2).trans ?_⟩
      exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j))
        (Finset.mem_range.mpr (by omega)))
    have hd := TerminalOuter.time_jet hT hV'
    exact ⟨max B B,by positivity,(hV'.of_le_order (Nat.le_succ n)).pair hd hS⟩
  obtain ⟨_,_,hA⟩ := ha 0
  refine ⟨extendedAngular_smooth.comp_contDiffOn hA.smooth,fun n ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := ha n
  obtain ⟨D,hD,hComp⟩ := compose_compact_model (H := ℝ³ × ℝ) isOpen_univ
    (isCompact_closedBall (0:ℂ × ℂ) C) (subset_univ _) extendedAngular_smooth.contDiffOn n hC
  exact ⟨D,fun x t ht ↦ (hComp hS h.mapsTo_ball h).bound n le_rfl (x,t) ⟨mem_univ _,ht⟩⟩

theorem far_distance {B : FilamentData} {K : ℝ} (he : 0 < B.ε) {t : ℝ}
    (hCurve : ∀ s, ‖B.γ s t‖ ≤ K) {x : ℝ³} (hx : (K+7*B.d)/B.ε < ‖x‖) :
    7*B.d/B.ε ≤ B.dist t x := by
  apply (le_infDist (range_nonempty (B.curve t))).mpr
  rintro _ ⟨s,rfl⟩
  have H := norm_sub_norm_le x (B.curve t s)
  have hh : ‖B.curve t s‖ ≤ K/B.ε := by
    rw [FilamentData.curve,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hCurve s) (inv_nonneg.mpr he.le)
  rw [dist_eq_norm]
  rw [add_div] at hx
  linarith only [H,hh,hx]

theorem outer_amplitude_lower {K : ℝ} {B : FilamentData} {t : ℝ}
    (h : IsOuterBackground K B t) (he₁ : B.ε ≤ 1) {x : ℝ³}
    (hx : 23/4*B.d/B.ε ≤ B.dist t x) : Real.exp (-1) ≤ ‖B.V x t‖ := by
  obtain ⟨hn,hb⟩ := h.modulus x hx
  have H := hb 0 (by decide) 0 (by decide)
  norm_num [iteratedDerivWithin_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at H
  have hh : -1 ≤ Real.log ‖B.V x t‖ := by linarith [neg_abs_le (Real.log ‖B.V x t‖)]
  have he := Real.exp_le_exp.mpr hh
  rwa [Real.exp_log (norm_pos_iff.mpr hn)] at he

end GPFilament.GaugeField
