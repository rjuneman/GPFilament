/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
import GPFilament.Phase.Quantitative

/-! # Bounds for the profile factors in the two normal regions -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus PhaseKernel

variable {S : Input → Prop} {N m : ℕ} {a b : ℝ} {w : ℝ → ℝ} {A : Rate} {p : ℝ}

theorem core_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ² → E}
    (hf : ContDiff ℝ ∞ f) : Estimate S m core uniform 0 (fun _ _ y ↦ f y) := by
  obtain ⟨B,hB,h⟩ := compact_model_bound isOpen_univ (isCompact_closedBall (0:ℝ²) 5)
    (subset_univ _) hf.contDiffOn m
  have H (k : ℕ) (hk : k ≤ m) (y : ℝ²) (hy : y ∈ closedBall 0 5) :
      ‖iteratedFDeriv ℝ k f y‖ ≤ (B*(6:ℝ)^m) * (1+‖y‖) ^ (0-(k:ℝ)) := by
    have H := h k hk y hy
    rw [iteratedFDerivWithin_univ] at H
    exact H.trans (by
      rw [zero_sub,Real.rpow_neg (show 0 ≤ 1 + ‖y‖ by positivity),Real.rpow_natCast,
        ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity)
          (by linarith [mem_closedBall_zero_iff.mp hy] : 1+‖y‖ ≤ 6) k).trans
          (pow_le_pow_right₀ (by norm_num) hk)) hB)
  -- A compact ball bound applies on its open interior.
  exact Estimate.lift_jet (V₀ := ball 0 5) isOpen_ball (fun _ ↦ subset_rfl)
    hf.contDiffOn (by positivity) (fun k hk y hy ↦ H k hk y (ball_subset_closedBall hy)) core_open

def cutCoeff (y : ℝ²) : ℂ := coreCut y

def logCoeff (w : ℝ → ℝ) (y : ℝ²) : ℂ := logPart w (fun _ ↦ 1) y

theorem logCoeff_smooth (hw : IsVortexProfile w) : ContDiff ℝ ∞ (logCoeff w) := by
  have H : Smooth (P := ℝ) univ univ (logFamily w (fun _ _ ↦ 1)) :=
    logFamily_smooth hw isOpen_univ contDiffOn_const
  exact contDiffOn_univ.mp (smooth_section_left (f := logFamily w (fun _ _ ↦ (1:ℂ)))
    H (v := ((0:ℝ),(0:ℝ))) ⟨mem_univ _,mem_univ _⟩)

theorem cutPart_bound {f : Field ℂ} (h : Estimate S m core A p f) :
    Estimate S m core A p (fun d ↦ cutPart (f d)) := by
  have hc : ContDiff ℝ ∞ cutCoeff := Complex.ofRealCLM.contDiff.comp coreCut_smooth
  have H := Estimate.mul core_open (core_fixed (S := S) (m := m) hc) h
  exact (H.reindex (fun _ _ ↦ one_mul _) (zero_add _)).congr (fun _ _ _ _ ↦ rfl)

theorem logPart_bound (hw : IsVortexProfile w) {f : Field ℂ}
    (h : Estimate S m core A p f) :
    Estimate S m core A p (fun d ↦ logFamily w (f d)) := by
  have H := Estimate.mul core_open (core_fixed (S := S) (m := m) (logCoeff_smooth hw)) h
  refine (H.reindex (fun _ _ ↦ one_mul _) (zero_add _)).congr (fun d _ z _ ↦ ?_)
  change logCoeff w z.2 * f d z.1 z.2 = logFamily w (f d) z.1 z.2
  simp only [logCoeff,logFamily,logPart,div_eq_mul_inv,one_mul]
  ring

theorem coreW_bound (hw : IsVortexProfile w) :
    Estimate S m core uniform 0 (fun _ ↦ vortexFamily w) :=
  core_fixed hw.toGL.contDiff_vortex

theorem outerW_bound (hw : IsVortexProfile w) :
    Estimate S m outer uniform 0 (fun _ ↦ vortexFamily w) := by
  obtain ⟨M,hM,h⟩ := vortex_jets hw m
  let V := {y : ℝ² | 3 < ‖y‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  exact Estimate.lift_jet (V := outer) hV (fun d _ hy ↦ hy.1) hw.toGL.contDiff_vortex.contDiffOn hM h outer_open

def reciprocal (c : ℝ) (z : ℂ) : ℂ :=
  ((1-Real.smoothTransition ((4-4*‖z‖^2/c^2)/3) : ℝ) : ℂ)*z⁻¹

theorem reciprocal_eq {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ ‖z‖) :
    reciprocal c z = z⁻¹ := by
  have hsq : c^2 ≤ ‖z‖^2 := pow_le_pow_left₀ hc.le hz 2
  have h : (4-4*‖z‖^2/c^2)/3 ≤ 0 := by
    have H := (le_div_iff₀ (sq_pos_of_pos hc)).mpr (show (4:ℝ)*c^2 ≤ 4*‖z‖^2 by linarith)
    linarith
  simp [reciprocal,Real.smoothTransition.zero_of_nonpos h]

theorem reciprocal_smooth {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (reciprocal c) := by
  have hsq : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖^2) := contDiff_norm_sq ℝ
  have hp : ContDiff ℝ ∞ (fun z : ℂ ↦ (4-4*‖z‖^2/c^2)/3) :=
    ((contDiff_const.sub (((contDiff_const (c := (4:ℝ))).mul hsq).div_const _)).div_const _)
  have h : ContDiff ℝ ∞ (fun z : ℂ ↦ ((1-Real.smoothTransition ((4-4*‖z‖^2/c^2)/3) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Real.smoothTransition.contDiff.comp hp))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < c/2 by linarith)] with z hz
    have hsq : ‖z‖^2 ≤ (c/2)^2 := pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le 2
    have hh : 1 ≤ (4-4*‖z‖^2/c^2)/3 := by
      have hh' : 4*‖z‖^2/c^2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith)
      linarith
    simp [reciprocal,Real.smoothTransition.one_of_one_le hh]
  · exact h.contDiffAt.mul (contDiffAt_id.inv hz)

theorem outerWinv_bound (hw : IsVortexProfile w) :
    Estimate S m outer uniform 0 (fun _ _ y ↦ (GLSolvability.vortex w y)⁻¹) := by
  have hc := hw.pos (by norm_num : (0:ℝ) < 1)
  have H := (outerW_bound (S := S) (m := m) hw).smoothMap outer_open _ (reciprocal_smooth hc)
  refine H.congr (fun d hd z hz ↦ ?_)
  have hy : 1 ≤ ‖z.2‖ := by linarith [hz.2.1]
  have h0 : z.2 ≠ 0 := by intro h; norm_num [h] at hy
  exact reciprocal_eq hc (by
    change w 1 ≤ ‖GLSolvability.vortex w z.2‖
    rw [hw.toGL.norm_vortex_eq h0]
    exact hw.toGL.strictMonoOn.monotoneOn (by norm_num) (zero_le_one.trans hy) hy)

theorem core_hyp_φ (hm : m ≤ N) :
    Estimate (Good w N a b) m core amp 0 (fun d ↦ d.φ) :=
  Estimate.of_symbol (fun _ hd ↦ hd.2.2.2.core.mono hm le_rfl)

theorem core_hyp_φ_small (hm : m ≤ N) :
    Estimate (Good w N a b) m core small 0 (fun d ↦ d.φ) :=
  Estimate.of_symbol (fun _ hd ↦ hd.2.2.1.core.mono hm le_rfl)

theorem core_hyp_Ξ (hm : m ≤ N) :
    Estimate (Good w N a b) m core small 0 (fun d ↦ d.Ξ) :=
  Estimate.of_symbol (fun _ hd ↦ hd.2.1.correction.core.mono hm le_rfl)

theorem outer_φ_phase (hm : m ≤ N) :
    Estimate (Good w N a b) m outer amp a (fun d v y ↦ (psiFamily w d.φ v y).re) :=
  Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.2.2.2.phase.mono hm le_rfl) (outer_open d)
    (fun _ hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩))

theorem outer_φ_amp (hm : m ≤ N) :
    Estimate (Good w N a b) m outer amp b (fun d v y ↦ (psiFamily w d.φ v y).im) :=
  Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.2.2.2.amplitude.mono hm le_rfl) (outer_open d)
    (fun _ hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩))

theorem outer_φ_phase_small (hm : m ≤ N) :
    Estimate (Good w N a b) m outer small 0 (fun d v y ↦ (psiFamily w d.φ v y).re) :=
  Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.2.2.1.phase.mono hm le_rfl) (outer_open d)
    (fun _ hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩))

theorem outer_φ_amp_small (hm : m ≤ N) :
    Estimate (Good w N a b) m outer small (-1) (fun d v y ↦ (psiFamily w d.φ v y).im) :=
  Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.2.2.1.amplitude.mono hm le_rfl) (outer_open d)
    (fun _ hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩))

theorem outer_Ξ_phase (hm : m ≤ N) :
    Estimate (Good w N a b) m outer small 0 (fun d v y ↦ (psiFamily w d.Ξ v y).re) :=
  Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.2.1.correction.phase.mono hm le_rfl) (outer_open d)
    (fun _ hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩))

theorem outer_Ξ_amp (hm : m ≤ N) :
    Estimate (Good w N a b) m outer small (-1) (fun d v y ↦ (psiFamily w d.Ξ v y).im) :=
  Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.2.1.correction.amplitude.mono hm le_rfl) (outer_open d)
    (fun _ hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩))

theorem from_components {f : Field ℂ} {V : Region}
    (hV : ∀ d, IsOpen (V d)) (h : Estimate S m V A p (fun d v y ↦ (f d v y).re))
    (h' : Estimate S m V A p (fun d v y ↦ (f d v y).im)) : Estimate S m V A p f := by
  have h₁ := h.linear hV Complex.ofRealCLM
  have h₂ := (h'.linear hV Complex.ofRealCLM).scalar hV Complex.I
  exact (h₁.add hV h₂).congr (fun d hd z hz ↦ by
    change ((f d z.1 z.2).re : ℂ) + Complex.I * ((f d z.1 z.2).im : ℂ) = f d z.1 z.2
    rw [mul_comm]
    exact Complex.re_add_im _)

theorem outer_φ (hm : m ≤ N) : Estimate (Good w N a b) m outer amp (max a b) (fun d ↦ psiFamily w d.φ) :=
  from_components outer_open ((outer_φ_phase hm).order (le_max_left _ _) (fun d _ ↦ d.nonneg_B))
    ((outer_φ_amp hm).order (le_max_right _ _) (fun d _ ↦ d.nonneg_B))

theorem outer_φ_small (hm : m ≤ N) : Estimate (Good w N a b) m outer small 0 (fun d ↦ psiFamily w d.φ) :=
  from_components outer_open (outer_φ_phase_small hm)
    ((outer_φ_amp_small hm).order (by norm_num) (fun d _ ↦ mul_nonneg d.eps_pos.le d.G_pos.le))

theorem outer_Ξ (hm : m ≤ N) : Estimate (Good w N a b) m outer small 0 (fun d ↦ psiFamily w d.Ξ) :=
  from_components outer_open (outer_Ξ_phase hm)
    ((outer_Ξ_amp hm).order (by norm_num) (fun d _ ↦ mul_nonneg d.eps_pos.le d.G_pos.le))

end GPFilament.ProfileUpdate
