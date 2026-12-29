/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
public import GPFilament.Basic.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import GLSolvability.Proof.Profile.Estimates

/-! # The rescaled logarithmic vortex profile away from the core -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftBackground

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem deriv_scaled_profile {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    deriv (fun a ↦ Real.log (w (e⁻¹ * a))) a = e⁻¹ * logDeriv w (e⁻¹ * a) := by
  let L : ℝ →L[ℝ] ℝ := e⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hr : 0 < L a := mul_pos (inv_pos.mpr he) ha
  have hW := (hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have hc : HasDerivAt L e⁻¹ a := by
    simpa [L,deriv] using L.hasFDerivAt.hasDerivAt
  have H := (Real.hasDerivAt_log (hw.pos hr).ne').comp a (hW.hasDerivAt.comp a hc)
  change HasDerivAt (fun a ↦ Real.log (w (e⁻¹ * a))) _ a at H
  rw [H.deriv]
  change (w (e⁻¹*a))⁻¹ * (deriv w (e⁻¹*a) * e⁻¹) = _
  unfold logDeriv
  simp only [Pi.div_apply,div_eq_mul_inv]
  ring

private theorem deriv_two_scaled_profile {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    deriv (deriv (fun a ↦ Real.log (w (e⁻¹ * a)))) a =
      e⁻¹ ^ 2 * deriv (logDeriv w) (e⁻¹ * a) := by
  have H : deriv (fun a ↦ Real.log (w (e⁻¹ * a))) =ᶠ[𝓝 a]
      fun a ↦ e⁻¹ * logDeriv w (e⁻¹ * a) := by
    filter_upwards [Ioi_mem_nhds ha] with b hb
    exact deriv_scaled_profile hw he hb
  rw [H.deriv_eq]
  have hC := (hw.toGL.contDiffOn_logDeriv.contDiffAt
    (Ioi_mem_nhds (mul_pos (inv_pos.mpr he) ha))).differentiableAt (by simp)
  have h' := (hC.hasDerivAt.comp a ((hasDerivAt_id a).const_mul e⁻¹)).const_mul e⁻¹
  change HasDerivAt (fun a ↦ e⁻¹ * logDeriv w (e⁻¹ * a)) _ a at h'
  rw [h'.deriv]
  change e⁻¹ * (deriv (logDeriv w) (e⁻¹*a) * (e⁻¹*1)) = _
  ring

theorem profile_phys_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {e : ℝ}, 0 < e → e ≤ 1 → e ≤ 4*d →
      JetBound 2 (Ioo (4*d) (8*d)) (fun a ↦ Real.log (w (e⁻¹*a))) C := by
  obtain ⟨J,_,hJ⟩ := hw.toGL.exists_logDeriv_bounds
  have hJ₀ : 0 ≤ J := by simpa using (abs_nonneg _).trans (hJ 1 le_rfl).1
  let C := |Real.log (w 1)| + J/(4*d)^3 + J/(4*d)^4
  have hd₄ : 0 < 4*d := by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro e he he₁ he₄
  let f (a : ℝ) := Real.log (w (e⁻¹*a))
  let I := Ioo (4*d) (8*d)
  have hF : ContDiffOn ℝ ∞ f I :=
    (hw.contDiffOn_infty.comp (contDiff_const.mul contDiff_id).contDiffOn
      (show MapsTo (fun a ↦ e⁻¹*a) I (Ioi 0) from
        fun a ha ↦ mul_pos (inv_pos.mpr he) (hd₄.trans ha.1))).log
      (fun a ha ↦ (hw.pos (mul_pos (inv_pos.mpr he) (hd₄.trans ha.1))).ne')
  refine ⟨hC,hF,?_⟩
  intro i hi a ha
  let r := e⁻¹*a
  have ha₀ := hd₄.trans ha.1
  have hr₁ : 1 ≤ r := by
    change 1 ≤ e⁻¹*a
    rw [← div_eq_inv_mul]
    exact (one_le_div he).mpr (he₄.trans ha.1.le)
  have hr₀ := zero_lt_one.trans_le hr₁
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioo ha,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases i
  · have h₁ := hw.toGL.strictMonoOn.monotoneOn (show (1:ℝ) ∈ Ici 0 by norm_num) hr₀.le hr₁
    have H := Real.log_le_log (hw.pos zero_lt_one) h₁
    have H₀ := Real.log_nonpos (hw.pos hr₀).le (hw.lt_one hr₀).le
    rw [iteratedDeriv_zero,Real.norm_eq_abs,abs_of_nonpos H₀]
    exact (by linarith [neg_abs_le (Real.log (w 1))] : -Real.log (w r) ≤ |Real.log (w 1)|).trans
      (by
        dsimp only [C]
        linarith [show 0 ≤ J/(4*d)^3 by positivity, show 0 ≤ J/(4*d)^4 by positivity])
  · rw [iteratedDeriv_one,Real.norm_eq_abs,deriv_scaled_profile hw he ha₀,abs_mul,
      abs_of_pos (inv_pos.mpr he)]
    exact (mul_le_mul_of_nonneg_left (hJ r hr₁).1 (inv_nonneg.mpr he.le)).trans
      (by
        calc
          _ = J*e^2/a^3 := by unfold r; field_simp
          _ ≤ J/(4*d)^3 := div_le_div₀ (by positivity)
            (mul_le_of_le_one_right hJ₀ (pow_le_one₀ he.le he₁))
            (by positivity) (pow_le_pow_left₀ hd₄.le ha.1.le 3)
          _ ≤ C := by unfold C; linarith [show 0 ≤ J/(4*d)^4 by positivity,abs_nonneg (Real.log (w 1))])
  · rw [iteratedDeriv_succ,iteratedDeriv_one,Real.norm_eq_abs,deriv_two_scaled_profile hw he ha₀,
      abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hJ r hr₁).2 (sq_nonneg _)).trans
      (by
        calc
          _ = J*e^2/a^4 := by unfold r; field_simp
          _ ≤ J/(4*d)^4 := div_le_div₀ (by positivity)
            (mul_le_of_le_one_right hJ₀ (pow_le_one₀ he.le he₁))
            (by positivity) (pow_le_pow_left₀ hd₄.le ha.1.le 4)
          _ ≤ C := by unfold C; linarith [show 0 ≤ J/(4*d)^3 by positivity,abs_nonneg (Real.log (w 1))])

theorem profile_radial_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {e : ℝ}, 0 < e → e ≤ 1 → e ≤ 4*d →
      JetBound 2 {z : ℝ² | 4*d < ‖z‖ ∧ ‖z‖ < 8*d}
        (fun z ↦ Real.log (w (e⁻¹ * ‖z‖))) C := by
  let U : Set ℝ² := {z : ℝ² | 4*d < ‖z‖ ∧ ‖z‖ < 8*d}
  let A := closedBall (0 : ℝ²) (8*d) \ ball 0 (4*d)
  let V := {z : ℝ² | z ≠ 0}
  have hU : IsOpen U := (isOpen_lt (continuous_const (y := 4*d)) (continuous_norm : Continuous (norm : ℝ² → ℝ))).inter
    (isOpen_lt continuous_norm (continuous_const (y := 8*d)))
  have hV : IsOpen V := isOpen_ne
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hAV : A ⊆ V := by
    intro z hz h
    apply hz.2
    simpa [h] using (show 0 < 4*d by positivity)
  have hnorm : ContDiffOn ℝ ∞ (norm : ℝ² → ℝ) V :=
    contDiffOn_id.norm ℝ (fun _ hz ↦ hz)
  obtain ⟨B,hB,hBN⟩ := compact_model_bound hV hA hAV hnorm 2
  obtain ⟨C,hC,hCb⟩ := profile_phys_jet hw hd
  let J := 2*C*max 1 B ^ 2
  refine ⟨J,by positivity,?_⟩
  intro e he he₁ he₄
  let I := Ioo (4*d) (8*d)
  have hProf := hCb he he₁ he₄
  have hUA : U ⊆ A := fun _ hz ↦ ⟨mem_closedBall_zero_iff.mpr hz.2.le,
    fun hz' ↦ hz.1.not_ge (mem_ball_zero_iff.mp hz').le⟩
  have hUV := hUA.trans hAV
  have hm : MapsTo (norm : ℝ² → ℝ) U I := fun _ hz ↦ hz
  have hf := hnorm.mono hUV
  refine ⟨by positivity,hProf.smooth.comp hf hm,?_⟩
  intro i hi z hz
  refine (norm_iteratedFDerivWithin_comp_le hProf.smooth hf (by simp)
    isOpen_Ioo.uniqueDiffOn hU.uniqueDiffOn hm hz
    (fun j hj ↦ hProf.bound _ (hj.trans hi) _ (hm hz)) (D := max 1 B) (fun j _ hj ↦ ?_)).trans ?_
  · rw [iteratedFDerivWithin_of_isOpen _ hU hz,← iteratedFDerivWithin_of_isOpen _ hV (hUV hz)]
    exact (hBN j (hj.trans hi) z (hUA hz)).trans ((le_max_right 1 B).trans (le_self_pow₀ (le_max_left 1 B) (by omega)))
  · have hi' : (i.factorial:ℝ) ≤ 2 := by exact_mod_cast (Nat.factorial_le hi)
    have hpow := pow_le_pow_right₀ (le_max_left 1 B) hi
    unfold J
    gcongr

end GPFilament.LiftBackground
