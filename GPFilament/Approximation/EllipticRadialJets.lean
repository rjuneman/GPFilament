/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticMoments
public import GPFilament.Inner.LeadingProfileRadialBounds
import GPFilament.Phase.Quantitative

/-! # Planar jets of the radial source -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus LeadingProfile PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

theorem radial_jets {m : ℕ} {p : ℝ} {a : ℝ → ℝ} (ha : RadialBound m p a) :
    ∃ B ≥ 0, ∀ k ≤ m, ∀ y : ℝ², 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z : ℝ² ↦ a ‖z‖) y‖ ≤ B * ‖y‖^(p-(k:ℝ)) := by
  obtain ⟨hs,A,hA,H⟩ := ha
  let U := ({0}ᶜ : Set ℝ²)
  let T := sphere (0:ℝ²) 1
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hTU : T ⊆ U := fun z hz hn ↦ by
    have H := mem_sphere_zero_iff_norm.mp hz
    norm_num [mem_singleton_iff.mp hn] at H
  obtain ⟨D,hD,hND⟩ := compact_model_bound hU (isCompact_sphere _ _) hTU norm_smooth_off_zero m
  let B : ℝ := (m.factorial:ℝ)*A*(max 1 D)^m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,fun k hk y hy ↦ ?_⟩
  let r := ‖y‖
  let z := r⁻¹ • y
  let L : ℝ² →L[ℝ] ℝ² := r⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  let g (t : ℝ) := a (r*t)
  let F (z : ℝ²) := g ‖z‖
  have hr : 0 < r := zero_lt_one.trans_le hy
  have hz : z ∈ T := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖r⁻¹ • y‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hzu := hTU hz
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := hs.comp
    (contDiff_const.mul contDiff_id).contDiffOn (fun s ht ↦ mul_pos hr ht)
  have hg' (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j g (Ioi 0) ‖z‖‖ ≤ A*r^p := by
    rw [mem_sphere_zero_iff_norm.mp hz]
    let M : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
    let N : ℝ →ᴬ[ℝ] ℝ := M.toContinuousAffineMap
    have hM : ‖N.contLinear‖ ≤ r := by
      change ‖M‖ ≤ r
      dsimp only [M]
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
    have H₀ := affine_iterated_bound N isOpen_Ioi.uniqueDiffOn isOpen_Ioi.uniqueDiffOn
      (show MapsTo N (Ioi 0) (Ioi 0) from fun s ht ↦ mul_pos hr ht)
      (by norm_num : (1:ℝ) ∈ Ioi 0) (hs.of_le (show (j:ℕ∞ω) ≤ ∞ by simp))
    change ‖iteratedFDerivWithin ℝ j g (Ioi 0) 1‖ ≤ _ at H₀
    rw [show N 1 = r by change r*1=r; ring,
      iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (show r ∈ Ioi 0 from hr),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at H₀
    refine H₀.trans ((mul_le_mul (H j (hj.trans hk) r hy)
      (pow_le_pow_left₀ (norm_nonneg _) hM j) (by positivity) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_natCast r j, mul_assoc,← Real.rpow_add hr]
    congr 2
    ring
  have hF : ContDiffOn ℝ ∞ F U := hg.comp norm_smooth_off_zero
    (fun s ht ↦ norm_pos_iff.mpr ht)
  have hJ : ‖iteratedFDeriv ℝ k F z‖ ≤ B*r^p := by
    rw [← iteratedFDerivWithin_of_isOpen _ hU hzu]
    have H₁ := norm_iteratedFDerivWithin_comp_le hg norm_smooth_off_zero
      (show (k:ℕ∞ω) ≤ ∞ by simp) (uniqueDiffOn_Ioi 0) hU.uniqueDiffOn
      (show MapsTo (fun z : ℝ² ↦ ‖z‖) U (Ioi 0) from fun s ht ↦ norm_pos_iff.mpr ht) hzu
      hg' (fun j hj hjk ↦ (hND j (hjk.trans hk) z hz).trans
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))))
    refine H₁.trans ?_
    have hP := pow_le_pow_right₀ (le_max_left 1 D) hk
    have hK : (k.factorial:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hk
    calc
      _ ≤ (m.factorial:ℝ)*(A*r^p)*(max 1 D)^m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) hP (by positivity) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hL : ‖L‖ ≤ r⁻¹ := by
    dsimp only [L]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  have he : F ∘ L = (fun x : ℝ² ↦ a ‖x‖) := by
    funext x
    change a (r*‖r⁻¹ • x‖) = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hyV : y ∈ L ⁻¹' U := hzu
  rw [← he, ← iteratedFDerivWithin_of_isOpen _ hV hyV,
    L.iteratedFDerivWithin_comp_right hF hU.uniqueDiffOn hV.uniqueDiffOn (show L y ∈ U from hzu)
      (by simp : (k : ℕ∞ω) ≤ ∞),
    iteratedFDerivWithin_of_isOpen _ hU (show L y ∈ U from hzu)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul hJ (pow_le_pow_left₀ (norm_nonneg _) hL k) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,inv_pow,← Real.rpow_natCast,← Real.rpow_neg hr.le,← Real.rpow_add hr]
  rfl

def radialProfile (w : ℝ → ℝ) (y : ℝ²) : ℂ :=
  Complex.I * GLSolvability.vortex w y * (Complex.I * ((1-‖GLSolvability.vortex w y‖^2 : ℝ) : ℂ))

theorem radialProfile_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) : ContDiff ℝ ∞ (radialProfile w) := by
  have hW := hw.toGL.contDiff_vortex
  exact (contDiff_const.mul hW).mul (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hW.norm_sq ℝ))))

theorem radialProfile_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) (y : ℝ²) :
    radialProfile w y = Complex.I * GLSolvability.vortex w y * (Complex.I * ((1-w ‖y‖^2 : ℝ) : ℂ)) := by
  simp only [radialProfile,show ‖GLSolvability.vortex w y‖ = w ‖y‖ from hw.norm_vortex y]

theorem radialProfile_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ p : ℝ, HasOrder w m B p (-2) 0 (radialProfile w) := by
  obtain ⟨A,hA,hJ⟩ := radial_jets (profile_sq_defect_order hw m)
  obtain ⟨B,hB,hCore⟩ := compact_model_bound isOpen_univ
    (isCompact_closedBall (0:ℝ²) 5) (subset_univ _) (radialProfile_smooth hw).contDiffOn m
  refine ⟨max A B,hA.trans (le_max_left _ _),fun p ↦ ⟨?_,?_,?_⟩⟩
  · intro j hj y hy
    exact (by simpa only [iteratedFDerivWithin_univ] using hCore j hj y (mem_closedBall_zero_iff.mpr hy) :
      ‖iteratedFDeriv ℝ j (radialProfile w) y‖ ≤ B).trans (le_max_right _ _)
  · intro j hj y hy
    have H : (fun z ↦ (GLSolvability.psi w (radialProfile w) z).re) =ᶠ[𝓝 y] (fun _ ↦ 0) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds
        (mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy)))] with z hz
      have h := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hz))
      rw [GLSolvability.psi,radialProfile_eq hw, mul_div_cancel_left₀ _ h]
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,sub_zero]
    rw [(H.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (0 : ℝ² → ℝ) y‖ ≤ _
    rw [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  · intro j hj y hy
    have H : (fun z ↦ (GLSolvability.psi w (radialProfile w) z).im) =ᶠ[𝓝 y] (fun z ↦ 1-w ‖z‖^2) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds
        (mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy)))] with z hz
      have h := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hz))
      rw [GLSolvability.psi,radialProfile_eq hw,mul_div_cancel_left₀ _ h]
      simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]
    rw [(H.iteratedFDeriv ℝ j).eq_of_nhds,pow_zero,mul_one]
    exact (hJ j hj y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end GPFilament.EllipticBatch
