/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateOperatorBounds
import GPFilament.Basic.ProfileInfinity
import GPFilament.Approximation.FamilyInverseOrders
import GPFilament.Phase.Quantitative

/-! # The vortex and the regularized reciprocal as symbols -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus PhaseKernel

theorem vortex_norm_le_one {w : ℝ → ℝ} (hw : IsVortexProfile w) (y : ℝ²) :
    ‖GLSolvability.vortex w y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy,GLSolvability.vortex]
  · rw [hw.toGL.norm_vortex_eq hy]
    exact (hw.toGL.lt_one (norm_pos_iff.mpr hy)).le

theorem scaled_profile_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ {r : ℝ}, 1 ≤ r → ∀ i ≤ m,
      ‖iteratedFDerivWithin ℝ i (fun s : ℝ ↦ w (r*s)) (Ioi 0) 1‖ ≤ B := by
  have hb (i : ℕ) : ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ‖iteratedFDerivWithin ℝ i (fun s : ℝ ↦ w (r*s)) (Ioi 0) 1‖ ≤ C := by
    cases i with
    | zero =>
      refine ⟨1,by norm_num,fun r hr ↦ ?_⟩
      rw [norm_iteratedFDerivWithin_zero,mul_one,Real.norm_of_nonneg (hw.pos (by linarith : 0 < r)).le]
      exact (hw.toGL.lt_one (by linarith)).le
    | succ i =>
      obtain ⟨C,hC⟩ := hw.exists_iteratedDeriv_bound (n := i+1) (by omega)
      refine ⟨max C 0,le_max_right _ _,fun r hr ↦ ?_⟩
      have hr₀ : 0 < r := by linarith
      let L : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
      let A : ℝ →ᴬ[ℝ] ℝ := L.toContinuousAffineMap
      have hm : MapsTo A (Ioi 0) (Ioi 0) := fun s hs ↦ mul_pos hr₀ hs
      have HA := affine_iterated_bound A (isOpen_Ioi.uniqueDiffOn) (isOpen_Ioi.uniqueDiffOn) hm
        (by norm_num : (1:ℝ) ∈ Ioi 0) (hw.contDiffOn_infty.of_le (by simp : (i+1:ℕ∞ω) ≤ ∞))
      change ‖iteratedFDerivWithin ℝ (i+1) (fun s : ℝ ↦ w (r*s)) (Ioi 0) 1‖ ≤ _ at HA
      have hA : A 1 = r := by change r*1 = r; ring
      have hL : ‖A.contLinear‖ ≤ r := by
        change ‖L‖ ≤ r
        dsimp only [L]
        rw [norm_smul,Real.norm_of_nonneg hr₀.le]
        exact mul_le_of_le_one_right hr₀.le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ))
      rw [hA,iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (show r ∈ Ioi 0 from hr₀),norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        Real.norm_eq_abs] at HA
      have H := mul_le_mul (hC r hr) (pow_le_pow_left₀ (norm_nonneg _) hL (i+1)) (pow_nonneg (norm_nonneg _) _)
        ((abs_nonneg _).trans (hC r hr))
      refine (HA.trans H).trans ?_
      calc
        _ = C / r^2 := by field_simp [hr₀.ne']; ring
        _ ≤ max C 0 := (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
          (div_le_self (le_max_right _ _) (one_le_pow₀ hr))
  choose C hC₀ hC using hb
  refine ⟨∑ i ∈ Finset.range (m+1), C i,Finset.sum_nonneg (fun i _ ↦ hC₀ i),?_⟩
  intro r hr i hi
  exact (hC i r hr).trans (Finset.single_le_sum (fun i _ ↦ hC₀ i) (Finset.mem_range_succ_iff.mpr hi))

theorem norm_smooth_off_zero : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ ‖z‖) ({0}ᶜ : Set ℝ²) :=
  fun z hz ↦ (contDiffAt_norm ℝ (show z ≠ 0 from hz)).contDiffWithinAt

def angularUnit (z : ℝ²) : ℂ :=
  ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) / (‖z‖ : ℂ)

theorem angularUnit_smooth : ContDiffOn ℝ ∞ angularUnit ({0}ᶜ : Set ℝ²) := by
  let U := ({0}ᶜ : Set ℝ²)
  have hc : ContDiff ℝ ∞ (fun z : ℝ² ↦ (z 0 : ℂ) + (z 1 : ℂ)*Complex.I) := ContinuousLinearMap.contDiff planeToComplex
  have hn : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (‖z‖ : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn norm_smooth_off_zero
  have hi := hn.inv (fun z hz ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  change ContDiffOn ℝ ∞ angularUnit U
  unfold angularUnit
  simp only [div_eq_mul_inv]
  exact hc.contDiffOn.mul hi

theorem scaled_vortex_eq {r : ℝ} (hr : 0 < r) (w : ℝ → ℝ) {z : ℝ²} (hz : z ≠ 0) :
    GLSolvability.vortex w (r • z) = (w (r*‖z‖) : ℂ) * angularUnit z := by
  have hn : r • z ≠ 0 := smul_ne_zero hr.ne' hz
  rw [GLSolvability.vortex,ite_eq_right hn,norm_smul,Real.norm_of_nonneg hr.le]
  simp only [angularUnit,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [hr',Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

theorem vortex_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ k ≤ m, ∀ y : ℝ², 3 < ‖y‖ →
      ‖iteratedFDeriv ℝ k (GLSolvability.vortex w) y‖ ≤ B * (1+‖y‖) ^ (0-(k:ℝ)) := by
  let U := ({0}ᶜ : Set ℝ²)
  let S := sphere (0:ℝ²) 1
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hS : IsCompact S := isCompact_sphere _ _
  have hSU : S ⊆ U := fun z hz hn ↦ by
    have H := mem_sphere_zero_iff_norm.mp hz
    norm_num [mem_singleton_iff.mp hn] at H
  obtain ⟨Bn,hBn,hN⟩ := compact_model_bound hU hS hSU norm_smooth_off_zero m
  obtain ⟨Bu,hBu,hBu'⟩ := compact_model_bound hU hS hSU angularUnit_smooth m
  obtain ⟨Bw,hBw,hBw'⟩ := scaled_profile_jet hw m
  let B0 := (m.factorial:ℝ)*Bw*(max 1 Bn)^m
  let B1 := ‖Complex.ofRealCLM‖*B0
  let B := ‖ContinuousLinearMap.mul ℝ ℂ‖*(2:ℝ)^m*B1*Bu
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  have hB1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(2:ℝ)^m*B,by positivity,fun k hk y hy ↦ ?_⟩
  let r := ‖y‖
  let L : ℝ² →L[ℝ] ℝ² := r⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  let z := r⁻¹ • y
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hz : z ∈ S := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖r⁻¹ • y‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    exact inv_mul_cancel₀ hr₀.ne'
  have hz₀ : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hzu := hSU hz
  let g (t : ℝ) := w (r*t)
  have hscale : ContDiff ℝ ∞ (fun t : ℝ ↦ r*t) := contDiff_const.mul contDiff_id
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := hw.contDiffOn_infty.comp hscale.contDiffOn
    (fun t ht ↦ mul_pos hr₀ ht)
  let N (t : ℝ²) := ‖t‖
  have hm : MapsTo N U (Ioi 0) := fun t ht ↦ norm_pos_iff.mpr ht
  have hN' (i : ℕ) (hi : i ≤ m) : ‖iteratedFDerivWithin ℝ i (g ∘ N) U z‖ ≤ B0 := by
    have H := norm_iteratedFDerivWithin_comp_le hg norm_smooth_off_zero
      (by simp : (i:ℕ∞ω) ≤ ∞) (uniqueDiffOn_Ioi 0) hU.uniqueDiffOn hm hzu
      (C := Bw) (D := max 1 Bn)
      (fun j hj ↦ by change ‖iteratedFDerivWithin ℝ j g (Ioi 0) ‖z‖‖ ≤ Bw; rw [hz₀]; exact hBw' hr j (hj.trans hi))
      (fun j hj hji ↦ (hN j (hji.trans hi) z hz).trans
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))))
    exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hBw)
      (pow_le_pow_right₀ (le_max_left 1 Bn) hi) (by positivity) (by positivity))
  let G (t : ℝ²) := (w (r*‖t‖) : ℂ)
  have hG : ContDiffOn ℝ ∞ G U := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hg.comp norm_smooth_off_zero hm)
  have hG' (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i G U z‖ ≤ B1 :=
    (Complex.ofRealCLM.norm_iteratedFDerivWithin_comp_left ((hg.comp norm_smooth_off_zero hm) z hzu)
      hU.uniqueDiffOn hzu (by simp : (i:ℕ∞ω) ≤ ∞)).trans
      (mul_le_mul_of_nonneg_left (hN' i (hi.trans hk)) (norm_nonneg _))
  let f (z : ℝ²) := GLSolvability.vortex w (r • z)
  have hEq : EqOn f (G*angularUnit) U := fun t ht ↦ scaled_vortex_eq hr₀ w ht
  have hF : ‖iteratedFDeriv ℝ k f z‖ ≤ B := by
    rw [← iteratedFDerivWithin_of_isOpen _ hU hzu,hEq.iteratedFDerivWithin k hzu]
    have H := bilinear_iterated_bound (ContinuousLinearMap.mul ℝ ℂ) hU.uniqueDiffOn hzu
      (hG.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) (angularUnit_smooth.of_le (by simp : (k:ℕ∞ω) ≤ ∞))
      hB1 hBu hG' (fun i hi ↦ hBu' i (hi.trans hk) z hz)
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (norm_nonneg (ContinuousLinearMap.mul ℝ ℂ))) hB1) hBu)
  have hscale' : ContDiff ℝ ∞ (fun x : ℝ² ↦ r • x) := (r • ContinuousLinearMap.id ℝ ℝ²).contDiff
  have hfs : ContDiff ℝ ∞ f := hw.toGL.contDiff_vortex.comp hscale'
  have hEq' : f ∘ L = GLSolvability.vortex w := by
    funext x
    change GLSolvability.vortex w (r • (r⁻¹ • x)) = _
    rw [smul_smul,mul_inv_cancel₀ hr₀.ne',one_smul]
  have hL : ‖L‖ ≤ r⁻¹ := by
    dsimp only [L]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr₀.le) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ²))
  rw [← hEq',L.iteratedFDeriv_comp_right hfs y (by simp : (k:ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have H := mul_le_mul hF (pow_le_pow_left₀ (norm_nonneg _) hL k) (pow_nonneg (norm_nonneg _) k) hB
  have ht := FamilyInverse.from_radial hr (show -(0-(k:ℝ)) ≤ m by rw [zero_sub, neg_neg]; exact_mod_cast hk)
  rw [zero_sub,Real.rpow_neg hr₀.le,Real.rpow_natCast] at ht
  exact (H.trans ((mul_le_mul_of_nonneg_left (by simpa only [inv_pow] using ht) hB))).trans_eq
    (by rw [max_eq_left (Nat.cast_nonneg m),Real.rpow_natCast]; dsimp only [r]; ring_nf)

end GPFilament.ProfileUpdate
