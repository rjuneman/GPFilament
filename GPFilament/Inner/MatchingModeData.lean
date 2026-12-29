/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingInverse
public import GPFilament.Inner.MatchingBarrier
public import GPFilament.Planar.ModeEstimates
import all GPFilament.Planar.CoreEstimate
import all GPFilament.Planar.InverseKernelWeights

/-! # Bounds for the inputs to the scalar phase-mode equation -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function Asymptotics
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament.Matching

open EuclideanSpace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem abs_amplitude_mode_le {g : ℝ² → ℂ} {M r : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, |(g (polar r t)).im| ≤ M) (k : ℕ) (l : ModeType) :
    |planarModeCoeff g k l r 1| ≤ 4*M := by
  let f (x : ℝ²) : ℂ := Complex.I * ((g x).im : ℂ)
  have he : planarModeCoeff f k l r 1 = planarModeCoeff g k l r 1 := by
    by_cases hk : k = 0 <;> cases l <;>
      simp [planarModeCoeff,hk,modeZeroCoeff,modeCoeff,f,Complex.mul_im]
  have H (t : ℝ) : ‖f (polar r t)‖ ≤ M := by
    simpa [f,norm_mul,Complex.norm_real,Real.norm_eq_abs] using h t
  rw [← he]
  exact (EuclideanSpace.abs_apply_le_norm _ _).trans (norm_planarModeCoeff_le hM H k l)

theorem phaseMode_equation {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {f u v : ℝ → ℝ²}
    (hu : IsRegularMode w k σ f u v) :
    ∀ r > 0, HasDerivAt (fun s ↦ u s 0) (v r 0) r ∧
      DifferentiableAt ℝ (deriv (fun s ↦ u s 0)) r ∧
      eulerMode k (fun s ↦ u s 0) r =
        f r 0 - 2*(deriv w r / w r)*v r 0 + 2*σ*k*r⁻¹^2*u r 1 := by
  intro r hr
  let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  have H₁ (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t ↦ u t 0) (v s 0) s :=
    L.hasFDerivAt.comp_hasDerivAt s (hu.solution s hs).1
  have H₂ := L.hasFDerivAt.comp_hasDerivAt r (hu.solution r hr).2
  have he : deriv (fun s ↦ u s 0) =ᶠ[𝓝 r] fun s ↦ v s 0 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (H₁ s hs).deriv
  have H₃ : HasDerivAt (deriv (fun s ↦ u s 0)) _ r := H₂.congr_of_eventuallyEq he
  refine ⟨H₁ r hr,H₃.differentiableAt,?_⟩
  rw [eulerMode,H₃.deriv,(H₁ r hr).deriv]
  simp [L,modeCoupling_apply]
  field_simp [hr.ne']
  ring

theorem mode_small_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ u → u 0 = 0 →
      HasOrder w 1 A 0 (-1) 2 u → ∀ k l r, 0 < r → r ≤ 1 →
      ‖planarModeCoeff (psi w u) k l r‖ ≤ B*A := by
  obtain ⟨C,_,hC,hC'⟩ := hw.toGL.exists_bound_min
  refine ⟨4/C,by positivity,fun {u A} hu hu₀ ho k l r hr hr₁ ↦ ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (by omega) 0 (by simp))
  have hpoint (x : ℝ²) (hx : ‖x‖ ≤ 1) : ‖u x‖ ≤ A*‖x‖ := by
    have H := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall (0:ℝ²) 1)
      (fun y _ ↦ hu.differentiable (by simp) y)
      (fun y hy ↦ by
        have h := ho.core 1 le_rfl y ((mem_closedBall_zero_iff.mp hy).trans (by norm_num))
        rwa [norm_iteratedFDeriv_one] at h)
      (convex_closedBall 0 1) (mem_closedBall_self one_pos.le) (mem_closedBall_zero_iff.mpr hx)
    simpa [hu₀] using H
  have hcircle (t : ℝ) : ‖psi w u (polar r t)‖ ≤ A/C := by
    have hn := EuclideanSpace.norm_polar_of_pos hr t
    have hx : polar r t ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
    have hw₀ := hw.pos hr
    have hCr := (hC' r hr).1
    rw [min_eq_left hr₁] at hCr
    rw [psi,norm_div,norm_mul,Complex.norm_I,one_mul,hw.toGL.norm_vortex_eq hx,hn]
    refine ((div_le_div_of_nonneg_right (hpoint _ (hn.symm ▸ hr₁)) hw₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hC hr) hCr)).trans_eq ?_
    rw [hn]
    field_simp
  exact (norm_planarModeCoeff_le (div_nonneg hA hC.le) hcircle k l).trans_eq (by ring)

theorem mode_exterior_data {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ} {B : ℝ}
    (hu : ContDiff ℝ ∞ u) (ho : HasOrder w 1 B 0 (-1) 2 u) :
    ∀ k l r, 1 ≤ r →
      |planarModeCoeff (psi w u) k l r 0| ≤ 8*B*(1+Real.log r)^2 ∧
      |planarModeCoeff (psi w u) k l r 1| ≤ 4*B*r⁻¹*(1+Real.log r)^2 ∧
      |planarModeCoeff (radialDeriv (psi w u)) k l r 0| ≤ 8*B*r⁻¹*(1+Real.log r)^2 := by
  have hB := (norm_nonneg _).trans (ho.core 0 (by omega) 0 (by simp))
  intro k l r hr
  have hr₀ := zero_lt_one.trans_le hr
  let ψ := psi w u
  have hψ := contDiffOn_psi_smooth hw hu
  have H (t : ℝ) : ‖polar r t‖ = r := EuclideanSpace.norm_polar_of_pos hr₀ t
  have hrem (t : ℝ) : |(ψ (polar r t)).re| ≤ B*(1+Real.log r)^2 := by
    simpa only [ψ,norm_iteratedFDeriv_zero,Real.norm_eq_abs,H,Nat.cast_zero,sub_zero,
      Real.rpow_zero,mul_one] using ho.phase 0 (by omega) (polar r t) (by rwa [H])
  have him (t : ℝ) : |(ψ (polar r t)).im| ≤ B*r⁻¹*(1+Real.log r)^2 := by
    simpa only [ψ,norm_iteratedFDeriv_zero,Real.norm_eq_abs,H,Nat.cast_zero,sub_zero,
      Real.rpow_neg_one] using ho.amplitude 0 (by omega) (polar r t) (by rwa [H])
  have hi := inv_le_one_of_one_le₀ hr
  have hψval (t : ℝ) : ‖ψ (polar r t)‖ ≤ 2*B*(1+Real.log r)^2 := by
    have H : |(ψ (polar r t)).im| ≤ B*(1+Real.log r)^2 :=
      (him t).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hi) (sq_nonneg _))
    exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (hrem t) H).trans_eq (by ring))
  have hrad (t : ℝ) : ‖radialDeriv ψ (polar r t)‖ ≤ 2*B*r⁻¹*(1+Real.log r)^2 := by
    let x := polar r t
    have hx : x ∈ ({0}ᶜ : Set ℝ²) := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rw [show ‖x‖ = r from H t]; exact hr₀))
    have hsh := (hψ x hx).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
    have h₁ := ho.phase 1 le_rfl x (by rw [show ‖x‖ = r from H t]; exact hr)
    have h₂ := ho.amplitude 1 le_rfl x (by rw [show ‖x‖ = r from H t]; exact hr)
    rw [show ‖x‖ = r from H t] at h₁ h₂
    have H₁ : ‖fderiv ℝ ψ x‖ ≤ 2*B*r⁻¹*(1+Real.log r)^2 := by
      have hh := norm_iteratedFDeriv_complex_le (hsh.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
      rw [norm_iteratedFDeriv_one] at hh
      have H₁' : ‖iteratedFDeriv ℝ 1 (fun y ↦ (psi w u y).re) x‖ ≤ B*r⁻¹*(1+Real.log r)^2 := by
        simpa only [Nat.cast_one,zero_sub,Real.rpow_neg_one] using h₁
      have H₂' : ‖iteratedFDeriv ℝ 1 (fun y ↦ (psi w u y).im) x‖ ≤ B*r⁻¹*(1+Real.log r)^2 := by
        simp only [Nat.cast_one] at h₂
        have hb := Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (-1:ℝ)-1 ≤ -1)
        rw [Real.rpow_neg_one] at hb
        exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hB) (sq_nonneg _))
      exact hh.trans ((add_le_add H₁' H₂').trans_eq (by ring))
    have e : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul,show ‖x‖ = r from H t,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),inv_mul_cancel₀ hr₀.ne']
    change ‖fderiv ℝ ψ x (‖x‖⁻¹ • x)‖ ≤ _
    exact ((fderiv ℝ ψ x).le_opNorm _).trans (by simpa only [e,mul_one] using H₁)
  refine ⟨?_,(abs_amplitude_mode_le (by positivity) him k l).trans_eq (by ring),?_⟩
  · exact ((EuclideanSpace.abs_apply_le_norm _ _).trans
      (norm_planarModeCoeff_le (by positivity) hψval k l)).trans_eq (by ring)
  · exact ((EuclideanSpace.abs_apply_le_norm _ _).trans
      (norm_planarModeCoeff_le (by positivity) hrad k l)).trans_eq (by ring)

theorem log_radius_shift {r : ℝ} (hr : 1 ≤ r) :
    1 + Real.log (1+r) ≤ modeLog r := by
  have hr₀ := zero_lt_one.trans_le hr
  have h := Real.log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr₀.ne'] at h
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold modeLog
  linarith

theorem translation_amplitude {w : ℝ → ℝ} (hw : IsVortexProfile w) (l : ModeType) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : planarSource} {u : ℝ² → ℂ} {A : ℝ},
      HasOrder w 0 A (-3) (-1) 0 h → SatisfiesOrthogonality w h →
      HasOrder w 1 A 0 (-1) 2 u → ContDiff ℝ ∞ u →
      (∀ y, GLSolvability.linearizedOp w u y = (h : ℝ² → ℂ) y) → HasLowGrowth w u →
      ∀ r ≥ 1, |modeCoeff (psi w u) 1 l r 1| ≤ C*A*r⁻¹*modeLog r := by
  obtain ⟨B,hB,hsource⟩ := exists_planar_mode_source hw 0
  obtain ⟨D,htrans⟩ := exists_planar_translation_bound hw
    (p := 0) (q := -1) le_rfl (by norm_num) l
  obtain ⟨G,hG,hlog⟩ := exists_logDeriv_order hw 0
  let L := 8 + max D 0 * B * (1+Real.log 2)
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold L
    positivity
  let E := max D 0 * B + L * G
  refine ⟨E,by unfold E; positivity,fun {h u A} hh horth ho hu he hlo r hr ↦ ?_⟩
  have hA := (norm_nonneg _).trans (hh.core 0 le_rfl 0 (by simp))
  have hs : HasOrder w 0 A (0-2) (-1) 0 h := hh.mono_weights (by norm_num) le_rfl le_rfl
  have hf := hsource (PlanarSource.smooth h) (PlanarSource.compact h) hs 1 l
  have hf' : IsModeSource 0 (-1) (B*A) (modeCoeff (psi w h) 1 l) := by
    simpa [planarModeCoeff] using hf
  obtain ⟨c,hc⟩ := htrans hf' (PlanarSource.smooth h).continuous (PlanarSource.compact h)
    (Or.inr horth) hu he hlo
  let U := modeCoeff (psi w u) 1 l
  let T := fun s ↦ modeOrientation l (translationSol w s)
  have hT (s : ℝ) (i : Fin 2) : |(c • T s) i| = |c| * |translationSol w s i| := by
    rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_modeOrientation_apply]
  have hc₁ : |c| ≤ L*A := by
    have hb := (mode_exterior_data hw hu ho 1 l 1 le_rfl).1
    simp [planarModeCoeff] at hb
    have hv := (hc 1 one_pos).1
    have hv' : |(U 1 - c • T 1) 0| ≤ max D 0 * (B*A) * (1+Real.log 2) := by
      have hh := hv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D 0) (by positivity))
        (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1+1); positivity))
      norm_num [Real.rpow_zero] at hh
      exact hh
    calc
      |c| = |(c • T 1) 0| := by rw [hT,translationSol_apply_zero,inv_one,abs_one,mul_one]
      _ = |U 1 0 - (U 1 - c • T 1) 0| := by rw [PiLp.sub_apply,sub_sub_cancel]
      _ ≤ |U 1 0| + |(U 1 - c • T 1) 0| := abs_sub _ _
      _ ≤ 8*A + max D 0*(B*A)*(1+Real.log 2) := by
        exact add_le_add hb hv'
      _ = L*A := by unfold L; ring
  have hr₀ := zero_lt_one.trans_le hr
  have hg (s : ℝ) (hs : 1 ≤ s) : |deriv w s/w s| ≤ G*s⁻¹ := by
    have H := hlog 0 le_rfl s hs
    simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero] at H
    exact H.trans (by
      rw [← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) hG)
  have hv := (hc r hr₀).2
  have hv' : |(U r - c • T r) 1| ≤ max D 0*(B*A)*r⁻¹*modeLog r := by
    have H1 : (1+r)^(-1:ℝ) ≤ r⁻¹ := by
      rw [Real.rpow_neg_one]
      exact inv_anti₀ hr₀ (by linarith)
    have H2 : 0 ≤ 1+Real.log (1+r) := by
      have := Real.log_nonneg (by linarith : 1 ≤ 1+r)
      linarith
    have hh := hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left D 0) (by positivity))
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) H2))
    refine hh.trans ?_
    have heq : max (-1:ℝ) (0-2) = -1 := by norm_num
    simp only [heq]
    calc
      _ ≤ max D 0*(B*A)*(r⁻¹*modeLog r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H1 (log_radius_shift hr)
          H2 (by positivity)) (by positivity)
      _ = _ := by ring
  have hlog₁ : 1 ≤ modeLog r := by unfold modeLog; linarith [Real.log_nonneg hr]
  calc
    |U r 1| = |(U r - c • T r) 1 + (c • T r) 1| := by rw [PiLp.sub_apply,sub_add_cancel]
    _ ≤ |(U r - c • T r) 1| + |(c • T r) 1| := abs_add_le .. 
    _ ≤ max D 0*(B*A)*r⁻¹*modeLog r + (L*A)*(G*r⁻¹) := by
      rw [hT,translationSol_apply_one,abs_neg]
      exact add_le_add hv' (mul_le_mul hc₁ (hg r hr) (abs_nonneg _) (by positivity))
    _ ≤ _ := by
      have H := le_mul_of_one_le_right (show 0 ≤ (L*A)*(G*r⁻¹) by positivity) hlog₁
      apply (add_le_add le_rfl H).trans_eq
      unfold E
      ring

end GPFilament.Matching

end
