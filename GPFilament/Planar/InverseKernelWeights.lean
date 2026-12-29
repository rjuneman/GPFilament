/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseOrders
import all GPFilament.Planar.InverseNormal
import all GPFilament.Planar.RadialDerivatives
import all GPFilament.Planar.ModeSum
import GLSolvability.Proof.Setup.PartialVortex

/-! # Weighted estimates for the phase and translation corrections -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem bounded_core_jet {u : ℝ² → ℂ} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ n, ∀ x : ℝ², ‖x‖ ≤ 5 → ‖iteratedFDeriv ℝ j u x‖ ≤ B := by
  have h (i : Fin (n + 1)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖x‖ ≤ 5 → ‖iteratedFDeriv ℝ (i : ℕ) u x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ²) 5).exists_bound_of_continuousOn
      (hu.continuous_iteratedFDeriv (m := (i : ℕ)) (by simp)).continuousOn
    exact ⟨max B 0, le_max_right .., fun x hx => (hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..)⟩
  choose B hB hb using h
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB i, fun j hj x hx => ?_⟩
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hb i x hx).trans (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i))

private theorem exists_logDeriv_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ HasRadialOrder n B (-3) (fun r => deriv w r / w r) := by
  obtain ⟨B, hB, hBi⟩ := exists_profile_inv_radialOrder hw n
  have hv : ContDiffOn ℝ ∞ (fun r => (w r)⁻¹) (Ioi 0) := hw.contDiffOn_infty.inv (fun r hr => (hw.pos hr).ne')
  have hw' : ContDiffOn ℝ ∞ (deriv w) (Ioi 0) := hw.contDiffOn_infty.deriv_of_isOpen isOpen_Ioi (by simp)
  have he (i : Fin (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ r, 1 ≤ r →
      |iteratedDeriv (i : ℕ) (deriv w) r| ≤ D * r ^ ((-3 : ℝ) - (i : ℕ)) := by
    obtain ⟨D, hD⟩ := hw.exists_iteratedDeriv_bound (Nat.succ_pos (i : ℕ))
    refine ⟨max D 0, le_max_right .., fun r hr => ?_⟩
    rw [← iteratedDeriv_succ']
    refine (hD r hr).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hr),
      show -(((i : ℕ) + 1 + 2 : ℕ) : ℝ) = (-3 : ℝ) - (i : ℕ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans hr) _)
  choose D hD hd using he
  let J := ∑ i, D i
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ => hD i
  have hj : HasRadialOrder n J (-3) (deriv w) := fun j hj r hr =>
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    (hd i r hr).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ i)) (Real.rpow_nonneg (zero_le_one.trans hr) _))
  refine ⟨2 ^ n * J * B, by positivity, ?_⟩
  simpa only [add_zero, div_eq_mul_inv, Pi.mul_def] using radialOrder_mul hj hBi hw' hv hJ hB

private theorem exists_separable_polar_order (m : ℕ) (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {u : ℝ² → ℝ} {a b : ℝ → ℝ} {A : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ u {0}ᶜ →
      (∀ r > 0, ∀ t, u (EuclideanSpace.polar r t) = a r * b t) →
      HasRadialOrder m A s a → (∀ k t, |iteratedDeriv k b t| ≤ 1) →
      ∀ j ≤ m, ∀ x : ℝ², 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ j u x‖ ≤ C * A * ‖x‖ ^ (s - j) * (1 + Real.log ‖x‖) ^ 2 := by
  obtain ⟨D, hD, hd⟩ := exists_cartesian_jet_bound_of_polar m s
  let C := D * (1 + Real.log 2) ^ 2
  refine ⟨C, by unfold C; positivity, fun {u a b A} hA hu he ha hb => ?_⟩
  have hP := contDiffOn_polarPullback hu
  have hbase t : HasRadialAngularBounds m (4 * m) A s
      (polarRayJet (fun x : ℝ × ℝ => u (EuclideanSpace.polar x.1 x.2)) t) := by
    intro j hj k hk r hr
    have hr₀ := zero_lt_one.trans_le hr
    have hjet : polarRayJet (fun x : ℝ × ℝ => u (EuclideanSpace.polar x.1 x.2)) t k =ᶠ[𝓝 r]
        fun r => a r * iteratedDeriv k b t := by
      filter_upwards [Ioi_mem_nhds hr₀] with r hr
      rw [polarRayJet, iterate_polarPartial_angular hP k hr]
      rw [show (fun t => u (EuclideanSpace.polar r t)) = (fun t => a r * b t) from funext (he r hr),
        iteratedDeriv_const_mul_field]
    rw [hjet.iteratedDeriv_eq]
    simp_rw [mul_comm _ (iteratedDeriv k b t)]
    rw [iteratedDeriv_const_mul_field, abs_mul]
    refine ((mul_le_mul (hb k t) (ha j hj r hr) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans ?_
    unfold radialLogWeight
    have hl := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.rpow_nonneg hr₀.le _)
      (show (1 : ℝ) ≤ (1 + Real.log (1 + r)) ^ 2 by nlinarith)) hA
  intro j hj x hx
  refine (hd hA hu (fun t _ => hbase t) j hj x hx).trans
    ((mul_le_mul_of_nonneg_left (radialLogWeight_le_exterior (s - j) hx) (mul_nonneg hD hA)).trans_eq (by unfold C; ring))

private def translationField (w : ℝ → ℝ) (i : Fin 2) (x : ℝ²) : ℂ :=
  fderiv ℝ (GLSolvability.vortex w) x (EuclideanSpace.single i 1)

private theorem contDiff_translationField {w : ℝ → ℝ} (hw : IsVortexProfile w) (i : Fin 2) :
    ContDiff ℝ ∞ (translationField w i) :=
  (hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const

private theorem exists_translation_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) (i : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ HasOrder w m C (-1) (-3) 2 (translationField w i) := by
  obtain ⟨B, hB, hcore⟩ := bounded_core_jet (contDiff_translationField hw i) m
  obtain ⟨E, hE, hphase⟩ := exists_separable_polar_order m (-1)
  obtain ⟨F, hF, hamp⟩ := exists_separable_polar_order m (-3)
  obtain ⟨D, hD, hradial⟩ := exists_logDeriv_order hw m
  obtain ⟨H, hH, hinv⟩ := exists_rpow_radialOrder m (-1)
  have ht := contDiffOn_psi_smooth hw (contDiff_translationField hw i)
  have hr' : ContDiffOn ℝ ∞ (fun x => (psi w (translationField w i) x).re) {0}ᶜ := Complex.reCLM.contDiff.comp_contDiffOn ht
  have hi' : ContDiffOn ℝ ∞ (fun x => (psi w (translationField w i) x).im) {0}ᶜ := Complex.imCLM.contDiff.comp_contDiffOn ht
  have hsin := Real.abs_iteratedDeriv_sin_le_one
  have hcos := Real.abs_iteratedDeriv_cos_le_one
  have h₀ : HasRadialOrder m H (-1) (fun r : ℝ => r⁻¹) := by simpa only [← Real.rpow_neg_one] using hinv
  have h₁ : HasRadialOrder m H (-1) (fun r : ℝ => -r⁻¹) := by
    intro j hj r hr
    simpa only [show (fun r : ℝ => -r⁻¹) = -(fun r : ℝ => r⁻¹) from rfl, iteratedDeriv_neg, abs_neg] using h₀ j hj r hr
  have h₂ : HasRadialOrder m D (-3) (fun r => -(deriv w r / w r)) := by
    intro j hj r hr
    simpa only [show (fun r => -(deriv w r / w r)) = -(fun r => deriv w r / w r) from rfl,
      iteratedDeriv_neg, abs_neg] using hradial j hj r hr
  have hp : ∀ j ≤ m, ∀ x : ℝ², 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun y => (psi w (translationField w i) y).re) x‖ ≤ E * H * ‖x‖ ^ ((-1 : ℝ) - j) * (1 + Real.log ‖x‖) ^ 2 := by
    fin_cases i
    · refine hphase hH hr' (a := fun r => -r⁻¹) (b := Real.sin) (fun r hr t => ?_) h₁ hsin
      change (psi w (translationField w 0) (EuclideanSpace.polar r t)).re = -r⁻¹ * Real.sin t
      unfold translationField
      rw [hw.toGL.psi_fderiv_vortex_single_zero hr]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, div_eq_mul_inv]
      ring
    · refine hphase hH hr' (a := fun r => r⁻¹) (b := Real.cos) (fun r hr t => ?_) h₀ hcos
      change (psi w (translationField w 1) (EuclideanSpace.polar r t)).re = r⁻¹ * Real.cos t
      unfold translationField
      rw [hw.toGL.psi_fderiv_vortex_single_one hr]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, div_eq_mul_inv]
      ring
  have hm : ∀ j ≤ m, ∀ x : ℝ², 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun y => (psi w (translationField w i) y).im) x‖ ≤ F * D * ‖x‖ ^ ((-3 : ℝ) - j) * (1 + Real.log ‖x‖) ^ 2 := by
    fin_cases i
    · refine hamp hD hi' (a := fun r => -(deriv w r / w r)) (b := Real.cos) (fun r hr t => ?_) h₂ hcos
      change (psi w (translationField w 0) (EuclideanSpace.polar r t)).im = -(deriv w r / w r) * Real.cos t
      unfold translationField
      rw [hw.toGL.psi_fderiv_vortex_single_zero hr]
      simp [Complex.cos_ofReal_re, Complex.mul_im]
    · refine hamp hD hi' (a := fun r => -(deriv w r / w r)) (b := Real.sin) (fun r hr t => ?_) h₂ hsin
      change (psi w (translationField w 1) (EuclideanSpace.polar r t)).im = -(deriv w r / w r) * Real.sin t
      unfold translationField
      rw [hw.toGL.psi_fderiv_vortex_single_one hr]
      simp [Complex.sin_ofReal_re, Complex.mul_im]
  refine ⟨max B (max (E * H) (F * D)), hB.trans (le_max_left ..),
    fun j hj x hx => (hcore j hj x hx).trans (le_max_left ..), ?_, ?_⟩
  · intro j hj x hx
    exact (hp j hj x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
  · intro j hj x hx
    exact (hm j hj x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))

private theorem exists_phaseField_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ HasOrder w m C 0 (-3) 2 (phaseField w) := by
  have hm : ContDiff ℝ ∞ (phaseField w) := contDiff_const.mul hw.toGL.contDiff_vortex
  obtain ⟨B, hB, hcore⟩ := bounded_core_jet hm m
  let C := max B 1
  have hC : 1 ≤ C := le_max_right ..
  have he x (hx : x ≠ 0) : psi w (phaseField w) x = 1 :=
    div_self (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx))
  refine ⟨C, zero_le_one.trans hC, fun j hj x hx => (hcore j hj x hx).trans (le_max_left ..), ?_, ?_⟩
  · intro j hj x hx
    have hlocal : (fun y => (psi w (phaseField w) y).re) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show x ∈ ({0}ᶜ : Set ℝ²) from mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hx)))]
        with y hy
      rw [he y (mem_compl_singleton_iff.mp hy), Complex.one_re]
    rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds]
    by_cases hj₀ : j = 0
    · subst j
      simp only [norm_iteratedFDeriv_zero, norm_one, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
      exact hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC)
        (by have := Real.log_nonneg hx; nlinarith))
    · rw [iteratedFDeriv_const_of_ne hj₀, Pi.zero_apply, norm_zero]
      positivity
  · intro j hj x hx
    have hlocal : (fun y => (psi w (phaseField w) y).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show x ∈ ({0}ᶜ : Set ℝ²) from mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hx)))]
        with y hy
      rw [he y (mem_compl_singleton_iff.mp hy), Complex.one_im]
    rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (0 : ℝ² → ℝ) x‖ ≤ _
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

theorem exists_kernelField_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ∀ b : ℝ², HasOrder w m (C * (|a| + ‖b‖)) 0 (-3) 2 (kernelField w a b) := by
  obtain ⟨B, hB, hphase⟩ := exists_phaseField_order hw m
  obtain ⟨D, hD, h₀⟩ := exists_translation_orders hw m 0
  obtain ⟨E, hE, h₁⟩ := exists_translation_orders hw m 1
  let C := B + D + E
  refine ⟨C, by unfold C; positivity, fun a b => ?_⟩
  have hphase' := hphase.smul hw (contDiff_const.mul hw.toGL.contDiff_vortex) a
  have htr₀ := (h₀.mono_weights (by norm_num : (-1 : ℝ) ≤ 0) le_rfl le_rfl).smul hw (contDiff_translationField hw 0) (-b 0)
  have htr₁ := (h₁.mono_weights (by norm_num : (-1 : ℝ) ≤ 0) le_rfl le_rfl).smul hw (contDiff_translationField hw 1) (-b 1)
  have hP : ContDiff ℝ ∞ (a • phaseField w) := (contDiff_const.mul hw.toGL.contDiff_vortex).const_smul a
  have hT₀ := (contDiff_translationField hw 0).const_smul (-b 0)
  have hT₁ := (contDiff_translationField hw 1).const_smul (-b 1)
  have h := (hphase'.sub hw hP hT₀ htr₀).sub hw (hP.sub hT₀) hT₁ htr₁
  have hb : (b 0) • EuclideanSpace.single 0 1 + (b 1) • EuclideanSpace.single 1 1 = b := by
    ext i
    fin_cases i <;> simp
  have he : a • phaseField w - (-b 0) • translationField w 0 - (-b 1) • translationField w 1 = kernelField w a b := by
    funext x
    have h' := congrArg (fderiv ℝ (GLSolvability.vortex w) x) hb
    simp only [map_add, map_smul] at h'
    change a • phaseField w x - (-b 0) • translationField w 0 x -
      (-b 1) • translationField w 1 x = _
    rw [neg_smul, sub_neg_eq_add, neg_smul, sub_neg_eq_add, add_assoc]
    change a • phaseField w x + _ = _
    rw [translationField, translationField, h']
    rfl
  change HasOrder w m _ 0 (-3) 2 (a • phaseField w - (-b 0) • translationField w 0 -
    (-b 1) • translationField w 1) at h
  rw [he] at h
  refine h.mono le_rfl ?_
  simp only [abs_neg]
  have h₀' := EuclideanSpace.abs_apply_le_norm b 0
  have h₁' := EuclideanSpace.abs_apply_le_norm b 1
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀' hD)) (mul_le_mul_of_nonneg_right h₁' hE)).trans
    (by unfold C; nlinarith [abs_nonneg a, norm_nonneg b])

theorem hasLowGrowth_kernelField {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ) (b : ℝ²) :
    HasLowGrowth w (kernelField w a b) := by
  obtain ⟨C, hC, hc⟩ := exists_kernelField_orders hw 0
  let A := C * (|a| + ‖b‖)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨4 * A, fun x hx => ?_⟩
  let r := ‖x‖
  have hr : 1 ≤ r := hx
  have hr₀ := zero_lt_one.trans_le hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr₀
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hr₀.le] at hlog
  have hsq : (1 + Real.log r) ^ 2 ≤ 4 * r := by
    have hl := Real.log_nonneg hr
    calc
      _ ≤ (2 * Real.sqrt r) ^ 2 := by gcongr; linarith
      _ = _ := by rw [mul_pow, Real.sq_sqrt hr₀.le]; norm_num
  have hp := (hc a b).phase 0 le_rfl x hx
  have hq := (hc a b).amplitude 0 le_rfl x hx
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one] at hp hq
  constructor
  · exact hp.trans ((mul_le_mul_of_nonneg_left hsq hA).trans_eq (by ring))
  · calc
      _ ≤ A * r ^ (-3 : ℝ) * (1 + Real.log r) ^ 2 := hq
      _ ≤ A * r ^ (-3 : ℝ) * (4 * r) := by gcongr
      _ = 4 * A * r ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -3 + 1 by norm_num, Real.rpow_add hr₀, Real.rpow_one]
        ring
      _ ≤ 4 * A := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num))

/-- Subtracting the kernel field prescribed by the normalization costs only the core bound. -/
theorem exists_normalization_order_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : -3 ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : ℝ² → ℂ} {A a : ℝ} {b : ℝ²}, ContDiff ℝ ∞ u →
      HasOrder w m A p q 2 u → PlanarNormalized w (u - kernelField w a b) →
      HasOrder w m (B * A) p q 2 (u - kernelField w a b) := by
  obtain ⟨C, hC, hc⟩ := exists_kernelField_orders hw m
  obtain ⟨α, hα, _, hD⟩ := hw.exists_hasFDerivAt_zero
  have hδ := phaseMoment_phaseField_pos hw
  let V := volume.real (ball (0 : ℝ²) 2)
  let D := V / phaseMoment w (phaseField w) + α⁻¹
  have hD₀ : 0 ≤ D := by unfold D V; positivity
  refine ⟨1 + C * D, by positivity, fun {u A a b} hu ho hN => ?_⟩
  have hcore x (hx : ‖x‖ ≤ 5) : ‖u x‖ ≤ A := by simpa using ho.core 0 (Nat.zero_le _) x hx
  have hb₀ : u 0 = fderiv ℝ (GLSolvability.vortex w) 0 b := by
    exact (sub_eq_zero.mp hN.1).trans (kernelField_apply_zero w a b)
  have hb : ‖b‖ ≤ α⁻¹ * A := by
    have hu₀ := hcore 0 (by simp)
    have hD' : fderiv ℝ (GLSolvability.vortex w) 0 = α • planeToComplex := hD.fderiv
    rw [hb₀, hD'] at hu₀
    change ‖α • planeToComplex b‖ ≤ A at hu₀
    rw [norm_smul, Real.norm_of_nonneg hα.le, norm_planeToComplex] at hu₀
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hα).2 (by simpa only [mul_comm] using hu₀)
  have ha₀ : phaseMoment w u = a * phaseMoment w (phaseField w) := by
    have h := hN.2
    rw [phaseMoment_sub hw hu.continuous (contDiff_kernelField hw a b).continuous, phaseMoment_kernelField hw] at h
    exact sub_eq_zero.mp h
  have hmoment : ‖phaseMoment w u‖ ≤ V * A := by
    rw [mul_comm]
    exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top (fun x hx => by
      have hW : ‖phaseField w x‖ ≤ 1 := by
        by_cases h : x = 0
        · simp [phaseField, h, GLSolvability.vortex]
        · rw [phaseField, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq h]
          exact (hw.toGL.lt_one (norm_pos_iff.mpr h)).le
      exact (norm_inner_le_norm (𝕜 := ℝ) (u x) (phaseField w x)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hW).trans (hcore x (by
          have := mem_ball_zero_iff.mp hx
          linarith))))
  have ha : |a| ≤ (V / phaseMoment w (phaseField w)) * A := by
    rw [ha₀, Real.norm_eq_abs, abs_mul, abs_of_pos hδ] at hmoment
    calc
      |a| ≤ V * A / phaseMoment w (phaseField w) := (le_div_iff₀ hδ).2 hmoment
      _ = _ := by ring
  have hab : |a| + ‖b‖ ≤ D * A := (add_le_add ha hb).trans_eq (by unfold D; ring)
  refine (ho.sub hw hu (contDiff_kernelField hw a b) ((hc a b).mono_weights hp hq le_rfl)).mono le_rfl ?_
  calc
    _ ≤ A + C * (D * A) := add_le_add_right (mul_le_mul_of_nonneg_left hab hC) _
    _ = _ := by ring

end GPFilament
