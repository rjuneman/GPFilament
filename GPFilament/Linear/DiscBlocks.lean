/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscSpectral

/-! # The real blocks recovered from pairs of complex Fourier coefficients -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

theorem origin_linear_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf₀ : f 0 = 0) {R : ℝ} :
    ∃ B, ∀ r ∈ Ioc 0 R, |f r| ≤ B * r := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R) hf.continuous_deriv_one.continuousOn
  refine ⟨B,fun r hr ↦ ?_⟩
  have h := (convex_Icc 0 R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hf.differentiable (by simp) x) hB ⟨le_rfl,hr.1.le.trans hr.2⟩ ⟨hr.1.le,hr.2⟩
  simpa only [Real.norm_eq_abs,hf₀,sub_zero,abs_of_pos hr.1] using h

theorem deriv_alpha {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (n : ℕ) (j : Fin 2) (r : ℝ) :
    deriv (alpha u n j) r = alpha (fun p ↦ radial u p.1 p.2) n j r := by
  have hP := (contDiff_radialCoeff hu (n + 1)).1.differentiable (by simp) r |>.hasDerivAt
  have hQ := (contDiff_radialCoeff hu (-(n + 1))).1.differentiable (by simp) r |>.hasDerivAt
  rw [(contDiff_radialCoeff hu (n + 1)).2 r] at hP
  rw [(contDiff_radialCoeff hu (-(n + 1))).2 r] at hQ
  by_cases hj : j = 0
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hP.add hQ)).deriv
    change deriv (fun s ↦ (radialCoeff u (n + 1) s + radialCoeff u (-(n + 1)) s).re) r = _ at h
    rw [show alpha u n j = (fun s ↦ (radialCoeff u (n + 1) s + radialCoeff u (-(n + 1)) s).re) from
      funext fun _ ↦ by simp [alpha,hj]]
    simpa only [alpha,hj,ite_true,radialCoeff,Complex.reCLM_apply] using h
  · have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hQ.sub hP)).deriv
    change deriv (fun s ↦ (radialCoeff u (-(n + 1)) s - radialCoeff u (n + 1) s).im) r = _ at h
    rw [show alpha u n j = (fun s ↦ (radialCoeff u (-(n + 1)) s - radialCoeff u (n + 1) s).im) from
      funext fun _ ↦ by simp [alpha,hj]]
    simpa only [alpha,hj,ite_false,radialCoeff,Complex.imCLM_apply] using h

theorem deriv_beta {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (n : ℕ) (j : Fin 2) (r : ℝ) :
    deriv (beta u n j) r = beta (fun p ↦ radial u p.1 p.2) n j r := by
  have hP := (contDiff_radialCoeff hu (n + 1)).1.differentiable (by simp) r |>.hasDerivAt
  have hQ := (contDiff_radialCoeff hu (-(n + 1))).1.differentiable (by simp) r |>.hasDerivAt
  rw [(contDiff_radialCoeff hu (n + 1)).2 r] at hP
  rw [(contDiff_radialCoeff hu (-(n + 1))).2 r] at hQ
  by_cases hj : j = 0
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hQ.sub hP)).deriv
    change deriv (fun s ↦ (radialCoeff u (-(n + 1)) s - radialCoeff u (n + 1) s).re) r = _ at h
    rw [show beta u n j = (fun s ↦ (radialCoeff u (-(n + 1)) s - radialCoeff u (n + 1) s).re) from
      funext fun _ ↦ by simp [beta,hj]]
    simpa only [beta,hj,ite_true,radialCoeff,Complex.reCLM_apply] using h
  · have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hP.add hQ)).deriv
    change deriv (fun s ↦ (radialCoeff u (n + 1) s + radialCoeff u (-(n + 1)) s).im) r = _ at h
    rw [show beta u n j = (fun s ↦ (radialCoeff u (n + 1) s + radialCoeff u (-(n + 1)) s).im) from
      funext fun _ ↦ by simp [beta,hj]]
    simpa only [beta,hj,ite_false,radialCoeff,Complex.imCLM_apply] using h

theorem pair_mass (u : ℝ × ℝ → ℂ) (n : ℕ) (r : ℝ) :
    modeMass u (n + 1) r + modeMass u (-(n + 1)) r =
      (∑ j : Fin 2, (alpha u n j r ^ 2 + beta u n j r ^ 2)) / 2 := by
  simp only [modeMass,norm_square,Fin.sum_univ_two,alpha,beta,ite_true,(by decide : (1 : Fin 2) ≠ 0),ite_false,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem pair_amplitude (u : ℝ × ℝ → ℂ) (n : ℕ) (r : ℝ) :
    modeAmplitude u (n + 1) r + modeAmplitude u (-(n + 1)) r =
      (∑ j : Fin 2, beta u n j r ^ 2) / 2 := by
  simp only [modeAmplitude,neg_neg,norm_square,Fin.sum_univ_two,beta,ite_true,(by decide : (1 : Fin 2) ≠ 0),ite_false,
    Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.add_im]
  ring

theorem pair_angular (u : ℝ × ℝ → ℂ) (n : ℕ) (r : ℝ) :
    (((n : ℝ) + 1) + 1) ^ 2 * modeMass u (n + 1) r +
      (-((n : ℝ) + 1) + 1) ^ 2 * modeMass u (-(n + 1)) r =
      (∑ j : Fin 2, ((((n + 1 : ℕ) : ℝ) ^ 2 + 1) * (alpha u n j r ^ 2 + beta u n j r ^ 2) -
        4 * ((n + 1 : ℕ) : ℝ) * (alpha u n j r * beta u n j r))) / 2 := by
  simp only [modeMass,norm_square,Fin.sum_univ_two,alpha,beta,ite_true,(by decide : (1 : Fin 2) ≠ 0),ite_false,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Nat.cast_add,Nat.cast_one]
  ring

theorem pair_radial {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (n : ℕ) (r : ℝ) :
    ‖deriv (radialCoeff u (n + 1)) r‖ ^ 2 + ‖deriv (radialCoeff u (-(n + 1))) r‖ ^ 2 =
      (∑ j : Fin 2, (deriv (alpha u n j) r ^ 2 + deriv (beta u n j) r ^ 2)) / 2 := by
  simp_rw [deriv_alpha hu,deriv_beta hu,(contDiff_radialCoeff hu (n + 1)).2 r,(contDiff_radialCoeff hu (-(n + 1))).2 r]
  exact pair_mass (fun p ↦ radial u p.1 p.2) n r

theorem pair_form {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (w : ℝ → ℝ) (n : ℕ) (r : ℝ) :
    modeForm w u (n + 1) r + modeForm w u (-(n + 1)) r =
      (∑ j : Fin 2, blockDensity w (n + 1) (alpha u n j) (beta u n j) r) / 2 := by
  have ha := pair_angular u n r
  have hm := pair_mass u n r
  have hv := pair_amplitude u n r
  have hd := pair_radial hu n r
  simp only [Fin.sum_univ_two] at ha hm hv hd ⊢
  simp only [modeForm,modeKinetic,blockDensity,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one]
  linear_combination r * hd + (r ^ 2)⁻¹ * r * ha - (1 - w r ^ 2) * r * hm + 2 * w r ^ 2 * r * hv

theorem pair_energy {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (w : ℝ → ℝ) (n : ℕ) (r : ℝ) :
    modeEnergy w u (n + 1) r + modeEnergy w u (-(n + 1)) r =
      (∑ j : Fin 2, blockEnergy w (n + 1) (alpha u n j) (beta u n j) r) / 2 := by
  have ha := pair_angular u n r
  have hm := pair_mass u n r
  have hv := pair_amplitude u n r
  have hd := pair_radial hu n r
  simp only [Fin.sum_univ_two] at ha hm hv hd ⊢
  simp only [modeEnergy,modeKinetic,blockEnergy,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one]
  linear_combination r * hd + (r ^ 2)⁻¹ * r * ha + r / (1 + r ^ 2) * hm + w r ^ 2 * r * hv

theorem pair_disc {u : ℝ × ℝ → ℂ} {w : ℝ → ℝ} {R : ℝ} {n : ℕ}
    (hu : ContDiff ℝ 1 u) (hi₁ : IntervalIntegrable (modeForm w u (n + 1)) volume 0 R)
    (hi₂ : IntervalIntegrable (modeForm w u (-(n + 1))) volume 0 R)
    (hd : ∀ j : Fin 2, IntervalIntegrable (blockDensity w (n + 1) (alpha u n j) (beta u n j)) volume 0 R) :
    (∫ r in (0 : ℝ)..R, modeForm w u (n + 1) r) + (∫ r in (0 : ℝ)..R, modeForm w u (-(n + 1)) r) -
        (R * logDeriv w R) * (modeMass u (n + 1) R + modeMass u (-(n + 1)) R) =
      (∑ j : Fin 2, discBlock w (n + 1) (alpha u n j) (beta u n j) R) / 2 := by
  have he : (∫ r in (0 : ℝ)..R, modeForm w u (n + 1) r) + (∫ r in (0 : ℝ)..R, modeForm w u (-(n + 1)) r) =
      ((∫ r in (0 : ℝ)..R, blockDensity w (n + 1) (alpha u n 0) (beta u n 0) r) +
        (∫ r in (0 : ℝ)..R, blockDensity w (n + 1) (alpha u n 1) (beta u n 1) r)) / 2 := by
    rw [← intervalIntegral.integral_add hi₁ hi₂,← intervalIntegral.integral_add (hd 0) (hd 1),← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun r _ ↦ by simpa only [Fin.sum_univ_two] using pair_form hu w n r
  rw [he,pair_mass u n R]
  simp only [Fin.sum_univ_two,discBlock]
  ring

theorem coeff_removeMean (u : ℝ × ℝ → ℂ) (hu : Continuous u) (n : ℤ) (r : ℝ) :
    radialCoeff (removeMean u) n r = radialCoeff u n r - if n = 0 then (meanPhase u r : ℂ) else 0 := by
  simp only [radialCoeff,removeMean]
  have hc : Continuous (fun t ↦ u (r,t)) := hu.comp (continuous_const.prodMk continuous_id)
  rw [coeff_sub hc (continuous_const (y := (meanPhase u r : ℂ))),coeff_constant]

theorem mode_energy_removeMean {u : ℝ × ℝ → ℂ} {n : ℤ} (hn : n ≠ 0) (hu : Continuous u)
    (w : ℝ → ℝ) (r : ℝ) : modeEnergy w (removeMean u) n r = modeEnergy w u n r := by
  have he (k : ℤ) (hk : k ≠ 0) : radialCoeff (removeMean u) k = radialCoeff u k :=
    funext fun r ↦ by simp [coeff_removeMean u hu, hk]
  simp only [modeEnergy,modeKinetic,modeMass,modeAmplitude,he n hn,he (-n) (neg_ne_zero.mpr hn)]

end GPFilament.DiscCoercivity
