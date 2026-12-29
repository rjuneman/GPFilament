/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerJets
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The Duhamel formula in Fourier variables -/

@[expose] public section

open MeasureTheory Set Function Filter InnerProductSpace Fourier
open scoped ContDiff Topology FourierTransform InnerProductSpace Interval Laplacian

noncomputable section

namespace GPFilament.Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

private def symbol (ξ : ℝ³) : ℝ := (2 * Real.pi)^2 * ‖ξ‖^2

private def rate (c : ℝ) (ξ : ℝ³) : ℂ := -Complex.I * (symbol ξ / c : ℝ)

private def sourceFactor (c : ℝ) : ℂ := -Complex.I / (c:ℂ)

private theorem symbol_smooth : ContDiff ℝ ∞ symbol := by
  unfold symbol
  rw [show (fun ξ : ℝ³ ↦ (2 * Real.pi)^2 * ‖ξ‖^2) =
      fun ξ ↦ (2 * Real.pi)^2 * ⟪ξ,ξ⟫_ℝ by
    funext ξ
    rw [real_inner_self_eq_norm_sq] ]
  have hi : ContDiff ℝ ∞ (fun ξ : ℝ³ ↦ ⟪ξ,ξ⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
  exact contDiff_const.mul hi

private theorem rate_smooth (c : ℝ) : ContDiff ℝ ∞ (rate c) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (symbol_smooth.div_const c))

private def profile (c : ℝ) (a : ℝ³ → ℂ) (g : P → ℂ) (p : P) : ℂ :=
  Complex.exp (rate c p.1 * (p.2:ℂ)) *
    (a p.1 + sourceFactor c * ∫ s in (0:ℝ)..p.2, Complex.exp (-(rate c p.1 * (s:ℂ))) * g (p.1,s))

private theorem profile_smooth {c : ℝ} {a : ℝ³ → ℂ} {g : P → ℂ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (profile c a g) := by
  have hR : ContDiff ℝ ∞ (fun x : ℝ ↦ (x:ℂ)) := Complex.ofRealCLM.contDiff
  let f (ξ : ℝ³) (s : ℝ) := Complex.exp (-(rate c ξ * (s:ℂ))) * g (ξ,s)
  have he (p : P) : (∫ s in (0:ℝ)..p.2, f p.1 s) =
      p.2 • ∫ s in (0:ℝ)..1, f p.1 (s*p.2) := by
    simpa only [zero_mul, one_mul] using (intervalIntegral.smul_integral_comp_mul_right (f := f p.1)
      (a := 0) (b := 1) p.2).symm
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have hr := rate_smooth c
    dsimp [f,uncurry]
    fun_prop
  have hd : ContDiff ℝ ∞ (fun p : P × ℝ ↦ f p.1.1 (p.2*p.1.2)) :=
    hf.comp (show ContDiff ℝ ∞ (fun p : P × ℝ ↦ (p.1.1,p.2*p.1.2)) by fun_prop)
  have hI : ContDiff ℝ ∞ (fun p : P ↦ ∫ s in (0:ℝ)..p.2, f p.1 s) := by
    simp_rw [he]
    exact contDiff_snd.smul (hd.parametric_intervalIntegral (μ := volume))
  have hr := rate_smooth c
  unfold profile
  change ContDiff ℝ ∞ (fun p : P ↦ Complex.exp (rate c p.1 * (p.2:ℂ)) *
    (a p.1 + sourceFactor c * ∫ s in (0:ℝ)..p.2, f p.1 s))
  fun_prop

private theorem profile_zero (c : ℝ) (a : ℝ³ → ℂ) (g : P → ℂ) (ξ : ℝ³) :
    profile c a g (ξ,0) = a ξ := by simp [profile]

private theorem profile_hasDeriv {c : ℝ} {a : ℝ³ → ℂ} {g : P → ℂ} (hg : Continuous g)
    (ξ : ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ profile c a g (ξ,s))
      (rate c ξ * profile c a g (ξ,t) + sourceFactor c * g (ξ,t)) t := by
  let f (s : ℝ) := Complex.exp (-(rate c ξ * (s:ℂ))) * g (ξ,s)
  have hfc : Continuous f :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
      (hg.comp (continuous_const.prodMk continuous_id))
  have hI := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 t)
    hfc.stronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (rate c ξ * (s:ℂ)))
      (Complex.exp (rate c ξ * (t:ℂ)) * rate c ξ) t := by
    have hR : HasDerivAt (fun s : ℝ ↦ (s:ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [mul_one] using (hR.const_mul (rate c ξ)).cexp
  have h := he.mul ((hI.const_mul (sourceFactor c)).const_add (a ξ))
  convert h using 1
  · rfl
  dsimp [profile, f]
  have hx : Complex.exp (rate c ξ * (t:ℂ)) * Complex.exp (-(rate c ξ * (t:ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    _ = Complex.exp (rate c ξ * (t:ℂ)) * rate c ξ *
        (a ξ + sourceFactor c * ∫ s in (0:ℝ)..t, Complex.exp (-(rate c ξ * (s:ℂ))) * g (ξ,s)) +
          (sourceFactor c * g (ξ,t)) * 1 := by ring
    _ = _ := by rw [← hx]; ring

private theorem profile_support {K : Set ℝ³} {c : ℝ} {a : ℝ³ → ℂ} {g : P → ℂ}
    (ha : ∀ ξ ∉ K, a ξ = 0) (hg : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) :
    ∀ ξ ∉ K, ∀ t, profile c a g (ξ,t) = 0 := by
  intro ξ hξ t
  simp [profile, ha ξ hξ, hg ξ hξ]

private def phase (x ξ : ℝ³) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * ⟪ξ,x⟫_ℝ)) * Complex.I)

private def frequencyDirection (v ξ : ℝ³) : ℂ :=
  (↑(2 * Real.pi * ⟪ξ,v⟫_ℝ)) * Complex.I

private def bandInverse (K : Set ℝ³) (g : P → ℂ) (p : P) : ℂ :=
  ∫ ξ in K, phase p.1 ξ * g (ξ,p.2)

private theorem phase_smooth : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ phase p.1 p.2) := by
  have hR : ContDiff ℝ ∞ (fun x : ℝ ↦ (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ ⟪p.2,p.1⟫_ℝ) := contDiff_snd.inner ℝ contDiff_fst
  unfold phase
  fun_prop

private theorem frequencyDirection_smooth (v : ℝ³) : ContDiff ℝ ∞ (frequencyDirection v) := by
  have hR : ContDiff ℝ ∞ (fun x : ℝ ↦ (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun ξ : ℝ³ ↦ ⟪ξ,v⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
  unfold frequencyDirection
  fun_prop

private theorem bandInverse_smooth {K : Set ℝ³} (hK : IsCompact K) {g : P → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (bandInverse K g) := by
  apply ContDiff.parametric_integral (μ := volume) hK Subset.rfl hK.measure_lt_top.ne
  exact (phase_smooth.comp (show ContDiff ℝ ∞ (fun p : P × ℝ³ ↦ (p.1.1,p.2)) by fun_prop)).mul
    (hg.comp (show ContDiff ℝ ∞ (fun p : P × ℝ³ ↦ (p.2,p.1.2)) by fun_prop))

private theorem bandInverse_eq {K : Set ℝ³} {g : P → ℂ}
    (h : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) (x : ℝ³) (t : ℝ) :
    bandInverse K g (x,t) = 𝓕⁻ (fun ξ ↦ g (ξ,t)) x := by
  rw [Real.fourierInv_eq']
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro ξ hξ
  simp [h ξ hξ t]

private theorem param_dir {K : Set ℝ³} (hK : IsCompact K) {f : P → ℝ³ → ℂ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (p v : P) :
    fderiv ℝ (fun x ↦ ∫ ξ in K, f x ξ) p v =
      ∫ ξ in K, fderiv ℝ (f · ξ) p v := by
  have h : ContDiff ℝ ∞ (fun q : P × ℝ³ ↦ fderiv ℝ (f · q.2) q.1) := by
    rw [← contDiffOn_univ, ← univ_prod_univ]
    exact ContDiffOn.fderiv_left isOpen_univ ((hf.of_le (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).contDiffOn)
  rw [(hasFDerivAt_integral_of_contDiffOn univ_mem hK hK.measure_lt_top.ne Subset.rfl
    ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)).fderiv, ContinuousLinearMap.integral_apply]
  exact ((h.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK)

private def bandSourceDir (v : P) (g : P → ℂ) (p : P) : ℂ :=
  frequencyDirection v.1 p.1 * g p + (v.2:ℂ) * deriv (fun s ↦ g (p.1,s)) p.2

private theorem bandSourceDir_smooth (v : P) {g : P → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (bandSourceDir v g) := by
  have he (p : P) : deriv (fun s ↦ g (p.1,s)) p.2 = fderiv ℝ g p (0,1) := by
    have hh := ((hg.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).hasDerivAt
    exact hh.deriv
  unfold bandSourceDir
  simp_rw [he]
  exact ((frequencyDirection_smooth v.1).comp contDiff_fst |>.mul hg).add
    (contDiff_const.mul ((hg.fderiv_right (by simp)).clm_apply contDiff_const))

private theorem bandSourceDir_support {K : Set ℝ³} (v : P) {g : P → ℂ}
    (hg : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) : ∀ ξ ∉ K, ∀ t, bandSourceDir v g (ξ,t) = 0 := by
  intro ξ hξ t
  simp [bandSourceDir, hg ξ hξ]

private theorem derivative_bandInverse {K : Set ℝ³} (hK : IsCompact K) {g : P → ℂ}
    (hg : ContDiff ℝ ∞ g) (p v : P) :
    fderiv ℝ (bandInverse K g) p v = bandInverse K (bandSourceDir v g) p := by
  let f (q : P) (ξ : ℝ³) := phase q.1 ξ * g (ξ,q.2)
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (phase_smooth.comp (show ContDiff ℝ ∞ (fun q : P × ℝ³ ↦ (q.1.1,q.2)) by fun_prop)).mul
      (hg.comp (show ContDiff ℝ ∞ (fun q : P × ℝ³ ↦ (q.2,q.1.2)) by fun_prop))
  change fderiv ℝ (fun q ↦ ∫ ξ in K, f q ξ) p v = _
  rw [param_dir hK hf]
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  let L : P →L[ℝ] ℝ := (2*Real.pi) • (innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ ℝ³ ℝ)
  let A : P →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip Complex.I ∘L Complex.ofRealCLM ∘L L
  let B : P →L[ℝ] P := (0 : P →L[ℝ] ℝ³).prod (ContinuousLinearMap.snd ℝ ℝ³ ℝ)
  have hA : HasFDerivAt (fun q : P ↦ phase q.1 ξ) (phase p.1 ξ • A) p := by
    exact A.hasFDerivAt.cexp
  have hB : HasFDerivAt (fun q : P ↦ g (ξ,q.2)) ((fderiv ℝ g (ξ,p.2)).comp B) p :=
    (hg.differentiable (by simp) (ξ,p.2)).hasFDerivAt.comp p
      ((hasFDerivAt_const ξ p).prodMk (ContinuousLinearMap.snd ℝ ℝ³ ℝ).hasFDerivAt)
  have hd := (hA.mul hB).fderiv
  change fderiv ℝ ((fun q ↦ phase q.1 ξ) * fun q ↦ g (ξ,q.2)) p v = _
  rw [hd]
  have ht : deriv (fun s ↦ g (ξ,s)) p.2 = fderiv ℝ g (ξ,p.2) (0,1) :=
    (((hg.differentiable (by simp) (ξ,p.2)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const ξ p.2).prodMk (hasFDerivAt_id p.2))).hasDerivAt).deriv
  change _ = phase p.1 ξ * bandSourceDir v g (ξ,p.2)
  dsimp [bandSourceDir]
  rw [ht]
  change phase p.1 ξ * fderiv ℝ g (ξ,p.2) (0,v.2) + g (ξ,p.2) *
    (phase p.1 ξ * frequencyDirection v.1 ξ) = _
  rw [show ((0:ℝ³),v.2) = v.2 • ((0:ℝ³),(1:ℝ)) by simp]
  rw [map_smul]
  simp [Complex.real_smul, frequencyDirection]
  ring

end GPFilament.Schrodinger

end
