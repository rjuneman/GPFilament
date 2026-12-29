/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerSpectralLimit
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerSpectralLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Rapid decay in space frequency for the Duhamel formula -/

@[expose] public section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped FourierTransform ContDiff InnerProductSpace Topology Interval

noncomputable section

namespace GPFilament.Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

private def timeDerivative (g : P → ℂ) (p : P) := deriv (fun s ↦ g (p.1,s)) p.2

private theorem timeDerivative_smooth {g : P → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (timeDerivative g) := by
  have he (p : P) : timeDerivative g p = fderiv ℝ g p (0,1) :=
    (((hg.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).hasDerivAt).deriv
  rw [funext he]
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

private def Decays (T : ℝ) (g : P → ℂ) : Prop :=
  ∀ n : ℕ, ∃ A ≥ 0, ∀ ξ t, t ∈ Icc 0 T → (1+‖ξ‖)^n * ‖g (ξ,t)‖ ≤ A

private def Rapid (T : ℝ) (g : P → ℂ) : Prop :=
  ∀ r : ℕ, Decays T (fun p ↦ iteratedDeriv r (fun s ↦ g (p.1,s)) p.2)

private theorem Decays.add {T : ℝ} {a b : P → ℂ} (ha : Decays T a) (hb : Decays T b) :
    Decays T (a+b) := by
  intro n
  obtain ⟨A,hA,h⟩ := ha n
  obtain ⟨B,hB,h'⟩ := hb n
  refine ⟨A+B, by positivity, fun ξ t ht ↦ ?_⟩
  change (1+‖ξ‖)^n * ‖a (ξ,t) + b (ξ,t)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (h ξ t ht) (h' ξ t ht)

private theorem Decays.mul_frequency {T : ℝ} {g : P → ℂ} (hg : Decays T g)
    {b : ℝ³ → ℂ} {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C*(1+‖ξ‖)^m) :
    Decays T (fun p ↦ b p.1 * g p) := by
  intro n
  obtain ⟨A,hA,h⟩ := hg (n+m)
  refine ⟨C*A, by positivity, fun ξ t ht ↦ ?_⟩
  rw [norm_mul]
  calc
    _ ≤ (1+‖ξ‖)^n * ((C*(1+‖ξ‖)^m) * ‖g (ξ,t)‖) := by gcongr; exact hb ξ
    _ = C * ((1+‖ξ‖)^(n+m) * ‖g (ξ,t)‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h ξ t ht) hC

private theorem Decays.const_mul {T : ℝ} {g : P → ℂ} (hg : Decays T g) (b : ℂ) :
    Decays T (fun p ↦ b * g p) :=
  hg.mul_frequency (b := fun _ ↦ b) (m := 0) (C := ‖b‖) (norm_nonneg _) (by simp)

private theorem Rapid.add {T : ℝ} {a b : P → ℂ} (ha : Rapid T a) (hb : Rapid T b)
    (hsa : ContDiff ℝ ∞ a) (hsb : ContDiff ℝ ∞ b) : Rapid T (a+b) := by
  intro r
  have he : (fun p : P ↦ iteratedDeriv r (fun s ↦ (a+b) (p.1,s)) p.2) =
      (fun p : P ↦ iteratedDeriv r (fun s ↦ a (p.1,s)) p.2) +
      (fun p : P ↦ iteratedDeriv r (fun s ↦ b (p.1,s)) p.2) := by
    funext p
    have hc : ContDiff ℝ ∞ (fun s : ℝ ↦ (p.1,s)) := contDiff_const.prodMk contDiff_id
    exact iteratedDeriv_add ((hsa.comp hc).contDiffAt.of_le (by simp)) ((hsb.comp hc).contDiffAt.of_le (by simp))
  rw [he]
  exact (ha r).add (hb r)

private theorem Rapid.mul_frequency {T : ℝ} {g : P → ℂ} (hg : Rapid T g)
    {b : ℝ³ → ℂ} {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C*(1+‖ξ‖)^m) :
    Rapid T (fun p ↦ b p.1 * g p) := by
  intro r
  have he : (fun p : P ↦ iteratedDeriv r (fun s ↦ b p.1 * g (p.1,s)) p.2) =
      fun p ↦ b p.1 * iteratedDeriv r (fun s ↦ g (p.1,s)) p.2 :=
    funext fun p ↦ iteratedDeriv_const_mul_field (b p.1) (fun s ↦ g (p.1,s))
  rw [he]
  exact (hg r).mul_frequency hC hb

private theorem Rapid.timeDerivative {T : ℝ} {g : P → ℂ} (hg : Rapid T g) : Rapid T (timeDerivative g) := by
  intro r
  have h := hg (r+1)
  simp_rw [iteratedDeriv_succ'] at h
  exact h

private theorem frequencyDirection_bound (v ξ : ℝ³) :
    ‖frequencyDirection v ξ‖ ≤ (2*Real.pi*‖v‖) * (1+‖ξ‖) := by
  rw [frequencyDirection, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  have hh := abs_real_inner_le_norm ξ v
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*Real.pi by positivity)).trans ?_
  have he : 0 ≤ 2*Real.pi*‖v‖ := by positivity
  nlinarith only [he]

private theorem Rapid.bandSourceDir {T : ℝ} (v : P) {g : P → ℂ} (hg : Rapid T g)
    (hs : ContDiff ℝ ∞ g) : Rapid T (bandSourceDir v g) := by
  have h₁ := hg.mul_frequency (m := 1) (show 0 ≤ 2*Real.pi*‖v.1‖ by positivity)
    (fun ξ ↦ by simpa only [pow_one] using frequencyDirection_bound v.1 ξ)
  have h₂ := hg.timeDerivative.mul_frequency (b := fun _ ↦ (v.2:ℂ)) (m := 0) (C := ‖(v.2:ℂ)‖) (norm_nonneg _) (by simp)
  have hs₁ := ((frequencyDirection_smooth v.1).comp contDiff_fst).mul hs
  have hs₂ : ContDiff ℝ ∞ (fun p ↦ (v.2:ℂ) * Schrodinger.timeDerivative g p) :=
    (show ContDiff ℝ ∞ (fun _ : P ↦ (v.2:ℂ)) from contDiff_const).mul (timeDerivative_smooth hs)
  exact h₁.add h₂ hs₁ hs₂

private theorem Rapid.bandJet {T : ℝ} {g : P → ℂ} (hg : Rapid T g) (hs : ContDiff ℝ ∞ g)
    {k : ℕ} (u : Fin k → P) : Rapid T (bandJet k u g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih => exact ih (hg.bandSourceDir _ hs) (bandSourceDir_smooth _ hs) (Fin.init u)

private theorem phase_rate_norm (c s : ℝ) (ξ : ℝ³) : ‖Complex.exp (rate c ξ * (s:ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [rate, Complex.mul_re, Complex.mul_im]

private theorem rate_bound (c : ℝ) (ξ : ℝ³) :
    ‖rate c ξ‖ ≤ ((2 * Real.pi)^2 * |c|⁻¹) * (1+‖ξ‖)^2 := by
  rw [rate, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ symbol ξ by unfold symbol; positivity)]
  unfold symbol
  rw [div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ξ]) (by positivity)

private theorem profile_decays {T c : ℝ} {a : ℝ³ → ℂ} {g : P → ℂ} (hT : 0 ≤ T)
    (ha : Decays T (a ∘ Prod.fst)) (hg : Decays T g) : Decays T (profile c a g) := by
  intro n
  obtain ⟨A,hA,ha'⟩ := ha n
  obtain ⟨B,hB,hg'⟩ := hg n
  refine ⟨A + ‖sourceFactor c‖ * (B*T), by positivity, fun ξ t ht ↦ ?_⟩
  let R := (1+‖ξ‖)^n
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let f (s : ℝ) := Complex.exp (-(rate c ξ * (s:ℂ))) * g (ξ,s)
  have hI : R * ‖∫ s in (0:ℝ)..t, f s‖ ≤ B*T := by
    have he : R = ‖(R:ℂ)‖ := (Complex.norm_real R).trans (Real.norm_of_nonneg hR) |>.symm
    calc
      _ = ‖(R:ℂ) * ∫ s in (0:ℝ)..t, f s‖ := by rw [norm_mul, ← he]
      _ ≤ _ := ?_
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (fun s hs ↦ ?_)).trans ?_
    · have hphase : ‖Complex.exp (-(rate c ξ * (s:ℂ)))‖ = 1 := by
        convert phase_rate_norm c (-s) ξ using 3
        push_cast
        ring
      rw [uIoc_of_le ht.1] at hs
      simp only [f, norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_of_nonneg hR]
      exact hg' ξ s ⟨hs.1.le,hs.2.trans ht.2⟩
    · rw [sub_zero, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hB
  change R * ‖profile c a g (ξ,t)‖ ≤ _
  rw [profile, norm_mul, phase_rate_norm, one_mul]
  change R * ‖a ξ + sourceFactor c * ∫ s in (0:ℝ)..t, f s‖ ≤ _
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hR).trans
  rw [mul_add, norm_mul, mul_left_comm R]
  exact add_le_add (ha' ξ t ht) (mul_le_mul_of_nonneg_left hI (norm_nonneg _))

private theorem profile_rapid {T c : ℝ} {a : ℝ³ → ℂ} {g : P → ℂ} (hT : 0 ≤ T)
    (has : ContDiff ℝ ∞ a) (hgs : ContDiff ℝ ∞ g)
    (ha : Decays T (a ∘ Prod.fst)) (hg : Rapid T g) : Rapid T (profile c a g) := by
  let G := profile c a g
  have hG := profile_smooth has hgs (c := c)
  intro r
  induction r with
  | zero =>
    exact profile_decays hT ha (by simpa only [iteratedDeriv_zero] using hg 0)
  | succ r ih =>
    have he (ξ : ℝ³) : (deriv fun s ↦ G (ξ,s)) =
        (fun s ↦ rate c ξ*G (ξ,s)) + (fun s ↦ sourceFactor c*g (ξ,s)) :=
      funext fun s ↦ (profile_hasDeriv hgs.continuous ξ s (c := c) (a := a)).deriv
    have hs (ξ : ℝ³) : ContDiff ℝ ∞ (fun s : ℝ ↦ (ξ,s)) := contDiff_const.prodMk contDiff_id
    have h₁ := ih.mul_frequency (b := rate c) (by positivity) (rate_bound c)
    have h₂ := (hg r).const_mul (sourceFactor c)
    have hjet (p : P) : iteratedDeriv (r+1) (fun s ↦ G (p.1,s)) p.2 =
        rate c p.1 * iteratedDeriv r (fun s ↦ G (p.1,s)) p.2 +
          sourceFactor c * iteratedDeriv r (fun s ↦ g (p.1,s)) p.2 := by
      rw [iteratedDeriv_succ', he, iteratedDeriv_add, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field]
      · exact (contDiff_const.mul (hG.comp (hs p.1))).contDiffAt.of_le (by simp)
      · exact (contDiff_const.mul (hgs.comp (hs p.1))).contDiffAt.of_le (by simp)
    change Decays T (fun p ↦ iteratedDeriv (r+1) (fun s ↦ G (p.1,s)) p.2)
    simp_rw [hjet]
    exact h₁.add h₂

private theorem decayWeight_integrable :
    Integrable (fun ξ : ℝ³ ↦ ((1+‖ξ‖)^4)⁻¹) := by
  have hh : (Module.finrank ℝ ℝ³ : ℝ) < 4 := by norm_num
  have he (ξ : ℝ³) : ((1+‖ξ‖)^4)⁻¹ = (1+‖ξ‖)^(-(4:ℝ)) := by
    rw [Real.rpow_neg (by positivity)]
    norm_num
  simpa only [he] using (integrable_one_add_norm (μ := volume) hh)

private theorem Decays.integrable_slice {T : ℝ} {g : P → ℂ} (hg : Decays T g)
    (hc : Continuous g) {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (fun ξ ↦ g (ξ,t)) := by
  obtain ⟨A,hA,h⟩ := hg 4
  refine (decayWeight_integrable.const_mul A).mono'
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans (h ξ t ht)

private theorem Decays.square_majorant {T : ℝ} {g : P → ℂ} (hg : Decays T g) :
    ∃ D : ℝ³ → ℝ, Integrable D ∧ ∀ ξ t, t ∈ Icc 0 T → ‖g (ξ,t)‖^2 ≤ D ξ := by
  obtain ⟨A,hA,h⟩ := hg 2
  refine ⟨fun ξ ↦ A^2 * ((1+‖ξ‖)^4)⁻¹, decayWeight_integrable.const_mul _, fun ξ t ht ↦ ?_⟩
  have hh := pow_le_pow_left₀ (show 0 ≤ (1+‖ξ‖)^2 * ‖g (ξ,t)‖ by positivity) (h ξ t ht) 2
  change ‖g (ξ,t)‖^2 ≤ A^2 * ((1+‖ξ‖)^4)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  convert hh using 1
  ring

private theorem free_of_rapid {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {a : ℝ³ → ℂ} {g : P → ℂ} (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (ha' : Decays T (a ∘ Prod.fst)) (hg' : Rapid T g) :
    ∃ W, IsSlabSobolev T W ∧ (∀ x, W x 0 = 𝓕⁻ a x) ∧
      IsSchrodingerSolution c T 0 0 (fun x t ↦ 𝓕⁻ (fun ξ ↦ g (ξ,t)) x) W := by
  apply free_of_spectral_majorants hc hT ha hg
  · exact ha'.integrable_slice (ha.continuous.comp continuous_fst) ⟨le_rfl,hT.le⟩
  · have hh : Decays T g := hg' 0
    exact fun _ ht ↦ hh.integrable_slice hg.continuous ht
  · intro k u
    have hh := (profile_rapid (c := c) hT.le ha hg ha' hg').bandJet (profile_smooth ha hg (c := c)) u
    exact (show Decays T (bandJet k u (profile c a g)) from hh 0).square_majorant

end GPFilament.Schrodinger

end
