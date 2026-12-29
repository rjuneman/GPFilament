/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Quadratic
public import GPFilament.Planar.QuadraticGround
public import GLSolvability.Proof.Profile.Estimates

/-! # Densities of the planar form on discs -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GPFilament

/-- The density of the energy norm `‖z‖²` of `𝓗_W` on the block of mode `k`, in the notation of `blockDensity`. -/
def blockEnergy (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv α r ^ 2 + deriv β r ^ 2 + ((k ^ 2 + 1) * (α r ^ 2 + β r ^ 2) - 4 * k * (α r * β r)) / r ^ 2
    + (α r ^ 2 + β r ^ 2) / (1 + r ^ 2) + w r ^ 2 * β r ^ 2) * r

/-- The form `p_R` of the paper on one block: the form on the disc of radius `R` without the boundary term of the modulus. -/
def discBlock (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (R : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..R, blockDensity w k α β r) - R * logDeriv w R * (α R ^ 2 + β R ^ 2)

/-- The measurement of the translation field on the block of mode one, with the weight `χ`. -/
def blockMoment (w χ : ℝ → ℝ) (α β : ℝ → ℝ) (R : ℝ) : ℝ := ∫ r in (0 : ℝ)..R, χ r * (w r / r * α r + deriv w r * β r) * r

namespace PlanarCoercivity

def mass (α β : ℝ → ℝ) (r : ℝ) : ℝ := α r ^ 2 + β r ^ 2

def flux (w α β : ℝ → ℝ) (r : ℝ) : ℝ := r * logDeriv w r * mass α β r

def phase (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((deriv α r - logDeriv w r * α r) ^ 2 + (deriv β r - logDeriv w r * β r) ^ 2 +
    ((k : ℝ) ^ 2 * mass α β r - 4 * (k : ℝ) * (α r * β r)) / r ^ 2 + 2 * w r ^ 2 * β r ^ 2) * r

theorem blockEnergy_nonneg (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ blockEnergy w k α β r := by
  have hang : 0 ≤ (((k : ℝ) ^ 2 + 1) * (α r ^ 2 + β r ^ 2) - 4 * (k : ℝ) * (α r * β r)) := by
    nlinarith [sq_nonneg ((k : ℝ) * α r - β r),sq_nonneg ((k : ℝ) * β r - α r)]
  unfold blockEnergy
  positivity

theorem energy_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {α β : ℝ → ℝ} (hD : IntervalIntegrable (blockDensity w k α β) volume 0 R)
    (hα : Continuous α) (hβ : Continuous β) : IntervalIntegrable (blockEnergy w k α β) volume 0 R := by
  let e (r : ℝ) := ((1 - w r ^ 2) * mass α β r + mass α β r / (1 + r ^ 2) - w r ^ 2 * β r ^ 2) * r
  have hwc : ContinuousOn w (Icc 0 R) := hw.continuousOn.mono Icc_subset_Ici_self
  have he : ContinuousOn e (Icc 0 R) := by
    dsimp [e,mass]
    fun_prop (discharger := intro r _; positivity)
  refine (hD.add (he.intervalIntegrable_of_Icc hR)).congr fun r _ ↦ ?_
  simp only [blockEnergy,blockDensity,e,mass]
  ring

theorem energy_mass {w : ℝ → ℝ} {k : ℕ} {α β : ℝ → ℝ} {r : ℝ} (hr : 1 ≤ r) :
    mass α β r / (2 * r) ≤ blockEnergy w k α β r := by
  have hr₀ : 0 < r := by linarith
  have hm : 0 ≤ mass α β r := by unfold mass; positivity
  have h1 : mass α β r / (2 * r) ≤ mass α β r / (1 + r ^ 2) * r := by
    calc
      _ = mass α β r / (2 * r ^ 2) * r := by field_simp
      _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg (r-1)]
  have hang : 0 ≤ (((k : ℝ) ^ 2 + 1) * (α r ^ 2 + β r ^ 2) - 4 * (k : ℝ) * (α r * β r)) / r ^ 2 := by
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [sq_nonneg ((k : ℝ) * α r - β r),sq_nonneg ((k : ℝ) * β r - α r)]
  refine h1.trans ?_
  unfold blockEnergy mass
  apply mul_le_mul_of_nonneg_right _ hr₀.le
  nlinarith [sq_nonneg (deriv α r), sq_nonneg (deriv β r), mul_nonneg (sq_nonneg (w r)) (sq_nonneg (β r))]

theorem phase_identity {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {r : ℝ} (hr : 0 < r) :
    blockDensity w k α β r = phase w k α β r + deriv (flux w α β) r := by
  have hwq : DifferentiableAt ℝ (logDeriv w) r :=
    ((hw.toGL.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp))
  have ha := (hα.differentiable (by simp) r).hasDerivAt
  have hb := (hβ.differentiable (by simp) r).hasDerivAt
  have hd := ((hasDerivAt_id' r).fun_mul hwq.hasDerivAt).fun_mul ((ha.pow 2).fun_add (hb.pow 2))
  change HasDerivAt (flux w α β) _ r at hd
  rw [hd.deriv]
  unfold blockDensity phase mass
  have hq : deriv (logDeriv w) r = _ := hw.toGL.deriv_logDeriv_eq hr
  rw [hq]
  simp only [logDeriv_apply, Pi.pow_apply]
  field_simp [hr.ne', (hw.pos hr).ne']
  ring

theorem phase_integral {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} {a R : ℝ}
    (ha : 0 < a) (hR : a ≤ R) {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) :
    IntervalIntegrable (phase w k α β) volume a R ∧
      (∫ r in a..R, blockDensity w k α β r) = (∫ r in a..R, phase w k α β r) + flux w α β R - flux w α β a := by
  have hsub : Icc a R ⊆ Ioi 0 := fun _ hr ↦ ha.trans_le hr.1
  have hwc := hw.toGL.continuousOn.mono (hsub.trans Ioi_subset_Ici_self)
  have hq := hw.toGL.contDiffOn_logDeriv.mono hsub
  have hC' (r) (hr : r ∈ Icc a R) : ContDiffAt ℝ 1 (flux w α β) r :=
    (contDiffAt_id.mul ((hw.toGL.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds (hsub hr))).of_le (by simp))).mul
      ((hα.contDiffAt.pow 2).add (hβ.contDiffAt.pow 2))
  have hdC : ContinuousOn (deriv (flux w α β)) (Icc a R) := fun r hr ↦
    ((hC' r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hp : IntervalIntegrable (phase w k α β) volume a R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR
    have hα' := hα.continuous_deriv_one.continuousOn (s := Icc a R)
    have hβ' := hβ.continuous_deriv_one.continuousOn (s := Icc a R)
    have hα₀ := hα.continuous.continuousOn (s := Icc a R)
    have hβ₀ := hβ.continuous.continuousOn (s := Icc a R)
    have hq' : ContinuousOn (logDeriv w) (Icc a R) := hq.continuousOn
    unfold phase mass
    fun_prop (discharger := intro r hr; exact pow_ne_zero _ (hsub hr).ne')
  have hd : IntervalIntegrable (deriv (flux w α β)) volume a R := hdC.intervalIntegrable_of_Icc hR
  refine ⟨hp,?_⟩
  calc
    _ = ∫ r in a..R, (phase w k α β r + deriv (flux w α β) r) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hR]
      exact fun _ hr ↦ phase_identity hw k hα hβ (hsub hr)
    _ = _ := by
      rw [intervalIntegral.integral_add hp hd, intervalIntegral.integral_deriv_eq_sub _ hd]
      · ring
      · rw [uIcc_of_le hR]
        exact fun r hr ↦ (hC' r hr).differentiableAt (by simp)

end PlanarCoercivity
end GPFilament
