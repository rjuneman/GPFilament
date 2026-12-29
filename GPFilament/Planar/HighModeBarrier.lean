/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.HighModeWeights
import GLSolvability.Proof.Profile.Monotone

/-! # Supersolutions for the high modes -/

@[expose] public section

open Set
open scoped Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.HighMode

/-- The diagonal coefficient of the system scaled by the squared radius. -/
def diagonal (w : ℝ → ℝ) (k : ℝ) (i : Fin 2) (r : ℝ) : ℝ :=
  if i = 0 then k ^ 2 else k ^ 2 + 2 * w r ^ 2 * r ^ 2

theorem sq_le_diagonal (w : ℝ → ℝ) (k : ℝ) (i : Fin 2) (r : ℝ) :
    k ^ 2 ≤ diagonal w k i r := by
  unfold diagonal
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (by positivity)

/-- One row of the scaled cooperative system, after changing the sign of the second mode. -/
def row (w : ℝ → ℝ) (k : ℝ) (u : Fin 2 → ℝ → ℝ) (i : Fin 2) (r : ℝ) : ℝ :=
  diffusion w (u i) r - diagonal w k i r * u i r + 2 * k * u i.rev r

theorem row_add {w : ℝ → ℝ} {k : ℝ} {u v : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, Smooth (u i)) (hv : ∀ i, Smooth (v i)) (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    row w k (u + v) i r = row w k u i r + row w k v i r := by
  simp only [row, Pi.add_apply, diffusion_add (hu i) (hv i) hr]
  ring

theorem row_const_mul {w : ℝ → ℝ} {k : ℝ} {u : Fin 2 → ℝ → ℝ}
    (c : ℝ) (hu : ∀ i, Smooth (u i)) (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    row w k (fun j s => c * u j s) i r = c * row w k u i r := by
  simp only [row, diffusion_const_mul c (hu i) hr]
  ring

/-- The two comparison weights for the high angular modes. -/
def barrier (a p q : ℝ) : Fin 2 → ℝ → ℝ :=
  ![weight p, damping a * weight p + weight q]

theorem barrier_smooth {a : ℝ} (ha : 0 ≤ a) (p q : ℝ) (i : Fin 2) :
    Smooth (barrier a p q i) := by
  fin_cases i
  · exact (weight_bounds p).smooth
  · exact ContDiffOn.add ((damping_bounds ha).mul (weight_bounds p)).smooth (weight_bounds q).smooth

theorem barrier_pos {a : ℝ} (ha : 0 ≤ a) (p q : ℝ) (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    0 < barrier a p q i r := by
  fin_cases i
  · exact (weight_bounds p).pos r hr
  · exact add_pos (((damping_bounds ha).mul (weight_bounds p)).pos r hr)
      ((weight_bounds q).pos r hr)

/-- A common perturbation weight controlling the two endpoint growth conditions. -/
def endWeight (r : ℝ) : ℝ := r ^ (-2 : ℝ) + r ^ (4 : ℝ)

theorem endWeight_smooth : Smooth endWeight :=
  ContDiffOn.add (power_bounds (-2)).smooth (power_bounds 4).smooth

theorem endWeight_pos {r : ℝ} (hr : 0 < r) : 0 < endWeight r :=
  add_pos ((power_bounds (-2)).pos r hr) ((power_bounds 4).pos r hr)

private theorem endWeight_row {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℝ}
    (hk : 24 + 2 * k ≤ k ^ 2) (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    row w k (fun _ => endWeight) i r ≤ 0 := by
  have hn := diffusion_le hw (power_bounds (-2)) hr
  have hp := diffusion_le hw (power_bounds 4) hr
  norm_num at hn hp
  have hd : diffusion w endWeight r ≤ 24 * endWeight r := by
    change diffusion w ((fun s : ℝ => s ^ (-2 : ℝ)) + (fun s : ℝ => s ^ (4 : ℝ))) r ≤ _
    rw [diffusion_add (power_bounds (-2)).smooth (power_bounds 4).smooth hr]
    change diffusion w (fun s : ℝ => s ^ (-2 : ℝ)) r +
      diffusion w (fun s : ℝ => s ^ (4 : ℝ)) r ≤ 24 * (r ^ (-2 : ℝ) + r ^ (4 : ℝ))
    norm_num
    linarith [inv_nonneg.mpr (sq_nonneg r)]
  have he := (endWeight_pos hr).le
  have hdiag := mul_le_mul_of_nonneg_right (sq_le_diagonal w k i r) he
  have hmul := mul_le_mul_of_nonneg_right hk he
  unfold row
  linarith

private theorem profile_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    w 1 ^ 2 * r ^ 2 ≤ w r ^ 2 * r ^ 2 + w 1 ^ 2 := by
  by_cases h : 1 ≤ r
  · have hm := hw.toGL.strictMonoOn.monotoneOn (show (1 : ℝ) ∈ Ici 0 by norm_num) hr.le h
    have hs := pow_le_pow_left₀ (hw.pos zero_lt_one).le hm 2
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg r)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have hs : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_ge h))]
    calc
      _ ≤ w 1 ^ 2 * 1 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ ≤ _ := by have := mul_nonneg (sq_nonneg (w r)) (sq_nonneg r); linarith

private def slope (s : ℝ) : ℝ := 1 + |s - 1|

private def curvature (s : ℝ) : ℝ := 2 * |s - 1| + |(s - 1) * (s - 2)|

/-- Uniform supersolution inequalities for the main and endpoint weights. -/
theorem exists_barrier_rows {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hq : q ≤ p) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      8 ≤ (k : ℝ) ∧ ∀ r > 0,
        row w k (barrier (w 1 ^ 2 / k) p q) 0 r ≤ -(k : ℝ) ^ 2 / 2 * weight p r ∧
        row w k (barrier (w 1 ^ 2 / k) p q) 1 r ≤ -(1 + w 1 ^ 2 * r ^ 2) * weight q r ∧
        ∀ i, row w k (fun _ => endWeight) i r ≤ 0 := by
  let ω := w 1 ^ 2
  let Bp := curvature p + 3 * slope p
  let Bq := curvature q + 3 * slope q
  let Bd := 10 + 2 * 2 * slope p + curvature p + 3 * (2 + slope p)
  have hω : 0 ≤ ω := sq_nonneg _
  have hBp : 0 ≤ Bp := by unfold Bp curvature slope; positivity
  have hBq : 0 ≤ Bq := by unfold Bq curvature slope; positivity
  have hBd : 0 ≤ Bd := by unfold Bd curvature slope; positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (24 + Bp + Bq + Bd + 3 * ω)
  refine ⟨K, fun k hk => ?_⟩
  have hk₀ := hK.trans (show (K : ℝ) ≤ k by exact_mod_cast hk)
  have hk₂₄ : 24 ≤ (k : ℝ) := by linarith
  have hk₈ : 8 ≤ (k : ℝ) := by linarith
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk₁₂ : 12 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hkpos.le (show 0 ≤ (k : ℝ) - 12 by linarith)]
  refine ⟨hk₈, fun r hr => ?_⟩
  let a := ω / (k : ℝ)
  let U := weight p
  let W := weight q
  let T := damping a * U
  have ha : 0 ≤ a := div_nonneg hω hkpos.le
  have hU : 0 ≤ U r := ((weight_bounds p).pos r hr).le
  have hW : 0 ≤ W r := ((weight_bounds q).pos r hr).le
  have hT : 0 ≤ T r := (((damping_bounds ha).mul (weight_bounds p)).pos r hr).le
  have hDU : diffusion w U r ≤ Bp * U r := diffusion_le hw (weight_bounds p) hr
  have hDW : diffusion w W r ≤ Bq * W r := diffusion_le hw (weight_bounds q) hr
  have hDT : diffusion w T r ≤ Bd * T r :=
    diffusion_le hw ((damping_bounds ha).mul (weight_bounds p)) hr
  have hWU : W r ≤ U r := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + r) (sub_le_sub_right hq 1)) hr.le
  have hTU : T r ≤ U r := by
    have hden : 1 ≤ 1 + a * r ^ 2 := le_add_of_nonneg_right (by positivity)
    exact mul_le_of_le_one_left hU (inv_le_one_of_one_le₀ hden)
  have hT_eq : 2 * (k : ℝ) * U r = (2 * (k : ℝ) + 2 * ω * r ^ 2) * T r := by
    have hden : 0 < 1 + a * r ^ 2 := by positivity
    change _ = _ * ((1 + a * r ^ 2)⁻¹ * U r)
    field_simp [hden.ne']
    dsimp [a]
    field_simp [hkpos.ne']
  have hm := profile_mass hw hr
  refine ⟨?_, ?_, fun i => endWeight_row hw (k := (k : ℝ)) (by linarith) i hr⟩
  · change diffusion w U r - (k : ℝ) ^ 2 * U r + 2 * (k : ℝ) * (T r + W r) ≤ _
    have hcoupl := mul_le_mul_of_nonneg_left (add_le_add hTU hWU) (show 0 ≤ 2 * (k : ℝ) by positivity)
    have hcoef := mul_le_mul_of_nonneg_right
      (show Bp + 4 * (k : ℝ) ≤ (k : ℝ) ^ 2 / 2 by linarith) hU
    linarith
  · change diffusion w (T + W) r - ((k : ℝ) ^ 2 + 2 * w r ^ 2 * r ^ 2) *
        (T r + W r) + 2 * (k : ℝ) * U r ≤ _
    rw [diffusion_add ((damping_bounds ha).mul (weight_bounds p)).smooth
      (weight_bounds q).smooth hr, hT_eq]
    have ht := mul_nonpos_of_nonpos_of_nonneg
      (show Bd - (k : ℝ) ^ 2 - 2 * w r ^ 2 * r ^ 2 + (2 * (k : ℝ) + 2 * ω * r ^ 2) ≤ 0 by
        change ω * r ^ 2 ≤ w r ^ 2 * r ^ 2 + ω at hm
        linarith) hT
    have hmass₀ : 0 ≤ w r ^ 2 * r ^ 2 := by positivity
    have hw' := mul_le_mul_of_nonneg_right
      (show Bq - (k : ℝ) ^ 2 - 2 * w r ^ 2 * r ^ 2 ≤ -(1 + ω * r ^ 2) by
        change ω * r ^ 2 ≤ w r ^ 2 * r ^ 2 + ω at hm
        linarith) hW
    linarith

end GPFilament.HighMode
