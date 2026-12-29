/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Fields
public import GPFilament.Planar.Angular
public import GPFilament.Planar.CoreEstimate
public import GPFilament.Planar.Radial
public import GPFilament.Planar.ModeCorrections
public import GPFilament.Planar.ModeSum
import GLSolvability.Proof.HigherModes.Symplectic
import GPFilament.Planar.Zero
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation

/-! # Finite-rank corrections of the planar inverse -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The Fourier type determined by the two-element index of a mode. -/
def modeTypeOfFin (l : Fin 2) : ModeType := if l = 0 then .one else .two

private theorem modeTypeOfFin_bijective : Function.Bijective modeTypeOfFin := by
  refine ⟨?_, ?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [modeTypeOfFin]
  · intro l
    cases l
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private def modeTypeFin : ModeType ≃ Fin 2 := (Equiv.ofBijective _ modeTypeOfFin_bijective).symm

private theorem modeTypeOfFin_modeTypeFin (l : ModeType) : modeTypeOfFin (modeTypeFin l) = l :=
  (Equiv.ofBijective _ modeTypeOfFin_bijective).apply_symm_apply l

/-- Smooth homogeneous corrections and their densities, indexed by the modes from two through `p`. -/
theorem exists_indexed_growth_corrections {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) :
    ∃ (z z' : Fin (p - 1) → Fin 4 → ℝ → ℝ²) (Z κ : Fin (p - 1) × Fin 2 → ℝ² → ℂ),
      (∀ j : Fin (p - 1), IsHighModeBasis w ((j : ℕ) + 2) (z j) (z' j) ∧ IsSymplecticBasis w (z j) (z' j) 1) ∧
      ∀ i, ContDiff ℝ ∞ (Z i) ∧ (∀ y, linearizedOp w (Z i) y = 0) ∧ LocallyIntegrable (κ i) ∧
        (∀ y : ℝ², y ≠ 0 → psi w (Z i) y =
          modeLift ((i.1 : ℕ) + 2) (modeTypeOfFin i.2) (modeOrientation (modeTypeOfFin i.2) ∘ z i.1 1) y) ∧
        κ i = growthDensity w ((i.1 : ℕ) + 2) (modeTypeOfFin i.2)
          (modeOrientation (modeTypeOfFin i.2) ∘ z i.1 0) := by
  choose z z' hz hs using fun j : Fin (p - 1) =>
    hw.toGL.exists_highMode_symplecticBasis (show 2 ≤ (j : ℕ) + 2 by omega)
  choose Z hZ hL hlift using fun i : Fin (p - 1) × Fin 2 =>
    exists_growth_field hw (show 2 ≤ (i.1 : ℕ) + 2 by omega) (hz i.1) (modeTypeOfFin i.2)
  let κ (i : Fin (p - 1) × Fin 2) :=
    growthDensity w ((i.1 : ℕ) + 2) (modeTypeOfFin i.2) (modeOrientation (modeTypeOfFin i.2) ∘ z i.1 0)
  refine ⟨z, z', Z, κ, fun j => ⟨hz j, hs j⟩, fun i => ⟨hZ i, hL i, ?_, hlift i, rfl⟩⟩
  let L := modeOrientation (modeTypeOfFin i.2)
  have hc : ContinuousOn (z i.1 0) (Ioi 0) := fun r hr => ((hz i.1).1 0 r hr).1.continuousAt.continuousWithinAt
  obtain ⟨C, _, hC⟩ := (hz i.1).2.2
  have hC₀ : 0 ≤ C := by
    have hc₀ := (abs_nonneg _).trans (hC 1 (by norm_num)).1.1
    simpa using hc₀
  refine growthDensity_locallyIntegrable hw _ _ (L.continuous.comp_continuousOn hc)
    (show 0 ≤ 2 * C by positivity) (fun r hr => ?_)
  rw [Function.comp_apply, norm_modeOrientation]
  have h₀ := (hC r (by linarith)).1.1
  have h₁ := (hC r (by linarith)).1.2.1
  have hp₀ : r ^ (-(((i.1 : ℕ) + 2 : ℕ) : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hr.le (by omega)
  have hp₁ : r ^ (-(((i.1 : ℕ) + 2 : ℕ) : ℤ) - 2) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hr.le (by omega)
  refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
  linarith [mul_le_of_le_one_right hC₀ hp₀, mul_le_of_le_one_right hC₀ hp₁]

/-- The finite family of smooth correction fields, with no fields for `p ≤ 1`. -/
theorem exists_growth_corrections {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) :
    ∃ (N : ℕ) (Z κ : Fin N → ℝ² → ℂ), (p ≤ 1 → N = 0) ∧
      ∀ i, ContDiff ℝ ∞ (Z i) ∧ (∀ y, linearizedOp w (Z i) y = 0) ∧ LocallyIntegrable (κ i) := by
  obtain ⟨_, _, Z, κ, _, hZ⟩ := exists_indexed_growth_corrections hw p
  let N := Fintype.card (Fin (p - 1) × Fin 2)
  let e := (Fintype.equivFin (Fin (p - 1) × Fin 2)).symm
  refine ⟨N, Z ∘ e, κ ∘ e, ?_, fun i => ?_⟩
  · intro hp
    simp [N, Nat.sub_eq_zero_of_le hp]
  · obtain ⟨h₁, h₂, h₃, _⟩ := hZ (e i)
    exact ⟨h₁, h₂, h₃⟩

private theorem sum_growth_mode {p k : ℕ} (l : ModeType) {V : Fin (p - 1) × Fin 2 → ℝ²}
    (hk : 2 ≤ k) (hkp : k ≤ p) :
    (∑ i : Fin (p - 1) × Fin 2, if k = (i.1 : ℕ) + 2 ∧ l = modeTypeOfFin i.2 then V i else 0) =
      V (⟨k - 2, by omega⟩, modeTypeFin l) := by
  let j : Fin (p - 1) × Fin 2 := (⟨k - 2, by omega⟩, modeTypeFin l)
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left]
    exact ⟨by dsimp [j]; omega, (modeTypeOfFin_modeTypeFin l).symm⟩
  · intro i _ hi
    refine ite_eq_right fun h => hi ?_
    apply Prod.ext
    · apply Fin.ext
      dsimp [j]
      omega
    · exact modeTypeOfFin_bijective.injective (h.2.symm.trans (modeTypeOfFin_modeTypeFin l).symm)
  · simp

private theorem sum_growth_mode_of_outside {p k : ℕ} (l : ModeType) {V : Fin (p - 1) × Fin 2 → ℝ²}
    (hk : k < 2 ∨ p < k) :
    (∑ i : Fin (p - 1) × Fin 2, if k = (i.1 : ℕ) + 2 ∧ l = modeTypeOfFin i.2 then V i else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.1.isLt
  exact ite_eq_right (by omega)

private theorem mono_modeWeight {s t r : ℝ} (hr : 0 < r) (hst : s ≤ t) : modeWeight s r ≤ modeWeight t r :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hst) (sq_nonneg _)

private theorem le_modeWeight {s r : ℝ} (hr : 0 < r) : (1 + r) ^ s ≤ modeWeight s r := by
  have hl := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
  exact le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) (by nlinarith)

private theorem log_le_modeWeight {s r : ℝ} (hr : 0 < r) :
    (1 + r) ^ s * (1 + Real.log (1 + r)) ≤ modeWeight s r :=
  mul_le_mul_of_nonneg_left (by nlinarith [Real.log_nonneg (show 1 ≤ 1 + r by linarith)])
    (Real.rpow_nonneg (by positivity) _)

private theorem zero_mode_weight_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hp : 0 ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {h φ : ℝ² → ℂ} {A : ℝ}, IsModeSource p q A (modeZeroCoeff (psi w h)) →
      ContDiff ℝ ∞ φ → (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∃ a : ℝ, ∀ r > 0, |modeZeroCoeff (psi w φ) r 0 - a| ≤ B * A * modeWeight p r ∧
        |modeZeroCoeff (psi w φ) r 1| ≤ B * A * modeWeight (max q (p - 2)) r := by
  obtain ⟨B, hB⟩ := zero_green hw (q := q) hp
  refine ⟨max B 0, le_max_right .., fun {h φ A} hf hφ he hlo => ?_⟩
  have hu := isRegularMode_planarModeCoeff hw hφ he hlo 0 .one
  simp only [planarModeCoeff, ite_true] at hu
  obtain ⟨a, ha⟩ := hB hf hu
  refine ⟨a, fun r hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := ha r hr
  have hA := hf.nonneg
  have hBA := mul_le_mul_of_nonneg_right (le_max_left B 0) hA
  have hpos : 0 ≤ max B 0 * A := by positivity
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hBA (by positivity)),
    h₂.trans ((mul_le_mul_of_nonneg_right hBA (by positivity)).trans (mul_le_mul_of_nonneg_left
      ((le_modeWeight hr).trans (mono_modeWeight hr (le_max_left ..))) hpos))⟩

private theorem translation_mode_weight_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ p) (l : ModeType) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {h φ : ℝ² → ℂ} {A : ℝ}, IsModeSource p q A (modeCoeff (psi w h) 1 l) →
      Continuous h → HasCompactSupport h → (1 ≤ p ∨ SatisfiesOrthogonality w h) →
      ContDiff ℝ ∞ φ → (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∃ c : ℝ, ∀ r > 0, let v := modeCoeff (psi w φ) 1 l r - c • modeOrientation l (translationSol w r)
        |v 0| ≤ B * A * modeWeight p r ∧ |v 1| ≤ B * A * modeWeight (max q (p - 2)) r := by
  obtain ⟨B, hB⟩ := exists_planar_translation_bound hw hp hq l
  refine ⟨max B 0, le_max_right .., fun {h φ A} hf hh hhc ho hφ he hlo => ?_⟩
  obtain ⟨c, hc⟩ := hB hf hh hhc ho hφ he hlo
  refine ⟨c, fun r hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := hc r hr
  have hA := hf.nonneg
  have hBA := mul_le_mul_of_nonneg_right (le_max_left B 0) hA
  have hpos : 0 ≤ max B 0 * A := by positivity
  have hlog := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_right hBA (by positivity)).trans
    (mul_le_mul_of_nonneg_left (log_le_modeWeight hr) hpos)),
    h₂.trans ((mul_le_mul_of_nonneg_right hBA (by positivity)).trans
      (mul_le_mul_of_nonneg_left (log_le_modeWeight hr) hpos))⟩

private theorem higher_mode_weight_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {p k : ℕ} (hk : 2 ≤ k)
    {z z' : Fin (p - 1) → Fin 4 → ℝ → ℝ²} {q : ℝ} (hq : q ≤ p)
    (hz : ∀ i : Fin (p - 1), IsHighModeBasis w ((i : ℕ) + 2) (z i) (z' i) ∧ IsSymplecticBasis w (z i) (z' i) 1)
    (l : ModeType) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {h φ : ℝ² → ℂ} {A : ℝ}, IsModeSource p q A (modeCoeff (psi w h) k l) →
      ContDiff ℝ ∞ φ → (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∀ r > 0, let v := modeCoeff (psi w φ) k l r - (if hkp : k ≤ p then
        let j : Fin (p - 1) := ⟨k - 2, by omega⟩
        growthCoeff w (modeOrientation l ∘ z j 0) (modeCoeff (psi w h) k l) • modeOrientation l (z j 1 r)
        else 0)
      |v 0| ≤ B * A * modeWeight p r ∧ |v 1| ≤ B * A * modeWeight (max q (p - 2)) r := by
  have haux {u u' : Fin 4 → ℝ → ℝ²} (hu : IsHighModeBasis w k u u') (hs : IsSymplecticBasis w u u' 1) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ {h φ : ℝ² → ℂ} {A : ℝ}, IsModeSource p q A (modeCoeff (psi w h) k l) →
        ContDiff ℝ ∞ φ → (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
        ∀ r > 0, let v := modeCoeff (psi w φ) k l r -
          (if (k : ℝ) ≤ p then growthCoeff w (modeOrientation l ∘ u 0) (modeCoeff (psi w h) k l) else 0) •
          modeOrientation l (u 1 r)
        |v 0| ≤ B * A * modeWeight p r ∧ |v 1| ≤ B * A * modeWeight (max q (p - 2)) r := by
    obtain ⟨B, hB⟩ := exists_planar_fixed_mode_bound hw hk hu hs (Nat.cast_nonneg p) hq l
    refine ⟨max B 0, le_max_right .., fun {h φ A} hf hφ he hlo r hr => ?_⟩
    obtain ⟨h₁, h₂⟩ := hB hf hφ he hlo r hr
    have hA := hf.nonneg
    have hBA := mul_le_mul_of_nonneg_right (le_max_left B 0) hA
    have hpos : 0 ≤ max B 0 * A := by positivity
    have hlog := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
    exact ⟨h₁.trans ((mul_le_mul_of_nonneg_right hBA (by positivity)).trans
      (mul_le_mul_of_nonneg_left (log_le_modeWeight hr) hpos)),
      h₂.trans ((mul_le_mul_of_nonneg_right hBA (by positivity)).trans
        (mul_le_mul_of_nonneg_left (log_le_modeWeight hr) hpos))⟩
  by_cases hkp : k ≤ p
  · let j : Fin (p - 1) := ⟨k - 2, by omega⟩
    have hj : (j : ℕ) + 2 = k := by dsimp [j]; omega
    have hu := (hz j).1
    rw [hj] at hu
    simpa [hkp, show (k : ℝ) ≤ p by exact_mod_cast hkp, j] using haux hu (hz j).2
  · obtain ⟨u, u', hu, hu'⟩ := hw.toGL.exists_highMode_symplecticBasis hk
    have hkp' : ¬(k : ℝ) ≤ p := by exact_mod_cast hkp
    simpa [hkp, hkp'] using haux hu hu'

private theorem exists_corrected_block_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {p : ℕ}
    {z z' : Fin (p - 1) → Fin 4 → ℝ → ℝ²} {Z κ : Fin (p - 1) × Fin 2 → ℝ² → ℂ}
    (hz : ∀ i : Fin (p - 1), IsHighModeBasis w ((i : ℕ) + 2) (z i) (z' i) ∧ IsSymplecticBasis w (z i) (z' i) 1)
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (hκ : ∀ i, LocallyIntegrable (κ i))
    (hZd : ∀ i x, x ≠ 0 → psi w (Z i) x = modeLift ((i.1 : ℕ) + 2) (modeTypeOfFin i.2)
      (modeOrientation (modeTypeOfFin i.2) ∘ z i.1 1) x)
    (hκd : ∀ i, κ i = growthDensity w ((i.1 : ℕ) + 2) (modeTypeOfFin i.2)
      (modeOrientation (modeTypeOfFin i.2) ∘ z i.1 0))
    {q : ℝ} (hq : q ≤ p) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h φ : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → HasOrder w n A (p - 2) q 0 h →
      (1 ≤ p ∨ SatisfiesOrthogonality w h) → ContDiff ℝ ∞ φ →
      (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∃ a b₁ b₂ : ℝ, ∀ (k : ℕ) (l : ModeType) r, 0 < r →
        let b : ℝ² := b₁ • EuclideanSpace.single 1 1 - b₂ • EuclideanSpace.single 0 1
        let u := fun x => φ x - ∑ i, (∫ y, ⟪κ i y, h y⟫_ℝ) • Z i x - kernelField w a b x
        let B := C * A / (max 1 (k : ℝ)) ^ n * (1 + k)
        |planarModeCoeff (psi w u) k l r 0| ≤ B * modeWeight p r ∧
        |planarModeCoeff (psi w u) k l r 1| ≤ B * modeWeight (max q (p - 2)) r := by
  classical
  obtain ⟨D, hD, hD'⟩ := exists_planar_mode_source hw n
  obtain ⟨K₀, Ch, hCh, hhigh⟩ := exists_planar_high_tail_bound hw hq n
  let K := max K₀ (p + 2)
  have hp := Nat.cast_nonneg (α := ℝ) p
  obtain ⟨Bz, hBz, hzero⟩ := zero_mode_weight_bound hw (q := q) hp
  obtain ⟨B₁, hB₁, hone⟩ := translation_mode_weight_bound hw hp hq .one
  obtain ⟨B₂, hB₂, htwo⟩ := translation_mode_weight_bound hw hp hq .two
  let I := {i : Fin K // 2 ≤ (i : ℕ)}
  choose G hG hfixed using fun i : I × Fin 2 => higher_mode_weight_bound hw i.1.2 hq hz (modeTypeOfFin i.2)
  let M := (Bz + B₁ + B₂ + ∑ i, G i) * D
  let C := max Ch M
  have hsum : 0 ≤ ∑ i, G i := Finset.sum_nonneg fun i _ => hG i
  have hC : 0 ≤ C := hCh.trans (le_max_left ..)
  refine ⟨C, hC, fun {h φ A} hh hhc ho hort hφ he hlo => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hs (k : ℕ) (l : ModeType) := hD' hh hhc ho k l
  have hs₀ : IsModeSource p q (D * A) (modeZeroCoeff (psi w h)) := by simpa [planarModeCoeff] using hs 0 .one
  have hs₁ (l : ModeType) : IsModeSource p q (D * A) (modeCoeff (psi w h) 1 l) := by simpa [planarModeCoeff] using hs 1 l
  have hort' : (1 : ℝ) ≤ p ∨ SatisfiesOrthogonality w h := hort.imp_left (by exact_mod_cast ·)
  obtain ⟨a, ha⟩ := hzero hs₀ hφ he hlo
  obtain ⟨b₁, hb₁⟩ := hone (hs₁ .one) hh.continuous hhc hort' hφ he hlo
  obtain ⟨b₂, hb₂⟩ := htwo (hs₁ .two) hh.continuous hhc hort' hφ he hlo
  let b : ℝ² := b₁ • EuclideanSpace.single (1 : Fin 2) 1 - b₂ • EuclideanSpace.single (0 : Fin 2) 1
  let c (i : Fin (p - 1) × Fin 2) := ∫ y, ⟪κ i y, h y⟫_ℝ
  let P (x : ℝ²) := ∑ i, c i • Z i x
  let V := kernelField w a b
  have hP : ContDiff ℝ ∞ P := ContDiff.sum (fun i _ => (hZ i).const_smul (c i))
  have hV : ContDiff ℝ ∞ V := by
    unfold V kernelField
    exact (contDiff_const.mul (contDiff_const.mul hw.toGL.contDiff_vortex)).add
      ((hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)
  have hcoeff i : c i = growthCoeff w (modeOrientation (modeTypeOfFin i.2) ∘ z i.1 0)
      (modeCoeff (psi w h) ((i.1 : ℕ) + 2) (modeTypeOfFin i.2)) := by
    have hi := integrable_inner_of_compactSupport (hκ i) hh.continuous hhc
    rw [hκd i] at hi
    dsimp [c]
    rw [hκd i]
    exact integral_growthDensity hw _ _ hh.continuous hi
  have hPmode k l r (hr : 0 < r) := planarModeCoeff_psi_growth_sum hw hZ (fun i => by omega) hZd c hr k l
  have hVmode k l r (hr : 0 < r) := planarModeCoeff_kernelField hw a b₁ b₂ hr k l
  refine ⟨a, b₁, b₂, fun k l r hr => ?_⟩
  change |planarModeCoeff (psi w ((φ - P) - V)) k l r 0| ≤ _ ∧
    |planarModeCoeff (psi w ((φ - P) - V)) k l r 1| ≤ _
  rw [planarModeCoeff_psi_sub (f := φ - P) (g := V) hw (hφ.sub hP) hV hr k l,
    planarModeCoeff_psi_sub (f := φ) (g := P) hw hφ hP hr k l,
    show planarModeCoeff (psi w P) k l r = _ from hPmode k l r hr,
    show planarModeCoeff (psi w V) k l r = _ from hVmode k l r hr]
  have hfac (B : ℝ) (hB : B ≤ Bz + B₁ + B₂ + ∑ i, G i) :
      B * (D * A / (max 1 (k : ℝ)) ^ n) ≤ C * A / (max 1 (k : ℝ)) ^ n * (1 + k) := by
    have hBM : B * D ≤ M := mul_le_mul_of_nonneg_right hB hD
    have hb' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hBM.trans (le_max_right Ch M)) hA)
      (by positivity : 0 ≤ (max 1 (k : ℝ)) ^ n)
    have hm : 1 ≤ 1 + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    exact (show B * (D * A / (max 1 (k : ℝ)) ^ n) = B * D * A / (max 1 (k : ℝ)) ^ n by ring).trans_le
      (hb'.trans (le_mul_of_one_le_right (by positivity) hm))
  have hwgt (s : ℝ) : 0 ≤ modeWeight s r := by unfold modeWeight; positivity
  rcases k with _ | k
  · rw [sum_growth_mode_of_outside l (Or.inl (by omega))]
    simp only [planarModeCoeff, ite_true, Nat.zero_ne_one, false_and, ite_false, add_zero, sub_zero, PiLp.sub_apply]
    obtain ⟨h₁, h₂⟩ := ha r hr
    have hle := hfac Bz (by linarith)
    have hle' : Bz * (D * A) ≤ C * A / (max 1 ((0 : ℕ) : ℝ)) ^ n * (1 + ((0 : ℕ) : ℝ)) := by
      simpa only [Nat.cast_zero, max_eq_left zero_le_one, one_pow, div_one] using hle
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hle' (hwgt p)), by
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using
        h₂.trans (mul_le_mul_of_nonneg_right hle' (hwgt _))⟩
  · rcases k with _ | k
    · rw [sum_growth_mode_of_outside l (Or.inl (by omega))]
      cases l
      · have hle : B₁ * (D * A) ≤ C * A * (1 + 1) := by
          simpa [Nat.zero_add] using hfac B₁ (by linarith)
        obtain ⟨h₁, h₂⟩ := hb₁ r hr
        simpa [planarModeCoeff, modeOrientation] using
          And.intro (h₁.trans (mul_le_mul_of_nonneg_right hle (hwgt p))) (h₂.trans (mul_le_mul_of_nonneg_right hle (hwgt _)))
      · have hle : B₂ * (D * A) ≤ C * A * (1 + 1) := by
          simpa [Nat.zero_add] using hfac B₂ (by linarith)
        obtain ⟨h₁, h₂⟩ := hb₂ r hr
        simpa [planarModeCoeff] using
          And.intro (h₁.trans (mul_le_mul_of_nonneg_right hle (hwgt p))) (h₂.trans (mul_le_mul_of_nonneg_right hle (hwgt _)))
    · let j := k + 1 + 1
      have hj₀ : j ≠ 0 := by omega
      have hj₁ : j ≠ 1 := by omega
      have hj₂ : 2 ≤ j := by omega
      have hkernel : ((if j = 0 then !₂[a, (0 : ℝ)] else 0) +
          (if j = 1 ∧ l = .one then b₁ • translationSol w r else 0) +
          (if j = 1 ∧ l = .two then b₂ • modeOrientation .two (translationSol w r) else 0)) = 0 := by simp [hj₀, hj₁]
      change |(planarModeCoeff (psi w φ) j l r - _ - _) 0| ≤ _ ∧
        |(planarModeCoeff (psi w φ) j l r - _ - _) 1| ≤ _
      rw [hkernel, sub_zero]
      by_cases hjK : K ≤ j
      · have hjp : p < j := by have := le_max_right K₀ (p + 2); change _ ≤ K at this; omega
        rw [sum_growth_mode_of_outside l (Or.inr hjp), sub_zero]
        obtain ⟨h₁, h₂⟩ := hhigh hh hhc ho hφ he hlo j ((le_max_left ..).trans hjK) l r hr
        have hle : Ch * A / (max 1 (j : ℝ)) ^ n ≤ C * A / (max 1 (j : ℝ)) ^ n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hA) (by positivity)
        have hmul : 1 ≤ 1 + (j : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
        have hCj : 0 ≤ C * A / (max 1 (j : ℝ)) ^ n := by positivity
        refine ⟨h₁.trans (mul_le_mul (hle.trans (le_mul_of_one_le_right hCj hmul)) (le_modeWeight hr)
          (by positivity) (by positivity)), h₂.trans ?_⟩
        rw [mul_comm (1 + (j : ℝ))]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hle (by positivity)) (le_modeWeight hr) (by positivity) (by positivity)
      · let i : I × Fin 2 := (⟨⟨j, by omega⟩, hj₂⟩, modeTypeFin l)
        have hi : G i ≤ Bz + B₁ + B₂ + ∑ i, G i := by
          linarith [Finset.single_le_sum (fun i _ => hG i) (Finset.mem_univ i)]
        have hfl : modeTypeOfFin i.2 = l := modeTypeOfFin_modeTypeFin l
        have hfs := @hfixed i h φ (D * A / (max 1 (j : ℝ)) ^ n)
        rw [hfl] at hfs
        have hsrc : IsModeSource p q (D * A / (max 1 (j : ℝ)) ^ n) (modeCoeff (psi w h) j l) :=
          by simpa only [planarModeCoeff, ite_eq_right hj₀] using hs j l
        have h := hfs hsrc hφ he hlo r hr
        have hb := hfac (G i) hi
        rw [planarModeCoeff, ite_eq_right hj₀]
        by_cases hjp : j ≤ p
        · rw [sum_growth_mode l hj₂ hjp, hcoeff]
          simp only [modeTypeOfFin_modeTypeFin, show j - 2 + 2 = j by omega]
          rw [dite_eq_left hjp] at h
          exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hb (hwgt p)), h.2.trans (mul_le_mul_of_nonneg_right hb (hwgt _))⟩
        · rw [sum_growth_mode_of_outside l (Or.inr (by omega))]
          rw [dite_eq_right hjp] at h
          exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hb (hwgt p)), h.2.trans (mul_le_mul_of_nonneg_right hb (hwgt _))⟩

/-- The order-zero estimate for the corrected planar Green solution. -/
theorem mode_green_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) :
    ∃ (N : ℕ) (Z κ : Fin N → ℝ² → ℂ), (p ≤ 1 → N = 0) ∧
      (∀ i, ContDiff ℝ ∞ (Z i) ∧ (∀ y, linearizedOp w (Z i) y = 0) ∧ LocallyIntegrable (κ i)) ∧
      ∀ q : ℝ, q ≤ p → ∃ C : ℝ, ∀ {h φ : ℝ² → ℂ} {A : ℝ},
        ContDiff ℝ ∞ h → HasCompactSupport h → HasOrder w 20 A (p - 2) q 0 h →
        (1 ≤ p ∨ SatisfiesOrthogonality w h) → ContDiff ℝ ∞ φ → (∀ y, linearizedOp w φ y = h y) →
        HasLowGrowth w φ → ∃ (a : ℝ) (b : ℝ²), HasOrder w 0 (C * A) p (max q (p - 2)) 2
          (fun y => φ y - ∑ i, (∫ x, ⟪κ i x, h x⟫_ℝ) • Z i y - kernelField w a b y) := by
  obtain ⟨z, z', Z, κ, hz, hZ⟩ := exists_indexed_growth_corrections hw p
  let e := (Fintype.equivFin (Fin (p - 1) × Fin 2)).symm
  refine ⟨_, Z ∘ e, κ ∘ e, ?_, ?_, fun q hq => ?_⟩
  · intro hp
    simp [Nat.sub_eq_zero_of_le hp]
  · intro i
    obtain ⟨hm, he, hi, _⟩ := hZ (e i)
    exact ⟨hm, he, hi⟩
  obtain ⟨C, hC, hblock⟩ := exists_corrected_block_bound hw hz (fun i => (hZ i).1) (fun i => (hZ i).2.2.1)
    (fun i => (hZ i).2.2.2.1) (fun i => (hZ i).2.2.2.2) hq 20
  obtain ⟨D, _, hsum⟩ := exists_hasOrder_zero_of_blocks hw p (max q (p - 2)) (show 3 ≤ 20 by decide)
  refine ⟨D * C, fun {h φ A} hh hhc ho hort hφ he hlo => ?_⟩
  obtain ⟨a, b₁, b₂, hab⟩ := hblock hh hhc ho hort hφ he hlo
  let b : ℝ² := b₁ • EuclideanSpace.single 1 1 - b₂ • EuclideanSpace.single 0 1
  let P (x : ℝ²) := ∑ i, (∫ y, ⟪κ i y, h y⟫_ℝ) • Z i x
  let V := kernelField w a b
  have hP : ContDiff ℝ ∞ P := ContDiff.sum (fun i _ => (hZ i).1.const_smul _)
  have hV : ContDiff ℝ ∞ V := by
    unfold V kernelField
    exact (contDiff_const.mul (contDiff_const.mul hw.toGL.contDiff_vortex)).add
      ((hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have horder := hsum (mul_nonneg hC hA) (hφ.sub hP |>.sub hV) hab
  refine ⟨a, b, ?_⟩
  have hP' y : (∑ i, (∫ x, ⟪(κ ∘ e) i x, h x⟫_ℝ) • (Z ∘ e) i y) = P y :=
    e.sum_comp (fun i => (∫ x, ⟪κ i x, h x⟫_ℝ) • Z i y)
  simp_rw [hP']
  simpa only [mul_assoc] using horder

/-- I5: the corrected planar Green solution has the weighted phase and amplitude derivative estimates. -/
theorem mode_green {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) : ∃ (N : ℕ) (Z κ : Fin N → ℝ² → ℂ), (p ≤ 1 → N = 0) ∧
    (∀ i, ContDiff ℝ ∞ (Z i) ∧ (∀ y, GLSolvability.linearizedOp w (Z i) y = 0) ∧ LocallyIntegrable (κ i)) ∧
    ∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ {h φ : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → HasOrder w (4 * m + 20) A (p - 2) q 0 h →
      (1 ≤ p ∨ GLSolvability.SatisfiesOrthogonality w h) → ContDiff ℝ ∞ φ → (∀ y, GLSolvability.linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∃ (a : ℝ) (b : ℝ²), HasOrder w m (C * A) p (max q (p - 2)) L (fun y ↦ φ y - ∑ i, (∫ z, ⟪κ i z, h z⟫_ℝ) • Z i y - kernelField w a b y) := by
  obtain ⟨z, z', Z, κ, hz, hZ⟩ := exists_indexed_growth_corrections hw p
  let e := (Fintype.equivFin (Fin (p - 1) × Fin 2)).symm
  refine ⟨_, Z ∘ e, κ ∘ e, ?_, ?_, fun q hq m => ?_⟩
  · intro hp
    simp [Nat.sub_eq_zero_of_le hp]
  · intro i
    obtain ⟨hm, he, hi, _⟩ := hZ (e i)
    exact ⟨hm, he, hi⟩
  let n := 4 * m + 20
  obtain ⟨B, hB, hblock⟩ := exists_corrected_block_bound hw hz (fun i => (hZ i).1) (fun i => (hZ i).2.2.1)
    (fun i => (hZ i).2.2.2.1) (fun i => (hZ i).2.2.2.2) hq n
  obtain ⟨D, _, hjet⟩ := exists_hasOrder_of_blocks hw hq m
  let C := max 1 B
  refine ⟨D * C, 2, fun {h φ A} hh hhc ho hort hφ he hlo => ?_⟩
  obtain ⟨a, b₁, b₂, hab⟩ := hblock hh hhc ho hort hφ he hlo
  let b : ℝ² := b₁ • EuclideanSpace.single 1 1 - b₂ • EuclideanSpace.single 0 1
  let c (i : Fin (p - 1) × Fin 2) := ∫ y, ⟪κ i y, h y⟫_ℝ
  let P (x : ℝ²) := ∑ i, c i • Z i x
  let V := kernelField w a b
  have hP : ContDiff ℝ ∞ P := ContDiff.sum (fun i _ => (hZ i).1.const_smul _)
  have hV : ContDiff ℝ ∞ V := by
    unfold V kernelField
    exact (contDiff_const.mul (contDiff_const.mul hw.toGL.contDiff_vortex)).add
      ((hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left ..)
  have hCA : A ≤ C * A := le_mul_of_one_le_left hA (le_max_left ..)
  have huEq y : linearizedOp w ((φ - P) - V) y = h y := by
    rw [linearizedOp_sub_of_smooth (u := φ - P) (v := V) (hφ.sub hP) hV,
      linearizedOp_sub_of_smooth hφ hP, he,
      show linearizedOp w P y = 0 from linearizedOp_homogeneous_sum_eq_zero (fun i => (hZ i).1) (fun i => (hZ i).2.1) c y,
      show linearizedOp w V y = 0 from linearizedOp_kernelField_eq_zero hw a b₁ b₂ y, sub_zero, sub_zero]
  have horder := hjet hh (hφ.sub hP |>.sub hV) huEq (ho.mono le_rfl hCA) (fun k l r hr => ?_)
  · refine ⟨a, b, ?_⟩
    have hP' y : (∑ i, (∫ x, ⟪(κ ∘ e) i x, h x⟫_ℝ) • (Z ∘ e) i y) = P y :=
      e.sum_comp (fun i => (∫ x, ⟪κ i x, h x⟫_ℝ) • Z i y)
    simp_rw [hP']
    simpa only [mul_assoc] using horder
  · obtain ⟨h₁, h₂⟩ := hab k l r hr
    have hBC : B * A / (max 1 (k : ℝ)) ^ n * (1 + k) ≤ C * A / (max 1 (k : ℝ)) ^ n * (1 + k) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
        (by positivity)) (by positivity)
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hBC (by unfold modeWeight; positivity)),
      h₂.trans (mul_le_mul_of_nonneg_right hBC (by unfold modeWeight; positivity))⟩

end GPFilament
