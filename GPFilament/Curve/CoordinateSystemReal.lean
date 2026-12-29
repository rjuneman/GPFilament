/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRealMaps
import all GPFilament.Curve.NormalSymbolIdentity

/-! # Reality of the prescribed diagonal, transport, and logarithmic terms -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff Matrix

namespace GPFilament.Coordinate

open NormalKernel KernelFourier

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

local instance : CompleteSpace (ℂ² →L[ℂ] ℂ²) := FiniteDimensional.completeSpace ℂ _

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
def conjPair : ℂ² →L[ℝ] ℂ² :=
  (normalProj.restrictScalars ℝ) ∘L conjTriple ∘L (normalIncl.restrictScalars ℝ)

@[simp] theorem conjPair_apply (z : ℂ²) (i : Fin 2) : conjPair z i = star (z i) := by
  change normalProj (conjTriple (normalIncl z)) i = _
  rw [normalProj_apply,conjTriple_apply,normalIncl_apply]

theorem conjPair_smul_complex (c : ℂ) (z : ℂ²) : conjPair (c • z) = star c • conjPair z := by
  ext i
  simp [star_mul,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem conjTriple_normalIncl (z : ℂ²) : conjTriple (normalIncl z) = normalIncl (conjPair z) := by
  ext i
  fin_cases i
  · change conjTriple (normalIncl z) (0 : Fin 2).castSucc = normalIncl (conjPair z) (0 : Fin 2).castSucc
    rw [conjTriple_apply,normalIncl_apply,normalIncl_apply,conjPair_apply]
  · change conjTriple (normalIncl z) (1 : Fin 2).castSucc = normalIncl (conjPair z) (1 : Fin 2).castSucc
    rw [conjTriple_apply,normalIncl_apply,normalIncl_apply,conjPair_apply]
  · simp

theorem conjPair_normalProj (z : ℂ³) : conjPair (normalProj z) = normalProj (conjTriple z) := by
  ext i
  rw [conjPair_apply,normalProj_apply,normalProj_apply,conjTriple_apply]

theorem conjPair_rotC (z : ℂ²) : conjPair (rotC z) = rotC (conjPair z) := by
  ext i
  fin_cases i <;> simp [rotC_apply_zero,rotC_apply_one,conjPair_apply]

theorem conjPair_rotSymbol (p q : ℝ) (z : ℂ²) :
    conjPair (rotSymbol p q z) = rotSymbol q p (conjPair z) := by
  simp only [rotSymbol,add_apply,smul_apply,ContinuousLinearMap.id_apply,map_add,conjPair_smul_complex,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_I,map_mul,conjPair_rotC]
  push_cast
  module

theorem conjPair_curvatureLog (k : ℝ²) (z : ℂ²) :
    conjPair (curvatureLog k z) = curvatureLog k (conjPair z) := by
  ext i
  rw [conjPair_apply]
  let M := !![0, -1; 1, 0] * ((1 / 2 : ℝ) • Matrix.vecMulVec k k -
    (3 / 4 * ‖k‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  change star ((M.map (fun x : ℝ ↦ (x : ℂ)) *ᵥ z.ofLp) i) =
    (M.map (fun x : ℝ ↦ (x : ℂ)) *ᵥ (conjPair z).ofLp) i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,conjPair_apply,star_mul,mul_comm]

omit [Fact (0 < L)] in
theorem circleReal_eval (c : ℝ → ℝ) (x : AddCircle L) :
    star (toCircle L (fun s ↦ (c s : ℂ)) x) = toCircle L (fun s ↦ (c s : ℂ)) x := by
  by_cases h : Continuous (fun s ↦ (c s : ℂ)) ∧ Periodic (fun s ↦ (c s : ℂ)) L
  · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [toCircle_apply h.1 h.2]
    exact Complex.conj_ofReal _
  · rw [toCircle,dite_eq_right h]
    simp

theorem circleReal_fourier (c : ℝ → ℝ) (j : ℤ) :
    star (AddCircle.fourierCoeff (toCircle L fun s ↦ (c s : ℂ)) j) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ (c s : ℂ)) (-j) := by
  unfold AddCircle.fourierCoeff
  rw [Complex.star_def,← integral_conj,neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,map_mul]
  have hr := circleReal_eval (L := L) c x
  rw [Complex.star_def] at hr
  rw [hr,AddCircle.fourier_neg]
  exact congrArg (· * toCircle L (fun s ↦ (c s : ℂ)) x) (star_star ((AddCircle.fourier j) x))

theorem curvatureLog_fourier_real (k : ℝ → ℝ²) (j : ℤ) (z : ℂ²) :
    conjPair (AddCircle.fourierCoeff (toCircle L fun s ↦ curvatureLog (k s)) j z) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ curvatureLog (k s)) (-j) (conjPair z) := by
  let C := toCircle L (fun s ↦ curvatureLog (k s))
  have hC (x : AddCircle L) : conjPair (C x z) = C x (conjPair z) := by
    by_cases h : Continuous (fun s ↦ curvatureLog (k s)) ∧ Periodic (fun s ↦ curvatureLog (k s)) L
    · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
      change conjPair (toCircle L (fun s ↦ curvatureLog (k s)) (s : AddCircle L) z) = _
      rw [toCircle_apply h.1 h.2]
      exact conjPair_curvatureLog _ _
    · have h₀ : C = 0 := by unfold C; rw [toCircle,dite_eq_right h]
      rw [h₀]
      simp
  let P (v : ℂ²) : (ℂ² →L[ℂ] ℂ²) →L[ℂ] ℂ² := (ContinuousLinearMap.apply ℂ ℂ²) v
  have he (v : ℂ²) (j : ℤ) :
      AddCircle.fourierCoeff (fun x ↦ C x v) j = AddCircle.fourierCoeff C j v := coefficient_map (P v) C j
  change conjPair (AddCircle.fourierCoeff C j z) = AddCircle.fourierCoeff C (-j) (conjPair z)
  rw [← he z j,← he (conjPair z) (-j)]
  unfold AddCircle.fourierCoeff
  have hc : Continuous (fun x ↦ C x z) := C.continuous.clm_apply continuous_const
  have hh := (circleIntegrable hc).fourier_smul (-j)
  rw [← conjPair.integral_comp_comm hh,neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [conjPair_smul_complex,hC]
  congr 1
  have h := AddCircle.fourier_neg (T := L) (n := -j) (x := x)
  rw [neg_neg] at h
  exact h.symm

/-- The prescribed principal, transport, and logarithmic terms. -/
def leadingChartSystem (L δ 𝔠 : ℝ) [Fact (0 < L)] (b : ℝ → Background) (f : ℝ → ℝ → ℝ²)
    (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) : CurveSystem ℂ³ :=
  chartSystem L δ 𝔠 b f g lam (fun _ ↦ 0)

set_option maxHeartbeats 850000 in
theorem leadingChartSystem_real {δ 𝔠 t : ℝ} (b : ℝ → Background) (f : ℝ → ℝ → ℝ²)
    (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (β : ℝ) :
    let V := directionCoeff L w β
    fourierConj ((leadingChartSystem L δ 𝔠 b f g lam).apply δ⁻¹ t V) =
      (leadingChartSystem L δ 𝔠 b f g lam).apply δ⁻¹ t V := by
  intro V
  let Γ := (b t).graph (f · t) (g · t)
  let e := (b t).loopFrame L (lam t) (f · t) (g · t)
  let a := frameConnection e.1 e.2 0
  let ℓ := L * lam t
  let u := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w))
  let p (n : ℤ) := principalSymbol ℓ (L*a) δ 𝔠 n
  let q (n : ℤ) := principalSymbol ℓ (-(L*a)) δ 𝔠 n
  let c (s : ℝ) := (liftComponent L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ) s -
    δ * tangentialField L (lam t) Γ s) / ℓ
  let A := toCircle L (fun s ↦ (c s : ℂ))
  let k := normalCurvature (lam t) Γ e.1 e.2
  let M := toCircle L (curvatureLog ∘ k)
  have hu (j : ℤ) : conjPair (u (-j)) = u j := by
    have hh := congrArg normalProj (congrFun (directionCoeff_real hw β) j)
    change normalProj (conjTriple (V (-j))) = normalProj (V j) at hh
    rw [← conjPair_normalProj] at hh
    exact (congrArg conjPair (normalProj_directionCoeff hw β (-j))).symm.trans
      (hh.trans (normalProj_directionCoeff hw β j))
  have hwp : IsSmoothPeriodic L (complexComponents ∘ w) :=
    ⟨complexComponents.contDiff.comp hw.smooth,hw.periodic.comp _⟩
  let aTerm (n j : ℤ) := AddCircle.fourierCoeff A (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • u j
  let mTerm (n j : ℤ) := (Real.log (freqWeight j) : ℂ) • AddCircle.fourierCoeff M (n-j) (u j)
  have hA (n : ℤ) : Summable (aTerm n) := transportSummable A hwp n
  have hM (n : ℤ) : Summable (mTerm n) := by
    simp only [mTerm,← map_smul]
    exact fourierCoeff_pointwise_summable M (summable_log_smul_fourierCoeff hwp) n
  have hsys (n : ℤ) : (leadingChartSystem L δ 𝔠 b f g lam).apply δ⁻¹ t V n =
      normalIncl (rotSymbol (p n) (q n) (u n) + (∑' j, aTerm n j) + δ • (∑' j, mTerm n j)) := by
    unfold leadingChartSystem
    rw [chartSystem_apply_direction b f g lam (fun _ ↦ 0) hw β n]
    change normalIncl _ + (0 : Mat).apply V n = _
    have hz : (0 : Mat).apply V n = 0 := by
      unfold OpMatrix.apply
      simp
    rw [hz,add_zero]
    rfl
  funext n
  change conjTriple ((leadingChartSystem L δ 𝔠 b f g lam).apply δ⁻¹ t V (-n)) = _
  rw [hsys (-n),hsys n,conjTriple_normalIncl]
  congr 1
  simp only [map_add,map_smul,conjPair_rotSymbol,hu,
    conjPair.map_tsum (hA (-n)),conjPair.map_tsum (hM (-n))]
  have hp : q (-n) = p n := by
    unfold q p
    rw [principalSymbol_neg_index,neg_neg]
  have hq : p (-n) = q n := principalSymbol_neg_index ℓ (L*a) δ 𝔠 n
  rw [hp,hq]
  have ha (j : ℤ) : conjPair (aTerm (-n) j) = aTerm n (-j) := by
    have h' : -(-n-j) = n - -j := by omega
    unfold aTerm
    rw [conjPair_smul_complex,conjPair_smul_complex,circleReal_fourier c,h']
    have huv := hu (-j)
    rw [neg_neg] at huv
    rw [huv]
    simp [Complex.conj_I]
    ring_nf
    rfl
  have hm (j : ℤ) : conjPair (mTerm (-n) j) = mTerm n (-j) := by
    have h' : -(-n-j) = n - -j := by omega
    have huv := hu (-j)
    rw [neg_neg] at huv
    simp only [mTerm,conjPair_smul_complex,Complex.star_def,Complex.conj_ofReal]
    have hC := curvatureLog_fourier_real (L := L) k (-n-j) (u j)
    change conjPair (AddCircle.fourierCoeff M (-n-j) (u j)) = _ at hC
    rw [hC,h',huv,freqWeight_neg]
    rfl
  simp_rw [ha,hm]
  have ha₀ : (∑' j, aTerm n (-j)) = ∑' j, aTerm n j := (Equiv.neg ℤ).tsum_eq (aTerm n)
  have hm₀ : (∑' j, mTerm n (-j)) = ∑' j, mTerm n j := (Equiv.neg ℤ).tsum_eq (mTerm n)
  rw [ha₀,hm₀]

theorem chartSystem_bounded_split {δ 𝔠 t : ℝ} (b : ℝ → Background) (f : ℝ → ℝ → ℝ²)
    (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (Q : ℝ → Mat) {w : ℝ → ℝ²}
    (hw : IsSmoothPeriodic L w) (β : ℝ) (n : ℤ) :
    let V := directionCoeff L w β
    (chartSystem L δ 𝔠 b f g lam Q).apply δ⁻¹ t V n =
      (leadingChartSystem L δ 𝔠 b f g lam).apply δ⁻¹ t V n + (Q t).apply V n := by
  intro V
  unfold leadingChartSystem
  rw [chartSystem_apply_direction b f g lam Q hw β n,chartSystem_apply_direction b f g lam (fun _ ↦ 0) hw β n]
  have hz : (0 : Mat).apply V n = 0 := by unfold OpMatrix.apply; simp
  rw [hz,add_zero]

end GPFilament.Coordinate
