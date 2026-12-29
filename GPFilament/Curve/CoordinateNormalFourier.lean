/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateSystem
public import GPFilament.Curve.CoordinateTransport
public import GPFilament.Curve.CoordinateLift
import all GPFilament.Curve.NormalSymbolIdentity

/-! # The principal, transport and logarithmic terms in the loop frame -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open NormalKernel KernelFourier

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

theorem normalProj_directionCoeff {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) (n : ℤ) :
    normalProj (directionCoeff L y β n) = AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n := by
  let z (s : ℝ) := complexTriple (y s) β
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic hy ⟨contDiff_const,fun _ ↦ rfl⟩
  let Z : C(AddCircle L,ℂ³) := toCircle L z
  have hZ : ContinuousLinearMap.compLeftContinuous ℂ (AddCircle L) normalProj Z =
      toCircle L (complexComponents ∘ y) := by
    symm
    apply toCircle_of_pointwise
    intro x
    change normalProj (Z (x : AddCircle L)) = _
    rw [toCircle_apply hz.smooth.continuous hz.periodic]
    ext i
    fin_cases i <;> simp [z,complexTriple,complexComponents]
  rw [← hZ,directionCoeff_eq_coefficient hy]
  exact (coefficient_map normalProj Z n).symm

theorem fourierCoeff_normalIncl {y : ℝ → ℂ²} (hy : Continuous y) (hp : Periodic y L) (n : ℤ) :
    normalIncl (AddCircle.fourierCoeff (toCircle L y) n) =
      AddCircle.fourierCoeff (toCircle L (normalIncl ∘ y)) n := by
  let Z := ContinuousLinearMap.compLeftContinuous ℂ (AddCircle L) normalIncl (toCircle L y)
  have he : toCircle L (normalIncl ∘ y) = Z := by
    apply toCircle_of_pointwise
    intro s
    change normalIncl (toCircle L y (s : AddCircle L)) = normalIncl (y s)
    rw [toCircle_apply hy hp]
  rw [he]
  exact (coefficient_map normalIncl (toCircle L y) n).symm

/-- At one time the system is the sum of its diagonal, transport, logarithmic and bounded terms. -/
theorem chartSystem_apply_direction {δ 𝔠 t : ℝ} (b : ℝ → Background)
    (f : ℝ → ℝ → ℝ²) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (Q : ℝ → OpMatrix ℂ³)
    {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (β : ℝ) (n : ℤ) :
    let Γ := (b t).graph (f · t) (g · t)
    let e := (b t).loopFrame L (lam t) (f · t) (g · t)
    let a := frameConnection e.1 e.2 0
    let A := toCircle L (fun s ↦ (((liftComponent L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ) s -
      δ * tangentialField L (lam t) Γ s) / (L*lam t) : ℝ) : ℂ))
    let M := toCircle L (fun s ↦ curvatureLog (normalCurvature (lam t) Γ e.1 e.2 s))
    let ℓ := L*lam t
    let V := directionCoeff L w β
    let v := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w))
    (chartSystem L δ 𝔠 b f g lam Q).apply δ⁻¹ t V n =
      normalIncl (rotSymbol (principalSymbol ℓ (L*a) δ 𝔠 n) (principalSymbol ℓ (-(L*a)) δ 𝔠 n) (v n) +
        (∑' k : ℤ, AddCircle.fourierCoeff A (n-k) • (2 * Real.pi * Complex.I * k : ℂ) • v k) +
        δ • (∑' k : ℤ, (Real.log (freqWeight k) : ℂ) • AddCircle.fourierCoeff M (n-k) (v k))) +
      (Q t).apply V n := by
  intro Γ e a A M ℓ V v
  have hwc : IsSmoothPeriodic L (complexComponents ∘ w) :=
    ⟨complexComponents.contDiff.comp hw.smooth,hw.periodic.comp _⟩
  let q (k : ℤ) := AddCircle.fourierCoeff A (n-k) • (2 * Real.pi * Complex.I * k : ℂ) • v k
  let m (k : ℤ) := (Real.log (freqWeight k) : ℂ) • AddCircle.fourierCoeff M (n-k) (v k)
  let r (k : ℤ) := Q t (n-k) k (V k)
  have hq : Summable q := transportSummable A hwc n
  have hm : Summable m := by
    simp only [m,← map_smul]
    exact fourierCoeff_pointwise_summable M (summable_log_smul_fourierCoeff hwc) n
  have hV : ∃ B, ∀ k, ‖V k‖ ≤ B := by
    have h : Summable (fun k ↦ ‖V k‖) := by simpa using directionCoeff_rapid hw β 0
    exact ⟨∑' k, ‖V k‖,fun k ↦ h.le_tsum k (fun _ _ ↦ norm_nonneg _)⟩
  have hr : Summable r := by
    obtain ⟨B,hB⟩ := hV
    have h := (OpMatrix.summable_action (Q t) hB n).of_norm
    convert ((Equiv.subLeft n).summable_iff).mpr h using 1
    funext k
    change (Q t) (n-k) k (V k) = (Q t) (n-k) (n-(n-k)) (V (n-(n-k)))
    rw [show n-(n-k) = k by omega]
  have hv (k : ℤ) : normalProj (V k) = v k := normalProj_directionCoeff hw β k
  have hterm (k : ℤ) :
      (chartSystem L δ 𝔠 b f g lam Q).A t (n-k) ((2 * Real.pi * Complex.I * k) • V k) +
      (δ⁻¹⁻¹ * Real.log (freqWeight k)) • (chartSystem L δ 𝔠 b f g lam Q).M t (n-k) (V k) +
      (chartSystem L δ 𝔠 b f g lam Q).Q t (n-k) k (V k) =
        normalIncl (q k) + δ • normalIncl (m k) + r k := by
    simp only [chartSystem, inv_inv,ContinuousLinearMap.comp_apply,smul_apply,map_smul,
      hv,q,m,r,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
    rw [mul_comm (2 * ↑Real.pi * Complex.I * ↑k : ℂ),RCLike.ofReal_mul]
    rfl
  have hdiag :
      (chartSystem L δ 𝔠 b f g lam Q).P t n (V n) =
        normalIncl (rotSymbol (principalSymbol ℓ (L*a) δ 𝔠 n) (principalSymbol ℓ (-(L*a)) δ 𝔠 n) (v n)) := by
    simp only [chartSystem,ContinuousLinearMap.comp_apply,hv]
    rfl
  unfold CurveSystem.apply
  simp_rw [hdiag,hterm]
  have hq' := normalIncl.summable hq
  have hm' := (normalIncl.summable hm).const_smul δ
  have he (j : ℤ) : r (n-j) = (Q t) j (n-j) (V (n-j)) := by
    unfold r
    rw [show n-(n-j) = j by omega]
  have hr' : (∑' j, r j) = (Q t).apply V n := by
    change (∑' j, r j) = ∑' j, (Q t) j (n-j) (V (n-j))
    simpa only [Equiv.subLeft_apply,he] using ((Equiv.subLeft n).tsum_eq r).symm
  have hs (z : ℂ²) : normalIncl (δ • z) = δ • normalIncl z :=
    (normalIncl.restrictScalars ℝ).map_smul δ z
  rw [(hq'.add hm').tsum_add hr,hq'.tsum_add hm',(normalIncl.summable hm).tsum_const_smul,
    ← normalIncl.map_tsum hq,← normalIncl.map_tsum hm,← hs,
    ← map_add,hr',← add_assoc,← map_add]
  congr 2
  abel

end GPFilament.Coordinate
