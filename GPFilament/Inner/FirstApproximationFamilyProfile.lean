/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualSymbols
public import GPFilament.Approximation.StageResidualExponent
public import GPFilament.Approximation.StageResidualProfile
import GPFilament.Inner.FirstApproximationFamilyDirection
import GPFilament.Approximation.DefectIncrementBounds

/-! # Bounds for the assembled inner profile and its exponential multiplier -/

@[expose] public noncomputable section

open Set Metric Function GLSolvability
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel ProfileUpdate StageResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
local notation "ProfilePoint" => (ℝ × Q) × ℝ²

/-- Smooth assembly of the inner profile. The unrestricted axis phase disappears from the estimates. -/
theorem family_profile_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {R A D : ℝ} {K : Set Q} {κ Ξ : (ℝ × Q) → ℝ² → ℂ},
      UniqueDiffOn ℝ K → 5 ≤ R → 0 ≤ A → A ≤ 1 → 1 ≤ D →
      let S : Set ProfilePoint := (univ ×ˢ K) ×ˢ ball 0 R
      IsSymbol n A 0 (univ ×ˢ K) (ball 0 R) Ξ →
      ContDiffOn ℝ ∞ (uncurry κ) S →
      (∀ q ∈ S, |(κ q.1 q.2).re| ≤ B) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k (uncurry κ) S q‖ ≤ D) →
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2 + logPart w (Ξ q.1) q.2))
        (C * D^n) ∧
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2)
        (C * D^n) := by
  obtain ⟨V,hV,hVortex⟩ := InnerField.vortex_family_symbol (P := Q) hw n
  obtain ⟨J,hJ,hCorrection⟩ := InnerField.correction_parts_symbol (P := Q) hw n
  obtain ⟨E,hE,hExp⟩ := exponent_jet (E := ProfilePoint) n (show 0 ≤ B+J by positivity)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let C₀ := E*(1+J)^n
  let C₁ := ‖L‖*(2:ℝ)^n*(V+J)*C₀
  refine ⟨max C₀ C₁,(by positivity : 0 ≤ C₀).trans (le_max_left _ _),?_⟩
  intro R A D K κ Ξ hK hR hA hA₁ hD S hΞ hκ hRe hDeriv
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  have hjA : J*A ≤ J := mul_le_of_le_one_right hJ hA₁
  obtain ⟨hCut,hLog⟩ := hCorrection hK hR hA hΞ
  have hCutJ := (symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball hCut).mono hjA
  have hLogJ := (symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball hLog).mono hjA
  have hVJ := symbol_jet le_rfl hV (uniqueDiffOn_univ.prod hK) isOpen_ball (hVortex (R := R) hK)
  let g (q : ProfilePoint) := κ q.1 q.2 + logPart w (Ξ q.1) q.2
  have hg : ContDiffOn ℝ ∞ g S := hκ.add hLogJ.smooth
  have hgRe (q : ProfilePoint) (hq : q ∈ S) : |(g q).re| ≤ B+J := by
    have H := hLogJ.bound 0 (Nat.zero_le _) q hq
    rw [norm_iteratedFDerivWithin_zero] at H
    exact (abs_add_le ..).trans (add_le_add (hRe q hq)
      ((Complex.abs_re_le_norm _).trans H))
  have hgDeriv (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (q : ProfilePoint) (hq : q ∈ S) :
      ‖iteratedFDerivWithin ℝ k g S q‖ ≤ D*(1+J) := by
    change ‖iteratedFDerivWithin ℝ k (fun q ↦ uncurry κ q + uncurry (logFamily w Ξ) q) S q‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply ((hκ q hq).of_le (by simp))
      ((hLogJ.smooth q hq).of_le (by simp)) hS hq]
    exact (norm_add_le _ _).trans ((add_le_add (hDeriv k hk hkn q hq)
      (hLogJ.bound k hkn q hq)).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hJ]))
  have hExpJ := hExp (D := D*(1+J))
    (one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right hJ)) hS hg hgRe hgDeriv
  have hExpJ' : JetBound n S (Complex.exp ∘ g) (C₀*D^n) := by
    convert hExpJ using 1
    dsimp [C₀]
    rw [mul_pow]
    ring
  have hField := (hVJ.add hCutJ hS).bilinear L hExpJ' hS
  have hField' : JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2) (C₁*D^n) := by
    apply (hField.mono (show ‖L‖*(2:ℝ)^n*(V+J)*(C₀*D^n) ≤ C₁*D^n by dsimp [C₁]; ring_nf; exact le_rfl)).congr
    intro q _
    change Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2 =
      (GLSolvability.vortex w q.2 + coreCut q.2 * Ξ q.1 q.2) * Complex.exp (g q)
    rw [innerFactor,show g q = κ q.1 q.2 + logPart w (Ξ q.1) q.2 from rfl,Complex.exp_add]
    ring
  exact ⟨hExpJ'.mono (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
    hField'.mono (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

set_option maxHeartbeats 1300000 in
theorem family_background_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε G R : ℝ} {K : Set Q} {κ Ξ : Family Q}, UniqueDiffOn ℝ K →
      0 < ε → ε ≤ 1 → 5 ≤ R → 1 ≤ G → ε*(C*G) ≤ 1 →
      IsSmallBackground w n G ε K R κ Ξ →
      let S : Set ProfilePoint := (univ ×ˢ K) ×ˢ ball 0 R
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2 + logPart w (Ξ q.1) q.2)) (C*G^n) ∧
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2) (C*G^n) := by
  obtain ⟨A,hA,hField⟩ := InnerField.complex_field_symbol (P := Q) hw n
  obtain ⟨B,hB,hProfile⟩ := family_profile_jet (Q := Q) hw n zero_le_one
  let C := 1 + A + B*4^n
  have hC : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ B*4^n by positivity]
  refine ⟨C,hC,?_⟩
  intro ε G R K κ Ξ hu hε hε₁ hR hG hgate hb S
  let D := (univ : Set ℝ) ×ˢ K
  let U := ball (0:ℝ²) R
  have hU : IsOpen U := isOpen_ball
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod hu
  have hS : UniqueDiffOn ℝ S := hD.prod hU.uniqueDiffOn
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hεG : ε*G ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG₀ hC) hε.le).trans hgate
  have hAE : A*(ε*G) ≤ 1 := by
    rw [show A*(ε*G) = ε*(A*G) by ring]
    have hAC : A ≤ C := by dsimp [C]; linarith [show 0 ≤ B*4^n by positivity]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAC hG₀) hε.le).trans hgate
  have hΞ := hField hu hR (mul_nonneg hε.le hG₀) hb.correction
  have hRe (q : ProfilePoint) (hq : q ∈ S) : |(κ q.1 q.2).re| ≤ 1 := by
    have H := (symbol_jet (by norm_num : (-1:ℝ) ≤ 0) (by positivity) hD hU hb.modulus).bound 0
      (Nat.zero_le n) q hq
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,uncurry_def] using H.trans hεG
  have hParam (q : ProfilePoint) (hq : q ∈ S) (a : ℝ × Q) :
      fderivWithin ℝ (uncurry κ) S q (a,0) = SymbolCalculus.paramOp D a κ q.1 q.2 := by
    let L : (ℝ × Q) →ᴬ[ℝ] ProfilePoint := freezeRight q.2
    have hm : MapsTo L D S := fun _ hz ↦ ⟨hz,hq.2⟩
    have he := (((hb.smooth q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp q.1
      L.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hD q.1 hq.1)
    exact (congrArg (fun M : (ℝ × Q) →L[ℝ] ℂ ↦ M a) he).symm
  have hNormal (q : ProfilePoint) (hq : q ∈ S) (a : ℝ²) :
      fderivWithin ℝ (uncurry κ) S q (0,a) = fderiv ℝ (κ q.1) q.2 a := by
    let L : ℝ² →ᴬ[ℝ] ProfilePoint := freezeLeft q.1
    have hm : MapsTo L U S := fun _ hz ↦ ⟨hq.1,hz⟩
    have he := (((hb.smooth q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp q.2
      L.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hU.uniqueDiffWithinAt hq.2)
    rw [fderivWithin_of_isOpen hU hq.2] at he
    exact (congrArg (fun M : ℝ² →L[ℝ] ℂ ↦ M a) he).symm
  have hDir (a : ProfilePoint) (ha : ‖a‖ ≤ 1) :
      JetBound n S (fun q ↦ fderivWithin ℝ (uncurry κ) S q a) (4*G) := by
    have ha₁ : |a.1.1| ≤ 1 := (le_max_left ‖a.1.1‖ ‖a.1.2‖).trans
      ((le_max_left ‖a.1‖ ‖a.2‖).trans ha)
    have haP : ‖a.1.2‖ ≤ 1 := (le_max_right ‖a.1.1‖ ‖a.1.2‖).trans
      ((le_max_left ‖a.1‖ ‖a.2‖).trans ha)
    have ha₂ (j : Fin 2) : |a.2 j| ≤ 1 := (PiLp.norm_apply_le a.2 j).trans
      ((le_max_right ‖a.1‖ ‖a.2‖).trans ha)
    have scale {f : ProfilePoint → ℂ} (h : JetBound n S f G) {c : ℝ} (hc : |c| ≤ 1) :
        JetBound n S (fun q ↦ c • f q) G :=
      ((DefectIncrement.scale_jet hS h c).mono (mul_le_of_le_one_left hG₀ hc))
    have hA := scale (symbol_jet le_rfl hG₀ hD hU hb.along) ha₁
    have hP := symbol_jet le_rfl hG₀ hD hU (hb.param a.1.2 haP)
    have hN (j : Fin 2) := scale ((symbol_jet le_rfl (by positivity) hD hU (hb.normal j)).mono
      (mul_le_of_le_one_left hG₀ hε₁)) (ha₂ j)
    refine ((((hA.add hP hS).add (hN 0) hS).add (hN 1) hS).mono (by ring_nf; rfl)).congr ?_
    intro z hz
    have hsplit : a = a.1.1 • (((1:ℝ),0),0) + (((0:ℝ),a.1.2),0) +
        a.2 0 • (0,EuclideanSpace.single (0:Fin 2) 1) +
        a.2 1 • (0,EuclideanSpace.single (1:Fin 2) 1) := by
      apply Prod.ext
      · apply Prod.ext <;> simp [Prod.smul_mk]
      · ext j
        fin_cases j <;> simp [Prod.smul_mk,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single]
    dsimp only
    nth_rw 1 [hsplit]
    rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,hParam z hz,hParam z hz,
      hNormal z hz,hNormal z hz,← along_eq_paramOp hu hU hb.smooth hz.1 hz.2,
      ← time_eq_paramOp hu hU hb.smooth hz.1 hz.2]
    rfl
  have hPos (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (q : ProfilePoint) (hq : q ∈ S) :=
    derivative_jet_bound hS hb.smooth (show 0 ≤ 4*G by positivity) hDir hk (by omega) hq
  obtain ⟨hExp,hVal⟩ := hProfile hu hR (show 0 ≤ A*(ε*G) by positivity) hAE
    (by linarith : 1 ≤ 4*G) hΞ hb.smooth hRe hPos
  have hBound : B*(4*G)^n ≤ C*G^n := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  exact ⟨hExp.mono hBound,hVal.mono hBound⟩

end GPFilament.FirstApproximationFamily

end
