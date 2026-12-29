/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateSystemReal
public import GPFilament.Curve.CoordinateRealDirections

/-! # Reality of the exact chart system on a graph path -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff ENNReal

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

theorem linearRemainder_comp_mean (u : Path L LinearJet) :
    composition (linearRemainder S NormalKernel.normalRemainder u) meanProjection =
      linearRemainder S NormalKernel.normalRemainder u := by
  unfold linearRemainder assembleRemainder meanBlock
  rw [composition_assoc,composition_assoc,meanProjection_idempotent]

set_option maxHeartbeats 1300000 in
/-- Each of the three coefficient matrices commutes with the real involution at every time of an actual path. -/
theorem coordinate_path_real {ρ ρ₁ ε : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hε : ε ≤ ρ) (hR : 0 < R)
    (hgeom : ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
        ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
        (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε → RecoveredGraph S b f g β lam δ 𝔠)
    {T a δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {g : ℝ → ℝ → ℝ} {β lam : ℝ → ℝ}
    (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b) (hg : IsGraphPath L T ε ρ₁ b f β g lam)
    (hU : ∀ t ∈ Icc 0 T, toCircle L (linearJet T δ 𝔠 b f β t) ∈ linearRemainderDomain S)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let u τ := toCircle L (linearJet T δ 𝔠 b f β τ)
    IsRealMatrix (toLoop S (coordinatePathInput (u t))) ∧
      IsRealMatrix (toBackground S (coordinatePathInput (u t))) ∧
      IsRealMatrix (linearRemainder S NormalKernel.normalRemainder (u t)) := by
  intro u
  let p τ := coordinatePathInput (u τ)
  let A τ := toLoop S (p τ)
  let B τ := toBackground S (p τ)
  let Q τ := linearRemainder S NormalKernel.normalRemainder (u τ)
  let K := timeCoordinateTerm S (p t) (coordinatePathRate (u t))
  have hf : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ (f w.1 w.2,β w.2)) (univ ×ˢ Icc 0 T) :=
    hg.smooth.fst.prodMk hg.smooth.snd.fst
  have hp τ (hτ : τ ∈ Icc 0 T) : Periodic (f · τ) L := (hg.chart τ hτ).graph_smooth.2
  have hstate τ (hτ : τ ∈ Icc 0 T) : stateBackground L (u τ) = input L (b τ) (f · τ) (β τ) δ 𝔠 :=
    stateBackground_linearJet hT hb hf hp hτ
  have hP τ (hτ : τ ∈ Icc 0 T) : p τ ∈ coordinateDomain S := (hU τ hτ).1.1.2.1
  have hrec τ (hτ : τ ∈ Icc 0 T) : RecoveredGraph S (b τ) (f · τ) (g · τ) (β τ) (lam τ) δ 𝔠 :=
    hgeom (hb.slice τ hτ).1 (hb.slice τ hτ).2 (hg.chart τ hτ) (hg.small τ hτ).1 (hg.small τ hτ).2
  have hreal τ (hτ : τ ∈ Icc 0 T) : IsRealMatrix (A τ) ∧ IsRealMatrix (B τ) :=
    coordinateMaps_real S (hb.slice τ hτ).1 ⟨(hg.chart τ hτ).graph_smooth.1,hp τ hτ⟩
      (hrec τ hτ) (congrArg coordinateInput (hstate τ hτ)) (hP τ hτ)
  have hK : IsRealMatrix K :=
    timeCoordinateTerm_real S hT hb hf hp ht (hP t ht) (fun τ hτ ↦ (hreal τ hτ).1) (hreal t ht).2
  refine ⟨(hreal t ht).1,(hreal t ht).2,?_⟩
  apply realMatrix_of_direction_fields (L := L) (linearRemainder_comp_mean S (u t))
  intro w hw βw
  let V := directionCoeff L w βw
  obtain ⟨y,βy,hy,hV⟩ := exists_chartDirection S (hb.slice t ht).1
    ⟨(hg.chart t ht).graph_smooth.1,hp t ht⟩ (hrec t ht) (congrArg coordinateInput (hstate t ht)) (hP t ht) hw βw
  change (A t).apply (directionCoeff L y βy) = V at hV
  let D := directionFourier (fderiv ℝ 𝔾 (input L (b t) (f · t) (β t) δ 𝔠) (perturbationJet L y βy))
  let J := (leadingChartSystem L δ 𝔠 b f g lam).apply δ⁻¹ t V
  have hD : fourierConj D = D := directionFourier_real _
  have hD_bound (n : ℤ) : ‖D n‖ ≤ ‖D‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero D n
  have hV_real : fourierConj V = V := directionCoeff_real hw βw
  have hV_summable : Summable (fun n ↦ ‖V n‖) := by simpa using directionCoeff_rapid hw βw 0
  have hV_bound (n : ℤ) : ‖V n‖ ≤ ∑' j, ‖V j‖ := hV_summable.le_tsum n (fun _ _ ↦ norm_nonneg _)
  have hJ : fourierConj J = J := leadingChartSystem_real b f g lam hw βw
  have hL : fourierConj ((A t).apply D + K.apply V) = (A t).apply D + K.apply V := by
    rw [fourierConj_add,realMatrix_action (hreal t ht).1 hD_bound,hD,realMatrix_action hK hV_bound,hV_real]
  have hEq : (A t).apply D + K.apply V = J + (Q t).apply V := by
    funext n
    have H := coordinate_equation_at S h𝔾 hε hR hgeom (hb.slice t ht).1 (hb.slice t ht).2 (hg.chart t ht)
      (hg.small t ht).1 (hg.small t ht).2 (hstate t ht) (hU t ht) hy (βy := βy) n
    change (A t).apply D n + K.apply ((A t).apply (directionCoeff L y βy)) n =
      (chartSystem L δ 𝔠 b f g lam Q).apply δ⁻¹ t ((A t).apply (directionCoeff L y βy)) n at H
    rw [hV] at H
    exact H.trans (chartSystem_bounded_split b f g lam Q hw βw n)
  rw [hEq,fourierConj_add,hJ] at hL
  exact add_left_cancel hL

end GPFilament.Coordinate
