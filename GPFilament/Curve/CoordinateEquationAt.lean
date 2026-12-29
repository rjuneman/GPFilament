/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinatePhysicalEquation
public import GPFilament.Curve.CoordinateEquationData
public import GPFilament.Curve.CoordinateReducedVariation

/-! # The transformed equation at a single time -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

set_option maxHeartbeats 1100000 in
/-- Apply the exact chart system to the derivative of the reduced field and the coordinate rate. -/
theorem coordinate_equation_at {ρ ρ₁ ε : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hε : ε ≤ ρ) (hR : 0 < R)
    (hgeom : ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
        ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
        (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε → RecoveredGraph S b f g β lam δ 𝔠)
    {δ 𝔠 t : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {β a : ℝ}
    (hb : (b t).IsSmooth L a) (hB : (b t).IsBounded L R δ 𝔠) (hc : (b t).IsChart L ρ₁ (f · t) β (g · t) (lam t))
    (hfsmall : ∀ s i, i ≤ 3 → ‖iteratedDeriv i (f · t) s‖ < ε) (hβsmall : |β| < ε)
    {u : ℝ → Path L LinearJet} (hu : stateBackground L (u t) = input L (b t) (f · t) β δ 𝔠)
    (hU : u t ∈ linearRemainderDomain S)
    {y : ℝ → ℝ²} {βy : ℝ} (hy : IsSmoothPeriodic L y) (n : ℤ) :
    let p := coordinatePathInput (u t)
    let W := (toLoop S p).apply (directionCoeff L y βy)
    let D := fderiv ℝ 𝔾 (input L (b t) (f · t) β δ 𝔠) (perturbationJet L y βy)
    let Q τ := linearRemainder S NormalKernel.normalRemainder (u τ)
    (toLoop S p).apply (directionFourier D) n + (timeCoordinateTerm S p (coordinatePathRate (u t))).apply W n =
      (chartSystem L δ 𝔠 b f g lam Q).apply δ⁻¹ t W n := by
  intro p W D Q
  let i := input L (b t) (f · t) β δ 𝔠
  let η := affineTangentVariation S i y βy
  let Y (s : ℝ) := fderiv ℝ (ambientVelocityField S) i (perturbationJet L y βy) (s : AddCircle L)
  have hf : IsSmoothPeriodic L (f · t) := ⟨hc.graph_smooth.1,hc.graph_smooth.2⟩
  have h := hgeom hb hB hc hfsmall hβsmall
  obtain ⟨d,hd,hfamily⟩ := exists_affineChart S (βy := βy) h𝔾 hε hgeom hb hB hf hy hfsmall hβsmall
  have hchart (τ : ℝ) (hτ : |τ| < d) := And.intro (hfamily τ hτ).2.2.1 (hfamily τ hτ).2.2.2.2.2
  have hη : (b t).IsChartVariation L (f · t) (g · t) y βy η := affineChartVariation S hd hb hf hy h hchart
  obtain ⟨μ,hY⟩ := affineAmbientLinearization S hd hR hb hf hy h hchart
  let z := variationNormal (b t).e₁ (b t).e₂ Y
  let βz := circleMean L fun s ↦ ⟪Y s,deriv (b t).c s⟫_ℝ
  have hz : IsSmoothPeriodic L z := variationNormal_smooth_periodic
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hY.smooth
  obtain ⟨e,he,hfamily'⟩ := exists_affineChart S (βy := βz) h𝔾 hε hgeom hb hB hf hz hfsmall hβsmall
  have hchart' (τ : ℝ) (hτ : |τ| < e) := And.intro (hfamily' τ hτ).2.2.1 (hfamily' τ hτ).2.2.2.2.2
  have hηY := affineChartVariation S he hb hf hz h hchart'
  have hD : D = backgroundProject (b t) (toCircle L Y - toCircle L (driftVariation (b t) y η)) := by
    have H := reducedField_deriv S (βy := βy) h𝔾 hε hR hb hB hf hy hd h
      (fun τ hτ ↦ ⟨(hfamily τ hτ).1,(hfamily τ hτ).2.2⟩)
    have hY₀ : fderiv ℝ (ambientVelocityField S) i (perturbationJet L y βy) = toCircle L Y :=
      (toCircle_of_pointwise _ fun _ ↦ rfl).symm
    change D = backgroundProject (b t) (fderiv ℝ (ambientVelocityField S) i (perturbationJet L y βy) -
      toCircle L (driftVariation (b t) y η)) at H
    rw [hY₀] at H
    exact H
  rw [hD]
  exact physical_equation S hR hb hf hc.smooth h hu hU hy hη hY hηY n

end GPFilament.Coordinate
