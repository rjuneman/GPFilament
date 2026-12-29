/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraintAction
public import GPFilament.Curve.CoordinateScalarActions
public import GPFilament.Curve.CoordinateLeading

/-! # The correction from the background constant-speed constraint -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem tangentCorrection_action (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) {ξ : ℝ → ℝ} (hξ : IsSmoothPeriodic L ξ) :
    let p := coordinateInput (input L b f β δ 𝔠)
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    (multiplierMatrix (tangentCorrectionCoefficient S) p).apply (tangentCoeff L ξ) =
      AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e.1 e.2 fun s ↦ ξ s • deriv b.c s)) := by
  intro p e Γ
  let T := framedTangent lam Γ
  let v (s : ℝ) := ![e.1 s,e.2 s,T s]
  let A (s : ℝ) := columns 0 0 (dotTriple (v s) (deriv b.c s))
  have hp : p.1 ∈ loopFrameDomain S := loopFrameDomain_cutInput S (by decide : 3 ≤ 3) h.loopDomain
  have hFrame (s : ℝ) : loopFrameRows S p.1 (s : AddCircle L) = v s := by
    change loopFrameRows S (cutInput 3 (input L b f β δ 𝔠)) (s : AddCircle L) = _
    have hi := frameInput_cutInput S (by decide : 3 ≤ 3) h.ready.1
    unfold loopFrameRows loopSecond loopFirst loopTangent
    rw [hi]
    have hF := (loop_frame_actual S hb h).2 s
    change vectorTriple (loopFirst S (input L b f β δ 𝔠)) (loopSecond S (input L b f β δ 𝔠))
      (loopTangent S (input L b f β δ 𝔠)) (s : AddCircle L) = _
    rw [vectorTriple_apply,hF.1,hF.2.1,hF.2.2]
  have hb₀ (s : ℝ) : backgroundRow 0 0 p.1 (s : AddCircle L) = deriv b.c s := by
    change (cutInput 3 (input L b f β δ 𝔠) (s : AddCircle L)).2.1 0 0 = _
    rw [cutInput_apply,input_apply L hb hf.smooth hf.periodic]
    rfl
  have hC : multiplierMatrix (tangentCorrectionCoefficient S) p = multiplyField (L := L) A := by
    apply multiplierMatrix_coordinate_eq (loopFrameDomain_open S) (tangentCorrectionCoefficient_built S)
      (loopFrameDomain_translate S) hb hf hp
    intro s
    have H : ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ³) × ℝ³ ↦ columns 0 0 (dotTriple p.1 p.2)) :=
      tangentColumn_smooth.comp dotTriple_smooth
    rw [tangentCorrectionCoefficient,superposition_apply H.continuous.continuousOn (fun _ ↦ mem_univ _)]
    change columns 0 0 (dotTriple (loopFrameRows S p.1 (s : AddCircle L))
      (backgroundRow 0 0 p.1 (s : AddCircle L))) = _
    rw [hFrame,hb₀]
  let z (s : ℝ) := complexTriple 0 (ξ s)
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic IsSmoothPeriodic.zero hξ
  have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hb' : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hv : IsSmoothPeriodic L v := by
    refine ⟨contDiff_pi.mpr fun i ↦ ?_,fun s ↦ ?_⟩
    · fin_cases i
      · exact h.framed.framed.smooth_fst
      · exact h.framed.framed.smooth_snd
      · exact hT.smooth
    · change ![e.1 (s+L),e.2 (s+L),T (s+L)] = v s
      rw [h.framed.periodic_fst s,h.framed.periodic_snd s,hT.periodic s]
  have hA : IsSmoothPeriodic L A := ⟨tangentColumn_smooth.comp
      (dotTriple_smooth.comp (hv.smooth.prodMk hb'.deriv.smooth)),fun s ↦ by
    change columns 0 0 (dotTriple (v (s+L)) (deriv b.c (s+L))) = _
    rw [hv.periodic s,hb'.deriv.periodic s]⟩
  rw [hC,multiplyField]
  change (multiplication L (toCircle L fun s ↦ (A s,deriv A s))).apply
    (AddCircle.fourierCoeff (toCircle L z)) = _
  rw [multiplication_action (hA.smooth.of_le (by simp)) hA.periodic hz]
  congr 3
  funext s
  simp only [A,columns_apply,smul_zero,zero_add]
  ext i
  fin_cases i <;> simp [z,v,T,fullLoopComponents,variationNormal,dotTriple,complexTriple,real_inner_smul_left,
    Complex.ofReal_mul,PiLp.smul_apply]

theorem constraintRemainder_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X : ℝ → ℝ³} (hX : IsSmoothPeriodic L X)
    {μ : ℝ} (hμ : ∀ s, ⟪deriv (b.graph f g) s,deriv X s⟫_ℝ = μ)
    {η : ℝ → ℝ} (hη : IsSmoothPeriodic L η) (hmean : circleMean L η = 0)
    (hp : (coordinateInput (input L b f β δ 𝔠)).1 ∈ tangentDensityDomain S)
    (hv : retainedField 6 (input L b f β δ 𝔠) ∈ tangentForcingDerivativeDomain S)
    (hs : ‖tangentConstraintCorrection S (coordinateInput (input L b f β δ 𝔠))‖ < 1)
    {c : ℝ}
    (hconstraint : ∀ s,
      let Γ := b.graph f g
      let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
      ⟪deriv Γ s,deriv b.c s⟫_ℝ * deriv η s + ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ * η s =
        c + ⟪deriv V s,deriv X s⟫_ℝ) :
    let u := input L b f β δ 𝔠
    let p := coordinateInput u
    let v := remainderInput u
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    let W := ambientLoopFourier (L := L) lam Γ e.1 e.2 X
    let C := multiplierMatrix (coefficientValue S 2) p
    (constraintRemainder S v p (loopLiftMatrix L C)).apply W =
      AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e.1 e.2 fun s ↦ η s • deriv b.c s)) := by
  intro u p v Γ e W C
  let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
  let A (s : ℝ) := ⟪deriv Γ s,deriv b.c s⟫_ℝ
  let B (s : ℝ) := ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ
  let d (s : ℝ) := (A s)⁻¹
  let b₀ (s : ℝ) := B s / A s
  let q (s : ℝ) := d s • deriv V s
  let φ (s : ℝ) := ⟪q s,X s⟫_ℝ
  let w (s : ℝ) := ⟪deriv q s,X s⟫_ℝ + b₀ s * φ s
  let F := composition (multiplierMatrix (tangentForceCoefficient S) v) (loopLiftMatrix L C)
  let G := composition (multiplierMatrix (tangentIntegratedCoefficient S) v) (loopLiftMatrix L C)
  let D := multiplierMatrix (tangentDensityCoefficient S) p
  let E := multiplierMatrix (tangentRatioCoefficient S) p
  obtain ⟨hA,hmeanD,hD,hE⟩ := physicalTangentConstraints S hb hf h hp
  have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have hB : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hA' : IsSmoothPeriodic L A := ⟨hΓ.deriv.smooth.inner ℝ hB.deriv.smooth,fun x ↦ by
    change ⟪deriv Γ (x+L),deriv b.c (x+L)⟫_ℝ = _
    rw [hΓ.deriv.periodic x,hB.deriv.periodic x]⟩
  have hB' : IsSmoothPeriodic L B := ⟨hΓ.deriv.smooth.inner ℝ hB.deriv.deriv.smooth,fun x ↦ by
    change ⟪deriv Γ (x+L),deriv (deriv b.c) (x+L)⟫_ℝ = _
    rw [hΓ.deriv.periodic x,hB.deriv.deriv.periodic x]⟩
  have hd : IsSmoothPeriodic L d := ⟨hA'.smooth.inv (fun x ↦ (hA x).ne'),hA'.periodic.comp _⟩
  have hb' : IsSmoothPeriodic L b₀ := ⟨hB'.smooth.div hA'.smooth (fun x ↦ (hA x).ne'),fun s ↦ by
    change B (s+L) / A (s+L) = _
    rw [hA'.periodic s,hB'.periodic s]⟩
  have hne (s h₀ : ℝ) (hh : h₀ ∈ Field.HalfPeriod L) : dividedDiff Γ s h₀ ≠ 0 :=
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower s h₀ hh))
  have hV : IsSmoothPeriodic L V := by
    have h₀ := loopVelocity_smooth_periodic (δ := δ) (𝔠 := 𝔠) (lam := lam) hΓ hne
    have h₁ := ambientLiftComponent_smooth_periodic h.framed hne δ 𝔠
    refine ⟨h₀.smooth.add ((h₁.smooth.div_const _).smul hΓ.deriv.smooth),fun s ↦ ?_⟩
    unfold V constantSpeedLift
    rw [h₀.periodic s,h₁.periodic s,hΓ.deriv.periodic s]
  have hq : IsSmoothPeriodic L q := ⟨hd.smooth.smul hV.deriv.smooth,fun x ↦ by
    change d (x+L) • deriv V (x+L) = _
    rw [hd.periodic x,hV.deriv.periodic x]⟩
  have hφ : IsSmoothPeriodic L φ := ⟨hq.smooth.inner ℝ hX.smooth,fun x ↦ by
    change ⟪q (x+L),X (x+L)⟫_ℝ = _
    rw [hq.periodic x,hX.periodic x]⟩
  have hw : IsSmoothPeriodic L w :=
    ⟨(hq.deriv.smooth.inner ℝ hX.smooth).add (hb'.smooth.mul hφ.smooth),fun x ↦ by
      change ⟪deriv q (x+L),X (x+L)⟫_ℝ + b₀ (x+L) * φ (x+L) = _
      rw [hq.deriv.periodic x,hX.periodic x,hb'.periodic x,hφ.periodic x]⟩
  have hspec := forced_tangent_primitive hA'.smooth (fun x ↦ (hA x).ne') hB'.smooth.continuous
    hV.deriv.smooth hX hη hA'.periodic hV.deriv.periodic hmean hconstraint hmeanD
  simp only [zero_sub] at hspec
  have hw₀ : IsRapid W := directionCoeff_rapid
    (variationNormal_smooth_periodic ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩
      ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩ hX) _
  have hS : Summable (fun n ↦ ‖W n‖) := by simpa using hw₀ 0
  have hW (n : ℤ) : ‖W n‖ ≤ ∑' k, ‖W k‖ := hS.le_tsum n (fun _ _ ↦ norm_nonneg _)
  have hLift := loopLift_physical S hb hf h hX hμ
  have hF : F.apply W = tangentCoeff L φ := by
    unfold F
    rw [composition_action _ _ hW,hLift]
    exact tangentForce_action S hR hb hf hg h hX hv.1
  have hG : G.apply W = tangentCoeff L w := by
    unfold G
    rw [composition_action _ _ hW,hLift]
    exact tangentIntegrated_action S hR hb hf hg h hX hv
  have hDefect : (tangentDefectMatrix L D E F G).apply W = tangentCoeff L η := by
    rw [show D = _ from hD,show E = _ from hE]
    apply tangentDefectMatrix_action hW hd hb' hφ hw hη hF hG hspec
    have he : tangentConstraintCorrection S p = tangentConstraintMatrix L D E := rfl
    rwa [he,show D = _ from hD,show E = _ from hE] at hs
  unfold constraintRemainder
  rw [composition_action _ _ hW,hDefect]
  exact tangentCorrection_action S hb hf h hη

end GPFilament.Coordinate
