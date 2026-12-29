/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateScalarActions
public import GPFilament.Curve.CoordinateAmbientRecovery

/-! # The moving-background drift term as a Fourier multiplier -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

omit [Fact (0 < L)] in
theorem driftCoefficientAt_action (p : DriftPoint) (y : ℝ²) (ψ : ℝ) :
    let X := y 0 • p.2.2 0 + y 1 • p.2.2 1 + ψ • p.2.2 2
    let V := ⟪X,p.2.1 0⟫_ℝ • p.1 0 + ⟪X,p.2.1 1⟫_ℝ • p.1 1 + ⟪X,p.2.1 2⟫_ℝ • p.1 2
    driftCoefficientAt p (complexTriple y ψ) = dotTriple p.2.1 V := by
  intro X V
  have h₀ : complexTriple y ψ 0 = (y 0 : ℂ) := rfl
  have h₁ : complexTriple y ψ 1 = (y 1 : ℂ) := rfl
  have h₂ : complexTriple y ψ 2 = (ψ : ℂ) := rfl
  rw [driftCoefficientAt,columns_apply,h₀,h₁,h₂]
  ext i
  simp only [dotTriple,PiLp.add_apply,PiLp.smul_apply,WithLp.ofLp_toLp,
    inner_add_left,real_inner_smul_left,X,V,
    Complex.ofReal_add,Complex.ofReal_mul,smul_eq_mul]
  ring

omit [Fact (0 < L)] in
theorem driftVariation_smooth_periodic {y : ℝ → ℝ²} {η : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hy : IsSmoothPeriodic L y) (hη : IsSmoothPeriodic L η) :
    IsSmoothPeriodic L (driftVariation b y η) := by
  refine ⟨?_,fun s ↦ ?_⟩
  · have h (i : Fin 2) : ContDiff ℝ ∞ (fun s ↦ y s i) :=
      (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp hy.smooth
    exact ((hη.smooth.smul hb.c'.deriv.smooth).add ((h 0).smul hb.e₁'.smooth)).add
      ((h 1).smul hb.e₂'.smooth)
  · unfold driftVariation
    rw [hη.periodic s,hy.periodic s,hb.c'.deriv.periodic s,hb.e₁'.periodic s,hb.e₂'.periodic s]

theorem drift_action (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠)
    {y : ℝ → ℝ²} {η : ℝ → ℝ} (hy : IsSmoothPeriodic L y) (hη : IsSmoothPeriodic L η) :
    let u := input L b f β δ 𝔠
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let X := b.variation y η
    let V := driftVariation b y η
    let W := AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e.1 e.2 X))
    meanProjection.apply ((multiplierMatrix (driftCoefficient S)
      (retainedField 6 u,shiftedField 6 (by decide) u)).apply W) =
      directionFourier (backgroundProject b (toCircle L V)) := by
  intro u e Γ X V W
  let T := framedTangent lam Γ
  let z := fullLoopComponents lam Γ e.1 e.2 X
  have hX : IsSmoothPeriodic L X := b.variation_smooth_periodic hb hy hη
  have hz : IsSmoothPeriodic L z := fullLoopComponents_smooth h.framed hX
  have hu : retainedField 6 u ∈ loopFrameDomain S :=
    (frameDomain_retainedField_iff S (by decide : 3 ≤ 6) u).mpr h.loopDomain
  have hM := multiplierMatrix_retained_action (loopFrameDomain_open S) (driftCoefficient_built S)
    (loopFrameDomain_translate S) hb hf (by decide : 6 < 9) hu hz
  have hV : IsSmoothPeriodic L V := driftVariation_smooth_periodic hb hy hη
  let v := variationNormal b.e₁ b.e₂ V
  let φ (s : ℝ) := ⟪V s,deriv b.c s⟫_ℝ
  rw [hM,backgroundProject_fourier hb hV]
  suffices hh : (fun s : ℝ ↦ driftCoefficient S (retainedField 6 u) (s : AddCircle L) (z s)) =
      (fun s ↦ complexTriple (v s) (φ s)) by
    rw [hh]
    have hv := variationNormal_smooth_periodic ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
      ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hV
    have hc : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
    have hφ : IsSmoothPeriodic L φ := ⟨hV.smooth.inner ℝ hc.deriv.smooth,fun x ↦ by
      change ⟪V (x+L),deriv b.c (x+L)⟫_ℝ = _
      rw [hV.periodic x,hc.deriv.periodic x]⟩
    exact meanProjection_coefficient hv hφ
  funext s
  let bg : Fin 3 → ℝ³ := ![b.e₁ s,b.e₂ s,deriv b.c s]
  let rate : Fin 3 → ℝ³ := ![b.e₁' s,b.e₂' s,deriv b.c' s]
  let eLoop : Fin 3 → ℝ³ := ![e.1 s,e.2 s,T s]
  have hbg : backgroundFrameRows (retainedField 6 u) (s : AddCircle L) = bg := by
    rw [backgroundFrameRows_apply,retainedField_apply,input_apply L hb hf.smooth hf.periodic]
    rfl
  have hrate : backgroundDriftRows (retainedField 6 u) (s : AddCircle L) = rate := by
    funext j
    change ![(backgroundRow (L := L) 0 4 : Path L InputJet → Path L ℝ³),
        backgroundRow 0 5,backgroundRow 1 3] j (retainedField 6 u) (s : AddCircle L) = rate j
    fin_cases j
    all_goals
      change (retainedField 6 u (s : AddCircle L)).2.1 _ _ = _
      rw [retainedField_apply,input_apply L hb hf.smooth hf.periodic]
      simp [truncateFieldRows,rate,backgroundJet]
  have he : loopFrameRows S (retainedField 6 u) (s : AddCircle L) = eLoop := by
    rw [loopFrameRows_retainedField S (by decide) h.loopDomain,loopFrameRows,vectorTriple_apply]
    have hF := (loop_frame_actual S hb h).2 s
    rw [hF.1,hF.2.1,hF.2.2]
  rw [driftCoefficient,superposition_apply driftCoefficientAt_smooth.continuous.continuousOn
    (fun _ ↦ mem_univ _)]
  change driftCoefficientAt (backgroundDriftRows (retainedField 6 u) (s : AddCircle L),
    backgroundFrameRows (retainedField 6 u) (s : AddCircle L),loopFrameRows S (retainedField 6 u) (s : AddCircle L))
    (z s) = _
  rw [hbg,hrate,he]
  change driftCoefficientAt (rate,bg,eLoop) (complexTriple (variationNormal e.1 e.2 X s) ⟪X s,T s⟫_ℝ) = _
  rw [driftCoefficientAt_action]
  dsimp only
  have hExp : variationNormal e.1 e.2 X s 0 • eLoop 0 + variationNormal e.1 e.2 X s 1 • eLoop 1 +
      ⟪X s,T s⟫_ℝ • eLoop 2 = X s := by
    change ⟪X s,e.1 s⟫_ℝ • e.1 s + ⟪X s,e.2 s⟫_ℝ • e.2 s + ⟪X s,T s⟫_ℝ • T s = _
    rw [add_comm _ (⟪X s,T s⟫_ℝ • T s),← add_assoc]
    exact h.framed.framed.expand s (X s)
  rw [hExp]
  obtain ⟨hc₀,hc₁,hc₂⟩ := b.variation_components hb y η s
  change dotTriple bg (⟪X s,b.e₁ s⟫_ℝ • b.e₁' s + ⟪X s,b.e₂ s⟫_ℝ • b.e₂' s +
    ⟪X s,deriv b.c s⟫_ℝ • deriv b.c' s) = _
  change ⟪X s,b.e₁ s⟫_ℝ = y s 0 at hc₀
  change ⟪X s,b.e₂ s⟫_ℝ = y s 1 at hc₁
  change ⟪X s,deriv b.c s⟫_ℝ = η s at hc₂
  rw [hc₀,hc₁,hc₂]
  have heq : y s 0 • b.e₁' s + y s 1 • b.e₂' s + η s • deriv b.c' s = V s := by
    simp [V,driftVariation]
    abel
  rw [heq]
  ext i
  fin_cases i <;> rfl

end GPFilament.Coordinate
