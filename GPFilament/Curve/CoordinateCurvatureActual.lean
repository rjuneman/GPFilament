/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalCoefficients
public import GPFilament.Curve.CoordinateRetained

/-! # Evaluation of the loop curvature and its derivative on graph jets -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem loop_frame_actual (hb : b.IsSmooth L a) (h : RecoveredGraph S b f g β lam δ 𝔠) :
    let u := input L b f β δ 𝔠
    let T := framedTangent lam (b.graph f g)
    let e := b.loopFrame L lam f g
    frameRate L (frameInput S u) = frameConnection e.1 e.2 0 ∧
      ∀ s : ℝ, loopTangent S u (s : AddCircle L) = T s ∧
        loopFirst S u (s : AddCircle L) = e.1 s ∧ loopSecond S u (s : AddCircle L) = e.2 s := by
  intro u T e
  have hΓ : IsSmoothPeriodic L (b.graph f g) := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have hT : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _,fun s ↦ by
    change lam⁻¹ • deriv (b.graph f g) (s+L) = lam⁻¹ • deriv (b.graph f g) s
    rw [hΓ.deriv.periodic s]⟩
  have hunit (s : ℝ) : ‖T s‖ = 1 := by
    change ‖lam⁻¹ • deriv (b.graph f g) s‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.framed.framed.pos),
      h.framed.framed.speed s,inv_mul_cancel₀ h.framed.framed.pos.ne']
  have he : IsSmoothPeriodic L b.e₁ := ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
  have ha := periodicFrame_spec (Fact.out : 0 < L) hT he hunit h.transverse
  refine ⟨?_,(loopFrame_eval S h.ready.1 hT he hunit h.transverse h.frameInput).2⟩
  rw [h.frameInput,(firstFrame_actual hT he hunit h.transverse).2.2]
  exact (ha.2.2.2.2.1 0).symm

theorem loopCurvature_cutInput {m : ℕ} (hm : 3 ≤ m) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    loopCurvature S (cutInput m u) = loopCurvature S u := by
  have he := frameInput_cutInput S hm hu.1
  unfold loopCurvature graphNormalRead loopSecond loopFirst loopTangent
  rw [he,graphRows_cutInput S hm (by decide : 1+2 ≤ 9) hu.1,read_cutInput (by omega : 2 ≤ m)]

theorem loopCurvature_retainedField {m : ℕ} (hm : 3 ≤ m) {u : Path L InputJet}
    (hu : u ∈ loopFrameDomain S) : loopCurvature S (retainedField m u) = loopCurvature S u := by
  have h' := (frameDomain_retainedField_iff S hm u).mpr hu
  rw [← loopCurvature_cutInput S le_rfl h',cutInput_retainedField hm,loopCurvature_cutInput S le_rfl hu]

theorem loopCurvature_actual (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let e := b.loopFrame L lam f g
    loopCurvature S (input L b f β δ 𝔠) (s : AddCircle L) = normalCurvature lam (b.graph f g) e.1 e.2 s := by
  intro e
  let u := input L b f β δ 𝔠
  let x : AddCircle L := s
  have hr : graphRows S 1 (by decide) u x = deriv (deriv (b.graph f g)) s := by
    rw [graphRows_actual S hb hf.smooth hf.periodic rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  have hF := (loop_frame_actual S hb h).2 s
  change (S.speed (read L u))⁻¹^2 • graphNormalRead S (graphRows S 1 (by decide)) u x = _
  rw [h.speed,graphNormalRead,superposition_apply (readComponents_smooth.continuous.continuousOn)
    (fun _ ↦ mem_univ _)]
  change lam⁻¹^2 • readComponents (loopFirst S u x) (loopSecond S u x)
    (graphRows S 1 (by decide) u x) = _
  rw [hF.2.1,hF.2.2,hr]
  ext i
  fin_cases i <;> simp [e,normalCurvature,readComponents,smul_eq_mul,div_eq_inv_mul,inv_pow]

theorem curvatureSpatial_actual (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let e := b.loopFrame L lam f g
    curvatureSpatial S (input L b f β δ 𝔠) (s : AddCircle L) =
      deriv (normalCurvature lam (b.graph f g) e.1 e.2) s := by
  intro e
  let u := input L b f β δ 𝔠
  let p := fun s ↦ truncateInput 3 (stateJet f β s,backgroundJet b δ 𝔠 s)
  have hp : IsSmoothPeriodic L p := ⟨(truncateInput_smooth 3).comp (input_smooth hb hf.smooth β δ 𝔠),
    (input_periodic hb hf.periodic β δ 𝔠).comp (truncateInput 3)⟩
  have h₀ : toCircle L p = cutInput 3 u := toCircle_of_pointwise _ fun x ↦ by
    rw [cutInput_apply,input_apply L hb hf.smooth hf.periodic]
  have h₁ : toCircle L (deriv p) = shiftRows 3 (by decide) u := toCircle_of_pointwise _ fun x ↦ by
    rw [shiftRows,superposition_apply (shiftedInput_smooth 3 (by decide)).continuous.continuousOn
      (fun _ ↦ mem_univ _),input_apply L hb hf.smooth hf.periodic,
      (hasDerivAt_cutInput_jet hb hf.smooth β δ 𝔠 3 (by decide) x).deriv]
  have hU : toCircle L p ∈ loopFrameDomain S := h₀ ▸ loopFrameDomain_cutInput S le_rfl h.loopDomain
  have he : TranslationEquivariant (loopFrameDomain S) (loopCurvature S) := fun a u hu ↦
    ⟨loopFrameDomain_translate S a hu,(loopCurvature_built S).2 a u hu⟩
  have hd := (hasDerivAt_evaluation (loopFrameDomain_open S)
    (loopCurvature_built S).1 he hp hU s).deriv
  rw [h₀,h₁,loopCurvature_cutInput S le_rfl h.loopDomain,
    funext (loopCurvature_actual S hb hf h)] at hd
  exact hd.symm

theorem curvatureCovariant_actual (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) {n : ℕ} (hn : 3 < n) (s : ℝ) :
    let e := b.loopFrame L lam f g
    curvatureCovariant S (retainedField n (input L b f β δ 𝔠)) (s : AddCircle L) =
      covariantDeriv (frameConnection e.1 e.2 0) (normalCurvature lam (b.graph f g) e.1 e.2) s := by
  intro e
  let u := input L b f β δ 𝔠
  have h' := (frameDomain_retainedField_iff S hn.le u).mpr h.loopDomain
  have hfR : frameInput S (retainedField n u) = frameInput S u := by
    rw [← frameInput_cutInput S le_rfl h'.1,cutInput_retainedField hn.le,
      frameInput_cutInput S le_rfl h.loopDomain.1]
  have hd : curvatureSpatial S (retainedField n u) = curvatureSpatial S u := by
    unfold curvatureSpatial
    rw [cutInput_retainedField hn.le,shiftRows_retainedField (by decide) hn]
  change curvatureSpatial S (retainedField n u) (s : AddCircle L) +
    frameRate L (frameInput S (retainedField n u)) • rotR
      (loopCurvature S (retainedField n u) (s : AddCircle L)) = _
  rw [hd,hfR,curvatureSpatial_actual S hb hf h,loopCurvature_retainedField S hn.le h.loopDomain,
    loopCurvature_actual S hb hf h,(loop_frame_actual S hb h).1]
  rfl

end GPFilament.Coordinate
