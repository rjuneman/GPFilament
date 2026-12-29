/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateAmbientNormal
public import GPFilament.Curve.CoordinateAmbientTangent
import all GPFilament.Curve.Frame

/-! # The differentiated ambient velocity in an affine chart direction -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {b : Background} {f y : ℝ → ℝ²} {β βy δ 𝔠 a : ℝ}

omit [Fact (0 < L)] in
theorem loopVelocity_isNormal {Γ : ℝ → ℝ³} {lam : ℝ} (hlam : 0 < lam)
    (hs : ∀ s, ‖deriv Γ s‖ = lam) (s : ℝ) :
    ⟪deriv Γ s,loopVelocity L δ 𝔠 lam Γ s⟫_ℝ = 0 := by
  unfold loopVelocity tangentialField
  rw [inner_add_right,real_inner_smul_right,inner_cross_left,mul_zero,zero_add,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hs,real_inner_smul_right,
    real_inner_comm (loopField L Γ s) (deriv Γ s)]
  field_simp [hlam.ne']
  ring

private def firstFieldRow : FieldJet →L[ℝ] ℝ³ :=
  (show FieldJet →ₗ[ℝ] ℝ³ from
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦ u (0,j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

private theorem firstFieldRow_eval (Γ : ℝ → ℝ³) (s : ℝ) :
    firstFieldRow (fieldJet Γ s) = deriv Γ s := by
  ext i
  change iteratedDeriv 1 Γ s i = deriv Γ s i
  rw [iteratedDeriv_one]

theorem tangentVelocityField_eval {g : ℝ → ℝ} {lam : ℝ} (hb : b.IsSmooth L a)
    (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) (hR : 0 < R)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let Γ := b.graph f g
    tangentVelocityField S (input L b f β δ 𝔠) (s : AddCircle L) =
      liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s := by
  intro Γ
  let w := FieldVelocity.normalMap S (finitePart L) (input L b f β δ 𝔠)
  let Y := loopVelocity L δ 𝔠 lam Γ
  have hn (x : ℝ) : w (x : AddCircle L) = (Y x,⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam) :=
    normalVelocityField_eval S hb hf.smooth hf.periodic hg rfl h.ready h.graph h.speed
      h.graph_deriv h.point_domain
      (fun z k hk ↦ norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower z k hk))) x
  have hP (x : ℝ) : superposition univ Prod.snd w (x : AddCircle L) =
      ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam := by
    rw [superposition_apply (continuous_snd : Continuous (Prod.snd : ℝ³ × ℝ → ℝ)).continuousOn
      (fun _ ↦ mem_univ _),hn x]
  change ChartPrimitive.primitive (superposition univ Prod.snd w) (s : AddCircle L) = _
  rw [ChartPrimitive.primitive_apply,funext hP]
  rfl

/-- Data for the normal, mean and constant-speed parts of the ambient derivative. -/
structure AmbientLinearization (L δ 𝔠 lam : ℝ) (Γ e₁ e₂ X Y : ℝ → ℝ³) (μ : ℝ) : Prop where
  smooth : IsSmoothPeriodic L Y
  speed : ∀ s, ⟪deriv Γ s,deriv X s⟫_ℝ = lam*μ
  normal : ∀ s,
    let c := 1 + δ*(Real.log (L*lam)+𝔠)
    let aZ := liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s
    let P := readComponents (e₁ s) (e₂ s)
    P (Y s) = P ((2*c) • fieldVariation Γ X s 0 + (2*δ*μ/lam) • fieldNumerator Γ s 0 +
      δ • normalFieldVariation L lam Γ X s + (aZ/lam) • deriv X s)
  tangentMean :
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    circleMean L (fun s ↦ ⟪Y s,deriv Γ s⟫_ℝ) = circleMean L (fun s ↦ ⟪deriv V s,X s⟫_ℝ)
  tangentConstraint :
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    ∃ c : ℝ, ∀ s, ⟪deriv Γ s,deriv Y s⟫_ℝ = c - ⟪deriv V s,deriv X s⟫_ℝ

set_option maxHeartbeats 850000 in
theorem affineAmbientLinearization {g : ℝ → ℝ} {lam ρ₁ d : ℝ} (hd : 0 < d)
    (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (hbase : RecoveredGraph S b f g β lam δ 𝔠)
    (hchart : ∀ τ, |τ| < d →
      let g' := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let l' := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      b.IsChart L ρ₁ (f + τ • y) (β + τ*βy) g' l' ∧ RecoveredGraph S b (f + τ • y) g' (β + τ*βy) l' δ 𝔠) :
    let u := input L b f β δ 𝔠
    let v := perturbationJet L y βy
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    let X := b.variation y (affineTangentVariation S u y βy)
    let Y := fun s : ℝ ↦ fderiv ℝ (ambientVelocityField S) u v (s : AddCircle L)
    ∃ μ, AmbientLinearization L δ 𝔠 lam Γ e.1 e.2 X Y μ := by
  intro u v Γ₀ e X Y
  let p := affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let q := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let l := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let Γ := affineCurve S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let N (τ : ℝ) := loopVelocity L δ 𝔠 (l τ) (Γ τ)
  let V (τ : ℝ) := constantSpeedLift L (l τ) (Γ τ) (N τ)
  have hnb : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ Metric.ball 0 d := Metric.ball_mem_nhds _ hd
  have hzero : p 0 = u := by
    apply ContinuousMap.ext
    intro x
    change u x + (0 : ℝ) • v x = u x
    simp
  have hq : q 0 = g := by
    funext s
    change S.graph (read L (p 0)) (s : AddCircle L) = g s
    rw [hzero]
    exact hbase.graph s
  have hl₀ : l 0 = lam := by
    change S.speed (read L (p 0)) = lam
    rw [hzero]
    exact hbase.speed
  have hΓ₀ : Γ 0 = Γ₀ := by
    change b.graph (f + (0 : ℝ) • y) (q 0) = b.graph f g
    rw [hq,zero_smul,add_zero]
  have hI (τ : ℝ) (hτ : τ ∈ Metric.ball 0 d) : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
  have hpval (τ : ℝ) : p τ = input L b (f + τ • y) (β + τ*βy) δ 𝔠 := (input_perturbation hb hf hy τ).symm
  have hready (τ : ℝ) (hτ : τ ∈ Metric.ball 0 d) : p τ ∈ ready S := by
    rw [hpval]
    exact (hchart τ (hI τ hτ)).2.ready
  have hbaseU : p 0 ∈ ready S := hready 0 (Metric.mem_ball_self hd)
  have hchart' : ∀ τ ∈ Metric.ball 0 d, p τ ∈ chartSet L σ (R+1) := fun τ ht ↦ (hready τ ht).1.1
  have hΓ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ Γ w.2 w.1) (univ ×ˢ Metric.ball 0 d) :=
    affineCurve_smooth S hb hf hy hchart'
  have hΓp (τ : ℝ) (hτ : τ ∈ Metric.ball 0 d) : Periodic (Γ τ) L :=
    graph_periodic hb (hf.add (hy.const_smul τ)).periodic (hchart τ (hI τ hτ)).1.smooth.periodic
  have hΓs (τ : ℝ) (hτ : τ ∈ Metric.ball 0 d) : IsSmoothPeriodic L (Γ τ) :=
    ⟨graph_smooth hb (hf.add (hy.const_smul τ)).smooth (hchart τ (hI τ hτ)).1.smooth.smooth,hΓp τ hτ⟩
  have hη := affineTangentVariation_smooth S (βy := βy) hb hf hy hbase.ready.1.1
  have hXs : IsSmoothPeriodic L X := b.variation_smooth_periodic hb hy hη
  have hX (s : ℝ) : HasDerivAt (fun τ ↦ Γ τ s) (X s) 0 := affineGraph_deriv S hbase.ready.1.1 s
  have hXi (i : ℕ) (s : ℝ) : HasDerivAt (fun τ ↦ iteratedDeriv i (Γ τ) s) (iteratedDeriv i X s) 0 :=
    parameter_derivative_iterated hd hΓ hΓp hX i s
  have hp := affineInput_deriv (L := L) b f y β βy δ 𝔠 0
  have hJ (τ : ℝ) (hτ : τ ∈ Metric.ball 0 d) (s : ℝ) :
      jets S (p τ) (s : AddCircle L) = fieldJet (Γ τ) s := by
    rw [hpval]
    exact jets_recovered_eval S hb (hf.add (hy.const_smul τ)) (hchart τ (hI τ hτ)).2 s
  have hJ' := recoveredJet_deriv S hzero hp hbase.ready.1
    (fun s ↦ hnb.mono fun _ ht ↦ hJ _ ht s) (fun i s _ ↦ hXi i s)
  have hJ₀ : jets S (p 0) = toCircle L (fieldJet (Γ 0)) :=
    (toCircle_of_pointwise _ (hJ 0 (Metric.mem_ball_self hd))).symm
  have hF (τ : ℝ) (ht : τ ∈ Metric.ball 0 d) :
      ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff (Γ τ) s h ≠ 0 := fun s h hh ↦
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le ((hchart τ (hI τ ht)).2.chord_lower s h hh))
  have hN (s : ℝ) := finitePartFamily_deriv (hΓs 0 (Metric.mem_ball_self hd)) hXs
    (hF 0 (Metric.mem_ball_self hd)) hJ' hJ₀ (fun s ↦ by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ ht
      rw [show jets S (p τ) = toCircle L (fieldJet (Γ τ)) from (toCircle_of_pointwise _ (hJ τ ht)).symm]
      exact (finitePart_eval (hΓs τ ht) (hF τ ht)).2 s) s
  have hVel (τ : ℝ) (ht : τ ∈ Metric.ball 0 d) (s : ℝ) :
      ambientVelocityField S (p τ) (s : AddCircle L) = V τ s := by
    rw [hpval]
    have ⟨hc,h⟩ := hchart τ (hI τ ht)
    have hf' := hf.add (hy.const_smul τ)
    exact ambientVelocityField_eval S hb hf'.smooth hf'.periodic hc.smooth rfl h.ready h.graph h.speed
      h.graph_deriv h.point_domain (hF τ ht) s
  have hVu : TranslationEquivariant (ready S) (ambientVelocityField S) :=
    fun a z hz ↦ ⟨ready_translate S finitePart_translate a hz,(ambientVelocityField_built S).2 a z hz⟩
  have hU₀ : IsSmoothPeriodic L (fun s ↦ (stateJet f β s,backgroundJet b δ 𝔠 s)) :=
    ⟨input_smooth hb hf.smooth β δ 𝔠,input_periodic hb hf.periodic β δ 𝔠⟩
  have hV₀ := perturbationJet_smooth_periodic hy βy
  have hVs : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ V w.2 w.1) (univ ×ˢ Metric.ball 0 d) :=
    (affine_evaluation_smooth (ambientVelocityField_built S).1 hVu hU₀ hV₀ hready).congr
      (fun w hw ↦ (hVel w.2 hw.2 w.1).symm)
  have hYS : IsSmoothPeriodic L Y :=
    affine_evaluation_variation (ready_open S finitePart_domain_open) (ambientVelocityField_built S).1 hVu
      hU₀ hV₀ hbase.ready
  have hV' := ((((ambientVelocityField_built S).1.differentiableOn (by simp) _ hbaseU).differentiableAt
    ((ready_open S finitePart_domain_open).mem_nhds hbaseU)).hasFDerivAt).comp_hasDerivAt 0 hp
  have hY (s : ℝ) : HasDerivAt (fun τ ↦ V τ s) (Y s) 0 := by
    have h := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0 hV'
    rw [hzero] at h
    exact h.congr_of_eventuallyEq (hnb.mono fun τ ht ↦ (hVel τ ht s).symm)
  have hVSp (τ : ℝ) (ht : τ ∈ Metric.ball 0 d) : IsSmoothPeriodic L (V τ) := by
    let e : ℝ → ℝ × ℝ := fun s ↦ (s,τ)
    have he : ContDiff ℝ ∞ e := contDiff_id.prodMk contDiff_const
    have hm : MapsTo e univ (univ ×ˢ Metric.ball 0 d) := fun x _ ↦ ⟨mem_univ x,ht⟩
    have hsm : ContDiffOn ℝ ∞ ((fun w : ℝ × ℝ ↦ V w.2 w.1) ∘ e) univ :=
      hVs.comp he.contDiffOn hm
    refine ⟨contDiffOn_univ.mp hsm,fun s ↦ ?_⟩
    rw [← hVel τ ht (s+L),← hVel τ ht s,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hlS : ContDiffOn ℝ ∞ l (Metric.ball 0 d) :=
    S.speed_smooth.comp ((read_smooth L).comp (affineInput_smooth b f y β βy δ 𝔠)).contDiffOn hchart'
  let μ := deriv l 0
  have hl : HasDerivAt l μ 0 := ((hlS.contDiffAt (Metric.ball_mem_nhds _ hd)).differentiableAt (by simp)).hasDerivAt
  have hs (s : ℝ) : ∀ᶠ τ in 𝓝 0, ‖deriv (Γ τ) s‖ = l τ :=
    hnb.mono fun τ ht ↦ (hchart τ (hI τ ht)).1.speed s
  have h₁ (s : ℝ) : HasDerivAt (fun τ ↦ deriv (Γ τ) s) (deriv X s) 0 := by
    simpa only [iteratedDeriv_one] using hXi 1 s
  have h₂ (s : ℝ) : HasDerivAt (fun τ ↦ deriv (deriv (Γ τ)) s) (deriv (deriv X) s) 0 := by
    simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ (n := 1),iteratedDeriv_one] using hXi 2 s
  have hmu (s : ℝ) : ⟪deriv (Γ 0) s,deriv X s⟫_ℝ = lam*μ := by
    have heq : (fun τ ↦ ⟪deriv (Γ τ) s,deriv (Γ τ) s⟫_ℝ) =ᶠ[𝓝 0] fun τ ↦ l τ * l τ :=
      (hs s).mono fun τ ht ↦ by
        change ⟪deriv (Γ τ) s,deriv (Γ τ) s⟫_ℝ = l τ * l τ
        rw [real_inner_self_eq_norm_sq,ht,pow_two]
    have he := (((h₁ s).inner ℝ (h₁ s)).congr_of_eventuallyEq heq.symm).unique (hl.mul hl)
    have hi : ⟪deriv X s,deriv (Γ 0) s⟫_ℝ = ⟪deriv (Γ 0) s,deriv X s⟫_ℝ := real_inner_comm _ _
    rw [hi,hl₀] at he
    linear_combination he / 2
  refine ⟨μ,⟨hYS,fun s ↦ hΓ₀ ▸ hmu s,?_,?_,?_⟩⟩
  · intro s
    have hTa := ((((tangentVelocityField_built S).1.differentiableOn (by simp) _ hbaseU).differentiableAt
      ((ready_open S finitePart_domain_open).mem_nhds hbaseU)).hasFDerivAt).comp_hasDerivAt 0 hp
    have hTa' := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0 hTa
    have hA := hTa'.congr_of_eventuallyEq (hnb.mono fun τ ht ↦ by
      change liftComponent L (l τ) (Γ τ) (N τ) s = tangentVelocityField S (p τ) (s : AddCircle L)
      rw [hpval]
      have ⟨hc,h⟩ := hchart τ (hI τ ht)
      exact (tangentVelocityField_eval S hb (hf.add (hy.const_smul τ)) hc.smooth hR h s).symm)
    have hfr : IsFramedCurve lam (Γ 0) e.1 e.2 := hΓ₀ ▸ hbase.framed.framed
    have h' := projectedAmbient_deriv hfr hl hl₀ (h₁ s) (h₂ s) (hN s) (hs s) (hmu s) hA
    have h'' := (readComponents (e.1 s) (e.2 s)).hasFDerivAt.comp_hasDerivAt 0 (hY s)
    have hh := h''.unique (show HasDerivAt (fun τ ↦ readComponents (e.1 s) (e.2 s) (V τ s)) _ 0 from h')
    simpa only [hΓ₀] using hh
  · let Q := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) firstFieldRow
    have hΓ' := Q.hasFDerivAt.comp_hasDerivAt 0 hJ'
    have hRow (τ : ℝ) (ht : τ ∈ Metric.ball 0 d) :
        Q (jets S (p τ)) = toCircle L (deriv (Γ τ)) := by
      symm
      exact toCircle_of_pointwise _ fun s ↦ by
        change firstFieldRow (jets S (p τ) (s : AddCircle L)) = _
        rw [hJ τ ht,firstFieldRow_eval]
    have hRowX : Q (toCircle L (fieldJet X)) = toCircle L (deriv X) := by
      symm
      exact toCircle_of_pointwise _ fun s ↦ by
        change firstFieldRow (toCircle L (fieldJet X) (s : AddCircle L)) = _
        have h := Field.fieldJet_smooth_periodic hXs
        rw [toCircle_apply h.smooth.continuous h.periodic,firstFieldRow_eval]
    rw [hRowX] at hΓ'
    have hΓ'' := hΓ'.congr_of_eventuallyEq (hnb.mono fun τ ht ↦ (hRow τ ht).symm)
    have hY' : HasDerivAt (fun τ ↦ toCircle L (V τ)) (toCircle L Y) 0 := by
      rw [hzero] at hV'
      have hY₀ : fderiv ℝ (ambientVelocityField S) u v = toCircle L Y :=
        (toCircle_of_pointwise _ fun _ ↦ rfl).symm
      change HasDerivAt (ambientVelocityField S ∘ p) (fderiv ℝ (ambientVelocityField S) u v) 0 at hV'
      rw [hY₀] at hV'
      exact hV'.congr_of_eventuallyEq (hnb.mono fun τ ht ↦
        toCircle_of_pointwise _ (hVel τ ht))
    have hmean : ∀ᶠ τ in 𝓝 0, circleMean L (fun s ↦ ⟪V τ s,deriv (Γ τ) s⟫_ℝ) = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ ht
      have ⟨hc,h⟩ := hchart τ (hI τ ht)
      have hpos : 0 < l τ := by linarith [h.speed_pos]
      have hSpeed (s : ℝ) : ‖deriv (Γ τ) s‖ = l τ := hc.speed s
      have hNormal : ∀ s, ⟪deriv (Γ τ) s,N τ s⟫_ℝ = 0 := loopVelocity_isNormal hpos hSpeed
      have he (s : ℝ) : ⟪V τ s,deriv (Γ τ) s⟫_ℝ = l τ * liftComponent L (l τ) (Γ τ) (N τ) s := by
        change ⟪constantSpeedLift L (l τ) (Γ τ) (N τ) s,deriv (Γ τ) s⟫_ℝ = _
        rw [constantSpeedLift,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hSpeed s,
          real_inner_comm (deriv (Γ τ) s),hNormal s,zero_add]
        field_simp [hpos.ne']
      have hN : IsSmoothPeriodic L (N τ) := loopVelocity_smooth_periodic (hΓs τ ht) (hF τ ht)
      have hd : Continuous (fun s ↦ ⟪deriv (deriv (Γ τ)) s,N τ s⟫_ℝ / l τ) :=
        ((hΓs τ ht).deriv.deriv.smooth.continuous.inner hN.smooth.continuous).div_const _
      rw [funext he,ChartPrimitive.mean_mul,liftComponent,ChartPrimitive.primitive_mean hd,mul_zero]
    have h := ambient_tangentialMean_deriv (hΓs 0 (Metric.mem_ball_self hd)) (hVSp 0 (Metric.mem_ball_self hd))
      hXs hYS hΓ'' hY'
      (hnb.mono hΓs) (hnb.mono hVSp) hmean
    simpa only [V,N,hΓ₀,hl₀] using h
  · have hs' : ∀ᶠ τ in 𝓝 0, ∀ s, ⟪deriv (Γ τ) s,deriv (V τ) s⟫_ℝ =
        ⟪deriv (Γ τ) 0,deriv (V τ) 0⟫_ℝ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ ht
      have ⟨hc,h⟩ := hchart τ (hI τ ht)
      have hpos : 0 < l τ := by linarith [h.speed_pos]
      have hN : IsSmoothPeriodic L (N τ) := loopVelocity_smooth_periodic (hΓs τ ht) (hF τ ht)
      have hSpeed (s : ℝ) : ‖deriv (Γ τ) s‖ = l τ := hc.speed s
      have h := lifted_speed_constraint (hΓs τ ht) (hN.smooth.differentiable (by simp)) hpos hSpeed
        (loopVelocity_isNormal hpos hSpeed)
      exact fun s ↦ (h s).trans (h 0).symm
    have h := ambient_speed_deriv hd hΓ hVs hΓp (fun τ ht ↦ (hVSp τ ht).periodic) hX hY hs'
    simpa only [V,N,hΓ₀,hl₀] using h

end GPFilament.Coordinate
