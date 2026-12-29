/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFamily

/-! # Derivatives of the graph and its speed in a chart direction -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fact (0 < L)] in
/-- Differentiate spatial derivatives along a smooth parameter family near zero. -/
theorem parameter_derivative_iterated {f : ℝ → ℝ → E} {X : ℝ → E} {d : ℝ} (hd : 0 < d)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f p.2 p.1) (univ ×ˢ Metric.ball 0 d))
    (hp : ∀ τ ∈ Metric.ball 0 d, Periodic (f τ) L)
    (hX : ∀ s, HasDerivAt (fun τ ↦ f τ s) (X s) 0) (i : ℕ) (s : ℝ) :
    HasDerivAt (fun τ ↦ iteratedDeriv i (f τ) s) (iteratedDeriv i X s) 0 := by
  let e := d/2
  have he : 0 < e := half_pos hd
  have h2e : 0 < 2*e := by positivity
  have hspan (t : ℝ) (ht : t ∈ Icc 0 (2*e)) : t-e ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    change 0 ≤ t ∧ t ≤ 2*e at ht
    dsimp [e] at ht ⊢
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let g (s t : ℝ) := f (t-e) s
  have hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 (2*e)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      (fun p hp' ↦ ⟨mem_univ _,hspan p.2 hp'.2⟩)
  have hp' (t : ℝ) (ht : t ∈ Icc 0 (2*e)) : Periodic (g · t) L := hp _ (hspan t ht)
  have ht : e ∈ Icc 0 (2*e) := ⟨he.le,by linarith⟩
  have hI : Icc 0 (2*e) ∈ 𝓝 e := Icc_mem_nhds he (by linarith)
  have hD (s : ℝ) : derivWithin (g s) (Icc 0 (2*e)) e = X s := by
    have hτ : HasDerivAt (fun t : ℝ ↦ t-e) 1 e := (hasDerivAt_id _).sub_const _
    have h := (hX s).scomp_of_eq e hτ (sub_self e).symm
    have h' : HasDerivAt (g s) (X s) e := by simpa only [one_smul,Function.comp_def,g] using h
    exact h'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h2e _ ht)
  have h := (spatialSlice_time_derivative h2e hg hp' ht i s).hasDerivAt hI
  rw [funext hD] at h
  have hτ : HasDerivAt (fun t : ℝ ↦ t+e) 1 0 := (hasDerivAt_id _).add_const _
  have hh := h.scomp_of_eq 0 hτ (zero_add e).symm
  have hfun : (fun t ↦ iteratedDeriv i (g · t) s) ∘ (fun t : ℝ ↦ t+e) =
      fun t ↦ iteratedDeriv i (f t) s := by
    funext t
    change iteratedDeriv i (f (t+e-e)) s = _
    rw [add_sub_cancel_right]
  rw [hfun,one_smul] at hh
  exact hh

/-- A smooth real-circle map has a smooth spatially evaluated first variation. -/
theorem affine_evaluation_variation {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set (Path L A)} (hU : IsOpen U) {G : Path L A → Path L B} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) {u v : ℝ → A} (hu : IsSmoothPeriodic L u) (hv : IsSmoothPeriodic L v)
    (h : toCircle L u ∈ U) :
    IsSmoothPeriodic L (fun s : ℝ ↦ fderiv ℝ G (toCircle L u) (toCircle L v) (s : AddCircle L)) := by
  let ev : Path L B →L[ℝ] B := ContinuousMap.evalCLM ℝ 0
  have hD := hG.fderiv_of_isOpen (m := ∞) hU (by simp)
  have ht : ∀ s : ℝ, translateCircle s (toCircle L u) ∈ U := fun s ↦ (he s _ h).1
  have hs : ContDiff ℝ ∞ (fun s ↦ ev (fderiv ℝ G (translateCircle s (toCircle L u))
      (translateCircle s (toCircle L v)))) :=
    ev.contDiff.comp ((hD.comp_contDiff (translateCircle_smooth hu) ht).clm_apply (translateCircle_smooth hv))
  have hh (s : ℝ) : ev (fderiv ℝ G (translateCircle s (toCircle L u)) (translateCircle s (toCircle L v))) =
      fderiv ℝ G (toCircle L u) (toCircle L v) (s : AddCircle L) := by
    change fderiv ℝ G (translateCircle s (toCircle L u)) (translateCircle s (toCircle L v)) 0 = _
    rw [fderiv_translate hU hG he s h,translateCircle_apply,zero_add]
  exact ⟨(funext hh) ▸ hs,fun s ↦ by rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]⟩

variable {b : Background} {f y : ℝ → ℝ²} {β βy δ 𝔠 a : ℝ}

/-- The derivative of the recovered tangent component in the given chart direction. -/
def affineTangentVariation (u : Path L InputJet) (y : ℝ → ℝ²) (β : ℝ) : ℝ → ℝ :=
  fun s ↦ fderiv ℝ (recoveredTangentGraph S) u (perturbationJet L y β) (s : AddCircle L)

theorem affineTangentVariation_smooth (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (h : input L b f β δ 𝔠 ∈ chartSet L σ (R+1)) :
    IsSmoothPeriodic L (affineTangentVariation S (input L b f β δ 𝔠) y βy) := by
  let u := fun s ↦ (stateJet f β s,backgroundJet b δ 𝔠 s)
  let v := fun s ↦ (stateJet y βy s,(0 : BackgroundJet))
  have hu : IsSmoothPeriodic L u := ⟨input_smooth hb hf.smooth β δ 𝔠,input_periodic hb hf.periodic β δ 𝔠⟩
  have hv : IsSmoothPeriodic L v := perturbationJet_smooth_periodic hy βy
  exact affine_evaluation_variation (chartSet_open σ (R+1)) (recoveredTangentGraph_smooth S)
    (recoveredTangentGraph_translate S) hu hv h

theorem affineGraph_deriv (hin : input L b f β δ 𝔠 ∈ chartSet L σ (R+1)) (s : ℝ) :
    HasDerivAt
      (fun τ ↦ affineCurve S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ s)
      (b.variation y (affineTangentVariation S (input L b f β δ 𝔠) y βy) s) 0 := by
  let u := affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  have hzero : u 0 = input L b f β δ 𝔠 := by simp [u,affineInput]
  have h : HasFDerivAt (recoveredTangentGraph S)
      (fderiv ℝ (recoveredTangentGraph S) (u 0)) (u 0) :=
    (((recoveredTangentGraph_smooth S).differentiableOn (by simp) _ (hzero ▸ hin)).differentiableAt
      ((chartSet_open σ (R+1)).mem_nhds (hzero ▸ hin))).hasFDerivAt
  have h' := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0
    (h.comp_hasDerivAt 0 (affineInput_deriv b f y β βy δ 𝔠 0))
  have hτ (i : Fin 2) : HasDerivAt (fun τ : ℝ ↦ (f + τ • y) s i) (y s i) 0 := by
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (y s i)).const_add (f s i))
  have h'' := (((h'.smul_const (deriv b.c s)).const_add (b.c s)).add
    ((hτ 0).smul_const (b.e₁ s))).add ((hτ 1).smul_const (b.e₂ s))
  rw [hzero] at h''
  exact h''

theorem affineChartVariation {g : ℝ → ℝ} {lam ρ₁ d : ℝ} (hd : 0 < d)
    (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (hbase : RecoveredGraph S b f g β lam δ 𝔠)
    (hchart : ∀ τ, |τ| < d →
      let g' := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let l' := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      b.IsChart L ρ₁ (f + τ • y) (β + τ*βy) g' l' ∧ RecoveredGraph S b (f + τ • y) g' (β + τ*βy) l' δ 𝔠) :
    b.IsChartVariation L f g y βy (affineTangentVariation S (input L b f β δ 𝔠) y βy) := by
  let u := input L b f β δ 𝔠
  let p := affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let q := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let l := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let Γ := affineCurve S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let η := affineTangentVariation S u y βy
  let X := b.variation y η
  have hzero : p 0 = u := by
    apply ContinuousMap.ext
    intro x
    change u x + (0 : ℝ) • perturbationJet L y βy x = u x
    simp
  have hq : q 0 = g := by
    funext s
    change recoveredTangentGraph S (p 0) (s : AddCircle L) = _
    rw [hzero]
    exact hbase.graph s
  have hΓ : Γ 0 = b.graph f g := by
    change b.graph (f + (0 : ℝ) • y) (q 0) = _
    rw [hq,zero_smul,add_zero]
  have hI : ∀ τ ∈ Metric.ball 0 d, p τ ∈ chartSet L σ (R+1) := by
    intro τ hτ
    have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
    have h := (hchart τ hτ').2.ready.1.1
    rwa [input_perturbation hb hf hy τ] at h
  have hη : IsSmoothPeriodic L η := affineTangentVariation_smooth S hb hf hy hbase.ready.1.1
  refine ⟨hη,?_,?_⟩
  · have h' : HasFDerivAt (recoveredTangentGraph S)
        (fderiv ℝ (recoveredTangentGraph S) (p 0)) (p 0) :=
      ((recoveredTangentGraph_smooth S).differentiableOn (by simp) _ (hI 0 (Metric.mem_ball_self hd)) |>.differentiableAt
        ((chartSet_open σ (R+1)).mem_nhds (hI 0 (Metric.mem_ball_self hd)))).hasFDerivAt
    have hmp := (ChartPrimitive.mean (L := L)).hasFDerivAt.comp_hasDerivAt 0
      (h'.comp_hasDerivAt 0 (affineInput_deriv b f y β βy δ 𝔠 0))
    have hm : HasDerivAt (fun τ ↦ ChartPrimitive.mean (recoveredTangentGraph S (p τ))) (circleMean L η) 0 := by
      rw [hzero] at hmp
      exact hmp
    have hme : (fun τ ↦ ChartPrimitive.mean (recoveredTangentGraph S (p τ))) =ᶠ[𝓝 0] fun τ ↦ β + τ*βy := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ hτ
      have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
      exact (hchart τ hτ').1.mean
    have hlin : HasDerivAt (fun τ : ℝ ↦ β + τ*βy) βy 0 := by
      simpa only [one_mul,id_eq] using (((hasDerivAt_id (0 : ℝ)).mul_const βy).const_add β)
    exact (hm.congr_of_eventuallyEq hme.symm).unique hlin
  · have hs : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ Γ w.2 w.1) (univ ×ˢ Metric.ball 0 d) :=
      affineCurve_smooth S hb hf hy hI
    have hp (τ : ℝ) (hτ : τ ∈ Metric.ball 0 d) : Periodic (Γ τ) L := by
      have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
      have hc := (hchart τ hτ').1
      exact graph_periodic hb hc.graph_smooth.2 hc.smooth.periodic
    have hX (s : ℝ) : HasDerivAt (fun τ ↦ Γ τ s) (X s) 0 :=
      affineGraph_deriv S hbase.ready.1.1 s
    have hX' (s : ℝ) : HasDerivAt (fun τ ↦ deriv (Γ τ) s) (deriv X s) 0 := by
      simpa only [iteratedDeriv_one] using parameter_derivative_iterated hd hs hp hX 1 s
    have hlS : ContDiffOn ℝ ∞ l (Metric.ball 0 d) :=
      S.speed_smooth.comp ((read_smooth L).comp (affineInput_smooth b f y β βy δ 𝔠)).contDiffOn
        (fun τ hτ ↦ hI τ hτ)
    have hl : HasDerivAt l (deriv l 0) 0 :=
      ((hlS.contDiffAt (Metric.ball_mem_nhds _ hd)).differentiableAt (by simp)).hasDerivAt
    refine ⟨l 0 * deriv l 0,fun s ↦ ?_⟩
    have hnorm : (fun τ ↦ ⟪deriv (Γ τ) s,deriv (Γ τ) s⟫_ℝ) =ᶠ[𝓝 0] fun τ ↦ l τ * l τ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ hτ
      have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
      have hc := (hchart τ hτ').1
      rw [real_inner_self_eq_norm_sq,show ‖deriv (Γ τ) s‖ = l τ from hc.speed s,pow_two]
    have he := ((hX' s).inner ℝ (hX' s)).congr_of_eventuallyEq hnorm.symm
    have hu := he.unique (hl.mul hl)
    rw [hΓ] at hu
    have hi : ⟪deriv X s,deriv (b.graph f g) s⟫_ℝ = ⟪deriv (b.graph f g) s,deriv X s⟫_ℝ :=
      real_inner_comm _ _
    simp only [hi] at hu
    change ⟪deriv (b.graph f g) s,deriv X s⟫_ℝ = _
    linear_combination hu / 2

end GPFilament.Coordinate
