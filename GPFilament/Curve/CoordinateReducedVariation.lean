/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFamilyVariation

/-! # The derivative of the reduced field as a projected ambient variation -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps FieldResult

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {b : Background} {f y : ℝ → ℝ²} {β βy δ 𝔠 a : ℝ}

/-- Take the two background normal components and the unaveraged tangential component. -/
def backgroundProjectionAt (e₁ e₂ T : ℝ³) : ℝ³ →L[ℝ] ℝ² × ℝ :=
  (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi ![innerSL ℝ e₁,innerSL ℝ e₂])).prod (innerSL ℝ T)

theorem backgroundProjectionAt_eval (e₁ e₂ T v : ℝ³) :
    backgroundProjectionAt e₁ e₂ T v = (!₂[⟪v,e₁⟫_ℝ,⟪v,e₂⟫_ℝ],⟪v,T⟫_ℝ) := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · change ⟪e₁,v⟫_ℝ = ⟪v,e₁⟫_ℝ
      exact real_inner_comm _ _
    · change ⟪e₂,v⟫_ℝ = ⟪v,e₂⟫_ℝ
      exact real_inner_comm _ _
  · change ⟪T,v⟫_ℝ = ⟪v,T⟫_ℝ
    exact real_inner_comm _ _

theorem backgroundProjectionAt_smooth :
    ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ × ℝ³ ↦ backgroundProjectionAt p.1 p.2.1 p.2.2) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P := (ContinuousLinearMap.piEquivL ℝ ℝ³ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ × ℝ³ ↦ ![innerSL ℝ p.1,innerSL ℝ p.2.1] i) := by
    fin_cases i
    · exact (innerSL ℝ).contDiff.comp contDiff_fst
    · exact (innerSL ℝ).contDiff.comp contDiff_snd.fst
  let C : (ℝ³ →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ³ →L[ℝ] ℝ² :=
    (ContinuousLinearMap.compL ℝ ℝ³ (Fin 2 → ℝ) ℝ²) e
  let D : ((ℝ³ →L[ℝ] ℝ²) × (ℝ³ →L[ℝ] ℝ)) ≃L[ℝ] (ℝ³ →L[ℝ] ℝ² × ℝ) :=
    ContinuousLinearMap.prodL ℝ
  exact D.contDiff.comp ((C.contDiff.comp (P.contDiff.comp (contDiff_pi.mpr h))).prodMk
    ((innerSL ℝ).contDiff.comp contDiff_snd.snd))

/-- Keep the normal field and replace its last component by the mean. -/
def meanTangentialOutput : Path L (ℝ² × ℝ) →L[ℝ] Path L (ℝ² × ℝ) :=
  ChartPrimitive.pair ∘L
    (ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.fst ℝ ℝ² ℝ)).prod
      ((ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)) ∘L ChartPrimitive.mean ∘L
        ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.snd ℝ ℝ² ℝ))

def backgroundProject (b : Background) : Path L ℝ³ →L[ℝ] Path L (ℝ² × ℝ) :=
  meanTangentialOutput ∘L
    pointwiseApply (AddCircle L) ℝ³ (ℝ² × ℝ)
      (toCircle L fun s ↦ backgroundProjectionAt (b.e₁ s) (b.e₂ s) (deriv b.c s))

set_option maxHeartbeats 650000 in
theorem backgroundProject_eval (hb : b.IsSmooth L a) (V : Path L ℝ³) (s : ℝ) :
    backgroundProject (L := L) b V (s : AddCircle L) =
      (!₂[⟪V (s : AddCircle L),b.e₁ s⟫_ℝ,⟪V (s : AddCircle L),b.e₂ s⟫_ℝ],
        circleMean L fun x ↦ ⟪V (x : AddCircle L),deriv b.c x⟫_ℝ) := by
  let A (s : ℝ) := backgroundProjectionAt (b.e₁ s) (b.e₂ s) (deriv b.c s)
  have hC : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hs : ContDiff ℝ ∞ (fun s : ℝ ↦ (b.e₁ s,b.e₂ s,deriv b.c s)) :=
    hb.loop.framed.smooth_fst.prodMk (hb.loop.framed.smooth_snd.prodMk hC.deriv.smooth)
  have hAs : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ ((fun p : ℝ³ × ℝ³ × ℝ³ ↦ backgroundProjectionAt p.1 p.2.1 p.2.2) ∘
      fun s : ℝ ↦ (b.e₁ s,b.e₂ s,deriv b.c s))
    exact backgroundProjectionAt_smooth.comp hs
  have hA : IsSmoothPeriodic L A := by
    refine ⟨hAs,fun x ↦ ?_⟩
    change backgroundProjectionAt (b.e₁ (x+L)) (b.e₂ (x+L)) (deriv b.c (x+L)) = A x
    rw [hb.loop.periodic_fst x,hb.loop.periodic_snd x,hC.deriv.periodic x]
  have hAt (x : ℝ) : toCircle L A (x : AddCircle L) (V (x : AddCircle L)) =
      (!₂[⟪V (x : AddCircle L),b.e₁ x⟫_ℝ,⟪V (x : AddCircle L),b.e₂ x⟫_ℝ],
        ⟪V (x : AddCircle L),deriv b.c x⟫_ℝ) := by
    rw [toCircle_apply hA.smooth.continuous hA.periodic x]
    exact backgroundProjectionAt_eval _ _ _ _
  change ((toCircle L A (s : AddCircle L) (V (s : AddCircle L))).1,
    circleMean L (fun x ↦ (toCircle L A (x : AddCircle L) (V (x : AddCircle L))).2)) = _
  simp_rw [hAt]

/-- The derivative of the ambient drift when the background is fixed. -/
def driftVariation (b : Background) (y : ℝ → ℝ²) (η : ℝ → ℝ) (s : ℝ) : ℝ³ :=
  η s • deriv b.c' s + y s 0 • b.e₁' s + y s 1 • b.e₂' s

def driftField (u : Path L InputJet) : Path L ℝ³ :=
  superposition univ FieldVelocity.driftAt (addChart S u)

theorem driftField_built : Built (chartSet L σ (R+1)) (driftField S) :=
  (Built.global FieldVelocity.driftAt_smooth).comp (addChart_built S) (mapsTo_univ _ _)

theorem driftField_actual {g : ℝ → ℝ} {lam : ℝ} (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    driftField S (input L b f β δ 𝔠) (s : AddCircle L) = b.drift f g s := by
  rw [driftField,superposition_apply FieldVelocity.driftAt_smooth.continuous.continuousOn (fun _ ↦ mem_univ _),
    addChart_eval S hb hf.smooth hf.periodic,h.graph s,h.speed]
  exact driftAt_eq b f g β δ 𝔠 lam s

/-- The reduced derivative equals the ambient derivative minus the drift derivative, read in the background. -/
theorem reducedField_deriv {ρ ρ₁ ε : ℝ} {U : Set (Path L InputJet)} {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hε : ε ≤ ρ) (hR : 0 < R)
    (hb : b.IsSmooth L a) (hB : b.IsBounded L R δ 𝔠) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    {g : ℝ → ℝ} {lam d : ℝ} (hd : 0 < d) (hbase : RecoveredGraph S b f g β lam δ 𝔠)
    (hchart : ∀ τ, |τ| < d →
      let u := affineInput (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let g' := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let l' := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      u ∈ U ∧ b.IsChart L ρ₁ (f + τ • y) (β + τ*βy) g' l' ∧
      (∀ s i, i ≤ 3 → ‖iteratedDeriv i (f + τ • y) s‖ < ε) ∧ |β + τ*βy| < ε ∧
      RecoveredGraph S b (f + τ • y) g' (β + τ*βy) l' δ 𝔠) :
    let u := input L b f β δ 𝔠
    let v := perturbationJet L y βy
    let η := affineTangentVariation S u y βy
    fderiv ℝ 𝔾 u v = backgroundProject b
      (fderiv ℝ (ambientVelocityField S) u v - toCircle L (driftVariation b y η)) := by
  intro u v η
  let p := affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let q := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  have hzero : p 0 = u := by
    apply ContinuousMap.ext
    intro x
    change u x + (0 : ℝ) • perturbationJet L y βy x = u x
    simp
  have hp := affineInput_deriv (L := L) b f y β βy δ 𝔠 0
  have hu : p 0 ∈ U := (hchart 0 (by simpa using hd)).1
  have hready : p 0 ∈ ready S := by rw [hzero]; exact hbase.ready
  have hG := (((h𝔾.smooth.differentiableOn (by simp) _ hu).differentiableAt
    (h𝔾.isOpen.mem_nhds hu)).hasFDerivAt).comp_hasDerivAt 0 hp
  have hV := ((((ambientVelocityField_built S).1.differentiableOn (by simp) _ hready).differentiableAt
    ((ready_open S finitePart_domain_open).mem_nhds hready)).hasFDerivAt).comp_hasDerivAt 0 hp
  have hdr := ((((driftField_built S).1.differentiableOn (by simp) _ hready.1.1).differentiableAt
    ((chartSet_open σ (R+1)).mem_nhds hready.1.1)).hasFDerivAt).comp_hasDerivAt 0 hp
  have he : fderiv ℝ (driftField S) (p 0) v = toCircle L (driftVariation b y η) := by
    symm
    apply toCircle_of_pointwise
    intro s
    have h₀ := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0 hdr
    have hq₀ : p 0 ∈ chartSet L σ (R+1) := hready.1.1
    have hq := ((((recoveredTangentGraph_smooth S).differentiableOn (by simp) _ hq₀).differentiableAt
      ((chartSet_open σ (R+1)).mem_nhds hq₀)).hasFDerivAt).comp_hasDerivAt 0 hp
    have hq' := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0 hq
    have hq'' : HasDerivAt (fun τ ↦ q τ s) (η s) 0 := by
      rw [hzero] at hq'
      exact hq'
    have hF (i : Fin 2) : HasDerivAt (fun τ : ℝ ↦ (f + τ • y) s i) (y s i) 0 := by
      simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (y s i)).const_add (f s i))
    have h₁ := (((hq''.smul_const (deriv b.c' s)).const_add (b.c' s)).add
      ((hF 0).smul_const (b.e₁' s))).add ((hF 1).smul_const (b.e₂' s))
    have hEq : (fun τ ↦ driftField S (p τ) (s : AddCircle L)) =ᶠ[𝓝 0]
        fun τ ↦ b.drift (f + τ • y) (q τ) s := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ hτ
      have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
      rw [show p τ = input L b (f + τ • y) (β + τ*βy) δ 𝔠 from (input_perturbation hb hf hy τ).symm]
      exact driftField_actual S hb (hf.add (hy.const_smul τ)) (hchart τ hτ').2.2.2.2 s
    exact (h₀.congr_of_eventuallyEq hEq.symm).unique h₁
  have hEq : (fun τ ↦ 𝔾 (p τ)) =ᶠ[𝓝 0] fun τ ↦
      backgroundProject b (ambientVelocityField S (p τ) - driftField S (p τ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with τ hτ
    have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
    obtain ⟨_,hc,hs,hb',h⟩ := hchart τ hτ'
    rw [show p τ = input L b (f + τ•y) (β+τ*βy) δ 𝔠 from (input_perturbation hb hf hy τ).symm]
    have hfield : 𝔾 (input L b (f + τ•y) (β+τ*βy) δ 𝔠) =
        toCircle L fun s ↦ ((reducedField L δ 𝔠 (affineSpeed S (b := b) (f := f) (y := y) (β := β)
          (βy := βy) (δ := δ) (𝔠 := 𝔠) τ) b (f+τ•y) (q τ)).1 s,
          (reducedField L δ 𝔠 (affineSpeed S (b := b) (f := f) (y := y) (β := β)
            (βy := βy) (δ := δ) (𝔠 := 𝔠) τ) b (f+τ•y) (q τ)).2) :=
      h𝔾.eq hb hB (fun s i hi ↦ (hs s i hi).trans_le hε) (hb'.trans_le hε) hc
    rw [hfield]
    apply toCircle_of_pointwise
    intro s
    have hf' := hf.add (hy.const_smul τ)
    have hx (x : ℝ) := ambientVelocityField_eval S hb hf'.smooth hf'.periodic hc.smooth rfl h.ready
      h.graph h.speed h.graph_deriv h.point_domain
      (fun z k hk ↦ norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower z k hk))) x
    have hxx (x : ℝ) := driftField_actual S hb hf' h x
    rw [backgroundProject_eval hb]
    simp only [sub_apply,hx,hxx]
    rfl
  have hP := (backgroundProject (L := L) b).hasFDerivAt.comp_hasDerivAt 0 (hV.sub hdr)
  have hresult := (hG.congr_of_eventuallyEq hEq.symm).unique hP
  rw [he,hzero] at hresult
  exact hresult

end GPFilament.Coordinate
