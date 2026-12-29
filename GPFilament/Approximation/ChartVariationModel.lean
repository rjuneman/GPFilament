/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionInput
public import GPFilament.Curve.CoordinateFamilyVariation
import GPFilament.Curve.CurveExistenceSpeed
import GPFilament.Curve.CurveExistenceRecovery

/-! # The derivative of the recovered curve in a chart direction -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.ChartVariation

open FieldMaps FieldRecovery FieldChart Coordinate ChartMotion CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

theorem variation_unique {R a δ 𝔠 : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (hB : b.IsBounded L R δ 𝔠) {f y : ℝ → ℝ²} {g θ ψ : ℝ → ℝ} {β : ℝ}
    (hΓ : ContDiff ℝ ∞ (b.graph f g))
    (hnear : ∀ s, ‖deriv (b.graph f g) s-deriv b.c s‖ < R⁻¹/2)
    (hy : ContDiff ℝ ∞ y) (hθ : b.IsChartVariation L f g y β θ) (hψ : b.IsChartVariation L f g y β ψ) :
    θ = ψ := by
  let T := deriv (b.graph f g)
  let X := deriv b.c
  let u := θ-ψ
  have hX : ContDiff ℝ ∞ X := hb.loop.framed.smooth.deriv' (n := ∞)
  have hc : ∀ s, 0 < ⟪T s,X s⟫_ℝ := by
    intro s
    have hR : 1 < R := background_bound_one hb hB
    have hy : ‖X s‖ = 1 := hb.loop.framed.speed s
    have hd : ‖T s-X s‖ < 1/2 := (hnear s).trans_le
      (div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hR.le) (by norm_num))
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm (T s-X s) (X s))
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hy] at hi
    linarith
  obtain ⟨hθs,hθm,c,hcθ⟩ := hθ
  obtain ⟨hψs,hψm,d,hcψ⟩ := hψ
  have h_u := hθs.smooth.sub hψs.smooth
  have hm : circleMean L u = 0 := by
    rw [show u = fun s ↦ θ s-ψ s from rfl,ChartPrimitive.mean_sub
      hθs.smooth.continuous hψs.smooth.continuous,hθm,hψm,sub_self]
  have he : b.variation y θ-b.variation y ψ = fun s ↦ u s • X s := by
    funext s
    change θ s • X s+y s 0 • b.e₁ s+y s 1 • b.e₂ s -
      (ψ s • X s+y s 0 • b.e₁ s+y s 1 • b.e₂ s) = (θ s-ψ s) • X s
    rw [sub_smul]
    abel
  have hy₀ : ContDiff ℝ ∞ (fun s ↦ y s 0) :=
    (EuclideanSpace.proj (0:Fin 2) (𝕜 := ℝ)).contDiff.comp hy
  have hy₁ : ContDiff ℝ ∞ (fun s ↦ y s 1) :=
    (EuclideanSpace.proj (1:Fin 2) (𝕜 := ℝ)).contDiff.comp hy
  have hYs (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (b.variation y η) :=
    ((hη.smul hX).add (hy₀.smul hb.loop.framed.smooth_fst)).add (hy₁.smul hb.loop.framed.smooth_snd)
  have h_u' : ContDiff ℝ ∞ u := h_u
  have hu0 : (∀ s, ⟪T s,X s⟫_ℝ * deriv u s + ⟪T s,deriv X s⟫_ℝ * u s = c-d) → u = 0 := tangential_defect_zero ((hΓ.deriv' (n := ∞)).continuous.inner hX.continuous) hc
    ((hΓ.deriv' (n := ∞)).continuous.inner (hX.deriv' (n := ∞)).continuous) (h_u.differentiable (by simp))
    (hθs.periodic.sub hψs.periodic) hm (k := c-d)
  exact sub_eq_zero.mp (hu0 (fun s ↦ by
    have H := congrArg (fun w : ℝ → ℝ³ ↦ ⟪T s,deriv w s⟫_ℝ) he
    change ⟪T s,deriv (b.variation y θ-b.variation y ψ) s⟫_ℝ =
      ⟪T s,deriv (fun s ↦ u s • X s) s⟫_ℝ at H
    rw [deriv_sub ((hYs θ hθs.smooth).differentiable (by simp) s)
      ((hYs ψ hψs.smooth).differentiable (by simp) s),inner_sub_right,hcθ s,hcψ s,
      deriv_fun_smul (h_u'.differentiable (by simp) s) (hX.differentiable (by simp) s),
      inner_add_right,real_inner_smul_right,real_inner_smul_right] at H
    linarith))

variable {r σ R K₀ : ℝ} (S : Solver L r σ (R+1) K₀)

def displacementMap (u : Path L InputJet) : Path L ℝ³ :=
  superposition univ displacement (addChart S u)

theorem displacementMap_built : Built (chartSet L σ (R+1)) (displacementMap S) := by
  have hd : ContDiff ℝ ∞ displacement :=
    contDiff_snd.snd.comp (recoveryModel.symm.contDiff.comp recoveryValue_smooth)
  exact (Built.global hd).comp (addChart_built S) (mapsTo_univ _ _)

def displacementEval (u : Path L InputJet) : ℝ³ := displacementMap S u 0

theorem displacementEval_smooth :
    ContDiffOn ℝ ∞ (displacementEval S) (chartSet L σ (R+1)) := by
  let E : Path L ℝ³ →L[ℝ] ℝ³ := ContinuousMap.evalCLM ℝ 0
  exact E.contDiff.comp_contDiffOn (displacementMap_built S).1

theorem displacementMap_eval {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hc : ContDiff ℝ ∞ f) (hp : Periodic f L)
    (hrec : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    displacementMap S (input L b f β δ 𝔠) (s : AddCircle L) = b.graph f g s-b.c s := by
  let u := input L b f β δ 𝔠
  have hd : ContDiff ℝ ∞ displacement :=
    contDiff_snd.snd.comp (recoveryModel.symm.contDiff.comp recoveryValue_smooth)
  have hq : addChart S u (s : AddCircle L) = ((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam) := by
    change (u (s : AddCircle L), S.graph (read L u) (s : AddCircle L), S.speed (read L u)) = _
    rw [hrec.graph s, hrec.speed, input_apply L hb hc hp]
  unfold displacementMap
  rw [superposition_apply hd.continuous.continuousOn (fun _ ↦ mem_univ _),hq]
  simp only [displacement, recoveryValue, ContinuousLinearEquiv.symm_apply_apply, stateJet,derivs,
    Fin.val_zero, iteratedDeriv_zero, backgroundJet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Background.graph]
  abel

theorem displacementEval_deriv {ρ ρ₁ ε : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hε : ε ≤ ρ)
    (hgeom : ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
      ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
        (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε → RecoveredGraph S b f g β lam δ 𝔠)
    {a δ 𝔠 β βy lam : ℝ} {b : Background} {f y : ℝ → ℝ²} {g θ : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hB : b.IsBounded L R δ 𝔠) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (hs : ∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) (hβ : |β| < ε)
    (hchart : b.IsChart L ρ₁ f β g lam) (hθ : b.IsChartVariation L f g y βy θ) (s : ℝ) :
    fderiv ℝ (displacementEval S) (translateCircle s (input L b f β δ 𝔠))
      (translateCircle s (perturbationJet L y βy)) = b.variation y θ s := by
  let p := affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)
  let J := input L b f β δ 𝔠
  let dJ := perturbationJet L y βy
  have hzero : p 0 = J := by simp [p,J,affineInput]
  have hbase := hgeom hb hB hchart hs hβ
  obtain ⟨d,hd,hpath⟩ := exists_affineChart (βy := βy) S h𝔾 hε hgeom hb hB hf hy hs hβ
  have hpath' : ∀ τ, |τ| < d →
      let g' := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let l' := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      b.IsChart L ρ₁ (f + τ • y) (β + τ*βy) g' l' ∧ RecoveredGraph S b (f + τ • y) g' (β + τ*βy) l' δ 𝔠 :=
    fun τ hτ ↦ ⟨(hpath τ hτ).2.2.1,(hpath τ hτ).2.2.2.2.2⟩
  have hvar := affineChartVariation S hd hb hf hy hbase hpath'
  have heθ := variation_unique hb hB hbase.framed.framed.smooth hbase.near hy.smooth hvar hθ
  let A : Path L InputJet →L[ℝ] Path L InputJet :=
    ContinuousMap.compCLM ℝ InputJet ⟨fun x ↦ x + (s : AddCircle L),by fun_prop⟩
  have hA (v : Path L InputJet) : A v = translateCircle s v := rfl
  have hm : A (p 0) ∈ chartSet L σ (R+1) := by
    rw [hA,hzero]
    exact (recoveredTangentGraph_translate S s J hbase.ready.1.1).1
  have hcD := (displacementEval_smooth S).contDiffAt ((chartSet_open σ (R+1)).mem_nhds hm)
  have hder := (hcD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (A.hasFDerivAt.comp_hasDerivAt 0 (affineInput_deriv b f y β βy δ 𝔠 0))
  have he : (fun τ ↦ displacementEval S (A (p τ))) =ᶠ[𝓝 0]
      fun τ ↦ affineCurve S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ s-b.c s := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with τ hτ
    have hτ' : |τ| < d := by simpa [Metric.mem_ball,Real.dist_eq] using hτ
    obtain ⟨hc,hr⟩ := hpath' τ hτ'
    have hinput : p τ = input L b (f + τ • y) (β + τ*βy) δ 𝔠 :=
      (input_perturbation hb hf hy τ).symm
    have hmem : p τ ∈ chartSet L σ (R+1) := hinput.symm ▸ hr.ready.1.1
    change displacementMap S (A (p τ)) 0 = _
    rw [hA,(displacementMap_built S).2 s (p τ) hmem,translateCircle_apply,zero_add,hinput,
      displacementMap_eval S hb hc.graph_smooth.1 hc.graph_smooth.2 hr]
    rfl
  have h' := (affineGraph_deriv S (y := y) (βy := βy) hbase.ready.1.1 s).sub_const (b.c s)
  have H := hder.unique (h'.congr_of_eventuallyEq he)
  rw [hzero,hA,hA,heθ] at H
  exact H

end GPFilament.ChartVariation
