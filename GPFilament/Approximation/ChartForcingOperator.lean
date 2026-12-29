/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotion
public import GPFilament.Curve.CoordinateAmbientTangent
public import GPFilament.Curve.CoordinateConstraint

/-! # The forcing as a linear operator on a circle field -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.ChartForcing

open FieldChart FieldRecovery FieldMaps Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K₀ : ℝ} (S : Solver L r σ (R+1) K₀)

def scaleCircle : Path L ℝ³ →L[ℝ] Path L ℝ →L[ℝ] Path L ℝ³ :=
  pointwiseApply (AddCircle L) ℝ ℝ³ ∘L
    ContinuousLinearMap.compLeftContinuous ℝ _
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³).flip

theorem scaleCircle_apply (T : Path L ℝ³) (c : Path L ℝ) (x : AddCircle L) :
    scaleCircle T c x = c x • T x := rfl

def curvature (u : Path L InputJet) : Path L ℝ³ :=
  ContinuousMap.const (AddCircle L) (S.speed (read L u))⁻¹ • graphRows S 1 (by decide) u

theorem curvature_built : Built (chartReady S) (curvature S) := by
  let e : ℝ →L[ℝ] Path L ℝ := ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)
  have hread : MapsTo (read L) (chartReady S) (chartDomain L σ (R+1)) := fun _ h ↦ h.1
  have hs := (S.speed_smooth.comp (read_smooth L).contDiffOn hread).inv (fun _ h ↦ h.2.1.ne')
  apply built_smul (w := graphRows S 1 (by decide)) _ (graphRows_built S 1 (by decide))
  refine ⟨e.contDiff.comp_contDiffOn hs,fun a u hu ↦ ?_⟩
  change ContinuousMap.const _ (S.speed (read L (translateCircle a u)))⁻¹ =
    translateCircle a (ContinuousMap.const _ (S.speed (read L u))⁻¹)
  rw [read_translate,S.speed_translate a _ hu.1]
  rfl

def normalOperator (T : Path L ℝ³) : Path L ℝ³ →L[ℝ] Path L ℝ³ :=
  ContinuousLinearMap.id ℝ _ - (scaleCircle T).comp (innerCircleCLM T)

def liftOperator (T H : Path L ℝ³) : Path L ℝ³ →L[ℝ] Path L ℝ³ :=
  (ContinuousLinearMap.id ℝ _ +
    (scaleCircle T).comp (ChartPrimitive.primitive.comp (innerCircleCLM H))).comp (normalOperator T)

theorem liftOperator_smooth : ContDiff ℝ ∞
    (fun p : Path L ℝ³ × Path L ℝ³ ↦ liftOperator p.1 p.2) := by
  let E := Path L ℝ³
  let F := Path L ℝ
  let M : E →L[ℝ] F →L[ℝ] E := scaleCircle
  let I : E →L[ℝ] E →L[ℝ] F := innerCircleCLM
  have hM := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := F →L[ℝ] E) (n := ∞) M
  have hI := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := E →L[ℝ] F) (n := ∞) I
  have hP : ContDiff ℝ ∞ (fun _ : E × E ↦ (ChartPrimitive.primitive : F →L[ℝ] F)) :=
    contDiff_const
  have hId : ContDiff ℝ ∞ (fun _ : E × E ↦ ContinuousLinearMap.id ℝ E) := contDiff_const
  have hs : ContDiff ℝ ∞ (fun p : E × E ↦ M p.1) := hM.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun p : E × E ↦ I p.1) := hI.comp contDiff_fst
  have hH : ContDiff ℝ ∞ (fun p : E × E ↦ I p.2) := hI.comp contDiff_snd
  exact (hId.add (hs.clm_comp (hP.clm_comp hH))).clm_comp (hId.sub (hs.clm_comp ht))

theorem normalOperator_apply (T W : Path L ℝ³) (x : AddCircle L) :
    normalOperator T W x = W x - ⟪T x,W x⟫_ℝ • T x := rfl

theorem liftOperator_apply (T H W : Path L ℝ³) (x : AddCircle L) :
    liftOperator T H W x = normalOperator T W x +
      ChartPrimitive.primitive (innerCircleCLM H (normalOperator T W)) x • T x := rfl

private theorem inner_translate (a : ℝ) (T W : Path L ℝ³) :
    innerCircleCLM (translateCircle a T) (translateCircle a W) =
      translateCircle a (innerCircleCLM T W) := rfl

private theorem normal_translate (a : ℝ) (T W : Path L ℝ³) :
    normalOperator (translateCircle a T) (translateCircle a W) =
      translateCircle a (normalOperator T W) := rfl

theorem liftOperator_translate (a : ℝ) (T H W : Path L ℝ³) :
    liftOperator (translateCircle a T) (translateCircle a H) (translateCircle a W) =
      translateCircle a (liftOperator T H W) := by
  apply ContinuousMap.ext
  intro x
  simp only [liftOperator_apply,normal_translate,inner_translate,ChartPrimitive.primitive_translateCircle,
    translateCircle_apply]

def liftAt (u : Path L InputJet) : Path L ℝ³ →L[ℝ] Path L ℝ³ :=
  liftOperator (graphTangent S u) (curvature S u)

def evalInner (x : AddCircle L) (E : Path L ℝ³) : Path L ℝ³ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp (innerCircleCLM E)

def toPlane : ℝ × ℝ →L[ℝ] ℝ² :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap

def forcingOperatorAt (x : AddCircle L) (u : Path L InputJet) : Path L ℝ³ →L[ℝ] ℝ² × ℝ :=
  let normal := toPlane.comp ((evalInner x (backgroundRow 0 1 u)).prod
    (evalInner x (backgroundRow 0 2 u)))
  let mean := ChartPrimitive.mean.comp (innerCircleCLM (backgroundRow 0 0 u))
  (normal.prod mean).comp (liftAt S u)

private theorem prod_smooth {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : X → E →L[ℝ] F} {B : X → E →L[ℝ] G}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x ↦ (A x).prod (B x)) := by
  let P := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ
  have H := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (E →L[ℝ] F) × (E →L[ℝ] G))
    (F := E →L[ℝ] F × G) (n := ∞) P.toContinuousLinearEquiv.toContinuousLinearMap
  exact H.comp (hA.prodMk hB)

set_option maxHeartbeats 1000000 in
theorem forcingOperatorAt_smooth (x : AddCircle L) :
    ContDiffOn ℝ ∞ (forcingOperatorAt S x) (chartReady S) := by
  have hL : ContDiffOn ℝ ∞ (liftAt S) (chartReady S) := by
    change ContDiffOn ℝ ∞
      ((fun p : Path L ℝ³ × Path L ℝ³ ↦ liftOperator p.1 p.2) ∘
        (fun u ↦ (graphTangent S u,curvature S u))) (chartReady S)
    exact (liftOperator_smooth (L := L)).comp_contDiffOn
      ((graphTangent_built S).1.prodMk (curvature_built S).1)
  have hI := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Path L ℝ³)
    (F := Path L ℝ³ →L[ℝ] Path L ℝ) (n := ∞) (innerCircleCLM (L := L))
  have hRow (i : Fin 6) :
      ContDiff ℝ ∞ (fun u : Path L InputJet ↦ innerCircleCLM (backgroundRow 0 i u)) := by
    have H := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Path L InputJet) (F := Path L ℝ³)
      (n := ∞) (backgroundRow 0 i)
    exact hI.comp H
  have hn (i : Fin 6) :
      ContDiff ℝ ∞ (fun u : Path L InputJet ↦ evalInner x (backgroundRow 0 i u)) :=
    (contDiff_const (c := ContinuousMap.evalCLM ℝ x)).clm_comp (hRow i)
  have hprod : ContDiff ℝ ∞ (fun u : Path L InputJet ↦
      (evalInner x (backgroundRow 0 1 u)).prod (evalInner x (backgroundRow 0 2 u))) :=
    prod_smooth (hn 1) (hn 2)
  have hN : ContDiff ℝ ∞ (fun u : Path L InputJet ↦ toPlane.comp
      ((evalInner x (backgroundRow 0 1 u)).prod (evalInner x (backgroundRow 0 2 u)))) :=
    (contDiff_const (c := toPlane)).clm_comp hprod
  have hM : ContDiff ℝ ∞ (fun u : Path L InputJet ↦
      ChartPrimitive.mean.comp (innerCircleCLM (backgroundRow 0 0 u))) :=
    (contDiff_const (c := ChartPrimitive.mean (L := L))).clm_comp (hRow 0)
  have H := prod_smooth hN hM
  exact H.contDiffOn.clm_comp hL

theorem forcingOperatorAt_apply (x : AddCircle L) (u : Path L InputJet) (W : Path L ℝ³) :
    forcingOperatorAt S x u W =
      (!₂[⟪backgroundRow 0 1 u x,liftAt S u W x⟫_ℝ,⟪backgroundRow 0 2 u x,liftAt S u W x⟫_ℝ],
        ChartPrimitive.mean (innerCircleCLM (backgroundRow 0 0 u) (liftAt S u W))) := rfl

theorem forcingOperatorAt_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ chartReady S)
    (W : Path L ℝ³) (x : AddCircle L) :
    forcingOperatorAt S x (translateCircle a u) (translateCircle a W) =
      forcingOperatorAt S (x+(a : AddCircle L)) u W := by
  have ht : liftAt S (translateCircle a u) (translateCircle a W) =
      translateCircle a (liftAt S u W) := by
    unfold liftAt
    rw [(graphTangent_built S).2 a u hu,(curvature_built S).2 a u hu,liftOperator_translate]
  rw [forcingOperatorAt_apply,forcingOperatorAt_apply,ht]
  simp only [(backgroundRow_built (U := chartReady S) 0 0).2 a u hu,
    (backgroundRow_built (U := chartReady S) 0 1).2 a u hu,
    (backgroundRow_built (U := chartReady S) 0 2).2 a u hu,
    inner_translate, ChartPrimitive.mean_translateCircle, translateCircle_apply]

theorem forcingOperatorAt_actual {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
    (hr : RecoveredGraph S b f g β lam δ 𝔠) (W : Path L ℝ³) (s : ℝ) :
    let Γ := b.graph f g
    let T (s : ℝ) := lam⁻¹ • deriv Γ s
    forcingOperatorAt S (s : AddCircle L) (input L b f β δ 𝔠) W =
      chartForcing L lam b Γ (fun s ↦ W (s : AddCircle L) - ⟪W (s : AddCircle L),T s⟫_ℝ • T s) s := by
  let u := input L b f β δ 𝔠
  let Γ := b.graph f g
  let T (s : ℝ) := lam⁻¹ • deriv Γ s
  let Y (s : ℝ) := W (s : AddCircle L) - ⟪W (s : AddCircle L),T s⟫_ℝ • T s
  have ht (x : ℝ) : graphTangent S u (x : AddCircle L) = T x := by
    change (S.speed (read L u))⁻¹ • graphRows S 0 (by decide) u (x : AddCircle L) = _
    rw [hr.speed,graphRows_actual S hb hf hp rfl hr.loopDomain.1 hr.graph hr.speed hr.graph_deriv
      hr.point_domain,iteratedDeriv_one]
  have hc (x : ℝ) : curvature S u (x : AddCircle L) = lam⁻¹ • deriv (deriv Γ) x := by
    change (S.speed (read L u))⁻¹ • graphRows S 1 (by decide) u (x : AddCircle L) = _
    rw [hr.speed,graphRows_actual S hb hf hp rfl hr.loopDomain.1 hr.graph hr.speed hr.graph_deriv
      hr.point_domain,iteratedDeriv_succ,iteratedDeriv_one]
  have hn (x : ℝ) : normalOperator (graphTangent S u) W (x : AddCircle L) = Y x := by
    rw [normalOperator_apply,ht,real_inner_comm]
  have hi : (fun x : ℝ ↦ innerCircleCLM (curvature S u) (normalOperator (graphTangent S u) W)
      (x : AddCircle L)) = fun x ↦ ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam := by
    funext x
    rw [innerCircleCLM_eval,hc,hn,real_inner_smul_left,div_eq_inv_mul]
  have hl (x : ℝ) : liftAt S u W (x : AddCircle L) = constantSpeedLift L lam Γ Y x := by
    rw [liftAt,liftOperator_apply,hn,ht,ChartPrimitive.primitive_apply,hi,constantSpeedLift,liftComponent,
      smul_smul,div_eq_mul_inv]
  have hbrow (j : Fin 6) (x : ℝ) :
      backgroundRow 0 j u (x : AddCircle L) = (backgroundJet b δ 𝔠 x).1 0 j := by
    change (u (x : AddCircle L)).2.1 0 j = _
    rw [input_apply L hb hf hp]
  change forcingOperatorAt S (s : AddCircle L) u W = chartForcing L lam b Γ Y s
  rw [forcingOperatorAt_apply,hl,hbrow,hbrow,chartForcing]
  have hm : ChartPrimitive.mean (innerCircleCLM (backgroundRow 0 0 u) (liftAt S u W)) =
      circleMean L (fun x ↦ ⟪constantSpeedLift L lam Γ Y x,deriv b.c x⟫_ℝ) := by
    rw [ChartPrimitive.mean_apply]
    congr 1
    funext x
    rw [innerCircleCLM_eval,hbrow,hl,real_inner_comm]
    rfl
  rw [hm,real_inner_comm _ (constantSpeedLift L lam Γ Y s),
    real_inner_comm _ (constantSpeedLift L lam Γ Y s)]
  rfl

end GPFilament.ChartForcing
