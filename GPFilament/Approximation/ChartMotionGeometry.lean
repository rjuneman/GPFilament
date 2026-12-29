/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionData
public import GPFilament.Curve.CoordinateCompactness
import GPFilament.Curve.CurveExistenceRecovery

/-! # The chart as a smooth translation-equivariant map of circle fields -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix NNReal

namespace GPFilament.ChartMotion

open FieldMaps FieldRecovery FieldResult FieldChart Coordinate CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev GeometryValue := ℝ³ × (ℝ³ × ℝ³) × ℝ

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K₀ : ℝ} (S : Solver L r σ (R+1) K₀)

def displacement (u : J) : ℝ³ := (recoveryModel.symm (recoveryValue u)).2.2

private theorem displacement_smooth : ContDiff ℝ ∞ displacement :=
  contDiff_snd.snd.comp (recoveryModel.symm.contDiff.comp recoveryValue_smooth)

def geometryMap (u : Path L InputJet) : Path L GeometryValue :=
  (superposition univ displacement (addChart S u)).prodMk
    (((loopFirst S u).prodMk (loopSecond S u)).prodMk (speedField S u))

theorem geometryMap_built : Built (loopFrameDomain S) (geometryMap S) := by
  have hd := (Built.global displacement_smooth).comp (addChart_built S) (mapsTo_univ _ _)
  exact (hd.mono (V := loopFrameDomain S) fun _ hu ↦ hu.1.1).pair
    (((loopFirst_built S).pair (loopSecond_built S)).pair ((speedField_built S).mono inter_subset_left))

theorem geometryMap_eval {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hc : ContDiff ℝ ∞ f) (hp : Periodic f L)
    (hrec : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    geometryMap S (input L b f β δ 𝔠) (s : AddCircle L) =
      (b.graph f g s - b.c s, ((b.loopFrame L lam f g).1 s, (b.loopFrame L lam f g).2 s), lam) := by
  let u := input L b f β δ 𝔠
  let Γ := b.graph f g
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨hrec.framed.framed.smooth,hrec.framed.periodic⟩
  have hT : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _, fun x ↦ by
    change lam⁻¹ • deriv Γ (x+L) = lam⁻¹ • deriv Γ x
    rw [hΓ.deriv.periodic x]⟩
  have hF := (loopFrame_eval S hrec.loopDomain.1 hT
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ hrec.framed.framed.norm_tangent
    hrec.transverse hrec.frameInput).2 s
  change geometryMap S u (s : AddCircle L) = _
  unfold geometryMap
  simp only [ContinuousMap.prod_eval]
  have hq : addChart S u (s : AddCircle L) = ((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam) := by
    change (u (s : AddCircle L), S.graph (read L u) (s : AddCircle L), S.speed (read L u)) = _
    rw [hrec.graph s, hrec.speed, input_apply L hb hc hp]
  have hdis : displacement (addChart S u (s : AddCircle L)) = b.graph f g s - b.c s := by
    rw [hq]
    simp only [displacement, recoveryValue, ContinuousLinearEquiv.symm_apply_apply, stateJet,derivs,
      Fin.val_zero, iteratedDeriv_zero, backgroundJet, Matrix.cons_val_zero, Matrix.cons_val_one,
      Background.graph]
    abel
  rw [superposition_apply displacement_smooth.continuous.continuousOn (fun _ ↦ mem_univ _), hdis]
  change (_, ((loopFirst S u) (s : AddCircle L), (loopSecond S u) (s : AddCircle L)),
    S.speed (read L u)) = _
  rw [show loopFirst S u (s : AddCircle L) = periodicFrame₁ L T b.e₁ s from hF.2.1,
    show loopSecond S u (s : AddCircle L) = periodicFrame₂ L T b.e₁ s from hF.2.2, hrec.speed]
  rfl

def frameCross (u : Path L InputJet) (x : AddCircle L) : ℝ³ :=
  Field.cross (frameRow 0 (frameInput S u x)) (frameRow 2 (frameInput S u x))

private theorem frameCross_continuousOn (x : AddCircle L) :
    ContinuousOn (fun u ↦ frameCross S u x) (chartReady S) := by
  let F : Path L FrameJet →L[ℝ] FrameJet := ContinuousMap.evalCLM ℝ x
  have h := F.continuous.comp_continuousOn (frameInput_built S).1.continuousOn
  exact ((Field.cross.continuous.comp (frameRow 0).continuous).comp_continuousOn h).clm_apply
    ((frameRow 2).continuous.comp_continuousOn h)

omit [Fact (0 < L)] in
private theorem frameCross_lower {a δ 𝔠 β lam ρ₁ : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hB : b.IsBounded L R δ 𝔠) (hc : b.IsChart L ρ₁ f β g lam)
    (hΓ : ∀ s, ‖deriv (b.graph f g) s - deriv b.c s‖ < R⁻¹/2) (hl : 0 < lam) (s : ℝ) :
    (1:ℝ)/3 ≤ ‖Field.cross (framedTangent lam (b.graph f g) s) (b.e₁ s)‖ := by
  let X := deriv (b.graph f g) s
  let t := deriv b.c s
  let e := b.e₁ s
  let e' := b.e₂ s
  have ht : ‖t‖ = 1 := hb.loop.framed.speed s
  have hd : ‖X-t‖ < 1/2 := (hΓ s).trans_le
    (div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ (background_bound_one hb hB).le) (by norm_num))
  have hm := neg_le_of_abs_le (abs_real_inner_le_norm (X-t) t)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, ht] at hm
  have hinner : 1/2 < ⟪X,t⟫_ℝ := by linarith
  have hnorm := norm_add_le (X-t) t
  rw [sub_add_cancel,ht,show ‖X‖ = lam from hc.speed s] at hnorm
  have hLam : lam ≤ 3/2 := by linarith
  have ht' : Field.cross e e' = t := by
    simpa [t,e,e',Field.cross_apply] using hb.loop.framed.cross_eq s
  have dot (x y : ℝ³) : ⟪x,y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  have he : ⟪X,t⟫_ℝ = ⟪e',Field.cross X e⟫_ℝ := by
    rw [← ht',dot,dot,Field.cross_apply,Field.cross_apply]
    exact (triple_product_permutation e'.ofLp X.ofLp e.ofLp).symm
  have hne : ‖e'‖ = 1 := (hb.loop.framed.orthonormal s).norm_eq_one 1
  have H := (le_abs_self ⟪e',Field.cross X e⟫_ℝ).trans (abs_real_inner_le_norm e' (Field.cross X e))
  rw [← he,hne,one_mul] at H
  have htEq : Field.cross X e = lam • Field.cross (lam⁻¹ • X) e := by
    simp only [map_smul, smul_apply, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [htEq,norm_smul,Real.norm_eq_abs,abs_of_pos hl] at H
  change (1:ℝ)/3 ≤ ‖Field.cross (lam⁻¹ • X) e‖
  nlinarith [mul_le_mul_of_nonneg_right hLam (norm_nonneg (Field.cross (lam⁻¹ • X) e))]

def frameMargin : Set (Path L InputJet) :=
  {u | ∀ x, (1:ℝ)/3 ≤ ‖frameCross S u x‖}

theorem frameMargin_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ chartReady S)
    (h : u ∈ frameMargin S) : translateCircle a u ∈ frameMargin S := by
  intro x
  change (1:ℝ)/3 ≤ ‖frameCross S (translateCircle a u) x‖
  unfold frameCross
  rw [(frameInput_built S).2 a u hu, translateCircle_apply]
  exact h _

theorem frameMargin_actual {a δ 𝔠 β lam ρ₁ : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hb : b.IsSmooth L a) (hB : b.IsBounded L R δ 𝔠) (hc : b.IsChart L ρ₁ f β g lam)
    (hrec : RecoveredGraph S b f g β lam δ 𝔠) :
    input L b f β δ 𝔠 ∈ frameMargin S := by
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  let Γ := b.graph f g
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨hrec.framed.framed.smooth,hrec.framed.periodic⟩
  have hT : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _, fun x ↦ by
    change lam⁻¹ • deriv Γ (x+L) = lam⁻¹ • deriv Γ x
    rw [hΓ.deriv.periodic x]⟩
  have he : IsSmoothPeriodic L b.e₁ := ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
  have hJ : IsSmoothPeriodic L (frameJet T b.e₁) := by
    change IsSmoothPeriodic L (fun x ↦ packFrameJet ![T x,deriv T x,b.e₁ x,deriv b.e₁ x])
    refine ⟨packFrameJet_smooth.comp (contDiff_pi.mpr fun i ↦ ?_), fun x ↦ by
      rw [hT.periodic x,hT.deriv.periodic x,he.periodic x,he.deriv.periodic x]⟩
    fin_cases i
    · exact hT.smooth
    · exact hT.deriv.smooth
    · exact he.smooth
    · exact he.deriv.smooth
  change (1:ℝ)/3 ≤ ‖frameCross S (input L b f β δ 𝔠) (s : AddCircle L)‖
  unfold frameCross
  rw [hrec.frameInput,toCircle_apply hJ.smooth.continuous hJ.periodic]
  exact frameCross_lower hb hB hc hrec.near hrec.framed.framed.pos s

theorem frameMargin_subset :
    chartReady S ∩ frameMargin S ⊆ loopFrameDomain S := by
  intro u hu
  refine ⟨hu.1,fun x ↦ ?_⟩
  change frameCross S u x ≠ 0
  exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/3).trans_le (hu.2 x))

theorem frameMargin_compact {U : Set (Path L InputJet)}
    (hU : IsCompact U) (hsub : U ⊆ chartReady S) : IsCompact (U ∩ frameMargin S) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hclosed : IsClosed {u : U | u.val ∈ frameMargin S} := by
    have H (x : AddCircle L) : IsClosed {u : U | (1:ℝ)/3 ≤ ‖frameCross S u.val x‖} := by
      have hcont : Continuous (fun u : U ↦ ‖frameCross S u.val x‖) :=
        (continuousOn_iff_continuous_domRestrict.mp ((frameCross_continuousOn S x).mono hsub)).norm
      exact isClosed_le continuous_const hcont
    convert isClosed_iInter H using 1
    ext u
    change (∀ x, (1:ℝ)/3 ≤ ‖frameCross S u.val x‖) ↔ _
    simp only [mem_iInter,mem_ofPred_eq]
  have H := hclosed.isCompact.image (continuous_subtypeVal : Continuous (Subtype.val : U → Path L InputJet))
  convert H using 1
  ext u
  constructor
  · intro hu
    exact ⟨⟨u,hu.1⟩,hu.2,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,hv⟩

end GPFilament.ChartMotion
