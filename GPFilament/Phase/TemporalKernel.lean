/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SpatialKernel

/-! # Cancellation of the velocity difference in the phase-time integral -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem scalar_triple_flip (X R T : ℝ³) :
    ⟪Field.cross X R,T⟫_ℝ = -⟪X,Field.cross T R⟫_ℝ := by
  rw [real_inner_comm T (Field.cross X R),Field.cross_flip T R,inner_neg_right,neg_neg]
  simpa only [Field.cross_apply, WithLp.ofLp_toLp, PiLp.inner_apply, Real.inner_apply, dotProduct, mul_comm] using
    triple_product_permutation T.ofLp X.ofLp R.ofLp

def temporalDifference (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (h : ℝ) : ℝ :=
  ⟪X (s+h)-X s,spatialIntegrand c (tubePoint c e₁ e₂ s z) (s+h)⟫_ℝ

def temporalOdd (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (h : ℝ) : ℝ :=
  let Z := NormalKernel.columns (e₁ s) (e₂ s) z
  let T := deriv c s
  h * (normalizedModel h Z T ^ 3)⁻¹ * ⟪deriv X s,Field.cross T Z⟫_ℝ

def temporalRest (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (h : ℝ) : ℝ :=
  temporalDifference c e₁ e₂ X s z h - temporalOdd c e₁ e₂ X s z h

theorem temporalOdd_odd (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) :
    Function.Odd (temporalOdd c e₁ e₂ X s z) := by
  intro h
  simp only [temporalOdd,normalizedModel,neg_sq,neg_mul]

theorem temporalOdd_integral (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (a : ℝ) :
    (∫ h in -a..a, temporalOdd c e₁ e₂ X s z h) = 0 :=
  integral_odd_symmetric (temporalOdd_odd c e₁ e₂ X s z)

theorem velocity_taylor {X : ℝ → ℝ³} (hf : ContDiff ℝ ∞ X) (s h : ℝ) :
    X (s+h)-X s = h • deriv X s+h^2 • weightedAverage (deriv (deriv X)) 1 s h := by
  have H := dividedDiff_eq hf s h
  have hD : dividedDiff X s h = weightedAverage (deriv X) 0 s h := by
    simp [dividedDiff,weightedAverage]
  rw [hD,weightedAverage_step (Field.smooth_deriv hf) 0] at H
  rw [← H]
  norm_num only [Nat.cast_zero,zero_add,inv_one,one_smul]
  module

theorem temporal_subtraction {c e₁ e₂ X : ℝ → ℝ³} (hX : ContDiff ℝ ∞ X) (s : ℝ) (z : ℝ²) (h : ℝ) :
    let Z := NormalKernel.columns (e₁ s) (e₂ s) z
    let T := deriv c s
    let P := (normalizedModel h Z T ^ 3)⁻¹ • Field.cross T Z
    let C := spatialIntegrand c (tubePoint c e₁ e₂ s z) (s+h)
    temporalRest c e₁ e₂ X s z h =
      h * ⟪deriv X s,C-P⟫_ℝ +
        h^2 * ⟪weightedAverage (deriv (deriv X)) 1 s h,C⟫_ℝ := by
  intro Z T P C
  unfold temporalRest temporalDifference temporalOdd
  rw [velocity_taylor hX]
  change ⟪h • deriv X s+h^2 • weightedAverage (deriv (deriv X)) 1 s h,C⟫_ℝ -
    h * (normalizedModel h Z T ^ 3)⁻¹ * ⟪deriv X s,Field.cross T Z⟫_ℝ = _
  dsimp only [P]
  simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

def temporalFullRest (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (h : ℝ) : ℝ :=
  -⟪X s,spatialRest c e₁ e₂ s z h⟫_ℝ - temporalRest c e₁ e₂ X s z h

abbrev TemporalData := LocalData × ℝ³ × ℝ³ × ℝ³

def normalizedTemporalRest (p : TemporalData) : ℝ :=
  let e := p.1.1
  let h := p.1.2.1
  let Z := p.1.2.2.1
  let T := p.1.2.2.2.1
  let Q := p.1.2.2.2.2.1
  let d := modelAt p.1
  let A := Field.cross T Z
  let B := h • Field.cross Q Z + (h^2/2) • Field.cross T Q
  let M₀ := (d^3)⁻¹ • A
  let M₁ := (d^3)⁻¹ • B + ((3/2)*h^2 * ⟪Z,Q⟫_ℝ * (d^5)⁻¹) • A
  let G := localAt p.1
  (-⟪p.2.1,G⟫_ℝ) -
    h*⟪p.2.2.1,M₁+e • G⟫_ℝ -
    h^2*⟪p.2.2.2,M₀+e • M₁+e^2 • G⟫_ℝ

theorem normalizedTemporal_eq {lam : ℝ} {c e₁ e₂ X : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (hX : ContDiff ℝ ∞ X)
    (s : ℝ) (z : ℝ²) (h : ℝ) {e : ℝ} (he : 0 < e)
    (hr : 0 < ‖tubePoint c e₁ e₂ s z-c (s+h)‖)
    (hd : 0 < normalizedModel h (NormalKernel.columns (e₁ s) (e₂ s) z) (deriv c s)) :
    temporalFullRest c e₁ e₂ X s z h = normalizedTemporalRest
      (localData c e₁ e₂ s z h e, X s, deriv X s, weightedAverage (deriv (deriv X)) 1 s h) := by
  let T := deriv c s
  let Q := deriv (deriv c) s
  let V := NormalKernel.columns (e₁ s) (e₂ s) z
  let Z := e⁻¹ • V
  let H := h/e
  let d := normalizedModel H Z T
  let A := Field.cross T Z
  let B := H • Field.cross Q Z + (H^2/2) • Field.cross T Q
  let M₀ := (d^3)⁻¹ • A
  let M₁ := (d^3)⁻¹ • B + ((3/2)*H^2 * ⟪Z,Q⟫_ℝ * (d^5)⁻¹) • A
  let G := localAt (localData c e₁ e₂ s z h e)
  let C := spatialIntegrand c (tubePoint c e₁ e₂ s z) (s+h)
  have heH : e * H = h := by dsimp only [H]; field_simp [he.ne']
  have heZ : e • Z = V := by dsimp only [Z]; rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
  have hD : normalizedModel h V T = e*d := model_scale V T h he
  have hd' : 0 < d := by
    have H' := hd
    change 0 < normalizedModel h V T at H'
    rw [hD] at H'
    exact pos_of_mul_pos_right H' he.le
  have hM : modelIntegrand V T Q h = (e^2)⁻¹ • M₀ + e⁻¹ • M₁ := by
    have hV : Field.cross T V = e • A := by rw [← heZ,map_smul]
    have hB : h • Field.cross Q V+(h^2/2) • Field.cross T Q = e^2 • B := by
      conv_lhs => rw [← heZ,map_smul,← heH]
      dsimp only [B]
      module
    unfold modelIntegrand
    rw [hD,hV,hB,← heZ,real_inner_smul_left,← heH]
    dsimp only [M₀,M₁]
    match_scalars <;> field_simp [he.ne',hd'.ne']
  have hP : (normalizedModel h V T ^ 3)⁻¹ • Field.cross T V = (e^2)⁻¹ • M₀ := by
    rw [hD,← heZ,map_smul]
    dsimp only [M₀,A]
    match_scalars; field_simp [he.ne',hd'.ne']
  have hR : C - modelIntegrand V T Q h = G := spatialRest_eq hf s z h he hr hd
  have hC : C = G+((e^2)⁻¹ • M₀+e⁻¹ • M₁) := by rw [← hM,← hR,sub_add_cancel]
  unfold temporalFullRest
  rw [spatialRest_eq hf s z h he hr hd,temporal_subtraction hX,hP]
  change -⟪X s,G⟫_ℝ - (h * ⟪deriv X s,C-(e^2)⁻¹ • M₀⟫_ℝ +
    h^2 * ⟪weightedAverage (deriv (deriv X)) 1 s h,C⟫_ℝ) = _
  rw [hC]
  change _ = -⟪X s,G⟫_ℝ - H*⟪deriv X s,M₁+e • G⟫_ℝ -
    H^2*⟪weightedAverage (deriv (deriv X)) 1 s h,M₀+e • M₁+e^2 • G⟫_ℝ
  generalize weightedAverage (deriv (deriv X)) 1 s h = Y
  rw [← heH]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
  field_simp [he.ne']
  ring

def temporalDomain : Set TemporalData := Prod.fst ⁻¹' localDomain

theorem temporalDomain_open : IsOpen temporalDomain := localDomain_open.preimage continuous_fst

theorem normalizedTemporal_smooth : ContDiffOn ℝ ∞ normalizedTemporalRest temporalDomain := by
  have hm : MapsTo (Prod.fst : TemporalData → LocalData) temporalDomain localDomain :=
    mapsTo_preimage _ _
  have hG := localAt_smooth.comp contDiffOn_fst hm
  have hd := modelAt_smooth.comp contDiffOn_fst hm
  have hd₀ (p : TemporalData) (hp : p ∈ temporalDomain) : modelAt p.1 ≠ 0 :=
    (show 0 < modelAt p.1 from (hm hp).2).ne'
  let a (p : TemporalData) := p.1.1
  let h (p : TemporalData) := p.1.2.1
  let Z (p : TemporalData) := p.1.2.2.1
  let T (p : TemporalData) := p.1.2.2.2.1
  let Q (p : TemporalData) := p.1.2.2.2.2.1
  have ha : ContDiff ℝ ∞ a := contDiff_fst.fst
  have hh : ContDiff ℝ ∞ h := contDiff_fst.snd.fst
  have hZ : ContDiff ℝ ∞ Z := contDiff_fst.snd.snd.fst
  have hT : ContDiff ℝ ∞ T := contDiff_fst.snd.snd.snd.fst
  have hQ : ContDiff ℝ ∞ Q := contDiff_fst.snd.snd.snd.snd.fst
  have hcross {f g : TemporalData → ℝ³} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p ↦ Field.cross (f p) (g p)) :=
    (Field.cross.contDiff.comp hf).clm_apply hg
  have hA := hcross hT hZ
  have hB := (hh.smul (hcross hQ hZ)).add (((hh.pow 2).div_const 2).smul (hcross hT hQ))
  have hd3 := (hd.pow 3).inv fun p hp ↦ pow_ne_zero 3 (hd₀ p hp)
  have hd5 := (hd.pow 5).inv fun p hp ↦ pow_ne_zero 5 (hd₀ p hp)
  have hM₀ := hd3.smul hA.contDiffOn
  have hcoef := (((hh.pow 2).const_smul (3/2:ℝ)).mul (hZ.inner ℝ hQ)).contDiffOn.mul hd5
  have hM₁ := (hd3.smul hB.contDiffOn).add (hcoef.smul hA.contDiffOn)
  have h₁ := (contDiffOn_snd.fst.inner ℝ hG).neg
  have h₂ := hh.contDiffOn.mul
    (contDiffOn_snd.snd.fst.inner ℝ (hM₁.add (ha.contDiffOn.smul hG)))
  have h₃ := (hh.pow 2).contDiffOn.mul (contDiffOn_snd.snd.snd.inner ℝ
    ((hM₀.add (ha.contDiffOn.smul hM₁)).add ((ha.pow 2).contDiffOn.smul hG)))
  exact (h₁.sub h₂).sub h₃

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem normalized_temporal_bound (N : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ {S : Set H} {f : H → TemporalData}, UniqueDiffOn ℝ S →
      JetBound N S f C → (∀ x ∈ S, ε ≤ radiusAt (f x).1 ∧ ε ≤ modelAt (f x).1) →
      JetBound N S (normalizedTemporalRest ∘ f) B := by
  let T := Metric.closedBall (0 : TemporalData) C ∩ {p | ε ≤ radiusAt p.1} ∩ {p | ε ≤ modelAt p.1}
  have hT : IsCompact T :=
    ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (radiusAt_continuous.comp continuous_fst))).inter_right
      (isClosed_le continuous_const (modelAt_continuous.comp continuous_fst))
  have hTV : T ⊆ temporalDomain := fun _ h ↦ ⟨hε.trans_le h.1.2,hε.trans_le h.2⟩
  obtain ⟨B,hB,h⟩ := compose_compact_model (H := H) temporalDomain_open hT hTV normalizedTemporal_smooth N hC
  refine ⟨B,hB,?_⟩
  intro S f hS hf hm
  apply h hS _ hf
  intro x hx
  exact ⟨⟨hf.mapsTo_ball hx,(hm x hx).1⟩,(hm x hx).2⟩

end GPFilament.PhaseKernel

end
