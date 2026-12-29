/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Circle
public import GPFilament.Curve.ChartPrimitive
public import Mathlib.LinearAlgebra.CrossProduct
import GPFilament.Curve.FieldKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The constant-connection periodic frame -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

noncomputable section

namespace GPFilament

open ChartPrimitive

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

/-- The unit vector in the direction of the normal part of the reference. -/
def normalPart (T r : ℝ³) : ℝ³ := ‖r - ⟪T, r⟫_ℝ • T‖⁻¹ • (r - ⟪T, r⟫_ℝ • T)

private def projection (T r : ℝ³) : ℝ³ := r - ⟪T, r⟫_ℝ • T

private theorem projection_ne {T r : ℝ³} (h : T ×ₑ r ≠ 0) : projection T r ≠ 0 := by
  intro he
  have hr := sub_eq_zero.mp he
  have hzero : Field.cross T r = 0 := by
    conv_lhs => rw [hr]
    rw [map_smul, Field.cross_self, smul_zero]
  exact h hzero

private theorem normalPart_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ normalPart p.1 p.2) {p | p.1 ×ₑ p.2 ≠ 0} := by
  let O : Set (ℝ³ × ℝ³) := {p | p.1 ×ₑ p.2 ≠ 0}
  have hp : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ projection p.1 p.2) := by
    unfold projection
    exact contDiff_snd.sub (ContDiff.smul (contDiff_inner (𝕜 := ℝ)) contDiff_fst)
  have hn := (hp.contDiffOn (s := O)).norm ℝ fun p hp ↦ projection_ne hp
  exact (hn.inv fun p hp ↦ norm_ne_zero_iff.mpr (projection_ne hp)).smul hp.contDiffOn

private theorem normal_domain_open : IsOpen {p : ℝ³ × ℝ³ | p.1 ×ₑ p.2 ≠ 0} :=
  isOpen_compl_singleton.preimage ((Field.cross.continuous.comp continuous_fst).clm_apply continuous_snd)

private theorem inner_eq_dot (u v : ℝ³) : ⟪u, v⟫_ℝ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem inner_cross_left (u v : ℝ³) : ⟪u, u ×ₑ v⟫_ℝ = 0 := by
  rw [inner_eq_dot]
  exact dot_self_cross _ _

private theorem inner_cross_right (u v : ℝ³) : ⟪v, u ×ₑ v⟫_ℝ = 0 := by
  rw [inner_eq_dot]
  exact dot_cross_self _ _

private theorem cross_norm (u v : ℝ³) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ‖u ×ₑ v‖ = 1 := by
  have h := cross_dot_cross (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp u) (WithLp.ofLp v)
  change WithLp.ofLp (u ×ₑ v) ⬝ᵥ WithLp.ofLp (u ×ₑ v) = _ at h
  have hn : ‖u ×ₑ v‖ ^ 2 = 1 := by
    change WithLp.ofLp (u ×ₑ v) ⬝ᵥ WithLp.ofLp (u ×ₑ v) = _ at h
    rw [← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot] at h
    simpa only [real_inner_self_eq_norm_sq, hu, hv, huv, zero_mul, one_pow, one_mul, sub_zero] using h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hn.trans (one_pow _).symm)

private theorem cross_cross (u v w : ℝ³) :
    u ×ₑ (v ×ₑ w) = ⟪u, w⟫_ℝ • v - ⟪v, u⟫_ℝ • w := by
  simp only [inner_eq_dot]
  exact congrArg (WithLp.toLp 2) (cross_cross_eq_smul_sub_smul' _ _ _)

private theorem normal_unit {T r : ℝ³} (h : T ×ₑ r ≠ 0) : ‖normalPart T r‖ = 1 := by
  change ‖‖projection T r‖⁻¹ • projection T r‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (projection_ne h))]

private theorem normal_orthogonal {T r : ℝ³} (h : ‖T‖ = 1) : ⟪T, normalPart T r⟫_ℝ = 0 := by
  simp [normalPart, inner_sub_right, real_inner_smul_right, h]

private theorem normal_smooth_periodic {L : ℝ} {T r : ℝ → ℝ³} (hT : IsSmoothPeriodic L T)
    (hr : IsSmoothPeriodic L r) (hTr : ∀ s, T s ×ₑ r s ≠ 0) :
    IsSmoothPeriodic L (fun s ↦ normalPart (T s) (r s)) := by
  refine ⟨?_, fun s ↦ by
    rw [hT.periodic s, hr.periodic s]⟩
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have hh : ContDiffAt ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ normalPart p.1 p.2) (T s,r s) :=
    normalPart_smooth.contDiffAt (normal_domain_open.mem_nhds (hTr s))
  exact ContDiffAt.comp (g := fun p : ℝ³ × ℝ³ ↦ normalPart p.1 p.2)
    (f := fun t : ℝ ↦ (T t,r t)) s hh (hT.smooth.prodMk hr.smooth).contDiffAt

/-- The connection of the projected reference field. -/
def projectedConnection (T r : ℝ → ℝ³) (s : ℝ) : ℝ :=
  ⟪deriv (fun s ↦ normalPart (T s) (r s)) s, T s ×ₑ normalPart (T s) (r s)⟫_ℝ

/-- The first vector of the periodic frame with constant connection along the tangent. -/
def periodicFrame₁ (L : ℝ) (T r : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  Real.cos (meanPrimitive L (projectedConnection T r) s) • normalPart (T s) (r s)
    - Real.sin (meanPrimitive L (projectedConnection T r) s) • (T s ×ₑ normalPart (T s) (r s))

/-- The second vector of the periodic frame. -/
def periodicFrame₂ (L : ℝ) (T r : ℝ → ℝ³) (s : ℝ) : ℝ³ := T s ×ₑ periodicFrame₁ L T r s

private theorem connection_smooth_periodic {L : ℝ} {T r : ℝ → ℝ³} (hT : IsSmoothPeriodic L T)
    (hr : IsSmoothPeriodic L r) (hTr : ∀ s, T s ×ₑ r s ≠ 0) :
    IsSmoothPeriodic L (projectedConnection T r) := by
  let e (s : ℝ) := normalPart (T s) (r s)
  have he : IsSmoothPeriodic L e := normal_smooth_periodic hT hr hTr
  have hn : IsSmoothPeriodic L (fun s ↦ T s ×ₑ e s) := by
    exact ⟨(Field.cross.contDiff.comp hT.smooth).clm_apply he.smooth,
      fun s ↦ by
        rw [hT.periodic s, he.periodic s]⟩
  exact ⟨he.deriv.smooth.inner ℝ hn.smooth, fun s ↦ by
    change ⟪deriv e (s+L), (fun s ↦ T s ×ₑ e s) (s+L)⟫_ℝ = _
    rw [he.deriv.periodic s, hn.periodic s]
    rfl⟩

private theorem rotation_orthogonal (u v w : ℝ³) {a b : ℝ}
    (huv : ⟪u, v⟫_ℝ = 0) (huw : ⟪u, w⟫_ℝ = 0) :
    ⟪u, a • v - b • w⟫_ℝ = 0 := by
  simp [inner_sub_right, real_inner_smul_right, huv, huw]

private theorem rotation_unit (v w : ℝ³) (t : ℝ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℝ = 0) : ‖Real.cos t • v - Real.sin t • w‖ = 1 := by
  let z := Real.cos t • v - Real.sin t • w
  have hwv : ⟪w, v⟫_ℝ = 0 := (real_inner_comm _ _).trans hvw
  have hi : ⟪z,z⟫_ℝ = 1 := by
    dsimp [z]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hvw, hwv, mul_zero, sub_zero, zero_sub]
    simp only [real_inner_self_eq_norm_sq, hv, hw, one_pow, mul_one]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [real_inner_self_eq_norm_sq] at hi
  exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using hi)

private theorem rotate_cross {u v : ℝ³} (hu : ‖u‖ = 1) (huv : ⟪u,v⟫_ℝ = 0) (a b : ℝ) :
    u ×ₑ (a • v - b • (u ×ₑ v)) = a • (u ×ₑ v) + b • v := by
  change Field.cross u (a • v - b • Field.cross u v) = _
  rw [map_sub, map_smul, map_smul, Field.cross_apply, Field.cross_apply, cross_cross,
    huv, real_inner_self_eq_norm_sq, hu]
  simp

private theorem rotation_connection {e n : ℝ → ℝ³} {α : ℝ → ℝ} {s : ℝ}
    (he : Differentiable ℝ e) (hn : Differentiable ℝ n) {a' : ℝ}
    (ha : HasDerivAt α a' s) (he₁ : ∀ x, ‖e x‖ = 1) (hn₁ : ∀ x, ‖n x‖ = 1)
    (hen : ∀ x, ⟪e x,n x⟫_ℝ = 0) :
    ⟪deriv (fun x ↦ Real.cos (α x) • e x - Real.sin (α x) • n x) s,
      Real.cos (α s) • n s + Real.sin (α s) • e s⟫_ℝ = ⟪deriv e s,n s⟫_ℝ - a' := by
  have hde := (he s).hasDerivAt
  have hdn := (hn s).hasDerivAt
  have hcc (g : ℝ → ℝ³) (hg : Differentiable ℝ g) (h₁ : ∀ x, ‖g x‖ = 1) :
      ⟪deriv g s, g s⟫_ℝ = 0 := by
    have hh := ((hg s).hasDerivAt.inner ℝ (hg s).hasDerivAt).deriv
    have hh' : (fun x ↦ ⟪g x, g x⟫_ℝ) = fun _ ↦ 1 := funext fun x ↦ by
      rw [real_inner_self_eq_norm_sq, h₁, one_pow]
    rw [hh', deriv_const, real_inner_comm (deriv g s) (g s)] at hh
    linarith
  have hskew : ⟪deriv n s, e s⟫_ℝ = -⟪deriv e s, n s⟫_ℝ := by
    have hh := (hde.inner ℝ hdn).deriv
    rw [show (fun x ↦ ⟪e x,n x⟫_ℝ) = fun _ ↦ 0 from funext hen, deriv_const,
      real_inner_comm (deriv n s) (e s)] at hh
    linarith
  have hrot := (((Real.hasDerivAt_cos (α s)).comp s ha).smul hde).sub
    (((Real.hasDerivAt_sin (α s)).comp s ha).smul hdn)
  have hder : HasDerivAt (fun x ↦ Real.cos (α x) • e x - Real.sin (α x) • n x)
      ((Real.cos (α s) • deriv e s + (-Real.sin (α s) * a') • e s) -
       (Real.sin (α s) • deriv n s + (Real.cos (α s) * a') • n s)) s := hrot
  rw [hder.deriv]
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hcc e he he₁, hcc n hn hn₁, hskew, hen, show ⟪n s,e s⟫_ℝ = 0 from (real_inner_comm _ _).trans (hen s),
    real_inner_self_eq_norm_sq, he₁, hn₁, one_pow, mul_zero, mul_one, zero_add, add_zero]
  have htrig := Real.sin_sq_add_cos_sq (α s)
  linear_combination (⟪deriv e s,n s⟫_ℝ - a') * htrig

/-- The rotated frame is periodic, orthonormal, and has constant connection. -/
theorem periodicFrame_spec {L : ℝ} (hL : 0 < L) {T r : ℝ → ℝ³} (hT : IsSmoothPeriodic L T) (hr : IsSmoothPeriodic L r)
    (hT1 : ∀ s, ‖T s‖ = 1) (hTr : ∀ s, T s ×ₑ r s ≠ 0) :
    IsSmoothPeriodic L (periodicFrame₁ L T r) ∧ IsSmoothPeriodic L (periodicFrame₂ L T r) ∧
      (∀ s, Orthonormal ℝ ![T s, periodicFrame₁ L T r s, periodicFrame₂ L T r s]) ∧
      (∀ s, periodicFrame₁ L T r s ×ₑ periodicFrame₂ L T r s = T s) ∧
      (∀ s, ⟪deriv (periodicFrame₁ L T r) s, periodicFrame₂ L T r s⟫_ℝ = circleMean L (projectedConnection T r)) ∧
      ((∀ s, ‖r s‖ = 1 ∧ ⟪T s, r s⟫_ℝ = 0) → (∀ s s', ⟪deriv r s, T s ×ₑ r s⟫_ℝ = ⟪deriv r s', T s' ×ₑ r s'⟫_ℝ) →
        periodicFrame₁ L T r = r) := by
  let : Fact (0 < L) := ⟨hL⟩
  let e (s : ℝ) := normalPart (T s) (r s)
  let n (s : ℝ) := T s ×ₑ e s
  let α := meanPrimitive L (projectedConnection T r)
  have he : IsSmoothPeriodic L e := normal_smooth_periodic hT hr hTr
  have hn : IsSmoothPeriodic L n := ⟨(Field.cross.contDiff.comp hT.smooth).clm_apply he.smooth,
    fun s ↦ by dsimp [n]; rw [hT.periodic s, he.periodic s]⟩
  have hC := connection_smooth_periodic hT hr hTr
  have ha : IsSmoothPeriodic L α := ⟨primitive_smooth hC.smooth, primitive_periodic hC.smooth.continuous hC.periodic⟩
  have h₁ : IsSmoothPeriodic L (periodicFrame₁ L T r) := by
    refine ⟨(ha.smooth.cos.smul he.smooth).sub (ha.smooth.sin.smul hn.smooth), fun x ↦ ?_⟩
    change Real.cos (α (x+L)) • e (x+L) - Real.sin (α (x+L)) • n (x+L) = _
    rw [ha.periodic x, he.periodic x, hn.periodic x]
    rfl
  have h₂ : IsSmoothPeriodic L (periodicFrame₂ L T r) :=
    ⟨(Field.cross.contDiff.comp hT.smooth).clm_apply h₁.smooth,
      fun s ↦ by unfold periodicFrame₂; rw [hT.periodic s, h₁.periodic s]⟩
  have he₁ (s : ℝ) : ‖e s‖ = 1 := normal_unit (hTr s)
  have hTe (s : ℝ) : ⟪T s, e s⟫_ℝ = 0 := normal_orthogonal (hT1 s)
  have hn₁ (s : ℝ) : ‖n s‖ = 1 := cross_norm _ _ (hT1 s) (he₁ s) (hTe s)
  have hen (s : ℝ) : ⟪e s, n s⟫_ℝ = 0 := inner_cross_right _ _
  have hx (s : ℝ) : ‖periodicFrame₁ L T r s‖ = 1 := rotation_unit _ _ _ (he₁ s) (hn₁ s) (hen s)
  have hTx (s : ℝ) : ⟪T s, periodicFrame₁ L T r s⟫_ℝ = 0 :=
    rotation_orthogonal _ _ _ (hTe s) (inner_cross_left _ _)
  have hy (s : ℝ) : ‖periodicFrame₂ L T r s‖ = 1 := cross_norm _ _ (hT1 s) (hx s) (hTx s)
  have hTy (s : ℝ) : ⟪T s, periodicFrame₂ L T r s⟫_ℝ = 0 := inner_cross_left _ _
  have hxy (s : ℝ) : ⟪periodicFrame₁ L T r s, periodicFrame₂ L T r s⟫_ℝ = 0 := inner_cross_right _ _
  refine ⟨h₁, h₂, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hT1, hx, hy, hTx, hTy, hxy, real_inner_comm]
  · intro s
    unfold periodicFrame₂
    rw [cross_cross, real_inner_self_eq_norm_sq, hx s, hTx s]
    simp
  · intro s
    have hsec : periodicFrame₂ L T r s = Real.cos (α s) • n s + Real.sin (α s) • e s :=
      rotate_cross (hT1 s) (hTe s) _ _
    rw [hsec]
    exact (rotation_connection (he.smooth.differentiable (by simp)) (hn.smooth.differentiable (by simp))
      (primitive_hasDerivAt hC.smooth.continuous s) he₁ hn₁ hen).trans (by
        change projectedConnection T r s - (projectedConnection T r s - _) = _
        ring)
  · intro hunit hc
    have hnormal : e = r := funext fun s ↦ by simp [e, normalPart, (hunit s).1, (hunit s).2]
    have hconst : projectedConnection T r = fun _ ↦ ⟪deriv r 0, T 0 ×ₑ r 0⟫_ℝ := by
      unfold projectedConnection
      change (fun s ↦ ⟪deriv e s, T s ×ₑ e s⟫_ℝ) = _
      rw [hnormal]
      exact funext fun s ↦ hc s 0
    funext s
    unfold periodicFrame₁
    rw [hconst]
    have hz : meanPrimitive L (fun _ ↦ ⟪deriv r 0,T 0 ×ₑ r 0⟫_ℝ) s = 0 := by
      simp only [meanPrimitive, mean_const, sub_self, intervalIntegral.integral_zero]
    rw [hz, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero]
    exact congrFun hnormal s

/-- The tangent and reference field together with their first derivatives. -/
abbrev FrameJet := EuclideanSpace ℝ (Fin 4 × Fin 3)

/-- The first jet of a tangent and a reference field. -/
def frameJet (T r : ℝ → ℝ³) (s : ℝ) : FrameJet :=
  WithLp.toLp 2 fun p ↦ ![T s, deriv T s, r s, deriv r s] p.1 p.2

/-- Circle jets for which the tangent and reference span a plane. -/
def frameDomain (L : ℝ) : Set C(AddCircle L, FrameJet) :=
  {u | ∀ x, (WithLp.toLp 2 fun i ↦ u x (0,i) : ℝ³) ×ₑ (WithLp.toLp 2 fun i ↦ u x (2,i)) ≠ 0}

private def row (j : Fin 4) : FrameJet →L[ℝ] ℝ³ :=
  (show FrameJet →ₗ[ℝ] ℝ³ from
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ u (j,i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

private def fieldPair : FrameJet →L[ℝ] ℝ³ × ℝ³ := (row 0).prod (row 2)

private def derivativePair : FrameJet →L[ℝ] ℝ³ × ℝ³ := (row 1).prod (row 3)

private def frameRegion : Set FrameJet := fieldPair ⁻¹' {p | p.1 ×ₑ p.2 ≠ 0}

private theorem frameRegion_open : IsOpen frameRegion := normal_domain_open.preimage fieldPair.continuous

private theorem jet_domain {L : ℝ} (u : C(AddCircle L,FrameJet)) :
    u ∈ frameDomain L ↔ ∀ x, u x ∈ frameRegion := Iff.rfl

private def normalMap (p : ℝ³ × ℝ³) : ℝ³ := normalPart p.1 p.2

private def connectionJet (z : FrameJet) : ℝ :=
  ⟪fderiv ℝ normalMap (fieldPair z) (derivativePair z), (row 0 z) ×ₑ normalMap (fieldPair z)⟫_ℝ

private theorem connectionJet_smooth : ContDiffOn ℝ ∞ connectionJet frameRegion := by
  have hm : ContDiffOn ℝ ∞ normalMap {p | p.1 ×ₑ p.2 ≠ 0} := normalPart_smooth
  have h₁ := (hm.fderiv_of_isOpen normal_domain_open (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp
    (fieldPair.contDiff.contDiffOn (s := frameRegion)) (fun _ hz ↦ hz)
  have h₂ := hm.comp (fieldPair.contDiff.contDiffOn (s := frameRegion)) (fun _ hz ↦ hz)
  exact (h₁.clm_apply derivativePair.contDiff.contDiffOn).inner ℝ
    ((Field.cross.contDiff.comp (row 0).contDiff).contDiffOn.clm_apply h₂)

private def rotationJet (p : FrameJet × ℝ) : ℝ³ :=
  Real.cos p.2 • normalMap (fieldPair p.1) - Real.sin p.2 • (row 0 p.1 ×ₑ normalMap (fieldPair p.1))

private theorem rotationJet_smooth : ContDiffOn ℝ ∞ rotationJet (Prod.fst ⁻¹' frameRegion) := by
  let O : Set (FrameJet × ℝ) := Prod.fst ⁻¹' frameRegion
  have hf : ContDiff ℝ ∞ (fun p : FrameJet × ℝ ↦ fieldPair p.1) :=
    fieldPair.contDiff.comp (contDiff_fst (F := ℝ))
  have h := normalPart_smooth.comp (hf.contDiffOn (s := O)) (fun _ hx ↦ hx)
  have hc := (Field.cross.contDiff.comp ((row 0).contDiff.comp (contDiff_fst (F := ℝ)))).contDiffOn.clm_apply h
  exact (contDiff_snd.cos.contDiffOn.smul h).sub (contDiff_snd.sin.contDiffOn.smul hc)

private theorem row_jet (T r : ℝ → ℝ³) (s : ℝ) (j : Fin 4) :
    row j (frameJet T r s) = ![T s,deriv T s,r s,deriv r s] j := by
  apply WithLp.ofLp_injective
  rfl

private theorem frameJet_smooth_periodic {L : ℝ} {T r : ℝ → ℝ³} (hT : IsSmoothPeriodic L T)
    (hr : IsSmoothPeriodic L r) : IsSmoothPeriodic L (frameJet T r) := by
  have hlin : ContDiff ℝ ∞ (WithLp.toLp 2 : ((Fin 4 × Fin 3) → ℝ) → FrameJet) :=
    ((WithLp.linearEquiv 2 ℝ ((Fin 4 × Fin 3) → ℝ)).symm.toContinuousLinearEquiv).contDiff
  refine ⟨hlin.comp (contDiff_pi.mpr fun p ↦ ?_), fun s ↦ ?_⟩
  · rcases p with ⟨j,i⟩
    fin_cases j
    · exact (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp hT.smooth
    · exact (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp hT.deriv.smooth
    · exact (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp hr.smooth
    · exact (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp hr.deriv.smooth
  · unfold frameJet
    rw [hT.periodic, hT.deriv.periodic, hr.periodic, hr.deriv.periodic]

private theorem connectionJet_eq {L : ℝ} {T r : ℝ → ℝ³} (hT : IsSmoothPeriodic L T)
    (hr : IsSmoothPeriodic L r) (hp : ∀ s, T s ×ₑ r s ≠ 0) (s : ℝ) :
    connectionJet (frameJet T r s) = projectedConnection T r s := by
  have hn : DifferentiableAt ℝ normalMap (T s,r s) :=
    (normalPart_smooth.differentiableOn (by simp) _ (hp s)).differentiableAt (normal_domain_open.mem_nhds (hp s))
  have hd := hn.hasFDerivAt.comp_hasDerivAt s
    (((hT.smooth.differentiable (by simp) s).hasDerivAt).prodMk ((hr.smooth.differentiable (by simp) s).hasDerivAt))
  change HasDerivAt (fun s ↦ normalPart (T s) (r s)) _ s at hd
  simp only [connectionJet, fieldPair, derivativePair, ContinuousLinearMap.prod_apply, row_jet,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, projectedConnection, hd.deriv]
  rfl

/-- The periodic frame and mean connection are smooth functions of the circle jet. -/
theorem tame_frame {L : ℝ} [Fact (0 < L)] :
    ∃ (𝔈 : C(AddCircle L, FrameJet) → C(AddCircle L, ℝ³)) (𝔠 : C(AddCircle L, FrameJet) → ℝ),
      ContDiffOn ℝ ∞ 𝔈 (frameDomain L) ∧ ContDiffOn ℝ ∞ 𝔠 (frameDomain L) ∧
      TranslationEquivariant (frameDomain L) 𝔈 ∧ (∀ a, ∀ u ∈ frameDomain L, 𝔠 (translateCircle a u) = 𝔠 u) ∧
      ∀ {T r : ℝ → ℝ³}, IsSmoothPeriodic L T → IsSmoothPeriodic L r → (∀ s, ‖T s‖ = 1) → (∀ s, T s ×ₑ r s ≠ 0) →
        toCircle L (frameJet T r) ∈ frameDomain L ∧ 𝔈 (toCircle L (frameJet T r)) = toCircle L (periodicFrame₁ L T r) ∧
          𝔠 (toCircle L (frameJet T r)) = circleMean L (projectedConnection T r) := by
  let c : C(AddCircle L,FrameJet) → C(AddCircle L,ℝ) := superposition frameRegion connectionJet
  let θ (u : C(AddCircle L,FrameJet)) := primitive (c u)
  let A (u : C(AddCircle L,FrameJet)) := pair (u,θ u)
  let E (u : C(AddCircle L,FrameJet)) := superposition (Prod.fst ⁻¹' frameRegion) rotationJet (A u)
  have hc : ContDiffOn ℝ ∞ c (frameDomain L) :=
    contDiffOn_superposition frameRegion_open connectionJet_smooth
      (fun _ h x ↦ superposition_apply connectionJet_smooth.continuousOn h x)
  have hA : ContDiffOn ℝ ∞ A (frameDomain L) :=
    (pair : C(AddCircle L,FrameJet) × C(AddCircle L,ℝ) →L[ℝ] C(AddCircle L,FrameJet × ℝ)).contDiff.comp_contDiffOn
      (contDiff_id.contDiffOn.prodMk ((primitive (L := L)).contDiff.comp_contDiffOn hc))
  have hreg (u : C(AddCircle L,FrameJet)) (hu : u ∈ frameDomain L) (x : AddCircle L) :
      A u x ∈ Prod.fst ⁻¹' frameRegion := hu x
  have hE : ContDiffOn ℝ ∞ E (frameDomain L) :=
    (contDiffOn_superposition (frameRegion_open.preimage continuous_fst) rotationJet_smooth
      (fun _ hv x ↦ superposition_apply rotationJet_smooth.continuousOn hv x)).comp hA
        (fun u hu ↦ hreg u hu)
  have hct : TranslationEquivariant (frameDomain L) c :=
    translationEquivariant_of_pointwise (fun _ hv x ↦ superposition_apply connectionJet_smooth.continuousOn hv x)
  refine ⟨E, fun u ↦ mean (c u), hE, (mean (L := L)).contDiff.comp_contDiffOn hc, ?_, ?_, ?_⟩
  · intro a u hu
    obtain ⟨ht,he⟩ := hct a u hu
    refine ⟨ht, ?_⟩
    have hθ : θ (translateCircle a u) = translateCircle a (θ u) := by
      change primitive (c (translateCircle a u)) = _
      rw [he, primitive_translateCircle]
    apply ContinuousMap.ext
    intro x
    change superposition _ _ (A (translateCircle a u)) x = _
    rw [superposition_apply rotationJet_smooth.continuousOn (hreg _ ht), translateCircle_apply]
    change rotationJet ((translateCircle a u) x, θ (translateCircle a u) x) =
      superposition _ _ (A u) (x+(a : AddCircle L))
    rw [superposition_apply rotationJet_smooth.continuousOn (hreg _ hu), hθ, translateCircle_apply, translateCircle_apply]
    rfl
  · intro a u hu
    change mean (c (translateCircle a u)) = mean (c u)
    rw [(hct a u hu).2, mean_translateCircle]
  · intro T r hT hr hT1 hp
    let u := toCircle L (frameJet T r)
    have hj := frameJet_smooth_periodic hT hr
    have hu (s : ℝ) : u (s : AddCircle L) = frameJet T r s := toCircle_apply hj.smooth.continuous hj.periodic s
    have hud : u ∈ frameDomain L := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        change row 0 (u (s : AddCircle L)) ×ₑ row 2 (u (s : AddCircle L)) ≠ 0
        simpa [hu, row_jet] using hp s
    have hcu (s : ℝ) : c u (s : AddCircle L) = projectedConnection T r s := by
      change superposition frameRegion connectionJet u _ = _
      rw [superposition_apply connectionJet_smooth.continuousOn ((jet_domain u).mp hud), hu, connectionJet_eq hT hr hp]
    have hθ (s : ℝ) : θ u (s : AddCircle L) = meanPrimitive L (projectedConnection T r) s := by
      change primitive (c u) (s : AddCircle L) = _
      rw [primitive_apply, funext hcu]
    have hfr := (periodicFrame_spec (Fact.out : 0 < L) hT hr hT1 hp).1
    refine ⟨hud, ?_, ?_⟩
    · apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        change superposition _ _ (A u) (s : AddCircle L) = _
        rw [superposition_apply rotationJet_smooth.continuousOn (hreg u hud),
          toCircle_apply hfr.smooth.continuous hfr.periodic]
        change rotationJet (u (s : AddCircle L), θ u (s : AddCircle L)) = _
        rw [hu, hθ]
        simp [rotationJet, periodicFrame₁, normalMap, fieldPair, row_jet]
    · change mean (c u) = _
      rw [mean_apply, funext hcu]

end GPFilament

end
