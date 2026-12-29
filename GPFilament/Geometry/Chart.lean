/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.Tube
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The constant-speed tubular chart, its frame, and its volume factor -/

@[expose] public section

open MeasureTheory Filter Set Function Metric
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth curve of constant speed `lam` with an oriented orthonormal normal frame, at a fixed time. -/
structure IsFramedCurve (lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) : Prop where
  pos : 0 < lam
  smooth : ContDiff ℝ ∞ c
  smooth_fst : ContDiff ℝ ∞ e₁
  smooth_snd : ContDiff ℝ ∞ e₂
  speed : ∀ s, ‖deriv c s‖ = lam
  orthonormal : ∀ s, Orthonormal ℝ ![e₁ s, e₂ s]
  cross_eq : ∀ s, e₁ s ×ₑ e₂ s = lam⁻¹ • deriv c s

/-- The chart `(s, z) ↦ c(s) + z₁ e₁(s) + z₂ e₂(s)` of a tube. -/
def tubePoint (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ³ := c s + z 0 • e₁ s + z 1 • e₂ s

/-- The curvature vector `(κ₁, κ₂)` in the frame, for a curve of constant speed `lam`. -/
def normalCurvature (lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) : ℝ² :=
  !₂[⟪deriv (deriv c) s, e₁ s⟫_ℝ / lam ^ 2, ⟪deriv (deriv c) s, e₂ s⟫_ℝ / lam ^ 2]

/-- The connection `𝔞 = ∂_s e₁ · e₂` of the frame, per unit of the parameter `s`. -/
def frameConnection (e₁ e₂ : ℝ → ℝ³) (s : ℝ) : ℝ := ⟪deriv e₁ s, e₂ s⟫_ℝ

/-- The factor `h = 1 - κ₁ z₁ - κ₂ z₂`. -/
def tubeFactor (lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ := 1 - ⟪normalCurvature lam c e₁ e₂ s, z⟫_ℝ

/-- The angular derivative `∂_θ g = Jz · ∇_z g`. -/
def angularDeriv (g : ℝ² → F) (z : ℝ²) : F := fderiv ℝ g z !₂[-z 1, z 0]

/-- The horizontal derivative `𝒟_s g = ∂_s g - 𝔞 ∂_θ g`. -/
def horizontalDeriv (e₁ e₂ : ℝ → ℝ³) (g : ℝ → ℝ² → F) (s : ℝ) (z : ℝ²) : F :=
  deriv (g · z) s - frameConnection e₁ e₂ s • angularDeriv (g s) z

variable {L lam ρ : ℝ} {c e₁ e₂ : ℝ → ℝ³}

def framedTangent (lam : ℝ) (c : ℝ → ℝ³) (s : ℝ) : ℝ³ := lam⁻¹ • deriv c s

private theorem inner_eq_dot (x y : ℝ³) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

theorem innerPlane (v w : ℝ²) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

namespace IsFramedCurve

variable (h : IsFramedCurve lam c e₁ e₂) (s : ℝ)
include h

theorem norm_tangent : ‖framedTangent lam c s‖ = 1 := by
  simp [framedTangent, norm_smul, h.speed, abs_of_pos h.pos, h.pos.ne']

theorem inner_tangent_fst : ⟪framedTangent lam c s, e₁ s⟫_ℝ = 0 := by
  rw [framedTangent, ← h.cross_eq, real_inner_comm, inner_eq_dot]
  exact dot_self_cross _ _

theorem inner_tangent_snd : ⟪framedTangent lam c s, e₂ s⟫_ℝ = 0 := by
  rw [framedTangent, ← h.cross_eq, real_inner_comm, inner_eq_dot]
  exact dot_cross_self _ _

theorem frameOrthonormal : Orthonormal ℝ ![framedTangent lam c s, e₁ s, e₂ s] := by
  have ha : ‖e₁ s‖ = 1 := (h.orthonormal s).norm_eq_one 0
  have hb : ‖e₂ s‖ = 1 := (h.orthonormal s).norm_eq_one 1
  have hab : ⟪e₁ s, e₂ s⟫_ℝ = 0 := (h.orthonormal s).inner_eq_zero (i := 0) (j := 1) (by decide)
  have hba : ⟪e₂ s, e₁ s⟫_ℝ = 0 := (real_inner_comm _ _).trans hab
  have hat : ⟪e₁ s, framedTangent lam c s⟫_ℝ = 0 := (real_inner_comm _ _).trans (h.inner_tangent_fst s)
  have hbt : ⟪e₂ s, framedTangent lam c s⟫_ℝ = 0 := (real_inner_comm _ _).trans (h.inner_tangent_snd s)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h.norm_tangent s, h.inner_tangent_fst s,
    h.inner_tangent_snd s, ha, hb, hab, hba, hat, hbt]

def basis : OrthonormalBasis (Fin 3) ℝ ℝ³ := by
  let f : Fin 3 → ℝ³ := ![framedTangent lam c s, e₁ s, e₂ s]
  have hf : Orthonormal ℝ f := h.frameOrthonormal s
  let b := basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent (by simp)
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact b.toOrthonormalBasis (hb.symm ▸ hf)

theorem basis_coe : ⇑(h.basis s) = ![framedTangent lam c s, e₁ s, e₂ s] := by
  unfold basis
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem expand (v : ℝ³) :
    ⟪v, framedTangent lam c s⟫_ℝ • framedTangent lam c s +
      ⟪v, e₁ s⟫_ℝ • e₁ s + ⟪v, e₂ s⟫_ℝ • e₂ s = v := by
  simpa [h.basis_coe s, Fin.sum_univ_three, real_inner_comm v, add_assoc] using (h.basis s).sum_repr' v

theorem tangentB : lam • framedTangent lam c s = deriv c s := by
  simp [framedTangent, smul_smul, h.pos.ne']

theorem normal_coeffs (z : ℝ²) :
    let v := z 0 • e₁ s + z 1 • e₂ s
    ⟪v, framedTangent lam c s⟫_ℝ = 0 ∧ ⟪v, e₁ s⟫_ℝ = z 0 ∧ ⟪v, e₂ s⟫_ℝ = z 1 := by
  have ha : ‖e₁ s‖ = 1 := (h.orthonormal s).norm_eq_one 0
  have hb : ‖e₂ s‖ = 1 := (h.orthonormal s).norm_eq_one 1
  have hab : ⟪e₁ s, e₂ s⟫_ℝ = 0 := (h.orthonormal s).inner_eq_zero (i := 0) (j := 1) (by decide)
  have hba : ⟪e₂ s, e₁ s⟫_ℝ = 0 := (real_inner_comm _ _).trans hab
  have hat : ⟪e₁ s, framedTangent lam c s⟫_ℝ = 0 := (real_inner_comm _ _).trans (h.inner_tangent_fst s)
  have hbt : ⟪e₂ s, framedTangent lam c s⟫_ℝ = 0 := (real_inner_comm _ _).trans (h.inner_tangent_snd s)
  exact ⟨by simp [inner_add_left, real_inner_smul_left, hat, hbt],
    by simp [inner_add_left, real_inner_smul_left, ha, hba],
    by simp [inner_add_left, real_inner_smul_left, hb, hab]⟩

theorem normal_norm (z : ℝ²) : ‖z 0 • e₁ s + z 1 • e₂ s‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, innerPlane, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, (h.normal_coeffs s z).2.1, (h.normal_coeffs s z).2.2]

end IsFramedCurve

theorem deriv_inner_of_const {a b : ℝ → ℝ³} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    {k : ℝ} (he : ∀ s, ⟪a s, b s⟫_ℝ = k) (s : ℝ) :
    ⟪deriv a s, b s⟫_ℝ + ⟪a s, deriv b s⟫_ℝ = 0 := by
  have h := ((ha s).hasDerivAt.inner ℝ (hb s).hasDerivAt).deriv
  rw [show (fun s ↦ ⟪a s, b s⟫_ℝ) = fun _ ↦ k from funext he, deriv_const] at h
  linarith

namespace IsFramedCurve

variable (h : IsFramedCurve lam c e₁ e₂)
include h

theorem frame_derivatives (s : ℝ) :
    deriv e₁ s = (-(lam * normalCurvature lam c e₁ e₂ s 0)) • framedTangent lam c s +
      frameConnection e₁ e₂ s • e₂ s ∧
    deriv e₂ s = (-(lam * normalCurvature lam c e₁ e₂ s 1)) • framedTangent lam c s -
      frameConnection e₁ e₂ s • e₁ s := by
  have ha := h.smooth_fst.differentiable (by simp)
  have hb := h.smooth_snd.differentiable (by simp)
  have hc := (h.smooth.deriv' (n := ∞)).differentiable (by simp)
  have hta (u : ℝ) : ⟪e₁ u, deriv c u⟫_ℝ = 0 := by
    rw [← h.tangentB u, real_inner_smul_right, real_inner_comm, h.inner_tangent_fst u, mul_zero]
  have htb (u : ℝ) : ⟪e₂ u, deriv c u⟫_ℝ = 0 := by
    rw [← h.tangentB u, real_inner_smul_right, real_inner_comm, h.inner_tangent_snd u, mul_zero]
  have he (i j : Fin 2) (u : ℝ) := orthonormal_iff_ite.mp (h.orthonormal u) i j
  have haa := deriv_inner_of_const ha ha (k := 1) (fun u ↦ by
    rw [real_inner_self_eq_norm_sq, show ‖e₁ u‖ = 1 from (h.orthonormal u).norm_eq_one 0, one_pow]) s
  have hbb := deriv_inner_of_const hb hb (k := 1) (fun u ↦ by
    rw [real_inner_self_eq_norm_sq, show ‖e₂ u‖ = 1 from (h.orthonormal u).norm_eq_one 1, one_pow]) s
  have hab := deriv_inner_of_const ha hb (fun u ↦ by simpa using he 0 1 u) s
  have h₁ := deriv_inner_of_const ha hc hta s
  have h₂ := deriv_inner_of_const hb hc htb s
  have hkt (e : ℝ → ℝ³) (he : ⟪deriv e s, deriv c s⟫_ℝ + ⟪e s, deriv (deriv c) s⟫_ℝ = 0) :
      ⟪deriv e s, framedTangent lam c s⟫_ℝ = -(lam * (⟪deriv (deriv c) s, e s⟫_ℝ / lam ^ 2)) := by
    rw [framedTangent, real_inner_smul_right, eq_neg_of_add_eq_zero_left he,
      real_inner_comm (deriv (deriv c) s) (e s)]
    field_simp [h.pos.ne']
  have ha₀ : ⟪deriv e₁ s, e₁ s⟫_ℝ = 0 := by rw [real_inner_comm (deriv e₁ s) (e₁ s)] at haa; linarith
  have hb₀ : ⟪deriv e₂ s, e₂ s⟫_ℝ = 0 := by rw [real_inner_comm (deriv e₂ s) (e₂ s)] at hbb; linarith
  have hba : ⟪deriv e₂ s, e₁ s⟫_ℝ = -frameConnection e₁ e₂ s := by
    rw [real_inner_comm (deriv e₂ s) (e₁ s)] at hab
    exact eq_neg_of_add_eq_zero_right hab
  constructor
  · simpa [hkt e₁ h₁, ha₀, normalCurvature, frameConnection] using (h.expand s (deriv e₁ s)).symm
  · simpa [hkt e₂ h₂, hb₀, hba, normalCurvature, sub_eq_add_neg, neg_smul] using (h.expand s (deriv e₂ s)).symm

theorem tubeVelocity (s : ℝ) (z : ℝ²) :
    deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s =
      (lam * tubeFactor lam c e₁ e₂ s z) • framedTangent lam c s +
      (-(frameConnection e₁ e₂ s * z 1)) • e₁ s + (frameConnection e₁ e₂ s * z 0) • e₂ s := by
  rw [← h.tangentB s, (h.frame_derivatives s).1, (h.frame_derivatives s).2, tubeFactor, innerPlane]
  simp only [smul_add, smul_smul, sub_eq_add_neg, mul_add, mul_neg, neg_smul]
  module

end IsFramedCurve

def tubeLinear (v a b : ℝ³) : (ℝ × ℝ²) →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ²).smulRight v +
    ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ ℝ²)).smulRight a +
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ ℝ²)).smulRight b

theorem tubeLinear_apply (v a b : ℝ³) (p : ℝ × ℝ²) :
    tubeLinear v a b p = p.1 • v + p.2 0 • a + p.2 1 • b := rfl

theorem IsFramedCurve.hasFDerivAt_tubePoint (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) :
    HasFDerivAt (uncurry (tubePoint c e₁ e₂))
      (tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)) (s, z) := by
  let P (i : Fin 2) := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ℝ²)
  have hd (g : ℝ → ℝ³) (hg : Differentiable ℝ g) :=
    (hg s).hasDerivAt.hasFDerivAt.comp (s, z) (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt
  have h₀ := hd c (h.smooth.differentiable (by simp))
  have h₁ := (P 0).hasFDerivAt.smul (hd e₁ (h.smooth_fst.differentiable (by simp)))
  have h₂ := (P 1).hasFDerivAt.smul (hd e₂ (h.smooth_snd.differentiable (by simp)))
  convert (h₀.add h₁).add h₂ using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro p
  change p.1 • (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) + p.2 0 • e₁ s + p.2 1 • e₂ s =
    p.1 • deriv c s + (z 0 • (p.1 • deriv e₁ s) + p.2 0 • e₁ s) +
      (z 1 • (p.1 • deriv e₂ s) + p.2 1 • e₂ s)
  module

-- The tube-radius hypothesis supplies the representative in the chosen period.
set_option linter.unusedVariables false in
/-- Inside a tube radius the chart maps one period bijectively onto the tube. -/
theorem tubePoint_bijOn (h : IsFramedCurve lam c e₁ e₂) (hL : 0 < L) (hc : Periodic c L)
    (hρ : IsTubeRadius L c ρ) :
    BijOn (uncurry (tubePoint c e₁ e₂)) (Ico 0 L ×ˢ Metric.ball 0 ρ)
      {x | Metric.infDist x (range c) < ρ} := by
  have normal (s : ℝ) (z : ℝ²) :
      tubePoint c e₁ e₂ s z - c s = z 0 • e₁ s + z 1 • e₂ s := by unfold tubePoint; abel
  have foot (p : ℝ × ℝ²) (hp : p ∈ Ico 0 L ×ˢ Metric.ball 0 ρ) :
      p.1 ∈ Ico 0 L ∧ ‖tubePoint c e₁ e₂ p.1 p.2 - c p.1‖ < ρ ∧
        ⟪tubePoint c e₁ e₂ p.1 p.2 - c p.1, deriv c p.1⟫_ℝ = 0 := by
    refine ⟨hp.1, ?_, ?_⟩
    · rw [normal, h.normal_norm, ← mem_ball_zero_iff]; exact hp.2
    · rw [normal, ← h.tangentB p.1, real_inner_smul_right, (h.normal_coeffs p.1 p.2).1, mul_zero]
  have hm : MapsTo (uncurry (tubePoint c e₁ e₂)) (Ico 0 L ×ˢ Metric.ball 0 ρ)
      {x | Metric.infDist x (range c) < ρ} := fun p hp ↦
    (Metric.infDist_le_dist_of_mem (mem_range_self p.1)).trans_lt (by rw [dist_eq_norm]; exact (foot p hp).2.1)
  refine ⟨hm, ?_, ?_⟩
  · rintro ⟨s, z⟩ hp ⟨s', z'⟩ hq (he : tubePoint c e₁ e₂ s z = tubePoint c e₁ e₂ s' z')
    have f₁ := foot (s, z) hp
    have f₂ := foot (s', z') hq
    have hi := hm (x := (s,z)) hp
    change infDist (tubePoint c e₁ e₂ s z) (range c) < ρ at hi
    have hs : s = s' := (hρ.2 _ hi).unique f₁ (by
      rw [he]; exact f₂)
    subst s'
    refine Prod.ext rfl (by
      ext i
      have he' := congrArg (fun x ↦ x - c s) he
      simp only [normal] at he'
      fin_cases i
      · exact ((h.normal_coeffs s z).2.1.symm.trans (congrArg (⟪·, e₁ s⟫_ℝ) he')).trans
          (h.normal_coeffs s z').2.1
      · exact ((h.normal_coeffs s z).2.2.symm.trans (congrArg (⟪·, e₂ s⟫_ℝ) he')).trans
          (h.normal_coeffs s z').2.2)
  · intro x hx
    obtain ⟨s, ⟨hs, hd, hn⟩, _⟩ := hρ.2 x hx
    let z : ℝ² := !₂[⟪x - c s, e₁ s⟫_ℝ, ⟪x - c s, e₂ s⟫_ℝ]
    have hn' : ⟪x - c s, framedTangent lam c s⟫_ℝ = 0 := by
      simp [framedTangent, real_inner_smul_right, hn]
    have he : z 0 • e₁ s + z 1 • e₂ s = x - c s := by
      simpa [z, hn'] using h.expand s (x - c s)
    refine ⟨(s,z), ⟨hs, mem_ball_zero_iff.mpr ?_⟩, ?_⟩
    · rw [← h.normal_norm s z, he]; exact hd
    · change tubePoint c e₁ e₂ s z = x
      rw [tubePoint, add_assoc, he]; abel

private theorem tube_local_min (h : IsFramedCurve lam c e₁ e₂) (hL : 0 < L)
    (hc : Periodic c L) (hρ : IsTubeRadius L c ρ) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < ρ) :
    IsLocalMin (fun u ↦ ‖tubePoint c e₁ e₂ s z - c u‖ ^ 2) s := by
  let x := tubePoint c e₁ e₂ s z
  have hn : x - c s = z 0 • e₁ s + z 1 • e₂ s := by dsimp [x, tubePoint]; abel
  have hnorm : ‖x - c s‖ = ‖z‖ := hn ▸ h.normal_norm s z
  have hi : infDist x (range c) < ρ := by
    exact (infDist_le_dist_of_mem (mem_range_self s)).trans_lt (by rwa [dist_eq_norm, hnorm])
  have hcpt : IsCompact (range c) := by
    rw [← hc.image_Icc hL 0]
    exact isCompact_Icc.image h.smooth.continuous
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hcpt.exists_infDist_eq_dist (range_nonempty c) x
  have hm : IsLocalMin (fun v ↦ ‖x - c v‖ ^ 2) u := .of_forall fun v ↦ by
    have := (infDist_le_dist_of_mem (x := x) (mem_range_self (f := c) v))
    rw [hu, dist_eq_norm, dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this _
  have hdp (v : ℝ) : HasDerivAt (fun v ↦ ‖x - c v‖ ^ 2)
      (2 * ⟪x - c v, -deriv c v⟫_ℝ) v :=
    (((h.smooth.differentiable (by simp) v).hasDerivAt).const_sub x).norm_sq
  have hdb : Periodic (deriv c) L := fun v ↦
    (deriv_comp_add_const c L v).symm.trans (congrArg (fun g ↦ deriv g v) (funext hc))
  -- Use the same integer shift for the values and the tangents.
  have hp : Periodic (fun v ↦ (c v, deriv c v)) L := fun v ↦ Prod.ext (hc v) (hdb v)
  have rep (v : ℝ) : ∃ w ∈ Ico 0 L, c w = c v ∧ deriv c w = deriv c v := by
    obtain ⟨w, hw, he⟩ := hp.exists_mem_Ico₀ hL v
    exact ⟨w, hw, congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩
  obtain ⟨a, ha, hea, hda⟩ := rep s
  obtain ⟨b, hb, heb, hdb'⟩ := rep u
  have hbo := hm.hasDerivAt_eq_zero (hdp u)
  rw [inner_neg_right] at hbo
  have hfb : b ∈ Ico 0 L ∧ ‖x - c b‖ < ρ ∧ ⟪x - c b, deriv c b⟫_ℝ = 0 := by
    refine ⟨hb, ?_, ?_⟩
    · rwa [heb, ← dist_eq_norm, ← hu]
    · rw [heb, hdb']; linarith
  have hfa : a ∈ Ico 0 L ∧ ‖x - c a‖ < ρ ∧ ⟪x - c a, deriv c a⟫_ℝ = 0 := by
    refine ⟨ha, by rwa [hea, hnorm], ?_⟩
    rw [hea, hda, hn, ← h.tangentB s, real_inner_smul_right, (h.normal_coeffs s z).1, mul_zero]
  have hae := (hρ.2 x hi).unique hfa hfb
  exact Filter.Eventually.of_forall fun v ↦ by
    change ‖x - c s‖ ^ 2 ≤ _
    rw [← hea, hae, heb]
    have hv := infDist_le_dist_of_mem (x := x) (mem_range_self (f := c) v)
    rw [hu, dist_eq_norm, dist_eq_norm] at hv
    exact pow_le_pow_left₀ (norm_nonneg _) hv _

private theorem tubeFactor_nonneg (h : IsFramedCurve lam c e₁ e₂) (hL : 0 < L) (hc : Periodic c L)
    (hρ : IsTubeRadius L c ρ) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < ρ) :
    0 ≤ tubeFactor lam c e₁ e₂ s z := by
  let x := tubePoint c e₁ e₂ s z
  have hlam := h.pos
  let q (u : ℝ) := ‖x - c u‖ ^ 2
  have hm : IsLocalMin q s := tube_local_min h hL hc hρ s hz
  have hd (u : ℝ) := ((h.smooth.differentiable (by simp) u).hasDerivAt).const_sub x
  have hd' := (h.smooth.deriv' (n := ∞)).differentiable (by simp)
  have he : deriv q = fun u ↦ -2 * ⟪x - c u, deriv c u⟫_ℝ := by
    funext u
    rw [(hd u).norm_sq.deriv, inner_neg_right]
    ring
  have hdd : deriv (deriv q) s = 2 * lam ^ 2 * tubeFactor lam c e₁ e₂ s z := by
    rw [he, (((hd s).inner ℝ (hd' s).hasDerivAt).const_mul (-2)).deriv,
      inner_neg_left, real_inner_self_eq_norm_sq, h.speed]
    have hn : x - c s = z 0 • e₁ s + z 1 • e₂ s := by dsimp [x, tubePoint]; abel
    rw [hn, inner_add_left, real_inner_smul_left, real_inner_smul_left, tubeFactor, innerPlane]
    simp only [normalCurvature, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_comm (deriv (deriv c) s) (e₁ s),
      real_inner_comm (deriv (deriv c) s) (e₂ s)]
    field_simp [h.pos.ne']
    ring
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg
    (show deriv (deriv q) s < 0 by rw [hdd]; exact mul_neg_of_pos_of_neg (by positivity) hneg)
    hm.deriv_eq_zero ((continuous_const.sub h.smooth.continuous).norm.pow 2).continuousAt
  have hconst : q =ᶠ[𝓝 s] fun _ ↦ q s :=
    (hm.and hmax).mono fun _ he ↦ he.2.antisymm he.1
  have hzero := hconst.deriv.deriv_eq
  simp only [deriv_const'] at hzero
  rw [hdd] at hzero
  exact (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * lam ^ 2) hneg).ne hzero

/-- Inside a tube radius the factor `h` is positive. -/
theorem tubeFactor_pos (h : IsFramedCurve lam c e₁ e₂) (hL : 0 < L) (hc : Periodic c L)
    (hρ : IsTubeRadius L c ρ) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < ρ) :
    0 < tubeFactor lam c e₁ e₂ s z := by
  have hn := tubeFactor_nonneg h hL hc hρ s hz
  by_contra! hbad
  have he := hn.antisymm hbad
  have hi : ⟪normalCurvature lam c e₁ e₂ s, z⟫_ℝ = 1 := by unfold tubeFactor at he; linarith
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (fun hz' ↦ by simp [hz'] at hi)
  let a := (1 + ρ / ‖z‖) / 2
  have ha : 1 < a := by
    have := (lt_div_iff₀ hz0).2 (by simpa using hz : 1 * ‖z‖ < ρ)
    dsimp [a]; linarith
  have haz : ‖a • z‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    dsimp [a]
    field_simp [hz0.ne']
    nlinarith
  have hcontra := tubeFactor_nonneg h hL hc hρ s haz
  rw [tubeFactor, real_inner_smul_right, hi, mul_one] at hcontra
  linarith

private def tubeSplit : ℝ³ ≃ᵐ ℝ × ℝ² :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private theorem tubeSplit_volume : MeasurePreserving tubeSplit :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm)))

private def tubeSplitL : ℝ³ →L[ℝ] (ℝ × ℝ²) :=
  (EuclideanSpace.proj 0).prod
    ((EuclideanSpace.proj 1).smulRight (!₂[1,0] : ℝ²) + (EuclideanSpace.proj 2).smulRight (!₂[0,1] : ℝ²))

private theorem tubeSplitL_apply (x : ℝ³) : tubeSplitL x = tubeSplit x := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  fin_cases i
  · change x 1 * 1 + x 2 * 0 = x 1
    ring
  · change x 1 * 0 + x 2 * 1 = x 2
    ring

private theorem tubeDet (u v w : ℝ³) :
    ((tubeLinear u v w).comp tubeSplitL).det = ⟪u, v ×ₑ w⟫_ℝ := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := ((tubeLinear u v w).comp tubeSplitL).toLinearMap
  have he : LinearMap.toMatrix B.toBasis B.toBasis D = (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply, B.coe_toBasis]
    change (D (B j)) i = _
    have hd (x : ℝ³) : D x = x 0 • u + x 1 • v + x 2 • w := by
      change tubeLinear u v w (tubeSplitL x) = _
      rw [tubeSplitL_apply, tubeLinear_apply]
      rfl
    rw [hd]
    fin_cases j <;> simp [B, EuclideanSpace.basisFun_apply, Matrix.transpose_apply, Matrix.of_apply]
  change D.det = _
  rw [← LinearMap.det_toMatrix B.toBasis, he, Matrix.det_transpose, inner_eq_dot, triple_product_eq_det]
  rfl

/-- Integration over a tube. -/
theorem integral_tube (h : IsFramedCurve lam c e₁ e₂) (hL : 0 < L) (hc : Periodic c L)
    (hρ : IsTubeRadius L c ρ) (f : ℝ³ → F) :
    ∫ x in {x | Metric.infDist x (range c) < ρ}, f x =
      ∫ p in Ico 0 L ×ˢ Metric.ball (0 : ℝ²) ρ,
        (lam * tubeFactor lam c e₁ e₂ p.1 p.2) • f (tubePoint c e₁ e₂ p.1 p.2) := by
  let S := Ico 0 L ×ˢ ball (0 : ℝ²) ρ
  let U := tubeSplit ⁻¹' S
  let Φ := uncurry (tubePoint c e₁ e₂)
  let V (p : ℝ × ℝ²) := deriv c p.1 + p.2 0 • deriv e₁ p.1 + p.2 1 • deriv e₂ p.1
  let g (p : ℝ × ℝ²) := (lam * tubeFactor lam c e₁ e₂ p.1 p.2) • f (Φ p)
  let D (x : ℝ³) := (tubeLinear (V (tubeSplit x)) (e₁ (x 0)) (e₂ (x 0))).comp tubeSplitL
  have hS : MeasurableSet S := measurableSet_Ico.prod measurableSet_ball
  have hU : MeasurableSet U := tubeSplit.measurable hS
  have hbij := tubePoint_bijOn h hL hc hρ
  have hinj : InjOn (Φ ∘ tubeSplit) U := hbij.injOn.comp tubeSplit.injective.injOn (fun _ hx ↦ hx)
  have himage : (Φ ∘ tubeSplit) '' U = {x | Metric.infDist x (range c) < ρ} := by
    rw [image_comp, tubeSplit.surjective.image_preimage]
    exact hbij.image_eq
  have hD (x : ℝ³) (_ : x ∈ U) : HasFDerivWithinAt (Φ ∘ tubeSplit) (D x) U x := by
    have hs : HasFDerivAt tubeSplit tubeSplitL x := by
      rw [← funext tubeSplitL_apply]
      exact tubeSplitL.hasFDerivAt
    exact ((h.hasFDerivAt_tubePoint (tubeSplit x).1 (tubeSplit x).2).comp x hs).hasFDerivWithinAt
  have hdet (x : ℝ³) (hx : x ∈ U) : |(D x).det| = lam * tubeFactor lam c e₁ e₂ (tubeSplit x).1 (tubeSplit x).2 := by
    let s := (tubeSplit x).1
    let z := (tubeSplit x).2
    change |((tubeLinear (V (s,z)) (e₁ s) (e₂ s)).comp tubeSplitL).det| = _
    rw [tubeDet, h.cross_eq, ← show framedTangent lam c s = lam⁻¹ • deriv c s from rfl]
    dsimp only [V]
    rw [h.tubeVelocity, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (framedTangent lam c s) (e₁ s),
      real_inner_comm (framedTangent lam c s) (e₂ s), h.inner_tangent_fst,
      h.inner_tangent_snd, real_inner_self_eq_norm_sq, h.norm_tangent]
    simp only [one_pow, mul_one, mul_zero, add_zero]
    exact abs_of_pos (mul_pos h.pos (tubeFactor_pos h hL hc hρ s (mem_ball_zero_iff.mp hx.2)))
  have heq : EqOn (fun x ↦ |(D x).det| • f ((Φ ∘ tubeSplit) x)) (g ∘ tubeSplit) U := by
    intro x hx
    dsimp [g, Function.comp_def]
    rw [hdet x hx]
  have hi := integral_image_eq_integral_abs_det_fderiv_smul volume hU hD hinj f
  rw [himage] at hi
  exact hi.trans ((setIntegral_congr_fun hU heq).trans
    (tubeSplit_volume.setIntegral_preimage_emb tubeSplit.measurableEmbedding g S))

end GPFilament

end
