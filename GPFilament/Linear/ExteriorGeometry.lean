/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorSobolev
public import GPFilament.Geometry.Coordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Distance, change of variables, and local inverses of a controlled tube -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {K L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}

def axisDist (c : ℝ → ℝ³) (x : ℝ³) : ℝ := infDist x (range c)

theorem continuous_axisDist (c : ℝ → ℝ³) : Continuous (axisDist c) := continuous_infDist_pt _

theorem tubePoint_periodic (h : IsControlledTube K L ρ lam c e₁ e₂) (z : ℝ²) :
    Periodic (tubePoint c e₁ e₂ · z) L := by
  intro s
  simp only [tubePoint,h.periodic.1 s,h.periodic.2.1 s,h.periodic.2.2 s]

theorem norm_tubePoint_sub (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) :
    ‖tubePoint c e₁ e₂ s z - c s‖ = ‖z‖ := by
  rw [tubePoint,show c s + z 0 • e₁ s + z 1 • e₂ s - c s = z 0 • e₁ s + z 1 • e₂ s by abel,
    h.normal_norm]

theorem axisDist_tubePoint (h : IsControlledTube K L ρ lam c e₁ e₂)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ < ρ) : axisDist c (tubePoint c e₁ e₂ s z) = ‖z‖ := by
  let X := tubePoint c e₁ e₂
  have hc : IsCompact (range c) := by
    rw [← h.periodic.1.image_Icc h.period 0]
    exact isCompact_Icc.image h.framed.smooth.continuous
  obtain ⟨s',hs',he⟩ := (tubePoint_periodic h z).exists_mem_Ico₀ h.period s
  change X s z = X s' z at he
  change axisDist c (X s z) = ‖z‖
  rw [he]
  let x := X s' z
  have hd : axisDist c x ≤ ‖z‖ := by
    exact (infDist_le_dist_of_mem (mem_range_self s')).trans_eq (by rw [dist_eq_norm]; exact norm_tubePoint_sub h.framed s' z)
  have hx : axisDist c x < ρ := hd.trans_lt hz
  obtain ⟨y,⟨t,rfl⟩,ht⟩ := hc.exists_infDist_eq_dist (range_nonempty c) x
  obtain ⟨u,hu,htu⟩ := h.periodic.1.exists_mem_Ico₀ h.period t
  rw [htu] at ht
  have hmin : IsLocalMin (fun q ↦ ‖x-c q‖^2) u :=
    Filter.Eventually.of_forall fun q ↦
      pow_le_pow_left₀ (norm_nonneg _) (by
        rw [← dist_eq_norm,← dist_eq_norm,← ht]
        exact infDist_le_dist_of_mem (mem_range_self q)) 2
  have hzer := hmin.hasDerivAt_eq_zero
    (((h.framed.smooth.differentiable (by simp) u).hasDerivAt.const_sub x).norm_sq)
  have hun : ⟪x-c u,deriv c u⟫_ℝ = 0 := by
    rw [inner_neg_right] at hzer
    linarith
  have hsn : ⟪x-c s',deriv c s'⟫_ℝ = 0 := by
    rw [show x-c s' = z 0 • e₁ s' + z 1 • e₂ s' by dsimp [x,X,tubePoint]; abel,
      ← h.framed.tangentB s',real_inner_smul_right,(h.framed.normal_coeffs s' z).1,mul_zero]
  have hsu := (h.radius.2 x hx).unique
    ⟨hs',(norm_tubePoint_sub h.framed s' z).trans_lt hz,hsn⟩
    ⟨hu,by rw [← dist_eq_norm,← ht]; exact hx,hun⟩
  have H : axisDist c x = ‖x - c s'‖ := by rw [← dist_eq_norm,hsu]; exact ht
  exact H.trans (norm_tubePoint_sub h.framed s' z)

theorem tubeFactor_bounds (h : IsControlledTube K L ρ lam c e₁ e₂)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ ≤ ρ) :
    (1/2:ℝ) ≤ tubeFactor lam c e₁ e₂ s z ∧ tubeFactor lam c e₁ e₂ s z ≤ 3/2 := by
  have H : |⟪normalCurvature lam c e₁ e₂ s,z⟫_ℝ| ≤ (1/2:ℝ) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
      ((mul_comm ‖normalCurvature lam c e₁ e₂ s‖ ρ).le.trans (h.curvature s)))
  obtain ⟨h₁,h₂⟩ := abs_le.mp H
  unfold tubeFactor
  constructor <;> linarith

theorem tubePoint_smooth (h : IsFramedCurve lam c e₁ e₂) :
    ContDiff ℝ ∞ (uncurry (tubePoint c e₁ e₂)) := by
  have hcoord (i : Fin 2) : ContDiff ℝ ∞ (fun p : ℝ × ℝ² ↦ p.2 i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (((h.smooth.comp contDiff_fst).add ((hcoord 0).smul (h.smooth_fst.comp contDiff_fst))).add
    ((hcoord 1).smul (h.smooth_snd.comp contDiff_fst)))

theorem tubePoint_local_inverse (h : IsControlledTube K L ρ lam c e₁ e₂)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ < ρ) :
    ∃ B : ℝ³ → ℝ × ℝ², ContDiffAt ℝ ∞ B (tubePoint c e₁ e₂ s z) ∧
      B (tubePoint c e₁ e₂ s z) = (s,z) ∧
      ∀ᶠ x in 𝓝 (tubePoint c e₁ e₂ s z), tubePoint c e₁ e₂ (B x).1 (B x).2 = x := by
  let X := uncurry (tubePoint c e₁ e₂)
  let A := tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
  let H := lam * tubeFactor lam c e₁ e₂ s z
  have hH : 0 < H := mul_pos h.framed.pos ((by norm_num : (0:ℝ) < 1/2).trans_le
    (tubeFactor_bounds h s hz.le).1)
  have hA : HasFDerivAt X A (s,z) := h.framed.hasFDerivAt_tubePoint s z
  let v : ℝ² := !₂[-z 1,z 0]
  have hhor : A (1,-frameConnection e₁ e₂ s • v) = H • framedTangent lam c s := by
    change tubeLinear _ _ _ _ = _
    rw [tubeLinear_apply,one_smul,h.framed.tubeVelocity]
    change _ + (-frameConnection e₁ e₂ s * -z 1) • e₁ s +
      (-frameConnection e₁ e₂ s * z 0) • e₂ s = _
    module
  have hsur : Surjective A := by
    intro w
    let y : ℝ² := !₂[⟪w,e₁ s⟫_ℝ,⟪w,e₂ s⟫_ℝ]
    refine ⟨(H⁻¹ * ⟪w,framedTangent lam c s⟫_ℝ) • (1,-frameConnection e₁ e₂ s • v) + (0,y),?_⟩
    rw [map_add,map_smul,hhor,smul_smul]
    have he : A (0,y) = y 0 • e₁ s + y 1 • e₂ s := by simp [A,tubeLinear_apply]
    rw [he,mul_comm H⁻¹, mul_assoc,inv_mul_cancel₀ hH.ne',mul_one, ← add_assoc]
    exact h.framed.expand s w
  have hinj : Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Module.finrank_prod])).mpr hsur
  let B := (LinearEquiv.ofBijective A.toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv
  have hB : HasFDerivAt X (B : (ℝ × ℝ²) →L[ℝ] ℝ³) (s,z) := hA
  have hs : ContDiffAt ℝ ∞ X (s,z) := (tubePoint_smooth h.framed).contDiffAt
  let e := hs.toOpenPartialHomeomorph X hB (by simp)
  have he : (s,z) ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hx : X (s,z) ∈ e.target := e.map_source he
  have hleft : e.symm (X (s,z)) = (s,z) := e.left_inv he
  have hinv := e.contDiffAt_symm hx (by rwa [hleft]) (by rwa [hleft])
  exact ⟨e.symm,hinv,hleft,Filter.eventually_of_mem (e.open_target.mem_nhds hx)
    (fun x hx ↦ e.right_inv hx)⟩

theorem tube_subset_compact (h : IsControlledTube K L ρ lam c e₁ e₂) {a : ℝ} (ha : a ≤ ρ) :
    ∃ T : Set ℝ³, IsCompact T ∧ {x | axisDist c x < a} ⊆ T := by
  let T := uncurry (tubePoint c e₁ e₂) '' (Icc 0 L ×ˢ closedBall (0 : ℝ²) ρ)
  have hT : IsCompact T :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (tubePoint_smooth h.framed).continuous
  refine ⟨T,hT,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := (tubePoint_bijOn h.framed h.period h.periodic.1 h.radius).surjOn
    (show axisDist c x < ρ from (show axisDist c x < a from hx).trans_le ha)
  exact ⟨p,⟨Ico_subset_Icc_self hp.1,ball_subset_closedBall hp.2⟩,rfl⟩

end GPFilament.Exterior
