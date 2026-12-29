/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftSpatialIdentity
import GPFilament.Linear.LiftStaticLongDifference
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # The longitudinal correction to the spatial source -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.StaticLift

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem longitudinal_correction_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ {K P B μ t}, IsLiftBackground w K P B μ t → B.ε^(3/4:ℝ) ≤ 1/2 →
      ∀ i (p : Q), p.2 ∈ ball 0 B.R →
        let D := 1+‖p.2‖
        let V := (B.V · t) ∘ uncurry (B.point t)
        let T := tangentDirection B t
        let N := vertical (en i)
        ‖along N V p‖ ≤ C/D → ‖along T V p‖ ≤ C*B.ε →
        ‖along T (along T V) p‖ ≤ C*B.ε^2 → ‖along T (along N V) p‖ ≤ C*B.ε/D →
        ‖(B.cut ‖p.2‖ : ℂ)*longitudinalCorrection T V (basisLift B t i) p‖ ≤ M*B.ε^2/D := by
  obtain ⟨m,hm,hmB⟩ := Regional.lower_V_off_core hw
  let M := C*C/m + 2*C*(C/m+C*C/m^2)
  refine ⟨M,by dsimp only [M]; positivity,?_⟩
  intro K P B μ t H hmod i p hy D V T N hN hT hTT hTN
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hD : 0 < D := by dsimp only [D]; positivity
  have hε := H.scales.2.2.2.1
  rcases le_or_gt ‖p.2‖ B.r₁ with hr | hr
  · rw [Regional.cut_zero Hs (norm_nonneg _) hr,Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  have hp : ‖p.2‖ < Regional.radius B := by
    have hh := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact (mem_ball_zero_iff.mp hy).trans (by linarith only [hh])
  have hmV : m ≤ ‖V p‖ := by
    apply hmB Hs hmod
    change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
    rw [Regional.dist_point Hs _ hp]
    exact hr.le
  have hv : V p ≠ 0 := norm_pos_iff.mp (hm.trans_le hmV)
  let f := basisLift B t i
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)
  have hDiff := hV.differentiable (by simp) p
  have hDiffN := (along_smooth (X := N) contDiffAt_const (hV.contDiffAt (x := p))).differentiableAt (by simp)
  have he : f =ᶠ[𝓝 p] fun q ↦ liftCutoff B q • along N V q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with q hq
    exact basisLift_normal H i hq
  have hχ : |liftCutoff B p| ≤ 1 := gram_cutoff_abs_le B p.2
  have hF : ‖f p‖ ≤ C/D := by
    rw [he.eq_of_nhds,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hχ hN (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hf : DifferentiableAt ℝ f p :=
    (((liftCutoff_smooth B).differentiable (by simp) p).smul hDiffN).congr_of_eventuallyEq he
  have hTF : ‖along T f p‖ ≤ C*B.ε/D := by
    rw [along_congr_nhds he,along_smul ((liftCutoff_smooth B).differentiable (by simp) p) hDiffN,
      along_tangent_liftCutoff,zero_smul,add_zero,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hχ hTN (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let q (x : Q) := f x/V x
  have hq : ‖q p‖ ≤ C/m/D := by
    rw [show q p = f p/V p from rfl,norm_div]
    exact (div_le_div₀ (by positivity) hF hm hmV).trans_eq (by ring)
  have hTq : ‖along T q p‖ ≤ (C/m+C*C/m^2)*B.ε/D := by
    have hinv := ((hasFDerivAt_inv hv).restrictScalars ℝ).comp p hDiff.hasFDerivAt
    have hh := (hf.hasFDerivAt.mul hinv).fderiv
    have hQ : along T q p = (along T f p*V p - f p*along T V p)/V p^2 := by
      unfold along q
      simp only [div_eq_mul_inv] at ⊢
      change fderiv ℝ (f * ((fun z : ℂ ↦ z⁻¹) ∘ V)) p (T p) = _
      rw [hh]
      change f p * ((fderiv ℝ V p (T p)) * (-(V p^2)⁻¹)) +
        (V p)⁻¹ * fderiv ℝ f p (T p) = _
      field_simp [hv]
      ring
    rw [hQ,sub_div,show along T f p * V p / V p^2 = along T f p / V p by field_simp [hv]]
    refine (norm_sub_le ..).trans ?_
    rw [norm_div,norm_div,norm_mul,norm_pow]
    have h₀ := div_le_div₀ (by positivity : 0 ≤ C*B.ε/D) hTF hm hmV
    have h₁ := div_le_div₀ (by positivity : 0 ≤ C/D*(C*B.ε))
      (mul_le_mul hF hT (norm_nonneg _) (by positivity)) (sq_pos_of_pos hm)
      (pow_le_pow_left₀ hm.le hmV 2)
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  have hB : ‖(B.cut ‖p.2‖ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Regional.cut_mem B _).1]
    exact (Regional.cut_mem B _).2
  have hTV : |(along T V p / V p).im| * ‖V p‖ ≤ C*B.ε := by
    refine (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _)).trans ?_
    rw [norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    exact hT
  have hc : ‖longitudinalCorrection T V f p‖ ≤ M*B.ε^2/D := by
    change ‖-(along T (along T V) p)*q p -
      2*Complex.I*((along T V p/V p).im : ℂ)*V p*along T q p‖ ≤ _
    refine (norm_sub_le ..).trans ?_
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [mul_assoc (2:ℝ)]
    exact (add_le_add (mul_le_mul hTT hq (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hTV (by norm_num)) hTq (norm_nonneg _) (by positivity))).trans_eq
      (by dsimp only [M]; ring)
  rw [norm_mul]
  exact (mul_le_mul hB hc (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end GPFilament.StaticLift

end
