/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateChartJetOps
public import GPFilament.Linear.LiftRateGeometryBounds
import GPFilament.Linear.LiftRateCurveJets
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Linear.LiftTube

/-! # The rescaled metric and horizontal direction with one material derivative -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem curveSection_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ iteratedDeriv k (f · z.2) z.1) (univ ×ˢ Icc 0 B.T) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero,Function.uncurry_def] using H.frameSmooth f hf
  | succ k ih =>
    simpa only [iteratedDeriv_succ,Function.uncurry_def] using
      PhaseKernel.spatial_deriv_smooth (f := fun u r ↦ iteratedDeriv k (f · r) u)
        (uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1) ih

theorem liftSpeed_smooth {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    ContDiffOn ℝ ∞ (speed B.γ) (Icc 0 B.T) := by
  have h : ContDiffOn ℝ ∞ (fun r ↦ iteratedDeriv 1 (B.γ · r) 0) (Icc 0 B.T) :=
    (curveSection_smooth (H t ht) (f := B.γ) (by simp) 1).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun r hr ↦ ⟨mem_univ (0:ℝ),hr⟩)
  have hne (r : ℝ) (hr : r ∈ Icc 0 B.T) : iteratedDeriv 1 (B.γ · r) 0 ≠ 0 := by
    exact norm_pos_iff.mp (by simpa only [iteratedDeriv_one,speed] using gram_speed_pos (H r hr))
  have hh : ContDiffOn ℝ ∞ (fun r ↦ ‖iteratedDeriv 1 (B.γ · r) 0‖) (Icc 0 B.T) :=
    fun r hr ↦ (contDiffAt_norm ℝ (hne r hr)).comp_contDiffWithinAt r (h r hr)
  unfold speed
  simpa only [iteratedDeriv_one] using hh

theorem connection_smooth_joint {w K P B μ t} (H : IsLiftBackground w K P B μ t) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ frameConnection (B.e₁ · z.2) (B.e₂ · z.2) z.1) (univ ×ˢ Icc 0 B.T) := by
  have h₀ := curveSection_smooth H (f := B.e₁) (by simp) 1
  have h₁ := curveSection_smooth H (f := B.e₂) (by simp) 0
  simpa only [frameConnection,iteratedDeriv_one,iteratedDeriv_zero] using h₀.inner ℝ h₁

theorem tubeCurvature_smooth_joint {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ tubeCurvature B z.2 z.1) (univ ×ˢ Icc 0 B.T) := by
  let S := (univ : Set ℝ) ×ˢ Icc 0 B.T
  have hΓ := curveSection_smooth (H t ht) (f := B.γ) (by simp) 2
  have hN (i : Fin 2) := curveSection_smooth (H t ht) (StaticLift.liftFrame_mem B i) 0
  have hS : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ speed B.γ z.2) S :=
    (liftSpeed_smooth H ht).comp contDiff_snd.contDiffOn (fun z hz ↦ hz.2)
  have hh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ B.ε/(speed B.γ z.2)^2) S :=
    contDiffOn_const.div (hS.pow 2) (fun z hz ↦ pow_ne_zero _ (gram_speed_pos (H z.2 hz.2)).ne')
  let f (z : ℝ × ℝ) (i : Fin 2) := B.ε/(speed B.γ z.2)^2 *
    ⟪iteratedDeriv 2 (B.γ · z.2) z.1,StaticLift.liftFrame B i z.1 z.2⟫_ℝ
  have hf : ContDiffOn ℝ ∞ f S := contDiffOn_pi.mpr fun i ↦ by
    simpa only [f,iteratedDeriv_zero] using hh.mul (hΓ.inner ℝ (hN i))
  refine (PiLp.contDiff_toLp.comp_contDiffOn hf).congr (fun z hz ↦ ?_)
  ext i
  exact tubeCurvature_coords (H z.2 hz.2) z.1 i

theorem scaled_metric_time_jets {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1/4) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let d := 1+‖y‖
    let D := {q : Q | ‖(dilatedChart d y q).2‖ < B.R}
    let M := 32*K^8
    let F := K+2*K^2+4*K^2
    let J := 1+64*M
    let I := 2+4*J+4*(2+4*J)^2*J
    let V := K^3
    let G := 16*V*I
    ChartJet B.T D t (s,0) 1 (fun q r ↦ (tubeMetric B r (dilatedChart d y q))⁻¹) I ∧
      ChartJet B.T D t (s,0) 1 (fun q r ↦ inverseMetric B r (dilatedChart d y q)) (G*B.ε) ∧
      ChartJet B.T D t (s,0) 1 (fun q r ↦ frameConnection (B.e₁ · r) (B.e₂ · r) q.1) F ∧
      ChartJet B.T D t (s,0) 1 (fun q r ↦ tubeCurvature B r q.1) (2*M*B.ε) := by
  intro d D M F J I V G
  let S := Icc 0 B.T
  let p : Q := (s,0)
  let Z (q : Q) := d⁻¹ • y+q.2
  let m (q : Q) (r : ℝ) := tubeMetric B r (dilatedChart d y q)
  let κ (q : Q) (r : ℝ) := tubeCurvature B r q.1
  let α (q : Q) (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) q.1
  let g (r : ℝ) := speed B.γ r
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have hd₀ : 0 < d := by unfold d; positivity
  have hp₀ : dilatedChart d y p = (s,y) := by simp [p,dilatedChart]
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth d y).continuous.snd
  have hp : p ∈ D := by change ‖(dilatedChart d y p).2‖ < B.R; rw [hp₀]; exact mem_ball_zero_iff.mp hy
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hκ : ChartJet B.T D t p 1 κ (2*M*B.ε) := by
    have h := tubeCurvature_time_bound H ht s
    refine ChartJet.of_axial (g := fun s r ↦ tubeCurvature B r s) hT ht (tubeCurvature_smooth_joint H ht) s ?_ h.2
    exact h.1.mono (by nlinarith only [show 0 ≤ M*B.ε by dsimp only [M]; positivity])
  have hα : ChartJet B.T D t p 1 α F :=
    ChartJet.of_axial (g := fun s r ↦ frameConnection (B.e₁ · r) (B.e₂ · r) s) hT ht (connection_smooth_joint Ht) s
      ((frameConnection_time_bound Ht s).mono (le_add_of_nonneg_right (by positivity)))
      ((connection_axial_time_bound H ht s).mono (le_add_of_nonneg_left (by positivity)))
  have hZ₀ : JetAt 1 Z p 1 := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt (x := p)
    refine JetAt.one (contDiff_const.add contDiff_snd).contDiffAt ?_ ?_
    · change ‖d⁻¹ • y+0‖ ≤ 1
      rw [add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le),← div_eq_inv_mul]
      exact (div_le_one hd₀).2 (by dsimp only [d]; linarith)
    · have h' : HasFDerivAt Z (ContinuousLinearMap.snd ℝ ℝ ℝ²) p := h.const_add _
      rw [h'.fderiv]
      exact ContinuousLinearMap.norm_snd_le ..
  have hZ : ChartJet B.T D t p 1 (fun q _ ↦ Z q) 1 := ChartJet.stationary hZ₀
    (contDiff_const.add contDiff_snd).contDiffOn
  have hδε : d*B.ε ≤ 2 := by
    have hεr : B.ε*‖y‖ ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le he.le
      rw [show B.ε*B.R = 4*B.d by unfold FilamentData.R; field_simp [he.ne']] at hh
      linarith only [hh,hd]
    unfold d
    nlinarith only [hεr,he₁]
  have hM : 0 ≤ M := by unfold M; positivity
  have hE (q : Q) (r : ℝ) : m q r = 1-d*⟪κ q r,Z q⟫_ℝ := by
    change 1-⟪κ q r,y+d • q.2⟫_ℝ = _
    rw [← real_inner_smul_right]
    congr 2
    simp [Z,smul_add,smul_smul,mul_inv_cancel₀ hd₀.ne']
  have hm : ChartJet B.T D t p 1 m J := by
    have hD₀ : ChartJet B.T D t p 1 (fun _ _ ↦ d) d :=
      (ChartJet.const d).mono le_rfl (by rw [Real.norm_eq_abs,abs_of_pos hd₀])
    have h := (ChartJet.const (1:ℝ)).sub hT hD hp ht (hD₀.mul hT hD hp ht (hκ.inner hT hD hp ht hZ))
    refine (h.congr (g := m) hD hp ht (fun q _ ↦ hE q.1 q.2)).mono le_rfl ?_
    simp only [norm_one,pow_one,mul_one]
    have h := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 32*M by positivity)
    unfold J
    nlinarith only [h,hM]
  have hmB (q : Q) (hq : q ∈ D) (r : ℝ) (hr : r ∈ S) : (1:ℝ)/2 ≤ m q r :=
    (Exterior.tubeFactor_bounds (H r hr).tube (dilatedChart d y q).1 (hq.le.trans hR.le)).1
  have hmI : ChartJet B.T D t p 1 (fun q r ↦ (m q r)⁻¹) I :=
    hm.real_inv hT hD hp ht (hmB p hp t ht) (fun q hq r hr ↦ (by linarith only [hmB q hq r hr]))
  have hg (r : ℝ) (hr : r ∈ S) := (speed_time_jets H hr).1
  have hg₀ : TimeBound S t g K := ⟨by rw [Real.norm_eq_abs,abs_of_pos (gram_speed_pos Ht)]; exact Ht.speed_mem.2,
    _,hg t ht,by simpa only [Real.norm_eq_abs] using (speed_time_jets H ht).2.2.1⟩
  have hgB : TimeBound S t (fun r ↦ (g r)⁻¹) V := by
    have h := hg₀.real_inv (inv_pos.mpr hK) (by rw [abs_of_pos (gram_speed_pos Ht)]; exact Ht.speed_mem.1)
    refine h.mono ?_
    unfold V
    rw [inv_inv,div_eq_mul_inv,← inv_pow,inv_inv]
    exact max_le ((by simpa only [pow_one] using pow_le_pow_right₀ (gram_background_K Ht) (show 1 ≤ (3:ℕ) by decide)))
      (by ring_nf; exact le_rfl)
  have hg₁ : TimeBound S t (fun _ ↦ (0:ℝ)) V := TimeBound.of_const 0 (by unfold V; simpa using pow_nonneg hK.le 3)
  have hgI : ChartJet B.T D t p 1 (fun _ r ↦ (g r)⁻¹) V := by
    have h : ContDiffOn ℝ ∞ (uncurry fun (_ : ℝ) r ↦ (g r)⁻¹) (univ ×ˢ S) :=
      ((liftSpeed_smooth H ht).inv (fun r hr ↦ (gram_speed_pos (H r hr)).ne')).comp
        contDiff_snd.contDiffOn (fun z hz ↦ hz.2)
    refine ChartJet.of_axial hT ht h s hgB ?_
    simpa only [deriv_const] using hg₁
  have hεJ : ChartJet B.T D t p 1 (fun _ _ ↦ B.ε) B.ε :=
    (ChartJet.const B.ε).mono le_rfl (by rw [Real.norm_eq_abs,abs_of_pos he])
  have hG₀ := hεJ.mul hT hD hp ht (hgI.mul hT hD hp ht hmI)
  have heq (q : Q × ℝ) (_hq : q ∈ D ×ˢ S) :
      inverseMetric B q.2 (dilatedChart d y q.1) = B.ε*((g q.2)⁻¹*(m q.1 q.2)⁻¹) := by
    unfold inverseMetric Regional.lam g m
    rw [mul_inv,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  refine ⟨hmI,?_,hα,hκ⟩
  refine (hG₀.congr (g := fun q r ↦ inverseMetric B r (dilatedChart d y q)) hD hp ht heq).mono le_rfl ?_
  unfold G
  simp only [pow_one]
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
