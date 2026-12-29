/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateDirectionGeometry
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Linear.LiftTube

/-! # The tangent direction and its commutators as first material jets -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem scaled_tangent_time_jets (K : ℝ) :
    ∃ C ≥ 0, ∀ {w P B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d ≤ 1/4 → B.ε ≤ 1 → ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ a : ℝ²,
      ‖a‖ ≤ 1 →
      let d := 1+‖y‖
      let D := {q : Q | ‖(dilatedChart d y q).2‖ < B.R}
      let T (q : Q) (r : ℝ) := scaledDirection d y (tangentDirection B r) q
      let S (q : Q) (r : ℝ) := scaledDirection d y (directionBracket (vertical a) (tangentDirection B r)) q
      ChartJet B.T D t (s,0) 1 T (C*B.ε) ∧ ChartJet B.T D t (s,0) 1 S (C*B.ε/d) := by
  let k := max 0 K
  let M := 32*k^8
  let F := k+2*k^2+4*k^2
  let J := 1+64*M
  let I := 2+4*J+4*(2+4*J)^2*J
  let V := k^3
  let G := 16*V*I
  let T₀ := 4*G*(1+4*F)
  let S₀ := 256*M*I*T₀+64*G*F
  let C := T₀+S₀
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  have hF : 0 ≤ F := by dsimp only [F,k]; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hI : 0 ≤ I := by unfold I; positivity
  have hG : 0 ≤ G := by dsimp only [G,V,k]; positivity
  have hT₀ : 0 ≤ T₀ := by unfold T₀; positivity
  have hS₀ : 0 ≤ S₀ := by unfold S₀; positivity
  refine ⟨C,add_nonneg hT₀ hS₀,?_⟩
  intro w P B μ H t ht hd he₁ s y hy a ha d D T R
  let p : Q := (s,0)
  let S := Icc 0 B.T
  let Z (q : Q) := d⁻¹ • y+q.2
  let m (q : Q) (r : ℝ) := (tubeMetric B r (dilatedChart d y q))⁻¹
  let g (q : Q) (r : ℝ) := inverseMetric B r (dilatedChart d y q)
  let κ (q : Q) (r : ℝ) := tubeCurvature B r q.1
  let α (q : Q) (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) q.1
  let U (q : Q) (r : ℝ) : Q := (1,-(α q r) • normalRotation (Z q))
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hk : k = K := max_eq_right hK.le
  have hε := Ht.scales.2.2.2.1
  have hd₀ : 0 < d := by unfold d; positivity
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth d y).continuous.snd
  have hp₀ : dilatedChart d y p = (s,y) := by simp [p,dilatedChart]
  have hp : p ∈ D := by change ‖(dilatedChart d y p).2‖ < B.R; rw [hp₀]; exact mem_ball_zero_iff.mp hy
  have hJ := scaled_metric_time_jets H ht hd he₁ s hy
  have hm : ChartJet B.T D t p 1 m I := by unfold I J M; rw [hk]; exact hJ.1
  have hg : ChartJet B.T D t p 1 g (G*B.ε) := by unfold G V I J M; rw [hk]; exact hJ.2.1
  have hα : ChartJet B.T D t p 1 α F := by unfold F; rw [hk]; exact hJ.2.2.1
  have hκ : ChartJet B.T D t p 1 κ (2*M*B.ε) := by unfold M; rw [hk]; exact hJ.2.2.2
  have hZ₀ : JetAt 1 Z p 1 := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt (x := p)
    refine JetAt.one (contDiff_const.add contDiff_snd).contDiffAt ?_ ?_
    · change ‖d⁻¹ • y+0‖ ≤ 1
      rw [add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le),← div_eq_inv_mul]
      exact (div_le_one hd₀).2 (by dsimp only [d]; linarith)
    · have h' : HasFDerivAt Z (ContinuousLinearMap.snd ℝ ℝ ℝ²) p := h.const_add _
      rw [h'.fderiv]
      exact ContinuousLinearMap.norm_snd_le ..
  have hZ : ChartJet B.T D t p 1 (fun q _ ↦ normalRotation (Z q)) 1 := by
    have h : ChartJet B.T D t p 1 (fun q _ ↦ Z q) 1 :=
      ChartJet.stationary hZ₀ ((contDiff_const.add contDiff_snd).contDiffOn)
    have hN : ‖normalRotation‖ ≤ 1 := normalRotation.opNorm_le_bound zero_le_one fun u ↦ by
      rw [normalRotation_norm,one_mul]
    refine (h.map hT hD hp ht normalRotation).mono le_rfl ?_
    rwa [mul_one]
  have hU : ChartJet B.T D t p 1 U (1+4*F) := by
    have h := (ChartJet.const (1:ℝ)).prod hT hD hp ht ((hα.neg hT hD hp ht).smul hT hD hp ht hZ)
    refine h.mono le_rfl ?_
    simp only [norm_one,pow_one,mul_one]
    exact max_le (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hT' : ChartJet B.T D t p 1 T (T₀*B.ε) := by
    have he (q : Q × ℝ) (_hq : q ∈ D ×ˢ S) : T q.1 q.2 = g q.1 q.2 • U q.1 q.2 := by
      have hN : (dilatedChart d y q.1).2 = d • Z q.1 := by
        simp [Z,dilatedChart,smul_add,smul_smul,mul_inv_cancel₀ hd₀.ne']
      unfold T scaledDirection tangentDirection
      rw [horizontal_eq_axial_angular]
      apply Prod.ext
      · simp [axialDirection,angularDirection,U,g,inverseMetric]
      · simp only [axialDirection,angularDirection,Prod.smul_def,Prod.sub_def]
        rw [hN,map_smul,zero_sub,← neg_smul]
        have he : d⁻¹*(g q.1 q.2*(-α q.1 q.2*d)) = g q.1 q.2*(-α q.1 q.2) := by field_simp [hd₀.ne']
        change d⁻¹ • (g q.1 q.2 • (-α q.1 q.2 • (d • normalRotation (Z q.1)))) = _
        simp only [smul_smul,he,U]
    convert ((hg.smul hT hD hp ht hU).congr (g := T) hD hp ht he) using 1
    unfold T₀
    simp only [pow_one]
    ring
  let b (q : Q) (r : ℝ) := ⟪κ q r,a⟫_ℝ * m q r
  let e : Q := (0,normalRotation a)
  let gα (q : Q) (r : ℝ) := -(d⁻¹ * (g q r * α q r))
  have haJ : ChartJet B.T D t p 1 (fun _ _ ↦ a) 1 := (ChartJet.const a).mono le_rfl ha
  have hb : ChartJet B.T D t p 1 b (32*M*I*B.ε) := by
    convert ((hκ.inner hT hD hp ht haJ).mul hT hD hp ht hm) using 1
    simp only [pow_one,mul_one]
    ring
  have heJ : ChartJet B.T D t p 1 (fun _ _ ↦ e) 1 := (ChartJet.const e).mono le_rfl
    (by simpa only [e,Prod.norm_def,norm_zero,normalRotation_norm,max_eq_right (norm_nonneg _)] using ha)
  have hDinv : ChartJet B.T D t p 1 (fun _ _ ↦ d⁻¹) d⁻¹ := (ChartJet.const d⁻¹).mono le_rfl
    (by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd₀)])
  have hgα : ChartJet B.T D t p 1 gα (16*G*F*B.ε/d) := by
    convert ((hDinv.mul hT hD hp ht (hg.mul hT hD hp ht hα)).neg hT hD hp ht) using 1
    simp only [pow_one,div_eq_mul_inv]
    ring
  have hR : ChartJet B.T D t p 1 R (S₀*B.ε/d) := by
    have hRg (q : Q × ℝ) (hq : q ∈ D ×ˢ S) : R q.1 q.2 = b q.1 q.2 • T q.1 q.2 + gα q.1 q.2 • e := by
      have hr : ‖(dilatedChart d y q.1).2‖ ≤ Regional.radius B := by
        have hR : B.R < Regional.radius B := by
          rw [Regional.radius,LiftGeometry.radius_eq]
          linarith only [LiftGeometry.radius_pos Ht.toIsMovingTube]
        exact (show ‖(dilatedChart d y q.1).2‖ < B.R from hq.1).le.trans hR.le
      unfold R scaledDirection
      rw [normal_tangent_bracket (H q.2 hq.2).toIsRateBackground.toIsStaticBackground hr a]
      ext
      · simp [b,κ,m,gα,e,vertical,tubeCurvature,Regional.lam,dilatedChart,T,scaledDirection,div_eq_mul_inv]
      · simp [b,κ,m,gα,e,vertical,g,inverseMetric,α,smul_smul,smul_sub,smul_comm (d⁻¹),dilatedChart,
          tubeCurvature,Regional.lam,T,scaledDirection,div_eq_mul_inv]
        ring
    have h := ((hb.smul hT hD hp ht hT').add hT hD hp ht (hgα.smul hT hD hp ht heJ)).congr (g := R) hD hp ht hRg
    refine h.mono le_rfl ?_
    have hεd : B.ε ≤ 2/d := (le_div_iff₀ hd₀).mpr (by
      have hεr := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hε.le
      rw [show B.ε*B.R = 4*B.d by unfold FilamentData.R; field_simp [hε.ne']] at hεr
      unfold d
      nlinarith only [hεr,hd,he₁])
    simp only [pow_one,mul_one]
    have hB := mul_le_mul_of_nonneg_left hεd (show 0 ≤ 128*M*I*T₀*B.ε by positivity)
    calc
      _ = 128*M*I*T₀*B.ε*B.ε + 64*G*F*B.ε/d := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ 128*M*I*T₀*B.ε*(2/d) + 64*G*F*B.ε/d := add_le_add hB le_rfl
      _ = _ := by
        unfold S₀
        simp only [div_eq_mul_inv]
        ring
  refine ⟨hT'.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS₀) hε.le),?_⟩
  exact hR.mono le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT₀) hε.le) hd₀.le)

end GPFilament.LiftRate

end
