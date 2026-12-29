/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ProjectionBase
import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar

@[expose] public noncomputable section

open Set MeasureTheory Function Filter
open scoped Real Matrix Interval InnerProductSpace ContDiff

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem projection_rot_add (x y : ℝ²) : rotPlane (x+y) = rotPlane x + rotPlane y := by
  ext j
  fin_cases j <;> simp [rotPlane,add_comm]

theorem projection_rot_smul (a : ℝ) (x : ℝ²) : rotPlane (a • x) = a • rotPlane x := by
  ext j
  fin_cases j <;> simp [rotPlane]

theorem projection_rot_rot (x : ℝ²) : rotPlane (rotPlane x) = -x := by
  ext j
  fin_cases j <;> simp [rotPlane]

private theorem angular_term {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (θ : ℝ) (k : ℝ²) :
    let y := EuclideanSpace.polar r θ
    let u : ℝ² := !₂[Real.cos θ,Real.sin θ]
    ⟪k, ε • y⟫_ℝ • polarField (ε • y) =
      (k 0 * Real.cos θ + k 1 * Real.sin θ) • rotPlane u := by
  let y := EuclideanSpace.polar r θ
  let u : ℝ² := !₂[Real.cos θ,Real.sin θ]
  have hy : y = r • u := by ext j; fin_cases j <;> rfl
  have hn : ‖ε • y‖ = ε*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε,show ‖y‖ = r from
      (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)]
  have hi : ⟪k,u⟫_ℝ = k 0 * Real.cos θ + k 1 * Real.sin θ := by
    simp [PiLp.inner_apply,Fin.sum_univ_two, u,mul_comm]
  change ⟪k, ε • y⟫_ℝ • polarField (ε • y) = _
  rw [polarField,hn,show (!₂[-(ε • y) 1,(ε • y) 0] : ℝ²) = rotPlane (ε • y) from rfl,
    hy]
  simp only [projection_rot_smul,real_inner_smul_right,hi,smul_smul]
  change _ • rotPlane u = _ • rotPlane u
  congr 1
  field_simp [hε.ne',hr.ne']

private theorem projection_radial_inner (r θ : ℝ) (k : ℝ²) :
    ⟪k,EuclideanSpace.polar r θ⟫_ℝ =
      r * (k 0 * Real.cos θ + k 1 * Real.sin θ) := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,EuclideanSpace.polar]
  ring

/-- After multiplying by the polar Jacobian, the projected source separates into
radial terms, a single angular tensor, and the normal Biot–Savart remainder. -/
theorem projection_polar_density {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L lam ε r : ℝ} (hL : 0 < L) (hε : 0 < ε) (hr : 0 < r)
    {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (X : ℝ → ℝ³) (s θ : ℝ) (j : Fin 2) :
    let y := EuclideanSpace.polar r θ
    let k := normalCurvature lam c e₁ e₂ s
    let U := -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
      (Real.log (L*lam/ε) - Real.log r - 1) • rotPlane k +
      normalComponents e₁ e₂ s (loopField L c s)
    let T := normalComponents e₁ e₂ s
      (loopBiotSavart L c (tubePoint c e₁ e₂ s (ε • y)) -
        biotSavartMain L lam c e₁ e₂ s (ε • y))
    r * ⟪firstSource w L lam ε c e₁ e₂ X s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ =
      w r * deriv w r * rotPlane U j -
        (w r * deriv w r + deriv w r ^ 2 * r) *
          ((k 0 * Real.cos θ + k 1 * Real.sin θ) * (!₂[Real.cos θ,Real.sin θ] : ℝ²) j) +
      2 * (w r * deriv w r * rotPlane T j) := by
  dsimp only
  rw [firstSource_translation_pairing_polar hw L lam ε c e₁ e₂ X s hr,
    firstDrift_eq_main_add_remainder hf, angular_term hε hr,
    projection_radial_inner]
  have hn : ‖ε • EuclideanSpace.polar r θ‖ = ε*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε,EuclideanSpace.norm_polar,abs_of_pos hr]
  have hdiv : L*lam/(ε*r) = (L*lam/ε)/r := by ring
  simp only [hn,hdiv,Real.log_div (div_ne_zero (mul_ne_zero hL.ne' hf.pos.ne') hε.ne') hr.ne',
    projection_rot_add,projection_rot_smul,projection_rot_rot,PiLp.add_apply,PiLp.smul_apply,
    PiLp.neg_apply,smul_eq_mul]
  field_simp [hr.ne']
  ring

/-- A polar radial majorant controls integrability on the punctured disc. -/
theorem projection_integrable_of_polar_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {f : ℝ² → E} {g : ℝ → ℝ}
    (hc : ContinuousOn f (Metric.ball 0 R \ {0})) (hg : IntegrableOn g (Ioo 0 R))
    (hb : ∀ r ∈ Ioo (0:ℝ) R, ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      r * ‖f (EuclideanSpace.polar r θ)‖ ≤ g r) :
    IntegrableOn f (Metric.ball 0 R) := by
  let A := Ioo (0:ℝ) R
  let B := Ioo (-Real.pi) Real.pi
  let f₀ := (Metric.ball (0 : ℝ²) R).indicator f
  let Q (p : ℝ × ℝ) := p.1 • f (EuclideanSpace.polar p.1 p.2)
  have hcQ : ContinuousOn Q (A ×ˢ B) := by
    have H : Continuous (fun p : ℝ × ℝ ↦ EuclideanSpace.polar p.1 p.2) := by
      unfold EuclideanSpace.polar
      fun_prop
    refine continuous_fst.continuousOn.smul (hc.comp H.continuousOn fun p hp ↦ ?_)
    have hp₀ : 0 < p.1 := hp.1.1
    rw [Set.mem_sdiff,Metric.mem_ball,dist_zero_right,EuclideanSpace.norm_polar,abs_of_pos hp₀]
    exact ⟨hp.1.2,norm_ne_zero_iff.mp (by rw [EuclideanSpace.norm_polar,abs_of_pos hp₀]; exact hp₀.ne')⟩
  have hB : volume B ≠ ⊤ := by simp [B]
  have hG : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1) (A ×ˢ B) := by
    rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict]
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1)
        ((volume.restrict A).prod (volume.restrict B)) :=
      hg.aestronglyMeasurable.comp_fst
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun r ↦ ?_),?_⟩
    · change Integrable (fun _ : ℝ ↦ g r) (volume.restrict B)
      exact integrable_const_iff.2 (Or.inr ⟨by simpa using hB.lt_top⟩)
    · simp only [integral_const,smul_eq_mul]
      exact hg.norm.const_mul _
  have hQ : IntegrableOn Q (A ×ˢ B) :=
    hG.mono' (hcQ.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
      (by
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        rw [show Q p = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hp.1.1]
        exact hb p.1 hp.1 p.2 hp.2)
  have he : EqOn (fun p : ℝ × ℝ ↦ p.1 • f₀ (EuclideanSpace.polar p.1 p.2))
      ((A ×ˢ B).indicator Q) (Ioi 0 ×ˢ B) := by
    intro p hp
    have hp₀ : 0 < p.1 := hp.1
    have H : EuclideanSpace.polar p.1 p.2 ∈ Metric.ball 0 R ↔ p.1 < R := by
      rw [Metric.mem_ball,dist_zero_right,EuclideanSpace.norm_polar,abs_of_pos hp₀]
    by_cases h : p.1 < R
    · rw [indicator_of_mem (show p ∈ A ×ˢ B from ⟨⟨hp₀,h⟩,hp.2⟩)]
      change p.1 • (Metric.ball (0:ℝ²) R).indicator f (EuclideanSpace.polar p.1 p.2) = Q p
      rw [indicator_of_mem (H.mpr h)]
    · rw [indicator_of_notMem (show p ∉ A ×ˢ B from fun h' ↦ h h'.1.2)]
      change p.1 • (Metric.ball (0:ℝ²) R).indicator f (EuclideanSpace.polar p.1 p.2) = 0
      rw [indicator_of_notMem (fun hu ↦ h (H.mp hu)),smul_zero]
  have hi := (hQ.integrable_indicator (measurableSet_Ioo.prod measurableSet_Ioo)).integrableOn
    (s := Ioi (0:ℝ) ×ˢ B)
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp
    ((EuclideanSpace.integrableOn_comp_polar_iff f₀).mp
      (hi.congr_fun he.symm (measurableSet_Ioi.prod measurableSet_Ioo)))

/-- The polar majorant returns an integrable weight for area measure on the disc. -/
theorem projection_plane_majorant (R : ℝ) :
    IntegrableOn (fun y : ℝ² ↦ (1+|Real.log ‖y‖|)/(1+‖y‖)^3) (Metric.ball 0 R) := by
  apply projection_integrable_of_polar_bound (g := fun r ↦ r/(1+r)^3*(1+|Real.log r|))
  · have H : ContinuousOn (fun y : ℝ² ↦ Real.log ‖y‖) ({0}ᶜ : Set ℝ²) :=
      Real.continuousOn_log.comp continuous_norm.continuousOn
        (fun y hy ↦ norm_ne_zero_iff.mpr (fun he ↦ hy (by simpa using he)))
    apply ContinuousOn.mono _ (Set.sdiff_subset_compl _ _)
    exact (continuousOn_const.add H.abs).div ((continuousOn_const.add continuous_norm.continuousOn).pow 3)
      (fun y _ ↦ by change (1+‖y‖)^3 ≠ 0; positivity)
  · exact projection_integrable_majorant.mono_set Ioo_subset_Ioi_self
  · intro r hr θ _
    rw [EuclideanSpace.norm_polar,abs_of_pos hr.1]
    rw [Real.norm_of_nonneg (by have := hr.1; positivity)]
    ring_nf
    exact le_rfl

theorem projection_plane_majorant_global :
    Integrable (fun y : ℝ² ↦ (1+|Real.log ‖y‖|)/(1+‖y‖)^3) := by
  let f (y : ℝ²) := (1+|Real.log ‖y‖|)/(1+‖y‖)^3
  let g (r : ℝ) := r/(1+r)^3*(1+|Real.log r|)
  let A := Ioi (0:ℝ)
  let B := Ioo (-Real.pi) Real.pi
  apply (EuclideanSpace.integrableOn_comp_polar_iff f).mp
  have he : EqOn (fun p : ℝ × ℝ ↦ g p.1)
      (fun p : ℝ × ℝ ↦ p.1 • f !₂[p.1*Real.cos p.2,p.1*Real.sin p.2]) (A ×ˢ B) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    change g p.1 = p.1 * f (EuclideanSpace.polar p.1 p.2)
    dsimp [f,g]
    rw [EuclideanSpace.norm_polar,abs_of_pos hr]
    ring
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1) (A ×ˢ B) := by
    rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict]
    have hg : IntegrableOn g A := projection_integrable_majorant
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1)
        ((volume.restrict A).prod (volume.restrict B)) :=
      hg.aestronglyMeasurable.comp_fst
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun r ↦ ?_),?_⟩
    · change Integrable (fun _ : ℝ ↦ g r) (volume.restrict B)
      exact integrable_const_iff.2 (Or.inr ⟨by simp [B]⟩)
    · simp only [integral_const,smul_eq_mul]
      exact hg.norm.const_mul _
  exact hi.congr_fun he (measurableSet_Ioi.prod measurableSet_Ioo)

private theorem projection_integral_ball_polar_integrable {R : ℝ} {f : ℝ² → ℝ}
    (hf : IntegrableOn f (Metric.ball 0 R)) (hR : 0 ≤ R) :
    IntervalIntegrable (fun r ↦ ∫ θ in -Real.pi..Real.pi, r * f (EuclideanSpace.polar r θ))
      volume 0 R := by
  let A := Ioo (0:ℝ) R
  let B := Ioo (-Real.pi) Real.pi
  let F (p : ℝ × ℝ) := p.1 * f (EuclideanSpace.polar p.1 p.2)
  have hi := (EuclideanSpace.integrableOn_comp_polar_iff ((Metric.ball 0 R).indicator f)).mpr
    (hf.integrable_indicator Metric.isOpen_ball.measurableSet)
  have hsub : A ×ˢ B ⊆ Ioi 0 ×ˢ B := prod_mono_left Ioo_subset_Ioi_self
  have hF : IntegrableOn F (A ×ˢ B) := by
    refine (hi.mono_set hsub).congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    have H : EuclideanSpace.polar p.1 p.2 ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball,dist_zero_right,EuclideanSpace.norm_polar,abs_of_pos hp.1.1]
      exact hp.1.2
    change p.1 * (Metric.ball (0:ℝ²) R).indicator f (EuclideanSpace.polar p.1 p.2) = _
    rw [indicator_of_mem H]
  rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at hF
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR,integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
  have hI : IntegrableOn (fun r ↦ ∫ θ in B, F (r,θ)) A := hF.integral_prod_left
  apply hI.congr_fun _ measurableSet_Ioo
  intro r _
  change (∫ θ in B, F (r,θ)) = ∫ θ in -Real.pi..Real.pi, F (r,θ)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]

private theorem projection_tensor_average (k : ℝ²) (j : Fin 2) :
    (∫ θ in -Real.pi..Real.pi, (k 0 * Real.cos θ + k 1 * Real.sin θ) *
      (!₂[Real.cos θ,Real.sin θ] : ℝ²) j) = Real.pi * k j := by
  fin_cases j
  · exact projection_cos_average _ _
  · exact projection_sin_average _ _

private theorem angular_integral_sum {a b d : ℝ} (k : ℝ²) (j : Fin 2)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    (∫ θ in -Real.pi..Real.pi, a - b*((k 0 * Real.cos θ + k 1 * Real.sin θ) *
      (!₂[Real.cos θ,Real.sin θ] : ℝ²) j) + d*f θ) =
      2*Real.pi*a - b*(Real.pi*k j) + d*(∫ θ in -Real.pi..Real.pi, f θ) := by
  let G (θ : ℝ) := (k 0 * Real.cos θ + k 1 * Real.sin θ) *
      (!₂[Real.cos θ,Real.sin θ] : ℝ²) j
  have hc : Continuous G := by
    fin_cases j
    · change Continuous (fun θ : ℝ ↦ (k 0 * Real.cos θ + k 1 * Real.sin θ)*Real.cos θ)
      fun_prop
    · change Continuous (fun θ : ℝ ↦ (k 0 * Real.cos θ + k 1 * Real.sin θ)*Real.sin θ)
      fun_prop
  have hG := (hc.intervalIntegrable (μ := volume) (-Real.pi) Real.pi).const_mul b
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hG) (hf.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const hG,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,projection_tensor_average,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem radial_integral_sum {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    (a b k : ℝ) :
    (∫ r in (0:ℝ)..R, 2*Real.pi*(w r * deriv w r)*(a - (b - Real.log r - 1)*k) -
      (w r * deriv w r + deriv w r ^ 2*r)*(Real.pi*k)) =
    Real.pi*w R^2*(a-(b+coreConstant w R)*k) := by
  have hM := projection_radial_mass_integrable hw hR.le
  obtain ⟨hK,hL⟩ := projection_core_integrable hw hR
  have he (r : ℝ) :
      2*Real.pi*(w r * deriv w r)*(a - (b - Real.log r - 1)*k) -
        (w r * deriv w r + deriv w r ^ 2*r)*(Real.pi*k) =
      (Real.pi*(2*a-2*b*k+k)) * (w r * deriv w r) +
        (2*Real.pi*k)*(w r*deriv w r*Real.log r) -
        (Real.pi*k)*(deriv w r^2*r) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hM.const_mul _).add (hL.const_mul _)) (hK.const_mul _),
    intervalIntegral.integral_add (hM.const_mul _) (hL.const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  have H := projection_core_combination hw hR
  rw [projection_radial_mass hw hR.le] at H ⊢
  linear_combination -(Real.pi*k)*H

/-- The polar profile integrates to the curve defect and the projected
Biot–Savart remainder. -/
theorem projection_exact_identity {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L lam ε R : ℝ} (hL : 0 < L) (hε : 0 < ε) (hR : 0 < R)
    {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (X : ℝ → ℝ³) (s : ℝ)
    (T : ℝ² → ℝ²)
    (hT : ∀ y, T y = normalComponents e₁ e₂ s
      (loopBiotSavart L c (tubePoint c e₁ e₂ s (ε • y)) -
        biotSavartMain L lam c e₁ e₂ s (ε • y)))
    (hTc : ContinuousOn T (Metric.ball 0 R \ {0}))
    (hTbound : IntegrableOn (fun y ↦ (w ‖y‖ * deriv w ‖y‖ / ‖y‖) • T y) (Metric.ball 0 R))
    (hi : ∀ j : Fin 2, IntegrableOn (fun y ↦
      ⟪firstSource w L lam ε c e₁ e₂ X s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) (Metric.ball 0 R)) :
    translationMoment w R (firstSource w L lam ε c e₁ e₂ X s) -
      (Real.pi * w R^2) • rotPlane (curveDefect w L lam ε R c e₁ e₂ X s) =
      (2:ℝ) • rotPlane (∫ y in Metric.ball 0 R, (w ‖y‖ * deriv w ‖y‖ / ‖y‖) • T y) := by
  let K := normalCurvature lam c e₁ e₂ s
  let X₀ := -|Real.log ε| • normalComponents e₁ e₂ s (X s)
  let N := normalComponents e₁ e₂ s (loopField L c s)
  let b := Real.log (L*lam/ε)
  let D (y : ℝ²) := (w ‖y‖ * deriv w ‖y‖ / ‖y‖) • T y
  have H (j : Fin 2) :
      (∫ y in Metric.ball (0:ℝ²) R,
          ⟪firstSource w L lam ε c e₁ e₂ X s y,
            fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) =
        Real.pi*w R^2*rotPlane (curveDefect w L lam ε R c e₁ e₂ X s) j +
          2*rotPlane (∫ y in Metric.ball 0 R, D y) j := by
    let a := rotPlane X₀ j + rotPlane N j
    let J : ℝ² →L[ℝ] ℝ := if j = 0 then -(EuclideanSpace.proj 1) else EuclideanSpace.proj 0
    have hJ (u : ℝ²) : J u = rotPlane u j := by
      fin_cases j <;> rfl
    have hDi : IntegrableOn (fun y ↦ J (D y)) (Metric.ball 0 R) :=
      J.integrable_comp hTbound
    let rem (r : ℝ) := ∫ θ in -Real.pi..Real.pi, r * J (D (EuclideanSpace.polar r θ))
    have hrad (r : ℝ) (hr : r ∈ Ioo (0:ℝ) R) :
        (∫ θ in -Real.pi..Real.pi, r * ⟪firstSource w L lam ε c e₁ e₂ X s (EuclideanSpace.polar r θ),
          fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1)⟫_ℝ) =
        2*Real.pi*(w r * deriv w r)*(a-(b-Real.log r-1)*K j) -
          (w r * deriv w r + deriv w r^2*r)*(Real.pi*K j) + 2*rem r := by
      have hTcθ : Continuous (fun θ ↦ T (EuclideanSpace.polar r θ)) :=
        hTc.comp_continuous (by unfold EuclideanSpace.polar; fun_prop) (fun θ ↦ by
          have hn : ‖EuclideanSpace.polar r θ‖ = r :=
            (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr.1)
          exact ⟨by simpa [Metric.mem_ball,dist_zero_right,hn] using hr.2,
            norm_ne_zero_iff.mp (hn.trans_ne hr.1.ne')⟩)
      have hrem (θ : ℝ) : r * J (D (EuclideanSpace.polar r θ)) =
          w r*deriv w r * J (T (EuclideanSpace.polar r θ)) := by
        dsimp only [D]
        rw [EuclideanSpace.norm_polar,abs_of_pos hr.1,map_smul,smul_eq_mul]
        field_simp [hr.1.ne']
      have hremi : IntervalIntegrable (fun θ ↦ r * J (D (EuclideanSpace.polar r θ))) volume
          (-Real.pi) Real.pi := by
        simp_rw [hrem]
        exact ((J.continuous.comp hTcθ).const_mul _).intervalIntegrable _ _
      have hpoint (θ : ℝ) := projection_polar_density hw hL hε hr.1 hf X s θ j
      simp only [← hT,projection_rot_add,projection_rot_smul,projection_rot_rot,PiLp.add_apply,
        PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,← hJ] at hpoint
      have hθ (θ : ℝ) :
          r * ⟪firstSource w L lam ε c e₁ e₂ X s (EuclideanSpace.polar r θ),
            fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1)⟫_ℝ =
          w r * deriv w r * (a-(b-Real.log r-1)*K j) -
            (w r * deriv w r + deriv w r^2*r) *
              ((K 0 * Real.cos θ + K 1 * Real.sin θ) * (!₂[Real.cos θ,Real.sin θ] : ℝ²) j) +
            2 * (r * J (D (EuclideanSpace.polar r θ))) := by
        rw [hpoint θ,hrem]
        dsimp only [a,b,K,X₀,N]
        simp only [hJ,projection_rot_smul,PiLp.smul_apply,smul_eq_mul]
        ring
      simp_rw [hθ]
      rw [angular_integral_sum K j hremi]
      dsimp [rem]
      ring
    let main (r : ℝ) := 2*Real.pi*(w r * deriv w r)*(a-(b-Real.log r-1)*K j) -
          (w r * deriv w r + deriv w r^2*r)*(Real.pi*K j)
    have hmain : IntervalIntegrable main volume 0 R := by
      have hM := projection_radial_mass_integrable hw hR.le
      obtain ⟨hK,hL⟩ := projection_core_integrable hw hR
      change IntervalIntegrable (fun r ↦ 2*Real.pi*(w r * deriv w r)*(a-(b-Real.log r-1)*K j) -
          (w r * deriv w r + deriv w r^2*r)*(Real.pi*K j)) volume 0 R
      simp_rw [show ∀ r : ℝ, 2*Real.pi*(w r * deriv w r)*(a-(b-Real.log r-1)*K j) -
          (w r * deriv w r + deriv w r^2*r)*(Real.pi*K j) =
          (Real.pi*(2*a-2*b*K j+K j))*(w r*deriv w r) +
            (2*Real.pi*K j)*(w r*deriv w r*Real.log r) - (Real.pi*K j)*(deriv w r^2*r)
          from fun r ↦ by ring]
      exact ((hM.const_mul _).add (hL.const_mul _)).sub (hK.const_mul _)
    have hremI : IntervalIntegrable rem volume 0 R :=
      projection_integral_ball_polar_integrable hDi hR.le
    have hD : IntegrableOn D (Metric.ball 0 R) := hTbound
    rw [projection_integral_ball_polar hR.le (hi j),intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo,setIntegral_congr_fun measurableSet_Ioo hrad,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_add hmain (hremI.const_mul _),
      intervalIntegral.integral_const_mul,radial_integral_sum hw hR,
      ← projection_integral_ball_polar hR.le hDi,J.integral_comp_comm hD,hJ]
    simp only [curveDefect,projection_rot_add,projection_rot_smul,projection_rot_rot,PiLp.add_apply,
      PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
    dsimp [a,b,K,X₀,N,D]
    simp only [projection_rot_smul,PiLp.smul_apply,smul_eq_mul]
    ring
  ext j
  fin_cases j
  · change (∫ y in Metric.ball 0 R, ⟪firstSource w L lam ε c e₁ e₂ X s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single 0 1)⟫_ℝ) -
      Real.pi*w R^2*rotPlane (curveDefect w L lam ε R c e₁ e₂ X s) 0 =
      2*rotPlane (∫ y in Metric.ball 0 R, D y) 0
    rw [H 0]
    ring
  · change (∫ y in Metric.ball 0 R, ⟪firstSource w L lam ε c e₁ e₂ X s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ) -
      Real.pi*w R^2*rotPlane (curveDefect w L lam ε R c e₁ e₂ X s) 1 =
      2*rotPlane (∫ y in Metric.ball 0 R, D y) 1
    rw [H 1]
    ring

end GPFilament
