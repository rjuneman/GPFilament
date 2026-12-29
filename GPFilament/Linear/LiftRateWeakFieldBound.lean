/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakLocal
import GPFilament.Linear.StaticLiftSpatialDerivatives
import GPFilament.Linear.LiftStaticFlux
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # The value and horizontal derivative of the weak axial field -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem jet_smooth_undilate {f : Q → ℂ} {s : ℝ} {y : ℝ²} {δ : ℝ}
    (hδ : δ ≠ 0) (h : ContDiffAt ℝ ∞ (f ∘ dilatedChart δ y) (s,0)) : ContDiffAt ℝ ∞ f (s,y) := by
  let R (p : Q) : Q := (p.1,δ⁻¹ • (p.2-y))
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).const_smul _)
  have hR₀ : R (s,y) = (s,0) := by simp [R]
  have hD : dilatedChart δ y ∘ R = id := by
    funext p
    simp [dilatedChart,R,smul_smul,mul_inv_cancel₀ hδ]
  rw [← hR₀] at h
  have h := h.comp (s,y) hR.contDiffAt
  change ContDiffAt ℝ ∞ (f ∘ (dilatedChart δ y ∘ R)) (s,y) at h
  exact h.congr_of_eventuallyEq (by rw [hD]; rfl)

set_option maxHeartbeats 850000 in
theorem weak_axial_source_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        let p : Q := (s,y)
        ‖weakAxialSource B t i p‖ ≤ C*B.ε/(1+‖y‖) ∧
          ‖along (horizontal (B.e₁ · t) (B.e₂ · t)) (weakAxialSource B t i) p‖ ≤ C*B.ε/(1+‖y‖) := by
  obtain ⟨A,hA,hAB⟩ := centered_weak_flux_chart_jet hw K P d hd
  obtain ⟨M,hM,hMB⟩ := weak_multiplier_bounds hw K P d hd
  let k := max 0 K
  let C := (A+M*A)*(1+k)+M*A
  have hk₀ : 0 ≤ k := le_max_left _ _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i p
  let δ := 1+‖y‖
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let z : Q := (s,0)
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let S := Icc 0 B.T
  let Z := pointPhase B p t
  let F (q : Q) (r : ℝ) := centeredWeakFlux B i p q r
  let f (q : Q) := F q t
  let f₁ (q : Q) := derivWithin (F q) S t
  let m := weakMultiplier B t p
  let q₀ := centeredWeakRate B t i p
  let χ (q : Q) := (matchingCutoff B.R q.2*liftCutoff B q:ℝ)
  have Ht := H t ht
  have hε := Ht.scales.2.2.2.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  have hJ := hAB H ht hBd he hc hl hs hm hpow s y hy i
  have hF : JetAt 1 (f ∘ dilatedChart δ y) z (A*B.ε/δ) := hJ.value
  have hF₁ : JetAt 1 (f₁ ∘ dilatedChart δ y) z (A*B.ε/δ) := hJ.rate
  have hF0 : ‖f p‖ ≤ A*B.ε/δ := by simpa only [Function.comp_apply,hz₀] using hF.value
  have hF10 : ‖f₁ p‖ ≤ A*B.ε/δ := by simpa only [Function.comp_apply,hz₀] using hF₁.value
  have hs₀ := jet_smooth_undilate hδ.ne' hF.smooth
  have hs₁ := jet_smooth_undilate hδ.ne' hF₁.smooth
  have hX : ‖scaledDirection δ y X z‖ ≤ 1+k := by
    have hb : |frameConnection (B.e₁ · t) (B.e₂ · t) s| ≤ k := by rw [hk]; exact Ht.connection s
    have hpX : X p = (1,-frameConnection (B.e₁ · t) (B.e₂ · t) s • normalRotation y) := by
      simp [X,p,horizontal_eq_axial_angular,axialDirection,angularDirection,Prod.smul_def,Prod.sub_def]
    unfold scaledDirection
    rw [hz₀,hpX]
    simp only [Prod.norm_def,norm_one,norm_smul,norm_neg,normalRotation_norm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
    have hb' : δ⁻¹*(|frameConnection (B.e₁ · t) (B.e₂ · t) s| * ‖y‖) ≤ k := by
      calc
        _ = |frameConnection (B.e₁ · t) (B.e₂ · t) s| * (‖y‖/δ) := by simp only [div_eq_mul_inv]; ring
        _ ≤ |frameConnection (B.e₁ · t) (B.e₂ · t) s| := mul_le_of_le_one_right (abs_nonneg _) ((div_le_iff₀ hδ).mpr (by unfold δ; linarith))
        _ ≤ k := hb
    exact max_le (by linarith) (hb'.trans (by linarith))
  have hxF := along_jet_value hδ.ne' hs₀ hF hX
  have hxF₁ := along_jet_value hδ.ne' hs₁ hF₁ hX
  obtain ⟨hm₀,hmD,hm₁⟩ := hMB H ht hBd he hc hl hs hm hpow s y hy
  have hm₀ : ‖m p‖ ≤ M := hm₀
  have hm₁ : ‖along X m p‖ ≤ M := hm₁
  have hq₀ : ‖q₀ p‖ ≤ (1+M)*(A*B.ε/δ) := by
    change ‖f₁ p-m p*f p‖ ≤ _
    exact ((norm_sub_le ..).trans (add_le_add hF10 ((norm_mul ..).le.trans
      (mul_le_mul hm₀ hF0 (norm_nonneg _) hM)))).trans_eq (by ring)
  have hqDiff : DifferentiableAt ℝ q₀ p := (hs₁.differentiableAt (by simp)).sub (hmD.mul (hs₀.differentiableAt (by simp)))
  have hq₁ : ‖along X q₀ p‖ ≤ ((1+M)*(1+k)+M)*(A*B.ε/δ) := by
    have hf : DifferentiableAt ℝ f p := hs₀.differentiableAt (by simp)
    have hf₁ : DifferentiableAt ℝ f₁ p := hs₁.differentiableAt (by simp)
    have hmD : DifferentiableAt ℝ m p := hmD
    change ‖along X (fun q ↦ f₁ q-(m*f) q) p‖ ≤ _
    rw [along_sub hf₁ (hmD.mul hf)]
    change ‖along X f₁ p-along X (fun q ↦ m q*f q) p‖ ≤ _
    rw [along_mul hmD hf]
    have hprod : ‖m p*along X f p+along X m p*f p‖ ≤
        M*((A*B.ε/δ)*(1+k))+M*(A*B.ε/δ) := by
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hm₀ hxF (norm_nonneg _) hM) (mul_le_mul hm₁ hF0 (norm_nonneg _) hM)
    exact ((norm_sub_le ..).trans (add_le_add hxF₁ hprod)).trans_eq (by ring)
  have hχc : ContDiff ℝ ∞ χ := ((Matching.cutoff_smooth B.R).comp contDiff_snd).mul (liftCutoff_smooth B)
  have hχ : |χ p| ≤ 1 := by
    unfold χ
    rw [abs_mul]
    have hc : |matchingCutoff B.R y| ≤ 1 := by
      unfold matchingCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    change |matchingCutoff B.R y| * |liftCutoff B (s,y)| ≤ _
    exact (mul_le_mul hc (gram_cutoff_abs_le B y) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hR : ‖p.2‖ ≤ Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hg : inverseMetric B t p ≠ 0 := (inverseMetric_bound Ht hR).1.ne'
  have hχ₁ : along X χ p = 0 := by
    change along X (fun q ↦ (matchingCutoff B.R ∘ Prod.snd) q * liftCutoff B q) p = 0
    rw [along_real_mul (((Matching.cutoff_smooth B.R).comp contDiff_snd).differentiable (by simp) p)
      ((liftCutoff_smooth B).differentiable (by simp) p)]
    have h₀ : along X (matchingCutoff B.R ∘ Prod.snd) p = 0 := horizontal_matchingCutoff_zero hg
    have h := horizontal_matchingCutoff_zero (R := B.R/4) hg
    change along X (liftCutoff B) p = 0 at h
    rw [h,h₀,zero_mul,mul_zero,add_zero]
  have hLocal : weakAxialSource B t i =ᶠ[𝓝 p] fun q ↦ Z*(χ q:ℂ)*q₀ q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with q hq
    let v : Q := (q.1,δ⁻¹ • (q.2-y))
    have hv : dilatedChart δ y v = q := by simp [v,dilatedChart,smul_smul,mul_inv_cancel₀ hδ.ne']
    have hvD : v ∈ D := by change ‖(dilatedChart δ y v).2‖ < B.R; rw [hv]; exact mem_ball_zero_iff.mp hq
    have hd := hJ.time_differentiable hvD ht
    have hd : DifferentiableWithinAt ℝ (F (dilatedChart δ y v)) S t := hd
    rw [hv] at hd
    exact weakAxialSource_local_eq H ht i hy hq hd
  have hAlong : along X (weakAxialSource B t i) p = Z*((χ p:ℂ)*along X q₀ p) := by
    have hχD := hχc.differentiable (by simp) p
    have hχC : DifferentiableAt ℝ (fun q ↦ (χ q:ℂ)) p := Complex.ofRealCLM.differentiableAt.comp p hχD
    have hcast : along X (fun q ↦ (χ q:ℂ)) p = ((along X χ p:ℝ):ℂ) := by
      unfold along
      change fderiv ℝ (Complex.ofRealCLM ∘ χ) p (X p) = _
      rw [fderiv_comp p Complex.ofRealCLM.differentiableAt hχD,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
      rfl
    rw [along_congr_nhds hLocal]
    have he : (fun q ↦ Z*(χ q:ℂ)*q₀ q) = fun q ↦ Z*((χ q:ℂ)*q₀ q) := funext fun _ ↦ mul_assoc ..
    have hχq : DifferentiableAt ℝ (fun q ↦ (χ q:ℂ)*q₀ q) p := hχC.mul hqDiff
    rw [he,along_const_mul hχq,along_mul hχC hqDiff,hcast,hχ₁,Complex.ofReal_zero,zero_mul,add_zero]
  have hZ : ‖Z‖ = 1 := pointPhase_norm B p t
  constructor
  · rw [hLocal.eq_of_nhds,norm_mul,norm_mul,hZ,one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine ((mul_le_of_le_one_left (norm_nonneg _) hχ).trans hq₀).trans ?_
    have h : (1+M)*A ≤ C := by unfold C; nlinarith only [mul_nonneg (add_nonneg hA (mul_nonneg hM hA)) hk₀,mul_nonneg hM hA]
    exact (by simp only [div_eq_mul_inv]; ring : (1+M)*(A*B.ε/δ) = ((1+M)*A)*B.ε/δ).le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hε.le) hδ.le)
  · rw [hAlong,norm_mul,hZ,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hχ).trans hq₁).trans_eq (by unfold C; simp only [div_eq_mul_inv]; ring)

end GPFilament.LiftRate

end
