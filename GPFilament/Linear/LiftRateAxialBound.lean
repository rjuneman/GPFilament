/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialLowerBounds
public import GPFilament.Linear.LiftRateAxialEquation
import GPFilament.Linear.LiftRateAxialForcing
import GPFilament.Linear.StaticLiftPhaseRecovery
import GPFilament.Linear.LiftRateMetricJets
import GPFilament.Linear.LiftTube

/-! # The uniform first and second axial derivatives of the material phase rate -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem axial_phase_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), ‖y‖ ≤ B.R → |deriv (fun u ↦ chartPhaseRate B u y t) s| ≤ C ∧
        |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u y t) s| ≤ C := by
  have hd₁ : d ∈ Ioc 0 1 := ⟨hd.1,hd.2.trans (by norm_num)⟩
  obtain ⟨A,hA,hAB⟩ := StaticLift.axial_phase_second_bound hw K P d hd
  obtain ⟨B₀,hB₀,hBB⟩ := phaseAxialLower_time_bounds hw K P d hd
  obtain ⟨D,hD,hDB⟩ := macroscopic_laplacian_imag_time_bound hw K P d hd₁
  let k := max 0 K
  let G := 4*k^2*(k+8*k^5+16*k^3)
  let z := 3*k/2
  let Q₀ := z^2*B₀
  let F₀ := z^2*(D+B₀+4*k*G*A+B₀*k*A)
  let M := Q₀*gronwallBound 0 Q₀ F₀ K+F₀+6*K
  let C := (1+k)*max 0 M
  have hQ₀ : 0 ≤ Q₀ := by unfold Q₀; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀,G,k]; positivity
  refine ⟨C,by dsimp only [C,k]; positivity,?_⟩
  intro B μ H t ht hBd he₁ hc hlog hsmall hm hpow s y hy
  let S := Icc 0 B.T
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he := Ht.scales.2.2.2.1
  have hK := gram_background_K Ht
  have hK₀ := zero_lt_one.trans_le hK
  have hk : k = K := max_eq_right hK₀.le
  have hBd' := hBd.trans_le hd.2
  have hBd₁ := hBd.trans_le hd₁.2
  have hT := Ht.toIsMovingTube.positive.2.1
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hAnchor (v : ℝ²) (hv : ‖v‖ = B.R/2) : ∃ q : ℝ → ℝ, (∀ s, |q s| ≤ Q₀) ∧
      ∀ s, |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u v t) s+q s*deriv (fun u ↦ chartPhaseRate B u v t) s| ≤ F₀ := by
    obtain ⟨hr,hyR,_⟩ := macroscopic_circle_bounds Ht hd.1 hBd hv
    have hvR := (mem_ball_zero_iff.mp hyR).le
    have hVr := (gram_scaled_radius Ht hBd₁ hvR).2
    let g (s r : ℝ) := inverseMetric B r (s,v)
    let U (s r : ℝ) := phaseAxialLower B r (fun z ↦ B.v z.1 z.2 r) (fun z ↦ B.Θ z.1 z.2 r) (s,v)
    let f (u : ℝ) := B.Θ u v t
    have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp <|
      Hs.smooth.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun u hu ↦ ⟨hu,mem_ball_zero_iff.mpr hVr⟩)
    have hPer := Ht.phasePeriodic t ht v (mem_ball_zero_iff.mpr hVr)
    have h₂ (u : ℝ) : |iteratedDeriv 2 f u| ≤ A := hAB Ht hBd he₁ hc hm hsmall u v hvR
    have h₁ (u : ℝ) : |deriv f u| ≤ k*A := by
      rw [hk]
      exact (periodic_first_deriv_bound hf Ht.scales.1 hPer hA h₂ u).trans
        (mul_le_mul_of_nonneg_right Ht.scales.2.1 hA)
    have hg (u : ℝ) := inverseMetric_bound Ht (p := (u,v)) (hvR.trans hR.le)
    have hgI (u : ℝ) : (g u t)⁻¹ ≤ z / B.ε := by
      rw [le_div_iff₀ he,mul_comm (g u t)⁻¹ B.ε,← div_eq_mul_inv,div_le_iff₀ (hg u).1,
        show z = 3*K/2 by unfold z; rw [hk]]
      exact (hg u).2.2
    have hgI₂ (u : ℝ) : ((g u t)^2)⁻¹ ≤ z^2/B.ε^2 := by
      rw [← inv_pow,← div_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hg u).1.le) (hgI u) 2
    have hFo : 0 ≤ D+B₀+4*k*G*A+B₀*k*A := by dsimp only [G,k]; positivity
    refine ⟨fun u ↦ (U u t).1/(g u t)^2,?_,?_⟩
    · intro u
      have h := (hBB H ht hBd he₁ hsmall hm u v hv).1.value
      rw [Real.norm_eq_abs] at h
      rw [abs_div,abs_of_nonneg (sq_nonneg (g u t)),div_eq_mul_inv]
      refine (mul_le_mul h (hgI₂ u) (inv_nonneg.mpr (sq_nonneg _)) (by positivity)).trans_eq ?_
      unfold Q₀
      field_simp [he.ne']
    · intro u
      let g₁ := derivWithin (g u) S t
      obtain ⟨gg,hgg,hggB⟩ := inverseMetric_time_le H ht hBd₁ u hvR
      have hg₁ : |g₁| ≤ G*B.ε := by
        rw [show g₁ = gg from hgg.derivWithin (uniqueDiffOn_Icc hT t ht)]
        simpa only [G,hk] using hggB
      obtain ⟨hb₀,hb₁⟩ := hBB H ht hBd he₁ hsmall hm u v hv
      obtain ⟨b₁,hb₁',hbB⟩ := hb₀.rate
      obtain ⟨e₁,he₁',heB⟩ := hb₁.rate
      rw [Real.norm_eq_abs] at hbB heB
      obtain ⟨q,hq,hqB⟩ := hDB H ht hBd he₁ hlog hsmall hm hpow u v hv
      have heq := axial_phase_time_equation H ht hw hBd₁ hm u hr hyR hb₁' he₁' hq
      change (g u t)^2*iteratedDeriv 2 (fun a ↦ chartPhaseRate B a v t) u+
        (U u t).1*deriv (fun a ↦ chartPhaseRate B a v t) u =
          q-e₁-2*g u t*g₁*iteratedDeriv 2 f u-b₁*deriv f u at heq
      let z₂ := iteratedDeriv 2 (fun a ↦ chartPhaseRate B a v t) u
      let z₁ := deriv (fun a ↦ chartPhaseRate B a v t) u
      have hgg₁ : |2*g u t*g₁*iteratedDeriv 2 f u| ≤ (4*k*G*A)*B.ε^2 := by
        have hgb : g u t ≤ 2*k*B.ε := by rw [hk]; exact (hg u).2.1
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (hg u).1,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hgb (by norm_num)) hg₁
          (abs_nonneg _) (by positivity)) (h₂ u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hbb₁ : |b₁*deriv f u| ≤ (B₀*k*A)*B.ε^2 := by
        rw [abs_mul]
        exact (mul_le_mul hbB (h₁ u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hRHS : |q-e₁-2*g u t*g₁*iteratedDeriv 2 f u-b₁*deriv f u| ≤
          (D+B₀+4*k*G*A+B₀*k*A)*B.ε^2 :=
        ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add
          ((abs_sub ..).trans (add_le_add hqB heB)) hgg₁)) hbb₁)).trans_eq (by ring)
      have hg₂ : 0 < (g u t)^2 := sq_pos_of_pos (hg u).1
      have heq' : z₂+(U u t).1/(g u t)^2*z₁ =
          (q-e₁-2*g u t*g₁*iteratedDeriv 2 f u-b₁*deriv f u)/(g u t)^2 := by
        apply (eq_div_iff hg₂.ne').mpr
        change (g u t)^2*z₂+(U u t).1*z₁ = _ at heq
        calc
          _ = (g u t)^2*z₂+(U u t).1*z₁ := by
            rw [add_mul,mul_comm z₂,mul_right_comm ((U u t).1/(g u t)^2),div_mul_cancel₀ _ hg₂.ne']
          _ = _ := heq
      change |z₂+(U u t).1/(g u t)^2*z₁| ≤ F₀
      rw [heq',abs_div,abs_of_pos hg₂,div_eq_mul_inv]
      exact (mul_le_mul hRHS (hgI₂ u) (inv_nonneg.mpr hg₂.le) (by positivity)).trans_eq (by
        unfold F₀; field_simp [he.ne'])
  have h := axial_phase_time_of_anchored_equation Ht hBd' hsmall hQ₀ hF₀ hAnchor s y hy
  have hM : 0 ≤ M := (abs_nonneg _).trans h.2
  have hcM : M ≤ C := by
    unfold C; rw [max_eq_right hM]
    exact le_mul_of_one_le_left hM (le_add_of_nonneg_right (le_max_left _ _))
  have hcK : K*M ≤ C := by
    unfold C; rw [max_eq_right hM,← hk]
    exact mul_le_mul_of_nonneg_right (by linarith) hM
  exact ⟨h.1.trans hcK,h.2.trans hcM⟩

end GPFilament.LiftRate

end
