/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground
import GPFilament.Linear.GaugeFieldVelocity
import GPFilament.Linear.GaugeFieldBounded
import GPFilament.Linear.GaugeFieldAxisBounds
import GPFilament.Linear.TerminalOuterGeometry
import GPFilament.Linear.TerminalTubeScales

/-! # The material velocity and gauge of a filament background -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament

open GaugeField PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

set_option maxHeartbeats 4500000 in
set_option maxSynthPendingDepth 12 in
/-- L6: the velocity field and the gauge of a background exist. -/
theorem gauge_field (w : ℝ → ℝ) (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {d : ℝ} (hd : 0 < d) : ∃ K' : ℝ, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ}, B.d = d → B.ε < ε₀ →
    IsSlabBounded B.T B.V → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧ IsOuterBackground K B t) →
      ∃ (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ), ∀ t ∈ Icc 0 B.T, IsGaugeBackground K' {B with Y := Y, θ := θ} t := by
  classical
  by_cases hK : 1 ≤ K
  · have hKn := zero_le_one.trans hK
    obtain ⟨A,hA,hVelocity⟩ := velocity_construct hK hd
    let C₀ := K*(3+|Real.log (8*d)|)*inverseBound K
    have hC₀ : 0 ≤ C₀ := by unfold C₀ inverseBound; positivity
    let C := A+C₀+K+K*A+K+2*K*A
    have hCa : A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hKn hA]
    have hCcore : C₀ ≤ C := by dsimp [C]; nlinarith [mul_nonneg hKn hA]
    have hCval : K+A*K ≤ C := by dsimp [C]; nlinarith [mul_nonneg hKn hA]
    have hCgrad : K+2*K*A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hKn hA]
    obtain ⟨η₁,hη₁,hSmall₁⟩ := TerminalTube.pow_log_small (a := 1/8) (by norm_num)
      1 0 (b := 1/2) (by norm_num)
    obtain ⟨η₂,hη₂,hSmall₂⟩ := TerminalTube.pow_log_small (a := 1) zero_lt_one
      (C₀*A) 1 (b := 1/2) (by norm_num)
    let e := min (Real.exp (-1)) (min (d/(K+1)) (min η₁ η₂))
    have hed : 0 < d/(K+1) := div_pos hd (by positivity)
    have hε₀ : 0 < e := lt_min (Real.exp_pos _) (lt_min hed (lt_min hη₁ hη₂))
    refine ⟨C,e,hε₀,?_⟩
    intro B μ hdB hε hV h
    by_cases hT : 0 ≤ B.T
    · have h0 : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,hT⟩
      have hB := (h 0 h0).1.toIsMovingTube
      obtain ⟨hL,hT₀,he,_⟩ := hB.positive
      have hεL : B.ε < Real.exp (-1) := hε.trans_le (min_le_left _ _)
      have he₁ : B.ε ≤ 1 := hεL.le.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
      have hLog : 1 ≤ |Real.log B.ε| := by
        have hh := Real.log_le_log he hεL.le
        rw [Real.log_exp] at hh
        linarith [neg_abs_le (Real.log B.ε)]
      have hδ : B.ε*(K+1) < d :=
        (lt_div_iff₀ (by positivity : 0 < K+1)).mp
          (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hCore : B.r₁/2 < 19/4*B.d/B.ε := by
        apply (lt_div_iff₀ he).mpr
        rw [hdB]
        have hR := mul_le_mul_of_nonneg_right (h 0 h0).1.scales.2.2.1 he.le
        nlinarith only [hδ,hR,he,hd]
      obtain ⟨Y,hYs,hVel,hY₀,hY⟩ := hVelocity hdB hB (fun t ht ↦ (h t ht).1)
      let θ := gauge B Y
      have hFam (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
          JetBound 1 (univ ×ˢ Icc 0 B.T) (uncurry f) (4*K) :=
        (TerminalOuter.curve_jet hT₀ hKn (hB.frameSmooth f hf)
          (fun k hk q hq s t ht ↦ (h t ht).1.curveJets f hf k (hk.trans (by decide)) q hq s)).of_le_order (by decide : 1 ≤ 2)
      have hChart := model_jet hT₀ (show 0 < 8*B.d by rw [hdB]; positivity)
        (hFam B.γ (by simp)) (hFam B.e₁ (by simp)) (hFam B.e₂ (by simp))
      have hθs : ContDiffOn ℝ ∞ (uncurry θ) (slab B.T) :=
        gauge_smooth h hw hCore hChart hK hYs hY
      have hTheta (t : ℝ) (ht : t ∈ Icc 0 B.T) (s : ℝ) (y : ℝ²)
          (hy : ‖y‖ < 6*B.d/B.ε) : θ (B.point t s y) t = axisRate B s y t :=
        gauge_inner (fun t ht ↦ (h t ht).1) ht s hy
      have hOuter (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 B.T) (hx : 19/4*B.d/B.ε ≤ B.dist t x) :=
        gauge_outer h hw hCore hY ht hx
      have hVbounds (t : ℝ) (ht : t ∈ Icc 0 B.T) (x : ℝ³) :
          ‖Y x t‖ ≤ A*B.ε⁻¹ ∧ ‖fderiv ℝ (Y · t) x‖ ≤ A := by
        have H := (hVel t ht x).1
        exact ⟨by simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,zero_sub,Real.rpow_neg he.le,
          Real.rpow_one] using H 0 (by decide),
          by simpa only [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,mul_one] using H 1 (by decide)⟩
      have hFar (t : ℝ) (ht : t ∈ Icc 0 B.T) (x : ℝ³) (hx : (K+7*B.d)/B.ε < ‖x‖) :
          7*B.d/B.ε ≤ B.dist t x :=
        far_distance he (fun s ↦ by
          simpa only [iteratedDerivWithin_zero,iteratedDeriv_zero] using
            (h t ht).1.curveJets B.γ (by simp) 0 (by decide) 0 (by decide) s) hx
      have hSmooth : (∀ i : Fin 3, IsSlabBounded B.T (fun x t ↦ ((Y x t i : ℝ) : ℂ))) ∧
          IsSlabBounded B.T (fun x t ↦ (θ x t : ℂ)) := by
        refine ⟨?_,?_⟩
        · intro i
          let L : ℝ³ →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
          refine bounded_tail hT₀ (L.contDiff.comp_contDiffOn hYs)
            (g := fun _ _ ↦ 0) ⟨contDiffOn_const,fun n ↦ ⟨0,fun x t ht ↦ ?_⟩⟩
            (R := (K+7*B.d)/B.ε) (fun t ht x hx ↦ ?_)
          · exact (JetBound.const (N := n) (S := slab B.T) (0:ℂ)).bound n le_rfl (x,t)
              ⟨mem_univ _,ht⟩ |>.trans_eq (norm_zero)
          · have HY := hY₀ t ht x ((div_le_div_of_nonneg_right
                (by rw [hdB]; linarith only [hd]) he.le).trans (hFar t ht x hx))
            simp [HY]
        · refine bounded_tail hT₀ (Complex.ofRealCLM.contDiff.comp_contDiffOn hθs)
            (extendedRate_bounded hT₀ hV) (R := (K+7*B.d)/B.ε) ?_
          intro t ht x hx
          have hd' : 0 < B.d := hdB ▸ hd
          have H := hFar t ht x hx
          have hθ := (hOuter x t ht ((div_le_div_of_nonneg_right (by linarith only [hd']) he.le).trans H)).2
          have hZ := hY₀ t ht x ((div_le_div_of_nonneg_right (by linarith only [hd']) he.le).trans H)
          change (gauge B Y x t : ℂ) = _
          rw [hθ,materialPhase_eq,phaseSlope,hZ,map_zero,inner_zero_right,zero_div,add_zero]
          exact (extendedRate_eq (outer_amplitude_lower (h t ht).2 he₁
            ((div_le_div_of_nonneg_right (by linarith only [hd']) he.le).trans H))).symm
      refine ⟨Y,θ,fun t ht ↦ ⟨hSmooth,?_,?_,hY₀,?_,?_⟩⟩
      · intro τ hτ s y hy
        have hRad : 5*B.d < 6*B.d := by linarith only [hB.positive.2.2.2]
        have hy' : ‖y‖ < 6*B.d/B.ε := (mem_ball_zero_iff.mp hy).trans (div_lt_div_of_pos_right hRad he)
        exact ⟨hY τ hτ s y hy'.le,hTheta τ hτ s y hy'⟩
      · intro x
        exact ⟨fun i hi ↦ ((hVel t ht x).1 i hi).trans (mul_le_mul_of_nonneg_right hCa (Real.rpow_nonneg he.le _)),
          fun i hi ↦ ((hVel t ht x).2 i hi).trans (mul_le_mul_of_nonneg_right hCa (Real.rpow_nonneg he.le _))⟩
      · intro x
        change |θ x t| ≤ C ∧ ‖fderiv ℝ (θ · t) x‖ ≤ C*B.ε*|Real.log B.ε| ∧
          (B.dist t x ≤ 4*B.r₁ → |derivWithin (θ x) (Icc 0 B.T) t| ≤ B.ε⁻¹)
        by_cases hx : dist B t (B.ε • x) < 6*B.d
        · obtain ⟨p,hp,hz,hPt⟩ := point_exists hB ht (hx.trans (by rw [hdB]; linarith))
          let y := B.ε⁻¹ • p.2
          have hxy : B.point t p.1 y = x := by
            have H := point_scale B he t p.1 y
            change point B t p.1 (B.ε • (B.ε⁻¹ • p.2)) = B.ε • B.point t p.1 y at H
            rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul,hPt] at H
            simpa only [smul_smul,inv_mul_cancel₀ he.ne',one_smul] using (congrArg (B.ε⁻¹ • ·) H).symm
          have H := point_in_tube hB ht p.1 hz
          rw [hPt] at H
          have hy : ‖y‖ < 6*B.d/B.ε := by
            dsimp only [y]
            rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul,← H]
            exact div_lt_div_of_pos_right hx he
          have hY' (τ : ℝ) (hτ : τ ∈ Icc 0 B.T) (s : ℝ) (v : ℝ²) (hv : ‖v‖ < 6*B.d/B.ε) :=
            hY τ hτ s v hv.le
          obtain ⟨hVal,hDeriv,hTime⟩ := inner_gauge_bound (fun t ht ↦ (h t ht).1)
            hLog hK hθs hTheta hY' ht p.1 hy
          rw [hxy] at hVal hDeriv hTime
          rw [hdB] at hDeriv hTime
          change ‖fderiv ℝ (θ · t) x‖ ≤ C₀*B.ε*|Real.log B.ε| at hDeriv
          change |derivWithin (θ x) (Icc 0 B.T) t| ≤
            B.ε^(-7/8:ℝ) + C₀ * B.ε * |Real.log B.ε| * ‖Y x t‖ at hTime
          refine ⟨hVal.trans (by nlinarith [mul_nonneg hA hKn]),
            hDeriv.trans (by gcongr),fun _ ↦ hTime.trans ?_⟩
          have hPow₁ : B.ε^(1/8:ℝ) ≤ 1/2 := by
            simpa using hSmall₁ B.ε ⟨he,hε.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))⟩
          have hPow₂ : C₀*A*|Real.log B.ε| *B.ε ≤ 1/2 := by
            simpa using hSmall₂ B.ε ⟨he,hε.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _)))⟩
          refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hVbounds t ht x).1 (by positivity))).trans ?_
          rw [← one_div]
          apply (le_div_iff₀ he).mpr
          have HP : B.ε^(-7/8:ℝ)*B.ε = B.ε^(1/8:ℝ) := by
            calc
              _ = B.ε^(-7/8:ℝ) * B.ε^(1:ℝ) := by rw [Real.rpow_one]
              _ = B.ε^(1/8:ℝ) := by rw [← Real.rpow_add he]; norm_num
          rw [add_mul,HP,show (C₀*B.ε*|Real.log B.ε| *(A*(1/B.ε)))*B.ε =
            C₀*A*|Real.log B.ε| *B.ε by field_simp [he.ne']]
          linarith only [hPow₁,hPow₂]
        · have hb : 6*B.d/B.ε ≤ B.dist t x := by
            apply (div_le_iff₀ he).mpr
            rw [mul_comm (B.dist t x) B.ε,← dist_scale B he]
            exact le_of_not_gt hx
          have hd' : 0 < B.d := hdB ▸ hd
          have hR : 23/4*B.d/B.ε ≤ B.dist t x :=
            (div_le_div_of_nonneg_right (by linarith only [hd']) he.le).trans hb
          obtain ⟨hVal,hGrad⟩ := exterior_gauge_bound hB ht (h t ht).2 hYs hKn hA (hVbounds t ht) hR
          have hLoc : (θ · t) =ᶠ[𝓝 x] (materialPhase B.T B.V Y · t) := by
            have hOpen : IsOpen {z : ℝ³ | 19/4*B.d/B.ε < B.dist t z} :=
              isOpen_lt continuous_const (continuous_infDist_pt _)
            have HH : 19/4*B.d/B.ε < B.dist t x :=
              (div_lt_div_of_pos_right (by linarith only [hd']) he).trans_le hb
            filter_upwards [hOpen.mem_nhds HH] with z hz using (hOuter z t ht hz.le).2
          rw [hLoc.eq_of_nhds,hLoc.fderiv_eq]
          refine ⟨hVal.trans (by simpa only [mul_comm A K] using hCval),hGrad.trans ?_,?_⟩
          · exact (mul_le_mul_of_nonneg_right hCgrad he.le).trans
              (le_mul_of_one_le_right (mul_nonneg (le_trans hA hCa) he.le) hLog)
          · intro hh
            exfalso
            have H := (div_le_iff₀ he).mp (hb.trans hh)
            rw [hdB] at H
            have hR' := mul_le_mul_of_nonneg_right (h t ht).1.scales.2.2.1 he.le
            nlinarith only [H,hR',hδ,hd,he]
      · intro τ hτ x hx
        have H := hOuter x τ hτ hx
        exact (phaseMotion_eq H.1).trans (sub_eq_zero.mpr H.2.symm)
    · exact ⟨0,0,fun t ht ↦ False.elim (hT (ht.1.trans ht.2))⟩
  · refine ⟨1,1,zero_lt_one,?_⟩
    intro B μ _ _ _ h
    exact ⟨0,0,fun t ht ↦ False.elim (hK ((h t ht).1.scales.2.1.trans (h t ht).1.scales.2.2.1))⟩

end GPFilament
