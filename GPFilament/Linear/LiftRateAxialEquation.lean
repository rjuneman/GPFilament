/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialLaplacian
import GPFilament.Linear.LiftRateMetricJets
import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.StaticLiftPhaseRecovery
import GPFilament.Linear.LiftStaticAxialPhase
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube
import GPFilament.Linear.TerminalTubeTimeOps

/-! # The time derivative of the axial phase equation on a normal circle -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem axial_phase_spatial_jet_rate {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {s : ℝ} {y : ℝ²} (hy : y ∈ ball 0 (8*B.d/B.ε)) (k : ℕ) :
    HasDerivWithinAt (fun r ↦ iteratedDeriv k (fun u ↦ B.Θ u y r) s)
      (iteratedDeriv k (fun u ↦ chartPhaseRate B u y t) s) (Icc 0 B.T) t := by
  let S := Icc 0 B.T
  let f (u r : ℝ) := B.Θ u y r
  let G (u r : ℝ) := iteratedDeriv k (f · r) u
  let E := fun r ↦ G s r
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hu := uniqueDiffOn_Icc hT
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ S) := by
    have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.1,y),p.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    exact H.tubeSmooth.1.comp h.contDiffOn (fun p hp ↦ ⟨⟨hp.1,hy⟩,hp.2⟩)
  have hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ S) := by
    unfold G
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ k ih =>
      simpa only [iteratedDeriv_succ,Function.uncurry_def] using
        PhaseKernel.spatial_deriv_smooth (f := fun u r ↦ iteratedDeriv k (f · r) u) hu ih
  have hE : DifferentiableWithinAt ℝ E S t :=
    ((hG.comp (contDiffOn_const.prodMk contDiffOn_id) (fun r hr ↦ ⟨mem_univ _,hr⟩)) t ht).differentiableWithinAt (by simp)
  have he := phase_rate_tubeJet H hy 0 k (s := s)
  let L := (continuousMultilinearCurryFin0 ℝ ℝ² ℝ).symm
  have hS (r : ℝ) (hr : r ∈ S) : ContDiff ℝ ∞ (f · r) :=
    contDiffOn_univ.mp (hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ ⟨hu,hr⟩))
  have he' (r : ℝ) (hr : r ∈ S) :
      iteratedDeriv k (fun u ↦ iteratedFDeriv ℝ 0 (fun z ↦ B.Θ u z r) y) s = L (E r) := by
    have heq : (fun u ↦ iteratedFDeriv ℝ 0 (fun z ↦ B.Θ u z r) y) = L ∘ (f · r) := by
      funext u
      simp [L,iteratedFDeriv_zero_eq_comp,f]
    rw [heq,iteratedDeriv_eq_iteratedFDeriv]
    change (iteratedFDeriv ℝ k (L.toLinearIsometry.toContinuousLinearMap ∘ (f · r)) s (fun _ ↦ 1)) = L (E r)
    rw [L.toLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_left (hS r hr).contDiffAt (by simp)]
    simp only [E,G,iteratedDeriv_eq_iteratedFDeriv]
    rfl
  have hRate : ContDiff ℝ ∞ (fun u ↦ chartPhaseRate B u y t) :=
    contDiffOn_univ.mp ((chartPhaseRate_smooth_slice H).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u hu ↦ ⟨hu,hy⟩))
  have heqR : (fun u ↦ iteratedFDeriv ℝ 0 (fun z ↦ chartPhaseRate B u z t) y) =
      L ∘ fun u ↦ chartPhaseRate B u y t := by
    funext u
    simp [L,iteratedFDeriv_zero_eq_comp]
  unfold tubeJet at he
  rw [iteratedDerivWithin_zero,iteratedDerivWithin_one,heqR,
    derivWithin_congr he' (he' t ht)] at he
  have hEL := (L.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    hE.hasDerivWithinAt).derivWithin (hu _ ht)
  change derivWithin (fun r ↦ L (E r)) S t = L (derivWithin E S t) at hEL
  rw [hEL] at he
  have heqL : iteratedDeriv k (L ∘ fun u ↦ chartPhaseRate B u y t) s =
      L (iteratedDeriv k (fun u ↦ chartPhaseRate B u y t) s) := by
    change iteratedDeriv k (L.toLinearIsometry.toContinuousLinearMap ∘ fun u ↦ chartPhaseRate B u y t) s = _
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [L.toLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_left hRate.contDiffAt (by simp)]
    rfl
  rw [heqL] at he
  exact hE.hasDerivWithinAt.congr_deriv ((L.injective he).symm)

/-- The terms multiplying the two pure axial derivatives in the differentiated equation. -/
theorem axial_phase_time_equation {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let g (r : ℝ) := inverseMetric B r (s,y)
    let D (r : ℝ) := phaseAxialLower B r (fun z ↦ B.v z.1 z.2 r) (fun z ↦ B.Θ z.1 z.2 r) (s,y)
    let g₁ := derivWithin g (Icc 0 B.T) t
    ∀ {b₁ e₁ q : ℝ},
      HasDerivWithinAt (fun r ↦ (D r).1) b₁ (Icc 0 B.T) t →
      HasDerivWithinAt (fun r ↦ (D r).2) e₁ (Icc 0 B.T) t →
      HasDerivWithinAt (fun r ↦ ((Δ (B.V · r)) (B.point r s y)/B.V (B.point r s y) r).im) q (Icc 0 B.T) t →
      (g t)^2*iteratedDeriv 2 (fun u ↦ chartPhaseRate B u y t) s+(D t).1*deriv (fun u ↦ chartPhaseRate B u y t) s =
        q-e₁-2*g t*g₁*iteratedDeriv 2 (fun u ↦ B.Θ u y t) s-b₁*deriv (fun u ↦ B.Θ u y t) s := by
  intro g D g₁ b₁ e₁ q hb hE hq
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hu := uniqueDiffOn_Icc hT
  have hR := mem_ball_zero_iff.mpr (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).2
  obtain ⟨G,hG,_⟩ := inverseMetric_time_le H ht hd s (mem_ball_zero_iff.mp hy).le
  have hG₁ : G = g₁ := (hG.derivWithin (hu t ht)).symm
  have hv := axial_phase_spatial_jet_rate Ht (s := s) hR 1
  have hv₂ := axial_phase_spatial_jet_rate Ht (s := s) hR 2
  simp only [iteratedDeriv_one] at hv
  have h := ((((hG.pow 2).mul hv₂).add (hb.mul hv)).add hE)
  have he (r : ℝ) (hr₀ : r ∈ Icc 0 B.T) := imaginary_laplacian_axial_eq (H r hr₀) hw hd hm s hr hy
  have hf' := (h.congr he (he t ht)).derivWithin (hu t ht)
  rw [hq.derivWithin (hu t ht),hG₁] at hf'
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,Pi.pow_apply] at hf'
  unfold g
  linarith only [hf']

/-- Convert bounds on the coefficients and forcing on a normal circle to axial phase bounds in the tube. -/
theorem axial_phase_time_of_anchored_equation {w K P B μ t}
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    {Q₀ F₀ : ℝ} (hQ₀ : 0 ≤ Q₀) (hF₀ : 0 ≤ F₀)
    (h : ∀ z : ℝ², ‖z‖ = B.R/2 → ∃ q : ℝ → ℝ, (∀ s, |q s| ≤ Q₀) ∧
      ∀ s, |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u z t) s + q s*deriv (fun u ↦ chartPhaseRate B u z t) s| ≤ F₀) :
    let M := Q₀*gronwallBound 0 Q₀ F₀ K+F₀+6*K
    ∀ s (y : ℝ²), ‖y‖ ≤ B.R →
      |deriv (fun u ↦ chartPhaseRate B u y t) s| ≤ K*M ∧
        |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u y t) s| ≤ M := by
  intro M
  have hK := gram_background_K H
  have hL := H.scales.1
  have hLK := H.scales.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hS (y : ℝ²) (hy : ‖y‖ ≤ B.R) : y ∈ ball 0 (8*B.d/B.ε) :=
    mem_ball_zero_iff.mpr (gram_scaled_radius H (hd.trans (by norm_num)) hy).2
  have hSmooth (y : ℝ²) (hy : ‖y‖ ≤ B.R) : ContDiff ℝ ∞ (fun u ↦ chartPhaseRate B u y t) :=
    contDiffOn_univ.mp ((chartPhaseRate_smooth_slice H).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ ⟨hu,hS y hy⟩))
  have hBase (z : ℝ²) (hz : ‖z‖ = B.R/2) (s : ℝ) :
      |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u z t) s| ≤ Q₀*gronwallBound 0 Q₀ F₀ K+F₀ := by
    obtain ⟨q,hq,hB⟩ := h z hz
    have hz' : ‖z‖ ≤ B.R := hz.trans_le (by linarith)
    have hh := periodic_derivatives_of_ode (hSmooth z hz') hL
      (chartPhaseRate_periodic H (hS z hz')) hQ₀ hF₀ hq hB s
    exact hh.2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (gronwallBound_mono le_rfl hF₀ hQ₀ hLK) hQ₀) le_rfl)
  have h2 (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) :
      |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u y t) s| ≤ M :=
    chartPhaseRate_second_from_circle H hd hsmall s hy (fun z hz ↦ hBase z hz s)
  intro s y hy
  have hM : 0 ≤ M := (abs_nonneg _).trans (h2 s y hy)
  have h1 := periodic_first_deriv_bound (hSmooth y hy) hL (chartPhaseRate_periodic H (hS y hy))
    hM (fun u ↦ h2 u y hy) s
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hLK hM),h2 s y hy⟩

end GPFilament.LiftRate

end
