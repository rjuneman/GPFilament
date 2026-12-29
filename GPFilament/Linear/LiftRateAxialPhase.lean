/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundTubeJets
import GPFilament.Linear.TerminalTubeTimeOps
import GPFilament.Linear.LiftStaticMixedJets
import GPFilament.Linear.LiftStaticPhaseVariation
import GPFilament.Linear.LiftStaticAxialPhase
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.MovingOperator
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.ODE.Gronwall

/-! # Transporting the mixed-time axial phase bound from a transverse circle -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- The fixed-coordinate time derivative of the regular phase. -/
def chartPhaseRate (B : FilamentData) (s : ℝ) (y : ℝ²) (t : ℝ) : ℝ :=
  derivWithin (B.Θ s y) (Icc 0 B.T) t

theorem phase_rate_tubeJet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {s : ℝ} {y : ℝ²} (hy : y ∈ ball 0 (8*B.d/B.ε)) (i k : ℕ) :
    tubeJet B.T (chartPhaseRate B) i k 0 s y t = tubeJet B.T B.Θ i k 1 s y t := by
  have h := TerminalTube.time_spatial_jet (f := fun p z ↦ B.Θ p.1 z p.2)
    (s := s) H.toIsMovingTube.positive.2.1 H.scales.2.2.2.2.2.2.2.2 isOpen_ball
    (LiftBackground.tube_reorder H.tubeSmooth.1) hy i k
  have he (u : ℝ) : TerminalTube.timeOp B.T (fun p z ↦ B.Θ p.1 z p.2) (u,t) =
      fun z ↦ chartPhaseRate B u z t := by funext z; rfl
  simp_rw [he] at h
  simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDerivWithin_one] using h.symm

theorem chartPhaseRate_smooth_slice {w K P B μ t} (H : IsLiftBackground w K P B μ t) :
    ContDiffOn ℝ ∞ (fun p : Q ↦ chartPhaseRate B p.1 p.2 t)
      (univ ×ˢ ball (0:ℝ²) (8*B.d/B.ε)) := by
  have h := LiftBackground.tube_time_jet_smooth H.toIsMovingTube.positive.2.1 isOpen_ball H.tubeSmooth.1
  exact h.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun p hp ↦ ⟨hp,H.scales.2.2.2.2.2.2.2.2⟩)

theorem chartPhaseRate_periodic {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {y : ℝ²} (hy : y ∈ ball 0 (8*B.d/B.ε)) : Periodic (fun s ↦ chartPhaseRate B s y t) B.L := by
  intro s
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he (r : ℝ) (hr : r ∈ Icc 0 B.T) := H.phasePeriodic r hr y hy s
  exact derivWithin_congr he (he t ht)

theorem chartPhaseRate_axial_derivatives {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {k : ℕ} (hk : k ≤ 2) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 (8*B.d/B.ε)) :
    ContDiffAt ℝ ∞ (fun y ↦ iteratedDeriv k (fun u ↦ chartPhaseRate B u y t) s) y := by
  let D := ball (0:ℝ²) (8*B.d/B.ε)
  let U := (univ : Set ℝ) ×ˢ D
  let F (p : Q) := chartPhaseRate B p.1 p.2 t
  have hD : IsOpen D := isOpen_ball
  have hU : IsOpen U := isOpen_univ.prod hD
  have hF : ContDiffOn ℝ ∞ F U := chartPhaseRate_smooth_slice H
  have hs : ContDiffAt ℝ ∞ F (s,y) :=
    (hF (s,y) ⟨mem_univ _,hy⟩).contDiffAt (hU.mem_nhds ⟨mem_univ _,hy⟩)
  have hm : ContinuousAt (fun z : ℝ² ↦ (s,z)) y := continuous_const.continuousAt.prodMk continuousAt_id
  interval_cases k
  · simp only [iteratedDeriv_zero]
    change ContDiffAt ℝ ∞ (F ∘ Prod.mk s) y
    exact hs.comp y (contDiff_prodMk_right s).contDiffAt
  · have hJ := along_smooth (X := axialDirection) contDiffAt_const hs
    have he : (fun z ↦ along axialDirection F (s,z)) =ᶠ[𝓝 y]
        fun z ↦ iteratedDeriv 1 (fun u ↦ chartPhaseRate B u z t) s := by
      filter_upwards [hm.eventually ((hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))] with z hz
      simpa only [iteratedDeriv_one] using along_axialDirection_eq (hz.differentiableAt (by simp))
    exact (hJ.comp y (contDiff_prodMk_right s).contDiffAt).congr_of_eventuallyEq he.symm
  · have hJ := along_smooth (X := axialDirection) contDiffAt_const
      (along_smooth (X := axialDirection) contDiffAt_const hs)
    have he : (fun z ↦ along axialDirection (along axialDirection F) (s,z)) =ᶠ[𝓝 y]
        fun z ↦ iteratedDeriv 2 (fun u ↦ chartPhaseRate B u z t) s := by
      filter_upwards [hm.eventually ((hs.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp))] with z hz
      exact along_axialDirection_two_eq hz
    exact (hJ.comp y (contDiff_prodMk_right s).contDiffAt).congr_of_eventuallyEq he.symm

theorem chartPhaseRate_normal_axial_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {k : ℕ} (hk : k ≤ 2) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 (8*B.d/B.ε)) :
    ‖fderiv ℝ (fun z ↦ iteratedDeriv k (fun u ↦ chartPhaseRate B u z t) s) y‖ ≤
      ‖tubeJet B.T B.Θ 1 k 1 s y t‖ := by
  have hS := chartPhaseRate_smooth_slice H
  have hs := (hS (s,y) ⟨mem_univ _,hy⟩).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hy⟩)
  have hJ := phase_rate_tubeJet H hy 1 k (s := s)
  rw [← hJ]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h : fderiv ℝ (fun z ↦ iteratedDeriv k (fun u ↦ chartPhaseRate B u z t) s) y v =
      tubeJet B.T (chartPhaseRate B) 1 k 0 s y t (fun _ ↦ v) := by
    interval_cases k
    · simp [tubeJet,iteratedFDeriv_one_apply]
    · simpa only [iteratedDeriv_one] using tubeJet_axial_normal_one (T := B.T) (v := v) hs
    · exact tubeJet_axial_normal_two (T := B.T) (v := v) hs
  rw [h]
  simpa only [Fin.prod_univ_one] using (tubeJet B.T (chartPhaseRate B) 1 k 0 s y t).le_opNorm (fun _ ↦ v)

theorem axial_time_phase_variation {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) {k : ℕ} (hk : k ≤ 2) (s : ℝ) {v : ℝ²} (hv : ‖v‖ = 1)
    {a b : ℝ} (ha : B.r₁ ≤ a) (hab : a ≤ b) (hb : b ≤ B.R) :
    |iteratedDeriv k (fun u ↦ chartPhaseRate B u (b • v) t) s -
      iteratedDeriv k (fun u ↦ chartPhaseRate B u (a • v) t) s| ≤ 3*K := by
  let ψ (z : ℝ²) := iteratedDeriv k (fun u ↦ chartPhaseRate B u z t) s
  have he := H.scales.2.2.2.1
  have ha₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans ha)
  have heB : B.ε*b ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb he.le).trans ?_
    rw [FilamentData.R,mul_div_cancel₀ _ he.ne']
    linarith only [hd]
  have hnorm (r : ℝ) (hr : a ≤ r) : ‖r • v‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg (ha₀.le.trans hr),hv,mul_one]
  have hrR (r : ℝ) (hr : r ∈ Icc a b) : r • v ∈ ball (0:ℝ²) (8*B.d/B.ε) := by
    apply mem_ball_zero_iff.mpr
    exact (gram_scaled_radius H (hd.trans (by norm_num)) ((hnorm r hr.1).trans_le (hr.2.trans hb))).2
  apply phase_variation_along_ray he ha₀ hab heB (zero_le_one.trans (gram_background_K H)) hv
    (ψ := ψ) (fun r hr ↦ (chartPhaseRate_axial_derivatives H hk s (hrR r hr)).of_le (by simp))
  intro r hr
  have hR := hrR r (Ioo_subset_Icc_self hr)
  have h := chartPhaseRate_normal_axial_bound H hk s hR
  have hJ := H.phaseJets 1 k 1 (by decide) (by omega) (by decide) s (r • v)
    ((hnorm r hr.1.le).symm ▸ ha.trans hr.1.le) (mem_ball_zero_iff.mp hR)
  refine h.trans ?_
  simpa only [le_refl,ite_true,hnorm r hr.1.le,mul_assoc] using hJ

theorem chartPhaseRate_second_from_circle {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) {A : ℝ}
    (h : ∀ z : ℝ², ‖z‖ = B.R/2 → |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u z t) s| ≤ A) :
    |iteratedDeriv 2 (fun u ↦ chartPhaseRate B u y t) s| ≤ A+6*K := by
  let ψ (z : ℝ²) := iteratedDeriv 2 (fun u ↦ chartPhaseRate B u z t) s
  have hr₁ := H.scales.2.2.2.2.2.1
  have hK := gram_background_K H
  have hrK := H.scales.2.2.2.2.2.2.1
  have hR₁ : B.r₁ ≤ B.R/2 := by linarith only [hr₁,H.scales.2.2.2.2.2.2.2.1]
  have hR₀ : 0 < B.R/2 := (zero_lt_one.trans_le hr₁).trans_le hR₁
  have hAnn (z : ℝ²) (hr : B.r₁ ≤ ‖z‖) (hR : ‖z‖ ≤ B.R) : |ψ z| ≤ A+3*K := by
    have hr₀ := zero_lt_one.trans_le (hr₁.trans hr)
    let v := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),inv_mul_cancel₀ hr₀.ne']
    have hvz : ‖z‖ • v = z := by dsimp only [v]; rw [smul_smul,mul_inv_cancel₀ hr₀.ne',one_smul]
    have hb : ‖(B.R/2) • v‖ = B.R/2 := by rw [norm_smul,Real.norm_of_nonneg hR₀.le,hv,mul_one]
    have hbase := h ((B.R/2) • v) hb
    have hVar : |ψ z-ψ ((B.R/2) • v)| ≤ 3*K := by
      rcases le_total ‖z‖ (B.R/2) with hab | hba
      · rw [abs_sub_comm,← hvz]
        exact axial_time_phase_variation H hd (k := 2) (by decide) s hv hr hab (by linarith)
      · rw [← hvz]
        exact axial_time_phase_variation H hd (k := 2) (by decide) s hv hR₁ hba hR
    have he := (abs_add_le (ψ z-ψ ((B.R/2) • v)) (ψ ((B.R/2) • v))).trans (add_le_add hVar hbase)
    rw [sub_add_cancel] at he
    exact he.trans_eq (by ring)
  rcases le_total B.r₁ ‖y‖ with hr | hr
  · exact (hAnn y hr hy).trans (by linarith only [hK])
  · let z : ℝ² := B.r₁ • EuclideanSpace.single 0 (1:ℝ)
    have hz : ‖z‖ = B.r₁ := by
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hr₁),show
        ‖(EuclideanSpace.single (0:Fin 2) (1:ℝ) : ℝ²)‖ = 1 by simp,mul_one]
    have hS (x : ℝ²) (hx : x ∈ closedBall (0:ℝ²) (2*B.r₁)) : x ∈ ball (0:ℝ²) (8*B.d/B.ε) := by
      have hR : ‖x‖ ≤ B.R := (mem_closedBall_zero_iff.mp hx).trans (by
        linarith only [hr₁,H.scales.2.2.2.2.2.2.2.1])
      exact mem_ball_zero_iff.mpr (gram_scaled_radius H (hd.trans (by norm_num)) hR).2
    have hD (x : ℝ²) (hx : x ∈ closedBall (0:ℝ²) (2*B.r₁)) : DifferentiableAt ℝ ψ x :=
      (chartPhaseRate_axial_derivatives H (k := 2) (by decide) s (hS x hx)).differentiableAt (by simp)
    have hG (x : ℝ²) (hx : x ∈ closedBall (0:ℝ²) (2*B.r₁)) : ‖fderiv ℝ ψ x‖ ≤ 1 := by
      have hj := H.coreJets 1 2 1 (by decide) (by decide) s x hx
      have hh := (le_max_right _ _).trans hj
      norm_num only [one_ne_zero,ite_false,ite_true,le_refl] at hh
      exact (chartPhaseRate_normal_axial_bound H (k := 2) (by decide) s (hS x hx)).trans (hh.trans hsmall)
    have hz₀ : z ∈ closedBall (0:ℝ²) (2*B.r₁) := mem_closedBall_zero_iff.mpr (hz.trans_le (by linarith))
    have hy₀ : y ∈ closedBall (0:ℝ²) (2*B.r₁) := mem_closedBall_zero_iff.mpr (hr.trans (by linarith))
    have hVar := (convex_closedBall (0:ℝ²) (2*B.r₁)).norm_image_sub_le_of_norm_fderiv_le hD hG hz₀ hy₀
    rw [one_mul,Real.norm_eq_abs] at hVar
    have hYZ : ‖y-z‖ ≤ 2*K := (norm_sub_le _ _).trans (by rw [hz]; linarith only [hr,hrK])
    have hbase := hAnn z hz.ge (hz.trans_le (hR₁.trans (by linarith)))
    have he := (abs_add_le (ψ y-ψ z) (ψ z)).trans (add_le_add (hVar.trans hYZ) hbase)
    rw [sub_add_cancel] at he
    exact he.trans (by linarith only [hK])

/-- Periodicity controls the first axial derivative by the second derivative on the circle. -/
theorem periodic_first_deriv_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {L A : ℝ}
    (hL : 0 < L) (hp : Periodic f L) (hA : 0 ≤ A) (h : ∀ s, |iteratedDeriv 2 f s| ≤ A) :
    ∀ s, |deriv f s| ≤ L*A := by
  intro s
  obtain ⟨r, hr, hz⟩ := exists_deriv_eq_zero (show s < s+L by linarith)
    hf.continuous.continuousOn (hp s).symm
  have hd : Differentiable ℝ (deriv f) :=
    ((hf.of_le (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).deriv').differentiable (by simp)
  have hb (x : ℝ) (_hx : x ∈ (univ : Set ℝ)) : ‖fderiv ℝ (deriv f) x‖ ≤ A := by
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
    simpa only [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero] using h x
  have hv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hd x) hb (mem_univ r) (mem_univ s)
  rw [hz,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (show s-r ≤ 0 by linarith only [hr.1])] at hv
  exact (hv.trans (mul_le_mul_of_nonneg_left (show -(s-r) ≤ L by linarith only [hr.2]) hA)).trans_eq (mul_comm _ _)

/-- Uniform forcing in the axial equation bounds the first and second phase derivatives. -/
theorem periodic_derivatives_of_ode {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {L K E : ℝ}
    (hL : 0 < L) (hp : Periodic f L) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hq : ∀ s, |q s| ≤ K) (h : ∀ s, |iteratedDeriv 2 f s + q s*deriv f s| ≤ E) :
    ∀ s, |deriv f s| ≤ gronwallBound 0 K E L ∧
      |iteratedDeriv 2 f s| ≤ K*gronwallBound 0 K E L+E := by
  have hg : ContDiff ℝ ∞ (deriv f) := (hf.of_le (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).deriv'
  have g₂ (s : ℝ) : iteratedDeriv 2 f s = deriv (deriv f) s := by
    rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have hp' (s : ℝ) : deriv f (s+L) = deriv f s := by
    have h' := (((hf.differentiable (by simp) (s+L)).hasDerivAt).comp_add_const s L)
    have he : f =ᶠ[𝓝 s] fun x ↦ f (x+L) := Eventually.of_forall fun x ↦ (hp x).symm
    exact (h'.congr_of_eventuallyEq he).deriv.symm
  have hb (s : ℝ) : ‖deriv (deriv f) s‖ ≤ K*‖deriv f s‖+E := by
    have h' := abs_sub (iteratedDeriv 2 f s+q s*deriv f s) (q s*deriv f s)
    rw [add_sub_cancel_right,abs_mul] at h'
    nth_rw 1 [g₂] at h'
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (h'.trans (add_le_add (h s) (mul_le_mul_of_nonneg_right (hq s) (abs_nonneg _)))).trans_eq (add_comm _ _)
  intro s
  obtain ⟨r, hr, hz⟩ := exists_deriv_eq_zero (show s < s+L by linarith)
    hf.continuous.continuousOn (hp s).symm
  have h' := norm_le_gronwallBound_of_norm_deriv_right_le (a := r) (b := s+L) (δ := 0)
    (K := K) (ε := E) hg.continuous.continuousOn
    (fun x _ ↦ ((hg.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt)
    (by simp [hz]) (fun x _ ↦ hb x) (s+L) ⟨hr.2.le,le_rfl⟩
  rw [hp',Real.norm_eq_abs] at h'
  have h₀ : |deriv f s| ≤ gronwallBound 0 K E L :=
    h'.trans (gronwallBound_mono le_rfl hE hK (show s+L-r ≤ L by linarith only [hr.1]))
  exact ⟨h₀,(by rw [g₂]; simpa only [Real.norm_eq_abs] using
    (hb s).trans (add_le_add (mul_le_mul_of_nonneg_left h₀ hK) le_rfl))⟩

/-- The spatial core estimate for the gauge gives a preliminary axial bound on the axis. -/
theorem chartPhaseRate_axis_deriv_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) :
    |deriv (fun u ↦ chartPhaseRate B u (0:ℝ²) t) s| ≤ K/B.ε * B.ε^(7/8:ℝ) := by
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have heq (u : ℝ) : chartPhaseRate B u 0 t = B.θ (B.curve t u) t := by
    rw [chartPhaseRate,← (H.material t ht u 0 (mem_ball_self hR)).2]
    simp [FilamentData.point,tubePoint]
  have hθ := (Moving.smooth_phase H.data ht).differentiable (by simp) (B.curve t s)
  have hC := H.tube.framed.smooth.differentiable (by simp) s
  have hD := (hθ.hasFDerivAt.comp_hasDerivAt s hC.hasDerivAt).deriv
  change deriv (fun u ↦ B.θ (B.curve t u) t) s =
    fderiv ℝ (B.θ · t) (B.curve t s) (deriv (B.curve t) s) at hD
  simp_rw [heq]
  rw [hD,← Real.norm_eq_abs]
  have hx : B.dist t (B.curve t s) ≤ 2*B.r₁ := by
    unfold FilamentData.dist
    exact ((infDist_le_dist_of_mem (x := B.curve t s) (mem_range_self s)).trans_eq (dist_self _)).trans
      (by linarith only [H.scales.2.2.2.2.2.1])
  have hg : ‖deriv (B.curve t) s‖ ≤ K/B.ε := by
    rw [H.tube.framed.speed s]
    exact div_le_div_of_nonneg_right H.speed_mem.2 he.le
  exact (((fderiv ℝ (B.θ · t) (B.curve t s)).le_opNorm _).trans
    (mul_le_mul (H.coreRate _ hx).2.2.2.1 hg (norm_nonneg _) (by positivity))).trans_eq (mul_comm _ _)

end GPFilament.LiftRate

end
