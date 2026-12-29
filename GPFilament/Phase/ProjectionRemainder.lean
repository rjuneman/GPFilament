/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ProjectionIdentity
public import GPFilament.Phase.ProjectionIntegral

@[expose] public noncomputable section

open Set MeasureTheory Filter Function
open scoped Topology ContDiff InnerProductSpace Matrix Real

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 800000 in
theorem projection_integral_component_explicit {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {N : ℕ} {C ρ₀ : ℝ} {M : ℕ → ℝ} {K : Set P}
    {e : ℝ → P → ℝ³} {f : ℝ → P → ℝ² → ℝ³}
    (hC : 0 ≤ C) (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hf : IsTubeSymbol N C ρ₀ 1 1 K f) (he : IsBoundedFamily N M K e) :
    ∀ {D : ℝ}, 0 ≤ D → (∀ r > 0, |w r * deriv w r| ≤ D / (1+r)^3) →
    ∀ {ε δ : ℝ}, 0 < ε → ε ≤ Real.exp (-1) → δ < ρ₀ →
      let S : Set (ℝ × P) := univ ×ˢ K
      let F := fun (p : ℝ × P) (y : ℝ²) ↦
        (w ‖y‖ * deriv w ‖y‖ / ‖y‖) * ⟪f p.1 p.2 (ε • y),e p.1 p.2⟫_ℝ
      let U := fun p ↦ ∫ y in Metric.ball 0 (δ/ε), F p y
      (∀ p ∈ S, IntegrableOn (F p) (Metric.ball 0 (δ/ε))) ∧ ContDiffOn ℝ N U S ∧
        ∀ n ≤ N, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ n U S p‖ ≤ projectionBound N C M * D * (∫ y : ℝ², (1+|Real.log ‖y‖|)/(1+‖y‖)^3) * ε * |Real.log ε| := by
  intro D hD hDb ε δ hε hε₁ hδ
  let A := projectionBound N C M
  have hA : 0 ≤ A := projectionBound_nonneg hC M
  let G (y : ℝ²) := (1+|Real.log ‖y‖|)/(1+‖y‖)^3
  have hGI : Integrable G := projection_plane_majorant_global
  dsimp only
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := Metric.ball 0 (δ/ε) \ {0}
  let μ : Measure ℝ² := volume.restrict V
  let a (y : ℝ²) := w ‖y‖ * deriv w ‖y‖ / ‖y‖
  let F (p : ℝ × P) (y : ℝ²) := a y * ⟪f p.1 p.2 (ε • y),e p.1 p.2⟫_ℝ
  let g (y : ℝ²) := (A*D*ε*|Real.log ε|) * G y
  have hV : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hconv : Convex ℝ S := convex_univ.prod hK
  have hz (y : ℝ²) (hy : y ∈ V) : y ≠ 0 ∧ ε*‖y‖ < ρ₀ := by
    refine ⟨fun h ↦ hy.2 (by simp [h]),?_⟩
    have H := (Metric.mem_ball.mp hy.1)
    rw [dist_zero_right] at H
    exact (by nlinarith [(lt_div_iff₀ hε).mp H] : ε*‖y‖ < δ).trans hδ
  have hc : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ V) := by
    have hn : ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ ‖z.2‖) (S ×ˢ V) := by
      intro z hz'
      exact ((contDiffAt_norm ℝ (hz z.2 hz'.2).1).comp z contDiff_snd.contDiffAt).contDiffWithinAt
    have hpos : MapsTo (fun z : (ℝ × P) × ℝ² ↦ ‖z.2‖) (S ×ˢ V) (Ioi 0) :=
      fun z hz' ↦ norm_pos_iff.mpr (hz z.2 hz'.2).1
    have ha := ((hw.contDiffOn_infty.comp hn hpos).mul
      ((hw.contDiffOn_infty.deriv_of_isOpen isOpen_Ioi (by simp)).comp hn hpos)).div hn
      (fun z hz' ↦ (hpos hz').ne')
    have hfc : ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ f z.1.1 z.1.2 (ε • z.2)) (S ×ˢ V) := hf.smooth.comp
      (contDiff_fst.prodMk (contDiff_snd.const_smul ε)).contDiffOn
      (fun z hz' ↦ by
        refine ⟨hz'.1,?_⟩
        change 0 < ‖ε • z.2‖ ∧ ‖ε • z.2‖ < ρ₀
        rw [show ‖ε • z.2‖ = ε*‖z.2‖ by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]]
        exact ⟨mul_pos hε (hpos hz'),(hz z.2 hz'.2).2⟩)
    exact ha.mul (hfc.inner ℝ (he.smooth.comp contDiff_fst.contDiffOn (fun z (hz' : z ∈ S ×ˢ V) ↦ hz'.1)))
  have hb (y : ℝ²) (hy : y ∈ V) (n : ℕ) (hn : n ≤ N) (p : ℝ × P) (hp : p ∈ S) :
      ‖iteratedFDerivWithin ℝ n (F · y) S p‖ ≤ g y := by
    have H := projection_component_bound hC hu hf he hn (s := p.1) hp.2 hε hε₁ y (hz y hy).1 (hz y hy).2
    have hc' : ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ ⟪f p.1 p.2 (ε • y),e p.1 p.2⟫_ℝ) S :=
      (hf.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz' ↦ by
        refine ⟨hz',?_⟩
        change 0 < ‖ε • y‖ ∧ ‖ε • y‖ < ρ₀
        rw [show ‖ε • y‖ = ε*‖y‖ by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]]
        exact ⟨mul_pos hε (norm_pos_iff.mpr (hz y hy).1),(hz y hy).2⟩)).inner ℝ he.smooth
    have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr (hz y hy).1
    have heq : (F · y) = a y • (fun p ↦ ⟪f p.1 p.2 (ε • y),e p.1 p.2⟫_ℝ) := rfl
    rw [heq,iteratedFDerivWithin_const_smul_apply ((hc'.of_le (by simp : (n:ℕ∞ω) ≤ ∞)) p hp) hS hp,
      norm_smul,Real.norm_eq_abs]
    have ha : |a y| ≤ (D/(1+‖y‖)^3)/‖y‖ := by
      rw [show a y = _ from rfl,abs_div,abs_of_pos hy₀]
      exact div_le_div_of_nonneg_right (hDb ‖y‖ hy₀) hy₀.le
    calc
      _ ≤ ((D/(1+‖y‖)^3)/‖y‖) * (A*ε*|Real.log ε| *(‖y‖*(1+|Real.log ‖y‖|))) :=
        mul_le_mul ha H (norm_nonneg _) (by positivity)
      _ = g y := by
        dsimp [g,G]
        field_simp [hy₀.ne']
  have hg : Integrable g μ := (hGI.const_mul _).integrableOn
  have hm (n : ℕ) (hn : n ≤ N) (p : ℝ × P) (hp : p ∈ S) :
      AEStronglyMeasurable (fun y ↦ iteratedFDerivWithin ℝ n (F · y) S p) μ := by
    apply ContinuousOn.aestronglyMeasurable _ hV.measurableSet
    let B := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
      (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ (ℝ × P) ℝ²)
    have H₀ := hc.continuousOn_iteratedFDerivWithin
      (by simp : (n:ℕ∞ω) ≤ ∞) (hS.prod hV.uniqueDiffOn)
    have H₁ := H₀.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun y ↦ (p,y)) V (S ×ˢ V) from fun y hy ↦ ⟨hp,hy⟩)
    have H := B.continuous.comp_continuousOn H₁
    refine H.congr (fun y hy ↦ ?_)
    have H := PhaseKernel.affine_iterated (f := uncurry F) (n := n)
      (PhaseKernel.freezeRight y) (hS.prod hV.uniqueDiffOn)
      hS (fun p hp ↦ ⟨hp,hy⟩) hp (hc.of_le (by simp))
    exact H
  have hF : ∀ᵐ y ∂μ, ContDiffOn ℝ N (F · y) S ∧ ∀ n ≤ N, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ n (F · y) S p‖ ≤ g y := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact ⟨((hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp ↦ ⟨hp,hy⟩)).of_le
      (by simp)),fun n hn p hp ↦ hb y hy n hn p hp⟩
  obtain ⟨hU,hder⟩ := ProjectionIntegral.contDiffOn_integral_dominated hconv hS hg hF hm
  have hμ : μ = volume.restrict (Metric.ball (0:ℝ²) (δ/ε)) := by
    apply Measure.restrict_congr_set
    filter_upwards [volume.ae_ne (0:ℝ²)] with y hy
    simp [V,hy]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    change Integrable (F p) (volume.restrict (Metric.ball 0 (δ/ε)))
    rw [← hμ]
    have hm₀ := hm 0 (Nat.zero_le _) p hp
    let Q := continuousMultilinearCurryFin0 ℝ (ℝ × P) ℝ
    have H := Q.continuous.comp_aestronglyMeasurable hm₀
    simp only [Q,continuousMultilinearCurryFin0_apply,iteratedFDerivWithin_zero_apply] at H
    apply hg.mono' H
    filter_upwards [hF] with y hy
    exact (norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (f := fun x ↦ F x y) (s := S) (x := p)).symm.trans_le (hy.2 0 (Nat.zero_le _) p hp)
  · simpa only [hμ] using hU
  · intro n hn p hp
    have H := hder n hn p hp
    rw [hμ] at H
    change ‖iteratedFDerivWithin ℝ n (fun p ↦ ∫ y in Metric.ball 0 (δ/ε), F p y) S p‖ ≤ _
    rw [H,← hμ]
    refine (norm_integral_le_of_norm_le hg (hF.mono fun y hy ↦ hy.2 n hn p hp)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral hGI (Eventually.of_forall fun _ ↦ by dsimp [G]; positivity))
      (by positivity)).trans_eq (by ring)

end GPFilament
