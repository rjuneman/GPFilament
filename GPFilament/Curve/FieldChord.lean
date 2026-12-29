/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldPoint
public import GPFilament.Curve.FieldBounds

/-! # Uniform chord bounds on reconstructed graphs -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.FieldPoint

open FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def base (u : Point 0) : Point 0 := (0,u.2.1,0,1)

private def boundedBase (R : ℝ) : Set (Point 0) :=
  {u | u.1 = 0 ∧ u.2.2 = (0,1)} ∩ Metric.closedBall 0 (max R 1)

private theorem boundedBase_compact (R : ℝ) : IsCompact (boundedBase R) :=
  (isCompact_closedBall _ _).inter_left
    ((isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd.snd continuous_const))

private theorem base_radicand {u : Point 0} (h₁ : u.1 = 0) (h₂ : u.2.2 = (0,1)) :
    radicand u = 1 := by
  unfold radicand controls chartNormal
  rw [h₁,h₂]
  change (1:ℝ)^2 - (0 - _ * 0 + _ * 0)^2 - (0 + _ * 0 + _ * 0)^2 = 1
  ring

private theorem base_velocity {u : Point 0} (h₁ : u.1 = 0) (h₂ : u.2.2 = (0,1)) :
    velocity 0 u = u.2.1 0 0 := by
  change √(radicand u) • _ + _ + _ = _
  rw [base_radicand h₁ h₂,Real.sqrt_one]
  unfold chartNormal controls
  simp only [h₁,h₂]
  change (1:ℝ) • u.2.1 0 0 + (0 - _ * 0 + _ * 0) • _ + (0 + _ * 0 + _ * 0) • _ = _
  simp

private theorem near_base_velocity (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u : Point 0, ‖u.2.1‖ ≤ R → dist u (base u) < η →
      ‖velocity 0 u - u.2.1 0 0‖ < ε := by
  have hc : ∀ u ∈ boundedBase R, ContinuousAt (velocity 0) u := by
    intro u hu
    have hu' : u ∈ domain 0 := by
      change 0 < radicand u
      rw [base_radicand hu.1.1 hu.1.2]
      exact zero_lt_one
    exact (velocity_smooth 0).continuousOn.continuousAt ((domain_open 0).mem_nhds hu')
  obtain ⟨η,hη,h⟩ := Metric.mem_uniformity_dist.mp
    ((boundedBase_compact R).uniformContinuousAt_of_continuousAt (velocity 0) hc (Metric.dist_mem_uniformity hε))
  refine ⟨η,hη,fun u hu hd ↦ ?_⟩
  have hb : base u ∈ boundedBase R := by
    refine ⟨⟨rfl,rfl⟩, ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change max ‖(0 : Fin 2 → ℝ²)‖ (max ‖u.2.1‖ (max ‖(0:ℝ)‖ ‖(1:ℝ)‖)) ≤ _
    simp only [norm_zero,norm_one,max_le_iff]
    exact ⟨zero_le_one.trans (le_max_right _ _),hu.trans (le_max_left _ _),
      zero_le_one.trans (le_max_right _ _),le_max_right _ _⟩
  have ha := h (a := base u) (b := u) (by rwa [dist_comm]) hb
  change dist (velocity 0 (base u)) (velocity 0 u) < ε at ha
  have hbv : velocity 0 (base u) = u.2.1 0 0 := base_velocity (u := base u) rfl rfl
  rw [dist_comm,dist_eq_norm,hbv] at ha
  exact ha

theorem uniform_velocity_close {R : ℝ} (hR : 0 < R) :
    ∃ η > 0, ∀ {L 𝔞 δ C : ℝ} {b : Background} (_hb : b.IsSmooth L 𝔞)
      (_hB : b.IsBounded L R δ C) {f : ℝ → ℝ²} {g : ℝ → ℝ} {lam : ℝ}
      (_hf : ContDiff ℝ ∞ f)
      (_hg : ∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s)
      (_hdom : ∀ s, actual 0 b f g lam s ∈ domain 0)
      (_h₀ : ∀ s, ‖f s‖ < η) (_h₁ : ∀ s, ‖deriv f s‖ < η)
      (_hq : ∀ s, |g s| < η) (_hlam : |lam-1| < η), ∀ s,
      ‖deriv (b.graph f g) s - deriv b.c s‖ < R⁻¹ / 2 := by
  obtain ⟨η,hη,h⟩ := near_base_velocity R (half_pos (inv_pos.mpr hR))
  refine ⟨η,hη,?_⟩
  intro L 𝔞 δ C b hb hB f g lam hf hg hdom h₀ h₁ hq hlam s
  let u := actual 0 b f g lam s
  have hu : ‖u.2.1‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg hR.le).mpr fun j ↦ ?_
    have he : u.2.1 i j = (backgroundJet b δ C s).1 (Fin.castLE (by decide : 2 ≤ 11) i)
      (Fin.castLE (by decide : 3 ≤ 6) j) := by fin_cases j <;> rfl
    rw [he]
    exact (background_coord_bound (hB.1 s) _ _).le
  have hd : dist u (base u) < η := by
    rw [dist_eq_norm]
    change max ‖u.1 - 0‖ (max ‖u.2.1-u.2.1‖ (max ‖g s-0‖ ‖lam-1‖)) < η
    simp only [sub_zero,sub_self,norm_zero,Real.norm_eq_abs,max_lt_iff]
    exact ⟨(pi_norm_lt_iff hη).mpr fun i ↦ by
      fin_cases i
      · exact h₀ s
      · change ‖iteratedDeriv 1 f s‖ < η
        rw [iteratedDeriv_one]
        exact h₁ s,
      hη,hq s,hlam⟩
  have hh := h u hu hd
  rw [show velocity 0 u = iteratedDeriv 1 (b.graph f g) s from velocity_actual hb hf hg hdom 0 s] at hh
  rw [iteratedDeriv_one] at hh
  change ‖deriv (b.graph f g) s - iteratedDeriv 0 (deriv b.c) s‖ < R⁻¹/2 at hh
  rwa [iteratedDeriv_zero] at hh

/-- The divided differences of a small graph have half the lower bound of the background. -/
theorem graph_chord_lower {L R δ C : ℝ} {b : Background} (hB : b.IsBounded L R δ C)
    {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ b.c) (hΓ : ContDiff ℝ ∞ (b.graph f g))
    (hclose : ∀ s, ‖deriv (b.graph f g) s - deriv b.c s‖ < R⁻¹/2) :
    ∀ s h, h ∈ Icc (-(L/2)) (L/2) → R⁻¹/2 ≤ ‖dividedDiff (b.graph f g) s h‖ := by
  intro s h hh
  let d (r : ℝ) := deriv (b.graph f g) (s+r*h) - deriv b.c (s+r*h)
  have heq : dividedDiff (b.graph f g) s h - dividedDiff b.c s h =
      ∫ r in (0:ℝ)..1, d r := by
    have ha : Continuous (fun r : ℝ ↦ s+r*h) := by fun_prop
    have hI := ((hΓ.deriv' (n := ∞)).continuous.comp ha).intervalIntegrable (μ := (volume : Measure ℝ)) 0 1
    have hJ := ((hc.deriv' (n := ∞)).continuous.comp ha).intervalIntegrable (μ := (volume : Measure ℝ)) 0 1
    exact (intervalIntegral.integral_sub hI hJ).symm
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := d) (a := 0) (b := 1) (fun r _ ↦ (hclose (s+r*h)).le)
  rw [← heq,sub_zero,abs_one,mul_one,norm_sub_rev] at hi
  linarith [hB.2 s h hh, norm_le_norm_add_norm_sub' (dividedDiff b.c s h) (dividedDiff (b.graph f g) s h)]

theorem graph_chord {L R δ C : ℝ} (hR : 0 < R) {b : Background} (hB : b.IsBounded L R δ C)
    {f : ℝ → ℝ²} {g : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ b.c) (hΓ : ContDiff ℝ ∞ (b.graph f g))
    (hclose : ∀ s, ‖deriv (b.graph f g) s - deriv b.c s‖ < R⁻¹/2) :
    ∀ s h, h ∈ Icc (-(L/2)) (L/2) → dividedDiff (b.graph f g) s h ≠ 0 := fun s h hh ↦
  norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (graph_chord_lower hB hc hΓ hclose s h hh))

end GPFilament.FieldPoint

end
