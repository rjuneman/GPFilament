/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.CurveFamilies
public import GPFilament.Analysis.Slab

/-! # Uniform lower bounds for the speed and chords of an embedded family -/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

namespace GPFilament.Prelim

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} {γ : ℝ → ℝ → ℝ³}

private theorem periodic_deriv {f : ℝ → ℝ³} (hf : Periodic f L) : Periodic (deriv f) L :=
  fun s => (deriv_comp_add_const f L s).symm.trans (congrArg (fun g => deriv g s) (funext hf))

private theorem period_representative (hL : 0 < L) (s : ℝ) :
    ∃ r ∈ Ico 0 L, (r : AddCircle L) = (s : AddCircle L) := by
  let : Fact (0 < L) := ⟨hL⟩
  let r := AddCircle.equivIco L 0 (s : AddCircle L)
  exact ⟨r, by simpa only [zero_add] using r.property, AddCircle.coe_equivIco⟩

private theorem periodic_eq_of_coe_eq {f : ℝ → ℝ³} (hf : Periodic f L) {x y : ℝ}
    (h : (x : AddCircle L) = (y : AddCircle L)) : f x = f y := by
  exact congrArg hf.lift h

private theorem speed_minimum (hγ : IsEmbeddedFamily L T γ)
    (hT : 0 < T) : ∃ m > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 L, m ≤ ‖deriv (γ t) s‖ := by
  let S := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) L
  let speed (p : ℝ × ℝ) := ‖deriv (γ p.1) p.2‖
  have hc : ContinuousOn speed S :=
    ((contDiffOn_deriv_snd hT hγ.contDiffOn).continuousOn.mono
      (Set.prod_mono_right (subset_univ _))).norm
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < speed p :=
    norm_pos_iff.mpr (hγ.deriv_ne_zero p.1 hp.1 p.2)
  obtain ⟨m, hm, hmin⟩ := hcompact.exists_forall_le' hc hpos
  exact ⟨m, hm, fun t ht s hs => hmin (t, s) ⟨ht, hs⟩⟩

/-- All spatial slices have a common positive lower bound for their speed. -/
theorem IsEmbeddedFamily.exists_speed_bound (hγ : IsEmbeddedFamily L T γ) (hL : 0 < L)
    (hT : 0 < T) : ∃ m > 0, ∀ t ∈ Icc 0 T, ∀ s, m ≤ ‖deriv (γ t) s‖ := by
  obtain ⟨m, hm, hmin⟩ := speed_minimum hγ hT
  refine ⟨m, hm, fun t ht s => ?_⟩
  obtain ⟨r, hr, he⟩ := period_representative hL s
  have hperiod : Periodic (deriv (γ t)) L := periodic_deriv (hγ.periodic t ht)
  have heq : deriv (γ t) r = deriv (γ t) s := periodic_eq_of_coe_eq hperiod he
  rw [← heq]
  exact hmin t ht r (Ico_subset_Icc_self hr)

private theorem eq_coe_of_curve_eq (hγ : IsEmbeddedFamily L T γ) (hL : 0 < L)
    {t x y : ℝ} (ht : t ∈ Icc 0 T) (h : γ t x = γ t y) :
    (x : AddCircle L) = (y : AddCircle L) := by
  obtain ⟨r, hr, her⟩ := period_representative hL x
  obtain ⟨q, hq, heq⟩ := period_representative hL y
  have he : γ t r = γ t q :=
    (periodic_eq_of_coe_eq (hγ.periodic t ht) her).trans
      (h.trans (periodic_eq_of_coe_eq (hγ.periodic t ht) heq).symm)
  exact her.symm.trans ((congrArg (fun z : ℝ => (z : AddCircle L))
    (hγ.injOn t ht hr hq he)).trans heq)

private theorem chord_eq_average (hγ : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s d : ℝ) :
    γ t (s + d) - γ t s = d • ∫ u in (0 : ℝ)..1, deriv (γ t) (s + u * d) := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (γ t) :=
    contDiff_slice ht hγ.contDiffOn
  have hderiv (u : ℝ) : HasDerivAt (fun v => γ t (s + v * d))
      (d • deriv (γ t) (s + u * d)) u := by
    have hu : HasDerivAt (fun v => s + v * d) d u := by
      simpa using ((hasDerivAt_id u).mul_const d).const_add s
    exact ((hc.differentiable (by simp) _).hasDerivAt).scomp u hu
  have hcd : Continuous (deriv (γ t)) := hc.continuous_deriv (by simp)
  have hi : Continuous (fun u : ℝ => d • deriv (γ t) (s + u * d)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hderiv u) (hi.intervalIntegrable (0 : ℝ) 1)
  simpa [intervalIntegral.integral_smul] using he.symm

private theorem average_continuous (hγ : IsEmbeddedFamily L T γ) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => ∫ u in (0 : ℝ)..1, deriv (γ p.1) (p.2.1 + u * p.2.2))
      (Icc 0 T ×ˢ (Icc 0 L ×ˢ Icc (-(L / 2)) (L / 2))) := by
  let S := Icc (0 : ℝ) T ×ˢ (Icc (0 : ℝ) L ×ˢ Icc (-(L / 2)) (L / 2))
  let D (p : ℝ × ℝ) := deriv (γ p.1) p.2
  have hD : ContinuousOn D (Icc 0 T ×ˢ univ) :=
    (contDiffOn_deriv_snd hT hγ.contDiffOn).continuousOn
  have hmap (p : ℝ × ℝ × ℝ) (hp : p ∈ S) (u : ℝ) (hu : u ∈ Icc 0 1) :
      (p.1, p.2.1 + u * p.2.2) ∈ Icc 0 T ×ˢ Icc (-(L / 2)) (L + L / 2) := by
    have hd : |p.2.2| ≤ L / 2 := abs_le.mpr hp.2.2
    have hmul : |u * p.2.2| ≤ L / 2 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hd
    exact ⟨hp.1, ⟨by linarith [(abs_le.mp hmul).1, hp.2.1.1],
      by linarith [(abs_le.mp hmul).2, hp.2.1.2]⟩⟩
  let K := Icc (0 : ℝ) T ×ˢ Icc (-(L / 2)) (L + L / 2)
  have hcK : ContinuousOn D K := hD.mono (Set.prod_mono_right (subset_univ _))
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hcK
  intro p hp
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
    (F := fun q u => D (q.1, q.2.1 + u * q.2.2)) (s := S) (a := 0) (b := 1)
    (bound := fun _ => M) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hslice := contDiff_slice hq.1 hγ.contDiffOn
    have hc : Continuous (deriv (γ q.1)) := hslice.continuous_deriv (by simp)
    have hh : Continuous (fun u : ℝ => D (q.1, q.2.1 + u * q.2.2)) := by
      exact hc.comp (by fun_prop)
    exact hh.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine .of_forall fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    exact hM (q.1, q.2.1 + u * q.2.2) (hmap q hq u (Ioc_subset_Icc_self hu))
  · exact continuous_const.intervalIntegrable _ _
  · refine .of_forall fun u _ => ?_
    let f (q : ℝ × ℝ × ℝ) := (q.1, q.2.1 + u * q.2.2)
    have hfc : Continuous f := by unfold f; fun_prop
    have hfs : MapsTo f S (Icc 0 T ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
    exact (hD.comp hfc.continuousOn hfs) p hp

private theorem chord_bound_on_representatives (hγ : IsEmbeddedFamily L T γ)
    (hL : 0 < L) (hT : 0 < T) :
    ∃ c > 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 L, ∀ d ∈ Icc (-(L / 2)) (L / 2),
      c * |d| ≤ ‖γ t (r + d) - γ t r‖ := by
  let S := Icc (0 : ℝ) T ×ˢ (Icc (0 : ℝ) L ×ˢ Icc (-(L / 2)) (L / 2))
  let V (p : ℝ × ℝ × ℝ) := ∫ u in (0 : ℝ)..1, deriv (γ p.1) (p.2.1 + u * p.2.2)
  have hc : ContinuousOn (fun p => ‖V p‖) S := (average_continuous hγ hT).norm
  have hpos (p : ℝ × ℝ × ℝ) (hp : p ∈ S) : 0 < ‖V p‖ := by
    apply norm_pos_iff.mpr
    rcases eq_or_ne p.2.2 0 with hz | hz
    · simpa [V, hz] using hγ.deriv_ne_zero p.1 hp.1 p.2.1
    · intro he
      have hch := chord_eq_average hγ hp.1 p.2.1 p.2.2
      change γ p.1 (p.2.1 + p.2.2) - γ p.1 p.2.1 = p.2.2 • V p at hch
      rw [he, smul_zero, sub_eq_zero] at hch
      have heq := eq_coe_of_curve_eq hγ hL hp.1 hch
      rw [AddCircle.coe_add] at heq
      have hezero : (p.2.2 : AddCircle L) = 0 :=
        add_left_cancel (heq.trans (add_zero _).symm)
      have hd : |p.2.2| ≤ L / 2 := abs_le.mpr hp.2.2
      have hn := (AddCircle.norm_coe_eq_abs_iff (x := p.2.2) L hL.ne').2
        (by rwa [abs_of_pos hL])
      exact hz (abs_eq_zero.mp (by simpa [hezero] using hn.symm))
  have hcompact : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨c, hc₀, hmin⟩ := hcompact.exists_forall_le' hc hpos
  refine ⟨c, hc₀, ?_⟩
  intro t ht r hr d hd
  calc
    c * |d| ≤ ‖V (t, r, d)‖ * |d| :=
      mul_le_mul_of_nonneg_right (hmin (t, r, d) ⟨ht, hr, hd⟩) (abs_nonneg _)
    _ = ‖γ t (r + d) - γ t r‖ := by
      rw [chord_eq_average hγ ht r d, norm_smul, Real.norm_eq_abs]
      exact mul_comm _ _

/-- Chords uniformly dominate the distance of their parameters on the circle. -/
theorem IsEmbeddedFamily.chordArc (hγ : IsEmbeddedFamily L T γ) (hL : 0 < L) (hT : 0 < T) :
    ∃ c > 0, ∀ t ∈ Icc 0 T, ∀ s s' : ℝ,
      c * ‖((s - s' : ℝ) : AddCircle L)‖ ≤ ‖γ t s - γ t s'‖ := by
  obtain ⟨c, hc, hbound⟩ := chord_bound_on_representatives hγ hL hT
  refine ⟨c, hc, ?_⟩
  intro t ht s s'
  obtain ⟨r, hr, her⟩ := period_representative hL s'
  let n := round (L⁻¹ * (s - s'))
  let d := s - s' - (n : ℝ) * L
  have hn : ‖((s - s' : ℝ) : AddCircle L)‖ = |d| := AddCircle.norm_eq L
  have hd : d ∈ Icc (-(L / 2)) (L / 2) := by
    apply abs_le.mp
    rw [← hn]
    simpa [abs_of_pos hL] using
      (AddCircle.norm_le_half_period (x := ((s - s' : ℝ) : AddCircle L)) L hL.ne')
  have hcoe : (d : AddCircle L) = ((s - s' : ℝ) : AddCircle L) := by
    dsimp [d]
    simp only [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  have hcor : ((r + d : ℝ) : AddCircle L) = (s : AddCircle L) := by
    rw [AddCircle.coe_add, her, hcoe, AddCircle.coe_sub]
    abel
  have h₁ : γ t (r + d) = γ t s := periodic_eq_of_coe_eq (hγ.periodic t ht) hcor
  have h₂ : γ t r = γ t s' := periodic_eq_of_coe_eq (hγ.periodic t ht) her
  rw [hn, ← h₁, ← h₂]
  exact hbound t ht r (Ico_subset_Icc_self hr) d hd

end GPFilament.Prelim
