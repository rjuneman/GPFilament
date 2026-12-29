/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Flow
import GPFilament.Geometry.ChordArc

/-!
# Uniform tube radii (node G2)

A smooth family of embedded closed curves has a tube radius that is uniform in time. Every smaller positive number is
also a tube radius, and the same radii work for every closed curve that is close to a curve of the family in `C²`.

The proof is direct. The nearest point of the curve satisfies the orthogonality condition. If two points `s` and
`s + d` satisfy it, then `d` is small by the chord–arc bound, and `u ↦ ⟨x - γ(u), γ'(u)⟩` is strictly decreasing
between them, because its derivative is `-|γ'|² + ⟨x - γ, γ''⟩`.
-/

@[expose] public section

open Set Function Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- `ρ` is a tube radius for the closed curve `c`: every point within distance `ρ` of `c` is `c(s) + v` for exactly
one `s ∈ 𝕋_L`, with `|v| < ρ` and `v` orthogonal to `c'(s)`. -/
def IsTubeRadius (L : ℝ) (c : ℝ → ℝ³) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ x : ℝ³, Metric.infDist x (range c) < ρ →
    ∃! s : ℝ, s ∈ Ico 0 L ∧ ‖x - c s‖ < ρ ∧ ⟪x - c s, deriv c s⟫_ℝ = 0

/-- A uniform tube radius is a tube radius at every time. -/
theorem isUniformTubeRadius_iff {L T : ℝ} (hT : 0 ≤ T) {γ : ℝ → ℝ → ℝ³} {ρ : ℝ} :
    IsUniformTubeRadius L T γ ρ ↔ ∀ t ∈ Icc 0 T, IsTubeRadius L (γ · t) ρ :=
  ⟨fun h t ht ↦ ⟨h.1, h.2 t ht⟩, fun h ↦ ⟨(h 0 ⟨le_rfl, hT⟩).1, fun t ht ↦ (h t ht).2⟩⟩

/-- Every smaller positive number is a tube radius too. -/
theorem IsTubeRadius.mono {L : ℝ} {c : ℝ → ℝ³} {ρ ρ' : ℝ} (h : IsTubeRadius L c ρ) (h0 : 0 < ρ') (hle : ρ' ≤ ρ)
    (hL : 0 < L) (hc : ContDiff ℝ 1 c) (hp : Periodic c L) : IsTubeRadius L c ρ' := by
  refine ⟨h0, fun x hx ↦ ?_⟩
  obtain ⟨s, ⟨hs, _, ho⟩, hu⟩ := h.2 x (hx.trans_le hle)
  -- a nearest point is at distance less than `ρ'`, and it is a foot of a perpendicular
  have hcpt : IsCompact (range c) := by
    rw [← hp.image_Icc hL 0]; exact isCompact_Icc.image hc.continuous
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hcpt.exists_infDist_eq_dist (range_nonempty c) x
  obtain ⟨b, hb, hab⟩ := hp.exists_mem_Ico₀ hL a
  have hdist : ‖x - c b‖ < ρ' := by rw [← hab, ← dist_eq_norm, ← ha]; exact hx
  have hd : HasDerivAt c (deriv c b) b := (hc.differentiable (by norm_num) b).hasDerivAt
  have hmin : IsLocalMin (fun u ↦ ‖x - c u‖ ^ 2) b := Filter.Eventually.of_forall fun u ↦ by
    have : ‖x - c b‖ ≤ ‖x - c u‖ := by
      rw [← hab, ← dist_eq_norm, ← dist_eq_norm, ← ha]; exact Metric.infDist_le_dist_of_mem (mem_range_self u)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h2 := hmin.hasDerivAt_eq_zero ((hd.const_sub x).norm_sq)
  have ho' : ⟪x - c b, deriv c b⟫_ℝ = 0 := by
    rw [inner_neg_right] at h2; linarith
  have hbs : b = s := hu b ⟨hb, hdist.trans_le hle, ho'⟩
  exact ⟨b, ⟨hb, hdist, ho'⟩, fun u hu' ↦ (hu u ⟨hu'.1, hu'.2.1.trans_le hle, hu'.2.2⟩).trans hbs.symm⟩

private theorem exists_rep {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∃ r ∈ Ico 0 L, (r : AddCircle L) = (s : AddCircle L) := by
  have : Fact (0 < L) := ⟨hL⟩
  exact ⟨AddCircle.equivIco L 0 s, by simpa only [zero_add] using (AddCircle.equivIco L 0 s).2,
    AddCircle.coe_equivIco⟩

private theorem exists_short (L s a : ℝ) :
    ∃ d : ℝ, ((a + d : ℝ) : AddCircle L) = (s : AddCircle L) ∧
      |d| = ‖((s - a : ℝ) : AddCircle L)‖ := by
  refine ⟨s - a - (round (L⁻¹ * (s - a)) : ℝ) * L, ?_, (AddCircle.norm_eq L).symm⟩
  rw [show a + (s - a - (round (L⁻¹ * (s - a)) : ℝ) * L) =
    s - (round (L⁻¹ * (s - a)) : ℤ) • L by rw [zsmul_eq_mul]; ring, AddCircle.coe_sub,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

private theorem periodic_deriv {f : ℝ → ℝ³} {L : ℝ} (hf : Periodic f L) : Periodic (deriv f) L :=
  fun s ↦ (deriv_comp_add_const f L s).symm.trans (congrArg (fun g ↦ deriv g s) (funext hf))

/-- A tube radius from bounds on the speed, the second derivative and the chords. -/
theorem isTubeRadius_of_bounds {L m B M c₀ ρ : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ 2 c)
    (hp : Periodic c L) (hm : 0 < m) (hmc : ∀ s, m ≤ ‖deriv c s‖) (hB : ∀ s, ‖deriv c s‖ ≤ B)
    (hM : ∀ s, ‖deriv (deriv c) s‖ ≤ M) (hc₀ : 0 < c₀)
    (hch : ∀ s s' : ℝ, c₀ * ‖((s - s' : ℝ) : AddCircle L)‖ ≤ ‖c s - c s'‖) (hρ : 0 < ρ)
    (hsmall : (ρ + B * (2 * ρ / c₀)) * M < m ^ 2) : IsTubeRadius L c ρ := by
  have hd (u : ℝ) : HasDerivAt c (deriv c u) u := (hc.differentiable (by norm_num) u).hasDerivAt
  have hc' : ContDiff ℝ 1 (deriv c) := by
    have h2 : ContDiff ℝ (1 + 1) c := by simpa [one_add_one_eq_two] using hc
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  have hd' (u : ℝ) : HasDerivAt (deriv c) (deriv (deriv c) u) u :=
    (hc'.differentiable (by norm_num) u).hasDerivAt
  have val {a b : ℝ} (e : (a : AddCircle L) = (b : AddCircle L)) : c a = c b := congrArg hp.lift e
  have val' {a b : ℝ} (e : (a : AddCircle L) = (b : AddCircle L)) : deriv c a = deriv c b :=
    congrArg (periodic_deriv hp).lift e
  refine ⟨hρ, fun x hx ↦ ?_⟩
  -- the function whose zeros are the feet of the perpendiculars from `x`
  let g (u : ℝ) : ℝ := ⟪x - c u, deriv c u⟫_ℝ
  have hg (u : ℝ) : HasDerivAt g (⟪x - c u, deriv (deriv c) u⟫_ℝ - ‖deriv c u‖ ^ 2) u := by
    have h := ((hd u).const_sub x).inner ℝ (hd' u)
    rwa [inner_neg_left, real_inner_self_eq_norm_sq, ← sub_eq_add_neg] at h
  obtain ⟨-, ⟨s₀, rfl⟩, hs₀⟩ := (Metric.infDist_lt_iff (range_nonempty c)).1 hx
  rw [dist_eq_norm] at hs₀
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- a nearest point
    have hF : Continuous fun s ↦ ‖x - c s‖ ^ 2 := (continuous_const.sub hc.continuous).norm.pow 2
    obtain ⟨s, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hL.le) hF.continuousOn
    have hall (u : ℝ) : ‖x - c s‖ ^ 2 ≤ ‖x - c u‖ ^ 2 := by
      obtain ⟨r, hr, e⟩ := exists_rep hL u
      rw [← val e]
      exact hmin (Ico_subset_Icc_self hr)
    obtain ⟨r, hr, e⟩ := exists_rep hL s
    refine ⟨r, hr, ?_, ?_⟩
    · rw [val e]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hall s₀)
        |>.trans_lt hs₀
    · rw [val e, val' e]
      have h1 : HasDerivAt (fun u ↦ ‖x - c u‖ ^ 2) (2 * ⟪x - c s, -deriv c s⟫_ℝ) s :=
        ((hd s).const_sub x).norm_sq
      have h2 := (isMinOn_univ_iff.2 hall).isLocalMin univ_mem |>.hasDerivAt_eq_zero h1
      rw [inner_neg_right] at h2
      linarith
  · rintro s s' ⟨hs, hsρ, hs0⟩ ⟨hs', hsρ', hs0'⟩
    obtain ⟨d, hd1, hd2⟩ := exists_short L s' s
    have hdρ : |d| ≤ 2 * ρ / c₀ := by
      rw [hd2, le_div_iff₀ hc₀, mul_comm]
      refine (hch s' s).trans ?_
      rw [show c s' - c s = (x - c s) - (x - c s') by abel]
      linarith [norm_sub_le (x - c s) (x - c s')]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hneg (u : ℝ) (hu : |u - s| ≤ |d|) :
        ⟪x - c u, deriv (deriv c) u⟫_ℝ - ‖deriv c u‖ ^ 2 < 0 := by
      have h1 : ‖c u - c s‖ ≤ B * |u - s| := by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun v _ ↦ (hd v).hasDerivWithinAt) (fun v _ ↦ hB v) (mem_univ s) (mem_univ u)
      have h2 : ‖x - c u‖ ≤ ρ + B * (2 * ρ / c₀) := by
        rw [show x - c u = (x - c s) - (c u - c s) by abel]
        refine (norm_sub_le _ _).trans (add_le_add hsρ.le (h1.trans ?_))
        exact mul_le_mul_of_nonneg_left (hu.trans hdρ) hB0
      have h3 : ⟪x - c u, deriv (deriv c) u⟫_ℝ ≤ (ρ + B * (2 * ρ / c₀)) * M :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul h2 (hM u) (norm_nonneg _) ((norm_nonneg _).trans h2))
      have h4 : m ^ 2 ≤ ‖deriv c u‖ ^ 2 := pow_le_pow_left₀ hm.le (hmc u) 2
      linarith
    have hgd : g (s + d) = 0 := by
      change ⟪x - c (s + d), deriv c (s + d)⟫_ℝ = 0
      rw [val hd1, val' hd1, hs0']
    have h0 : d = 0 := by
      by_contra hne
      have hcg : Continuous g := continuous_iff_continuousAt.2 fun u ↦ (hg u).continuousAt
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero (show s + d < s by linarith)
          hcg.continuousOn (hgd.trans hs0.symm) fun u _ ↦ hg u
        refine (hneg u ?_).ne hu0
        rw [abs_le, abs_of_neg h]
        constructor <;> linarith [hu.1, hu.2]
      · obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero (show s < s + d by linarith)
          hcg.continuousOn (hs0.trans hgd.symm) fun u _ ↦ hg u
        refine (hneg u ?_).ne hu0
        rw [abs_le, abs_of_pos h]
        constructor <;> linarith [hu.1, hu.2]
    rw [h0, add_zero] at hd1
    have : Fact (0 < L) := ⟨hL⟩
    exact (AddCircle.injOn_coe_Ico L 0) (by simpa using hs) (by simpa using hs') hd1

private theorem exists_bound {F : ℝ → ℝ → ℝ³} {L T : ℝ} (hL : 0 < L)
    (hF : ContinuousOn (uncurry F) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, Periodic (F · t) L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ s, ‖F s t‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF.mono (prod_mono_left (subset_univ (Icc 0 L))))
  refine ⟨max K 0, le_max_right _ _, fun t ht s ↦ ?_⟩
  obtain ⟨a, ha, e⟩ := exists_rep hL s
  rw [← show F a t = F s t from congrArg (hper t ht).lift e]
  exact (hK (a, t) ⟨Ico_subset_Icc_self ha, ht⟩).trans (le_max_left _ _)

/-- **Node G2.** A smooth family of embedded closed curves has tube radii that are uniform in time and stable: there
are `r > 0` and `δ > 0` such that every `0 < ρ ≤ r` is a tube radius of every closed `C²` curve whose first two
derivatives are within `δ` of those of a curve of the family. -/
theorem uniform_tube {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) :
    ∃ r > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ c : ℝ → ℝ³, ContDiff ℝ 2 c → Periodic c L →
      (∀ s, ‖deriv c s - deriv (γ · t) s‖ ≤ δ) →
      (∀ s, ‖deriv (deriv c) s - deriv (deriv (γ · t)) s‖ ≤ δ) →
      ∀ ρ ∈ Ioc 0 r, IsTubeRadius L c ρ := by
  obtain ⟨m, hm, hm'⟩ := h.toTimeFirst.exists_speed_bound hL hT
  obtain ⟨c₀, hc₀, hch⟩ := h.toTimeFirst.chordArc hL hT
  have h1 := contDiffOn_deriv hT h.smooth
  obtain ⟨B, hB0, hB⟩ := exists_bound hL h1.continuousOn fun t ht ↦ periodic_deriv (h.periodic t ht)
  obtain ⟨M, hM0, hM⟩ := exists_bound hL (contDiffOn_deriv hT h1).continuousOn
    fun t ht ↦ periodic_deriv (periodic_deriv (h.periodic t ht))
  let δ := min (m / 2) (c₀ / 2)
  have hδ : 0 < δ := by positivity
  let A := (1 + (B + δ) * (2 / (c₀ / 2))) * (M + δ)
  have hA : 0 < A := by positivity
  refine ⟨(m / 2) ^ 2 / (2 * A), by positivity, δ, hδ, fun t ht c hc hp hc1 hc2 ρ hρ ↦ ?_⟩
  have hsl : ContDiff ℝ ∞ (γ · t) := contDiff_slice h.smooth ht
  refine isTubeRadius_of_bounds (m := m / 2) (B := B + δ) (M := M + δ) (c₀ := c₀ / 2) hL hc hp
    (by positivity) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (by positivity) (fun s s' ↦ ?_) hρ.1 ?_
  · have h3 := norm_sub_norm_le (deriv (γ · t) s) (deriv c s)
    rw [norm_sub_rev] at h3
    linarith [hm' t ht s, hc1 s, min_le_left (m / 2) (c₀ / 2)]
  · linarith [norm_sub_norm_le (deriv c s) (deriv (γ · t) s), hc1 s, hB t ht s]
  · linarith [norm_sub_norm_le (deriv (deriv c) s) (deriv (deriv (γ · t)) s), hc2 s, hM t ht s]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (Prelim.chordArc_of_close hL (contDiff_infty.1 hsl 1)
        (hc.of_le (by norm_num)) (h.periodic t ht) hp hc1 (hch t ht) s s')
    linarith [min_le_right (m / 2) (c₀ / 2)]
  · calc (ρ + (B + δ) * (2 * ρ / (c₀ / 2))) * (M + δ) = ρ * A := by simp only [A]; ring
      _ ≤ (m / 2) ^ 2 / (2 * A) * A := mul_le_mul_of_nonneg_right hρ.2 hA.le
      _ = (m / 2) ^ 2 / 2 := by field_simp
      _ < (m / 2) ^ 2 := by linarith [show 0 < (m / 2) ^ 2 by positivity]

/-- A smooth family of embedded closed curves has a uniform tube radius, and every smaller positive number is one. -/
theorem IsEmbeddedFamily.exists_isUniformTubeRadius {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {γ : ℝ → ℝ → ℝ³} (h : IsEmbeddedFamily L T γ) :
    ∃ r > 0, ∀ ρ ∈ Ioc 0 r, IsUniformTubeRadius L T γ ρ := by
  obtain ⟨r, hr, δ, hδ, H⟩ := uniform_tube hL hT h
  refine ⟨r, hr, fun ρ hρ ↦ (isUniformTubeRadius_iff hT.le).2 fun t ht ↦ ?_⟩
  exact H t ht _ (contDiff_infty.1 (contDiff_slice h.smooth ht) 2) (h.periodic t ht)
    (fun s ↦ by simpa using hδ.le) (fun s ↦ by simpa using hδ.le) ρ hρ

end GPFilament

end
