/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleWaveTime
public import GPFilament.Approximation.TubeCutoff
public import GPFilament.Approximation.NextWaveGluing

/-! # Cutoffs for the near and far parts of a cycle -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.CycleWave

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ

abbrev Exterior (Γ : ℝ → ℝ → ℝ³) (c r : ℝ) (x : ℝ³) (τ : ℝ) : Prop :=
  ∀ s, r ≤ ‖x - Γ s (c*τ)‖

abbrev StrictExterior (Γ : ℝ → ℝ → ℝ³) (c r : ℝ) (x : ℝ³) (τ : ℝ) : Prop :=
  ∀ s, r < ‖x - Γ s (c*τ)‖

def cycleBall (M : ℕ → ℝ) (r : ℝ) : ℝ := |M 0| + r + 1

theorem cycleBall_pos (M : ℕ → ℝ) {r : ℝ} (hr : 0 < r) : 0 < cycleBall M r := by
  unfold cycleBall
  positivity

theorem strict_exterior_germ {L c T r : ℝ} (hL : 0 < L) (hc : 0 < c)
    {Γ : ℝ → ℝ → ℝ³} (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)))
    (hp : ∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hx : StrictExterior Γ c r x τ) :
    ∀ᶠ q in 𝓝[slab T] (x,τ), StrictExterior Γ c r q.1 q.2 := by
  obtain ⟨O,hO,hxO,hsep⟩ := TubeCutoff.separated_neighborhood hL hΓ hp
    (p := (x,c*τ)) (FarResidual.mul_mem hc hτ) hx
  let J (q : Q) := (q.1,c*q.2)
  have hJ : Continuous J := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hO' : ∀ᶠ q in 𝓝[slab T] (x,τ), J q ∈ O :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hJ.continuousAt.eventually (hO.mem_nhds hxO))
  filter_upwards [self_mem_nhdsWithin,hO'] with q hq hqO
  exact hsep (J q) ⟨⟨mem_univ _,FarResidual.mul_mem hc hq.2⟩,hqO⟩

/-- Extending the values by clamping the time keeps the topological support in the moving tube on the slab. -/
theorem clamped_support {L c T r : ℝ} (hL : 0 < L) (hc : 0 < c) (hT : 0 < T)
    {Γ : ℝ → ℝ → ℝ³} (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)))
    (hp : ∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) {u : Field}
    (hu : ∀ t ∈ Icc 0 (c*T), ∀ y, (∀ s, r ≤ ‖y - Γ s t‖) → u y t = 0)
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hx : (x,τ) ∈ tsupport (uncurry fun y t ↦ u y (c*(Set.projIcc 0 T hT.le t : ℝ)))) :
    ∃ s, ‖x - Γ s (c*τ)‖ ≤ r := by
  by_contra! h
  obtain ⟨O,hO,hxO,hsep⟩ := TubeCutoff.separated_neighborhood hL hΓ hp
    (p := (x,c*τ)) (FarResidual.mul_mem hc hτ) h
  let J (q : Q) : Q := (q.1,c*(Set.projIcc 0 T hT.le q.2 : ℝ))
  have hJ : Continuous J := continuous_fst.prodMk
    (continuous_const.mul ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_snd))
  have hval : J (x,τ) = (x,c*τ) := by simp [J,Set.projIcc_of_mem hT.le hτ]
  have hJτ : J (x,τ) ∈ O := hval ▸ hxO
  have he : (uncurry fun y t ↦ u y (c*(Set.projIcc 0 T hT.le t : ℝ))) =ᶠ[𝓝 (x,τ)] fun _ ↦ 0 := by
    filter_upwards [hJ.continuousAt.eventually (hO.mem_nhds hJτ)] with q hq
    have hj : (J q).2 ∈ Icc 0 (c*T) :=
      FarResidual.mul_mem hc (Set.projIcc 0 T hT.le q.2).property
    exact hu _ hj _ (fun s ↦ (hsep (J q) ⟨⟨mem_univ _,hj⟩,hq⟩ s).le)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

theorem axis_bound {L c T m₀ : ℝ} {M : ℕ → ℝ} {n : ℕ} {lam : ℝ → ℝ} {Γ f₁ f₂ : ℝ → ℝ → ℝ³}
    (hF : IsTubeFamily L n M m₀ (Icc 0 (c*T)) lam Γ f₁ f₂) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (c*T)) :
    ‖Γ s t‖ ≤ |M 0| := by
  simpa only [norm_iteratedFDerivWithin_zero,uncurry_apply_pair] using
    (hF.curve.bound 0 (Nat.zero_le n) (s,t) ⟨mem_univ _,ht⟩).trans (le_abs_self _)

structure Cutoffs (Γ : ℝ → ℝ → ℝ³) (c T ϱ R : ℝ) (N : ℕ) (B : ℝ) (χ ζ : Field) : Prop where
  near_smooth : Smooth T χ
  far_smooth : Smooth T ζ
  near_bound : HasSlabBound T N B χ
  far_bound : HasSlabBound T N B ζ
  far_rate : HasSlabBound T N (c*B) (slabRate T ζ)
  support : ∀ x, ∀ τ ∈ Icc 0 T, (x,τ) ∈ tsupport (uncurry χ) →
    ‖x‖ ≤ R ∧ ∃ s, ‖x-Γ s (c*τ)‖ ≤ ϱ
  near_one : ∀ x, ∀ τ ∈ Icc 0 T, χ x τ ≠ 1 → StrictExterior Γ c (7/8*ϱ) x τ
  far_zero : ∀ x, ∀ τ ∈ Icc 0 T, ζ x τ ≠ 0 → StrictExterior Γ c (91/120*ϱ) x τ
  far_one : ∀ x, ∀ τ ∈ Icc 0 T, Exterior Γ c (13/15*ϱ) x τ → ζ x τ = 1
  far_ball : ∀ x, ∀ τ ∈ Icc 0 T, R ≤ ‖x‖ → ζ x τ = 1

set_option maxHeartbeats 600000 in
/-- Uniform cutoffs at fixed radii, with the time derivative gaining the physical time scale. -/
theorem moving_cutoffs {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ d → ∀ N : ℕ, ∃ B ≥ 1,
      ∀ {c T : ℝ} {lam : ℝ → ℝ} {Γ f₁ f₂ : ℝ → ℝ → ℝ³}, 0 < c → c ≤ 1 → 0 < T →
      IsTubeFamily L ((N+1)+3) M m₀ (Icc 0 (c*T)) lam Γ f₁ f₂ →
      ∃ χ ζ, Cutoffs Γ c T ϱ (cycleBall M ϱ) N B χ ζ := by
  obtain ⟨d,hd,hcut⟩ := tube_cutoff (P := ℝ) hL hm M
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro ϱ hϱ hϱd N
  obtain ⟨C,hC⟩ := hcut (N+1)
  let r := 13/15*ϱ
  have hr : 0 < r := by dsimp [r]; positivity
  have hrϱ : r ≤ ϱ := by dsimp [r]; linarith
  have hϱ₁ : ϱ ≤ 1 := hϱd.trans (min_le_right _ _)
  let B₀ := |C| *(r^(N+1))⁻¹
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  let B := 1+B₀
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro c T lam Γ f₁ f₂ hc hc₁ hT hF
  have hTd := mul_pos hc hT
  have hdϱ : ϱ ≤ d := hϱd.trans (min_le_left _ _)
  have hU := uniqueDiffOn_Icc hTd
  obtain ⟨u,hu,_,huval,hub⟩ := hC hϱ hdϱ (convex_Icc 0 (c*T)) hU hF
  obtain ⟨w,hw,_,hwval,hwb⟩ := hC hr (hrϱ.trans hdϱ) (convex_Icc 0 (c*T)) hU hF
  have hbound {a : ℝ} (ha : r ≤ a) {f : Field}
      (hf : ∀ k ≤ N+1, ∀ x t, t ∈ Icc 0 (c*T) → jet (c*T) f k x t ≤ C*(a^k)⁻¹) :
      HasSlabBound (c*T) (N+1) B₀ f := by
    refine ⟨hB₀,fun k hk x t ht ↦ (hf k hk x t ht).trans ?_⟩
    have ha₀ : 0 < a := hr.trans_le ha
    unfold B₀
    apply mul_le_mul (le_abs_self C) _ (inv_nonneg.mpr (pow_nonneg ha₀.le _)) (abs_nonneg _)
    apply inv_anti₀ (pow_pos hr _)
    exact (pow_le_pow_of_le_one hr.le (hrϱ.trans hϱ₁) hk).trans (pow_le_pow_left₀ hr.le ha _)
  let χ (x : ℝ³) (t : ℝ) := u x (c*(Set.projIcc 0 T hT.le t : ℝ))
  let ζ : Field := 1 - pullTime c w
  have hχ (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : χ x t = pullTime c u x t := by
    simp [χ,Set.projIcc_of_mem hT.le ht]
  have hχs : Smooth T χ := smooth_congr (pull_smooth hc hu) hχ
  have hχb := (pull_bounds hT hc hc₁ hu (hbound hrϱ hub)).1
  have hζs : Smooth T ζ := contDiffOn_const.sub (pull_smooth hc hw)
  have hwb' := pull_bounds hT hc hc₁ hw (hbound le_rfl hwb)
  have huw := weighted_of_slab (pull_smooth hc hw) hwb'.1
  have hζb : HasSlabBound T N B ζ := (NextWave.bounded_sub hT (NextWave.bounded_one N) huw).slabBound
  have hζr : HasSlabBound T N (c*B) (slabRate T ζ) := by
    have hW := weighted_of_slab (smooth_rate hT huw.1) hwb'.2
    have hN := weighted_scale hT (-1) hW
    have hh : FarSource.Bounded T N (|(-1:ℝ)| *(c*B₀)) (slabRate T ζ) := by
      apply hN.congr
      intro x t ht
      have hJ := ((FarResidual.time_slice huw.1 x).differentiableOn (by simp) _ ht).hasDerivWithinAt
      have hd' := ((hasDerivWithinAt_const t (Icc 0 T) (1:ℝ)).sub hJ).derivWithin (uniqueDiffOn_Icc hT _ ht)
      change slabRate T ζ x t = _ at hd'
      simpa only [Pi.sub_apply,Pi.one_apply,zero_sub,Pi.smul_apply,smul_eq_mul,neg_one_mul,slabRate] using hd'
    exact (hh.mono le_rfl (by dsimp [B]; rw [abs_neg,abs_one,one_mul]; nlinarith) (fun _ ↦ zero_le_one)).slabBound
  refine ⟨χ,ζ,⟨hχs,hζs,?_,hζb,hζr,?_,?_,?_,?_,?_⟩⟩
  · exact (((weighted_of_slab (pull_smooth hc hu) hχb).congr hχ).mono le_rfl
      (le_add_of_nonneg_left zero_le_one) (fun _ ↦ zero_le_one)).slabBound
  · intro x τ ht hx
    obtain ⟨s,hs⟩ := clamped_support hL hc hT hF.curve.smooth (fun t ht ↦ (hF.periodic t ht).1)
      (fun t ht x ↦ (huval t ht x).2.1) ht hx
    have hn := norm_add_le (x-Γ s (c*τ)) (Γ s (c*τ))
    rw [sub_add_cancel] at hn
    exact ⟨hn.trans (by unfold cycleBall; linarith [axis_bound hF s (FarResidual.mul_mem hc ht)]),s,hs⟩
  · intro x τ ht h s
    exact lt_of_not_ge (fun hs ↦ h ((hχ x τ ht).trans ((huval _ (FarResidual.mul_mem hc ht) x).2.2 s hs)))
  · intro x τ ht h s
    apply lt_of_not_ge
    intro hs
    have hw1 := (hwval _ (FarResidual.mul_mem hc ht) x).2.2 s
      (show ‖x-Γ s (c*τ)‖ ≤ 7/8*r by dsimp only [r]; linarith)
    exact h (show 1 - w x (c*τ) = 0 by rw [hw1,sub_self])
  · intro x τ ht h
    exact sub_eq_self.mpr ((hwval _ (FarResidual.mul_mem hc ht) x).2.1 h)
  · intro x τ ht hx
    apply sub_eq_self.mpr
    apply (hwval _ (FarResidual.mul_mem hc ht) x).2.1
    intro s
    have H := norm_sub_norm_le x (Γ s (c*τ))
    unfold cycleBall at hx
    linarith [axis_bound hF s (FarResidual.mul_mem hc ht)]

end GPFilament.CycleWave
