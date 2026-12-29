/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FarFieldJets

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament

open FarField PhaseKernel SolidAngle

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace FarField

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem scaled_remainder {L ϱ μ : ℝ} (_hL : 0 < L) (hϱ : 0 < ϱ)
    (hμ : 0 < μ) (hμ' : μ ≤ (2*ϱ)⁻¹) {c : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hb : ∀ s, ‖c s‖ ≤ ϱ) {x : ℝ³}
    (hx : μ • x ∈ annulus) :
    farPhase L c x - phaseDipole L c x =
      μ^3 * ∫ s in (0:ℝ)..L, remModel (μ • x, μ, c s, deriv c s) := by
  let f (s : ℝ) : Data := (μ • x, μ, c s, deriv c s)
  have hD (s : ℝ) : f s ∈ domain := by
    change ‖μ • c s‖ < ‖μ • x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    calc
      _ ≤ (2*ϱ)⁻¹ * ϱ := mul_le_mul hμ' (hb s) (norm_nonneg _) (by positivity)
      _ = 1/2 := by field_simp
      _ < _ := (by norm_num : (1/2:ℝ) < 3/4).trans hx.1
  have hf : Continuous f := continuous_const.prodMk (continuous_const.prodMk
    (hc.continuous.prodMk (hc.continuous_deriv (by simp))))
  have hcont {G : Data → ℝ} (hG : ContDiffOn ℝ ∞ G domain) : Continuous (G ∘ f) :=
    continuousOn_univ.mp (hG.continuousOn.comp hf.continuousOn (fun s _ ↦ hD s))
  have hi := (hcont model_smooth).intervalIntegrable (μ := volume) (0:ℝ) L
  have hj := (hcont dipModel_smooth).intervalIntegrable (μ := volume) (0:ℝ) L
  rw [phase_scaled hμ, dip_scaled hμ L c hc]
  change μ^2 * (∫ s in (0:ℝ)..L, (model ∘ f) s) - μ^2 * (∫ s in (0:ℝ)..L, (dipModel ∘ f) s) = _
  rw [← mul_sub, ← intervalIntegral.integral_sub hi hj]
  have hE : (fun s ↦ (model ∘ f) s - (dipModel ∘ f) s) = fun s ↦ μ * remModel (f s) :=
    funext (fun s ↦ model_sub_eq (hD s))
  rw [hE, intervalIntegral.integral_const_mul, ← mul_assoc]
  ring

private theorem scale_iterated {W : Set ℝ³} (hW : IsOpen W) {g : ℝ³ → ℝ}
    (hg : ContDiffOn ℝ ∞ g W) {x : ℝ³} {μ : ℝ} (hx : μ • x ∈ W) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z ↦ g (μ • z)) x = μ^k • iteratedFDeriv ℝ k g (μ • x) := by
  let A := (μ • ContinuousLinearMap.id ℝ ℝ³).toContinuousAffineMap
  let U := A ⁻¹' W
  have hU : IsOpen U := hW.preimage A.continuous
  have hx' : x ∈ U := hx
  have hAx : A x ∈ W := hx
  have H := affine_iterated (n := k) A hW.uniqueDiffOn hU.uniqueDiffOn
    (mapsTo_preimage _ _) hx' (hg.of_le (by simp))
  rw [iteratedFDerivWithin_of_isOpen k hU hx', iteratedFDerivWithin_of_isOpen k hW hAx] at H
  rw [show (fun z ↦ g (μ • z)) = g ∘ A from rfl, H]
  apply ContinuousMultilinearMap.ext
  intro w
  change (iteratedFDeriv ℝ k g (μ • x)) (fun i ↦ μ • w i) =
    μ^k • (iteratedFDeriv ℝ k g (μ • x)) w
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ k g (μ • x)).map_smul_univ (fun _ ↦ μ) w

theorem scaled_bound {K : Set P} (hu : UniqueDiffOn ℝ K) {v : P} (hv : v ∈ K) {x : ℝ³}
    {μ : ℝ} (hμ : 0 < μ) (hx : μ • x ∈ annulus) {N n k j : ℕ} (hnk : n+k ≤ N)
    {G : P × ℝ³ → ℝ} {C : ℝ} (hG : JetBound N (K ×ˢ annulus) G C) {f : P → ℝ³ → ℝ}
    (he : ∀ u ∈ K, ∀ y, μ • y ∈ annulus → f u y = μ^j * G (u,μ • y)) :
    ‖iteratedFDerivWithin ℝ n (fun u ↦ iteratedFDeriv ℝ k (f u) x) K v‖ ≤ C * μ^(j+k) := by
  let R (u : P) := iteratedFDeriv ℝ k (fun y ↦ G (u,y)) (μ • x)
  have hR : ContDiffOn ℝ ∞ R K := partial_iterated_smooth hu annulus_open hx hG.smooth k
  have hE : EqOn (fun u ↦ iteratedFDeriv ℝ k (f u) x) (μ^(j+k) • R) K := by
    intro u hu'
    let φ (y : ℝ³) := μ • y
    let U := φ ⁻¹' annulus
    have hc : ContDiff ℝ ∞ φ := contDiff_const_smul μ
    have hU : IsOpen U := annulus_open.preimage hc.continuous
    have hxU : x ∈ U := hx
    have hq : f u =ᶠ[𝓝 x] fun y ↦ μ^j • G (u, μ • y) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact he u hu' y hy
    have hg : ContDiffOn ℝ ∞ (fun y ↦ G (u,y)) annulus :=
      hG.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy ↦ ⟨hu',hy⟩)
    have hgs : ContDiffOn ℝ ∞ (fun y ↦ G (u,μ • y)) U := hg.comp hc.contDiffOn (mapsTo_preimage _ _)
    have hgs' : ContDiffAt ℝ k (fun y ↦ G (u,μ • y)) x :=
      (hgs.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)
    change iteratedFDeriv ℝ k (f u) x = μ^(j+k) • R u
    rw [(hq.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_const_smul_apply' hgs',
      scale_iterated annulus_open hg hx]
    simp [R, pow_add, smul_smul]
  rw [hE.iteratedFDerivWithin n hv,
    iteratedFDerivWithin_const_smul_apply ((hR.of_le (by simp)) v hv) hu hv,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hμ.le _)]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left
    ((mixed_iterated_bound hu annulus_open hv hx hG.smooth n k).trans
      (hG.bound (n+k) hnk (v,μ • x) ⟨hv,hx⟩)) (pow_nonneg hμ.le _)

end FarField

set_option maxHeartbeats 1000000 in
/-- I6 (Lemma 5.4): far from the curves the phase is the dipole of the vector area up to `O(|x|⁻³)`, with all derivatives, uniformly for bounded
families. -/
theorem far_field {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (M : ℕ → ℝ) (N : ℕ) :
    ∃ C, ∀ {K : Set P} {γ : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → IsBoundedFamily (N + 2) M K γ → (∀ v ∈ K, Periodic (γ · v) L) →
      (∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) → ∀ n k, n + k ≤ N → ∀ v ∈ K, ∀ x : ℝ³, 2 * ϱ ≤ ‖x‖ →
        ‖iteratedFDerivWithin ℝ n (fun v ↦ iteratedFDeriv ℝ k (farPhase L (γ · v) - phaseDipole L (γ · v)) x) K v‖ ≤ C * ‖x‖ ^ (-3 - k : ℤ) ∧
        ‖iteratedFDerivWithin ℝ n (fun v ↦ iteratedFDeriv ℝ k (phaseDipole L (γ · v)) x) K v‖ ≤ C * ‖x‖ ^ (-2 - k : ℤ) := by
  obtain ⟨Cr,hCr,hr⟩ := integrated_bound (P := P) hL hϱ M N remModel_smooth
  obtain ⟨Cd,hCd,hd⟩ := integrated_bound (P := P) hL hϱ M N dipModel_smooth
  refine ⟨max Cr Cd,?_⟩
  intro K γ hc hu hf _hp hb n k hnk v hv x hx
  have hx₀ : 0 < ‖x‖ := (mul_pos (by norm_num) hϱ).trans_le hx
  let μ := ‖x‖⁻¹
  have hμ : 0 < μ := inv_pos.mpr hx₀
  have hμ' : μ ≤ (2*ϱ)⁻¹ := inv_anti₀ (mul_pos (by norm_num) hϱ) hx
  have hx' : μ • x ∈ annulus := by
    have H := direction_unit (norm_pos_iff.mp hx₀)
    change ‖μ • x‖ = 1 at H
    change (3/4:ℝ) < ‖μ • x‖ ∧ ‖μ • x‖ < 5/4
    rw [H]
    norm_num
  have hR := scaled_bound hu hv hμ hx' hnk (j := 3)
    (hr hc hu hf hb μ ⟨hμ.le,hμ'⟩)
    (f := fun u ↦ farPhase L (γ · u) - phaseDipole L (γ · u))
    (fun u hu' y hy ↦ scaled_remainder hL hϱ hμ hμ' (smooth_slice hf.smooth hu') (hb u hu') hy)
  have hD := scaled_bound hu hv hμ hx' hnk (j := 2)
    (hd hc hu hf hb μ ⟨hμ.le,hμ'⟩)
    (f := fun u ↦ phaseDipole L (γ · u))
    (fun u hu' y _ ↦ dip_scaled hμ L (γ · u) (smooth_slice hf.smooth hu') y)
  have hpow (j : ℕ) : μ^(j+k) = ‖x‖ ^ (-(j:ℤ) - k) := by
    rw [show -(j:ℤ) - k = -((j+k:ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
  exact ⟨(hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans_eq
      (congrArg (max Cr Cd * ·) (hpow 3)),
    (hD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans_eq
      (congrArg (max Cr Cd * ·) (hpow 2))⟩

/-- I6: if the vector area is constant along the family, for example along a corrected curve (`vector_area_constant`), every derivative in the
parameters decays like `|x|⁻³`. -/
theorem far_field_constant_area {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (M : ℕ → ℝ) (N : ℕ) :
    ∃ C, ∀ {K : Set P} {γ : ℝ → P → ℝ³} {A : ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → IsBoundedFamily (N + 2) M K γ → (∀ v ∈ K, Periodic (γ · v) L) →
      (∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) → (∀ v ∈ K, vectorArea L (γ · v) = A) → ∀ n k, 1 ≤ n → n + k ≤ N → ∀ v ∈ K, ∀ x : ℝ³, 2 * ϱ ≤ ‖x‖ →
        ‖iteratedFDerivWithin ℝ n (fun v ↦ iteratedFDeriv ℝ k (farPhase L (γ · v)) x) K v‖ ≤ C * ‖x‖ ^ (-3 - k : ℤ) := by
  obtain ⟨C,hC⟩ := far_field (P := P) hL hϱ M N
  refine ⟨C,?_⟩
  intro K γ A hc hu hf hp hb ha n k hn hnk v hv x hx
  let g (y : ℝ³) := -(1/2:ℝ) * ⟪A,y⟫_ℝ / ‖y‖^3
  have he : EqOn (fun u ↦ iteratedFDeriv ℝ k (farPhase L (γ · u) - phaseDipole L (γ · u)) x)
      (fun u ↦ iteratedFDeriv ℝ k (farPhase L (γ · u)) x - iteratedFDeriv ℝ k g x) K := by
    intro u hu'
    have hd : phaseDipole L (γ · u) = g := by funext y; simp [phaseDipole,g,ha u hu']
    change iteratedFDeriv ℝ k (farPhase L (γ · u) - phaseDipole L (γ · u)) x =
      iteratedFDeriv ℝ k (farPhase L (γ · u)) x - iteratedFDeriv ℝ k g x
    rw [hd]
    have hx' : ϱ < ‖x‖ := (by linarith : ϱ < 2*ϱ).trans_le hx
    let W : Set ℝ³ := {y | ϱ < ‖y‖}
    have hW : IsOpen W := isOpen_lt continuous_const continuous_norm
    have H := (farPhase_eq hL hc hu hf.smooth hp hb).1
    have hF : ContDiffAt ℝ ∞ (farPhase L (γ · u)) x :=
      (H.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun y (hy : y ∈ W) ↦ ⟨hy,hu'⟩)).contDiffAt (hW.mem_nhds hx')
    have hG : ContDiffAt ℝ ∞ g x := by
      unfold g
      apply (contDiffAt_const.mul ((innerSL ℝ A).contDiff.contDiffAt)).div
      · exact (contDiffAt_norm ℝ (norm_pos_iff.mp (hϱ.trans hx'))).pow _
      · exact pow_ne_zero _ (hϱ.trans hx').ne'
    exact iteratedFDeriv_sub_apply (hF.of_le (by simp)) (hG.of_le (by simp))
  have H := (hC hc hu hf hp hb n k hnk v hv x hx).1
  rw [he.iteratedFDerivWithin n hv] at H
  rw [iteratedFDerivWithin_sub_const_apply hn hu hv] at H
  exact H

end GPFilament
