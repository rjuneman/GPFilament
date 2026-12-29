/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeField
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.TubeCutoffGeometry
import GPFilament.Phase.ProjectionBase

/-! # Uniform geometry of the rescaled terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.TerminalTube

open PhaseKernel MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem deriv_scaled {a : ℝ} {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ) (s : ℝ) :
    deriv (fun s ↦ a • γ s) s = a • deriv γ s :=
  (((hγ.differentiable (by simp) s).hasDerivAt).const_smul a).deriv

private theorem scale_radius {L a d : ℝ} {γ : ℝ → ℝ³} (ha : 0 < a) (hγ : ContDiff ℝ ∞ γ)
    (h : IsTubeRadius L γ d) : IsTubeRadius L (fun s ↦ a • γ s) (a * d) := by
  refine ⟨mul_pos ha h.1, fun x hx ↦ ?_⟩
  let z := a⁻¹ • x
  have hxz : a • z = x := by dsimp [z]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hnorm (s : ℝ) : ‖x - a • γ s‖ = a * ‖z - γ s‖ := by
    conv_lhs => rw [← hxz, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  have hz : infDist z (range γ) < d := by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (infDist_lt_iff (range_nonempty _)).mp hx
    refine (infDist_lt_iff (range_nonempty _)).mpr ⟨γ s, mem_range_self s, ?_⟩
    rw [dist_eq_norm, hnorm] at hs
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left hs ha.le
  have he (s : ℝ) : ⟪x - a • γ s, deriv (fun u ↦ a • γ u) s⟫_ℝ =
      a ^ 2 * ⟪z - γ s, deriv γ s⟫_ℝ := by
    rw [deriv_scaled hγ, ← hxz, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
    ring
  obtain ⟨s, hs, hu⟩ := h.2 z hz
  refine ⟨s, ⟨hs.1, ?_, ?_⟩, ?_⟩
  · rw [hnorm]; exact mul_lt_mul_of_pos_left hs.2.1 ha
  · rw [he, hs.2.2, mul_zero]
  · intro s' hs'
    have hdist : ‖z - γ s'‖ < d :=
      lt_of_mul_lt_mul_left ((hnorm s').symm ▸ hs'.2.1) ha.le
    have hortho := hs'.2.2
    rw [he] at hortho
    exact hu s' ⟨hs'.1, hdist, (mul_eq_zero.mp hortho).resolve_left (pow_ne_zero _ ha.ne')⟩

private theorem scale_framed {a ell : ℝ} {γ e₁ e₂ : ℝ → ℝ³} (ha : 0 < a)
    (h : IsFramedCurve ell γ e₁ e₂) : IsFramedCurve (a * ell) (fun s ↦ a • γ s) e₁ e₂ := by
  refine ⟨mul_pos ha h.pos, h.smooth.const_smul a, h.smooth_fst, h.smooth_snd, ?_,
    h.orthonormal, ?_⟩
  · intro s
    rw [deriv_scaled h.smooth, norm_smul, Real.norm_of_nonneg ha.le, h.speed]
  · intro s
    rw [deriv_scaled h.smooth, smul_smul, h.cross_eq]
    congr 1
    field_simp [ha.ne', h.pos.ne']

private theorem scale_curvature {a ell : ℝ} {γ e₁ e₂ : ℝ → ℝ³} (ha : 0 < a)
    (h : IsFramedCurve ell γ e₁ e₂) (s : ℝ) :
    normalCurvature (a * ell) (fun s ↦ a • γ s) e₁ e₂ s = a⁻¹ • normalCurvature ell γ e₁ e₂ s := by
  have he : deriv (fun s ↦ a • γ s) = fun s ↦ a • deriv γ s :=
    funext (deriv_scaled h.smooth)
  unfold normalCurvature
  rw [he, deriv_scaled (h.smooth.deriv' (n := ∞))]
  have H (u : ℝ) : (a * u) / (a * ell) ^ 2 = a⁻¹ * (u / ell ^ 2) := by
    field_simp [ha.ne', h.pos.ne']
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change ⟪a • deriv (deriv γ) s, e₁ s⟫_ℝ / (a * ell)^2 =
      a⁻¹ * (⟪deriv (deriv γ) s, e₁ s⟫_ℝ / ell^2)
    rw [real_inner_smul_left]
    exact H _
  · change ⟪a • deriv (deriv γ) s, e₂ s⟫_ℝ / (a * ell)^2 =
      a⁻¹ * (⟪deriv (deriv γ) s, e₂ s⟫_ℝ / ell^2)
    rw [real_inner_smul_left]
    exact H _

private theorem curvature_bound {ell M : ℝ} {γ e₁ e₂ : ℝ → ℝ³} (h : IsFramedCurve ell γ e₁ e₂)
    (hγ : ∀ s, ‖deriv (deriv γ) s‖ ≤ M) (s : ℝ) :
    ‖normalCurvature ell γ e₁ e₂ s‖ ≤ (ell ^ 2)⁻¹ * (2 * M) := by
  have he : normalCurvature ell γ e₁ e₂ s =
      (ell ^ 2)⁻¹ • normalComponents e₁ e₂ s (deriv (deriv γ) s) := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [normalCurvature, normalComponents, div_eq_inv_mul]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((norm_normalComponents_le h s _).trans (mul_le_mul_of_nonneg_left (hγ s) (by norm_num))) (by positivity)

theorem controlled_tubes {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∃ K ≥ max L 4, ∀ {ε T : ℝ} {j : ℕ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
      (_hε : 0 < ε) (_hT : 0 < T), 2 ≤ j → IsTubeFamily L j M m₀ (Icc 0 T) lam γ e₁ e₂ →
      ∀ t ∈ Icc 0 T, ∀ ϱ ∈ Ioc 0 d, lam t ∈ Icc K⁻¹ K ∧
        IsControlledTube K L (ϱ / ε) (lam t / ε) (fun s ↦ ε⁻¹ • γ s t) (e₁ · t) (e₂ · t) := by
  obtain ⟨r, hr, hR⟩ := TubeCutoff.uniform_radius (P := ℝ) hL hm₀ M
  let A := 1 + |M 2|
  let Q := 1 + |M 1|
  let d := min 1 (min r (m₀ ^ 2 / (4 * A)))
  let K := max (max L 4) (max Q (max m₀⁻¹ (Q / m₀)))
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hd : 0 < d := lt_min zero_lt_one (lt_min hr (by positivity))
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 4).trans_le
    ((le_max_right L 4).trans (le_max_left _ _))
  have hKQ : Q ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKm : m₀⁻¹ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKconn : Q / m₀ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨d, hd, K, le_max_left _ _, ?_⟩
  intro ε T j lam γ e₁ e₂ hε hT hj hF t ht ϱ hϱ
  have hFr := hF.framed t ht
  have hl₀ : m₀ ≤ lam t := chord_speed_lower hL hF ht 0
  have hU := uniqueDiffOn_Icc hT
  have hl₁ : lam t ≤ Q := by
    have H := slice_bound hU hF.curve ht (n := 1) (by omega) 0
    rw [iteratedDeriv_one, hFr.speed] at H
    exact H.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hD₂ (s : ℝ) : ‖deriv (deriv (γ · t)) s‖ ≤ A := by
    have H := slice_bound hU hF.curve ht hj s
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one] at H
    exact H.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hC (s : ℝ) : |frameConnection (e₁ · t) (e₂ · t) s| ≤ Q := by
    have hs := (hFr.orthonormal s).norm_eq_one 1
    change ‖e₂ s t‖ = 1 at hs
    have H := slice_bound hU hF.fst ht (n := 1) (by omega) s
    rw [iteratedDeriv_one] at H
    unfold frameConnection
    simpa only [hs, mul_one] using (abs_real_inner_le_norm (deriv (e₁ · t) s) (e₂ s t)).trans
      (mul_le_mul_of_nonneg_right (H.trans ((le_abs_self _).trans
        (le_add_of_nonneg_left zero_le_one))) (norm_nonneg _))
  have hFr' := scale_framed (inv_pos.mpr hε) hFr
  have hR' := scale_radius (inv_pos.mpr hε) hFr.smooth
    (hR hj hU hF t ht ϱ ⟨hϱ.1, hϱ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)
  have hr₁ : ϱ ≤ 1 := hϱ.2.trans (min_le_left _ _)
  refine ⟨⟨(inv_le_comm₀ hK hm₀).mpr hKm |>.trans hl₀, hl₁.trans hKQ⟩,
    ⟨hL, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [div_eq_inv_mul] using hFr'
  · obtain ⟨hγ, h₁, h₂⟩ := hF.periodic t ht
    exact ⟨fun s ↦ congrArg (ε⁻¹ • ·) (hγ s), h₁, h₂⟩
  · simpa only [div_eq_inv_mul] using hR'
  · intro s
    rw [div_eq_inv_mul (lam t), scale_curvature (inv_pos.mpr hε) hFr, inv_inv,
      norm_smul, Real.norm_of_nonneg hε.le]
    have hp : ϱ / ε * ε = ϱ := div_mul_cancel₀ _ hε.ne'
    rw [← mul_assoc, hp]
    have hϱ' := hϱ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hell : ((lam t) ^ 2)⁻¹ ≤ (m₀ ^ 2)⁻¹ := by
      exact inv_anti₀ (sq_pos_of_pos hm₀) (pow_le_pow_left₀ hm₀.le hl₀ 2)
    calc
      _ ≤ ϱ * ((m₀ ^ 2)⁻¹ * (2 * A)) :=
        mul_le_mul_of_nonneg_left ((curvature_bound hFr hD₂ s).trans
          (mul_le_mul_of_nonneg_right hell (by positivity))) hϱ.1.le
      _ ≤ (m₀ ^ 2 / (4 * A)) * ((m₀ ^ 2)⁻¹ * (2 * A)) := by gcongr
      _ = _ := by
        field_simp [hm₀.ne', hA.ne']
        ring
  · intro s
    apply le_of_mul_le_mul_right _ hε
    have hConn := (div_le_iff₀ hm₀).mp hKconn
    calc
      _ = ϱ * |frameConnection (e₁ · t) (e₂ · t) s| := by
        rw [mul_right_comm, div_mul_cancel₀ _ hε.ne']
      _ ≤ ϱ * Q := mul_le_mul_of_nonneg_left (hC s) hϱ.1.le
      _ ≤ Q := mul_le_of_le_one_left hQ.le hr₁
      _ ≤ K * m₀ := hConn
      _ ≤ K * lam t := mul_le_mul_of_nonneg_left hl₀ hK.le
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hε.ne']

theorem movingTube_of_stage {L T₀ ϱ K : ℝ} {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {b : ℝ → Background} {S : StageSetting} {X : StageData} {Φ : ℝ → ℝ → ℝ² → ℝ}
    {βₐ : ℝ → ℝ → ℝ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T₀) (hϱ : 0 < ϱ) (hε : 0 < S.ε)
    (hc : 0 < S.c) (hcT : S.c * S.T = T₀)
    (hU : ContDiffOn ℝ ∞ (uncurry X.U) (univ ×ˢ Icc 0 (S.c * S.T)))
    {j : ℕ} {M : ℕ → ℝ} {m₀ : ℝ}
    (hF : IsTubeFamily L j M m₀ (Icc 0 S.T) X.lam
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2))
    (hTube : ∀ τ ∈ Icc 0 S.T, X.lam τ ∈ Icc K⁻¹ K ∧
      IsControlledTube K L (ϱ / S.ε) (X.lam τ / S.ε)
        (fun s ↦ S.ε⁻¹ • (stageGeometry L b S X s τ).1)
        (fun s ↦ (stageGeometry L b S X s τ).2.1)
        (fun s ↦ (stageGeometry L b S X s τ).2.2)) :
    let B := slowTube hw L T₀ ϱ b S X Φ βₐ Y θ
    IsMovingTube K B ∧ ∀ t ∈ Icc 0 B.T, speed B.γ t ∈ Icc K⁻¹ K := by
  intro B
  have hs : ∀ t ∈ Icc 0 T₀, speed B.γ t = X.lam (t / S.c) :=
    fun t ht ↦ (hF.framed _ (ModulationTime.div_mem hc hcT ht)).speed 0
  refine ⟨⟨⟨hL, hT, hε, by change 0 < ϱ / 8; positivity⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro f hf
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hf :
      f = B.γ ∨ f = B.e₁ ∨ f = B.e₂) with rfl | rfl | rfl
    · exact ModulationTime.smooth_div hc hcT hF.curve.smooth
    · exact ModulationTime.smooth_div hc hcT hF.fst.smooth
    · exact ModulationTime.smooth_div hc hcT hF.snd.smooth
  · rw [hcT] at hU
    let A (p : ℝ³ × ℝ) := (S.ε • p.1, p.2)
    have hA : ContDiff ℝ ∞ A := (contDiff_fst.const_smul _).prodMk contDiff_snd
    exact hU.comp hA.contDiffOn (fun p hp ↦ ⟨mem_univ _, hp.2⟩)
  · intro t ht
    rw [hs t ht]
    change IsControlledTube K L (8 * (ϱ / 8) / S.ε) (X.lam (t / S.c) / S.ε) _ _ _
    rw [show 8 * (ϱ / 8) = ϱ by ring]
    exact (hTube _ (ModulationTime.div_mem hc hcT ht)).2
  · intro t ht
    rw [hs t ht]
    exact (hTube _ (ModulationTime.div_mem hc hcT ht)).1

end GPFilament.TerminalTube
