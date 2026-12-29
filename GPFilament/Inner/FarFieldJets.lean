/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FarFieldPhase

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.FarField

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def annulus : Set ℝ³ := {y | (3/4:ℝ) < ‖y‖ ∧ ‖y‖ < 5/4}

theorem annulus_open : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def compactData (ϱ B : ℝ) : Set Data :=
  ({y | (3/4:ℝ) ≤ ‖y‖} ∩ Metric.closedBall 0 (5/4)) ×ˢ
    (Icc 0 (2*ϱ)⁻¹ ×ˢ (Metric.closedBall 0 ϱ ×ˢ Metric.closedBall 0 B))

theorem compactData_compact (ϱ B : ℝ) : IsCompact (compactData ϱ B) :=
  ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)).prod
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

theorem compactData_subset {ϱ B : ℝ} (hϱ : 0 < ϱ) : compactData ϱ B ⊆ domain := by
  intro u hu
  have ha : ‖u.2.2.1‖ ≤ ϱ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2.2.1
  have hm : 0 ≤ u.2.1 := hu.2.1.1
  have hm' : u.2.1 ≤ (2*ϱ)⁻¹ := hu.2.1.2
  change ‖u.2.1 • u.2.2.1‖ < ‖u.1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
  calc
    _ ≤ (2*ϱ)⁻¹ * ϱ := mul_le_mul hm' ha (norm_nonneg _) (by positivity)
    _ = 1/2 := by field_simp
    _ < 3/4 := by norm_num
    _ ≤ _ := hu.1.1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem data_in_compact {ϱ B μ : ℝ} {K : Set P} {γ : ℝ → P → ℝ³}
    (hb : ∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) (hd : ∀ v ∈ K, ∀ s, ‖deriv (γ · v) s‖ ≤ B)
    (hμ : μ ∈ Icc 0 (2*ϱ)⁻¹) (s : ℝ) {v : P} (hv : v ∈ K) {y : ℝ³} (hy : y ∈ annulus) :
    curveData γ μ s v y ∈ compactData ϱ B :=
  ⟨⟨hy.1.le, by simpa [Metric.mem_closedBall,dist_zero_right,curveData] using hy.2.le⟩,
    hμ, by simpa [Metric.mem_closedBall,dist_zero_right,curveData] using hb v hv s,
    by simpa [Metric.mem_closedBall,dist_zero_right,curveData] using hd v hv s⟩

private def freezeS (s : ℝ) : (P × ℝ³) →ᴬ[ℝ] (ℝ × P) :=
  { toFun := fun p ↦ (s,p.1)
    linear := (LinearMap.inr ℝ ℝ P).comp (LinearMap.fst ℝ P ℝ³)
    map_vadd' := fun p q ↦ by simp
    cont := continuous_const.prodMk continuous_fst }

private theorem freezeS_bound (s : ℝ) : ‖(freezeS (P := P) s).contLinear‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖((0:ℝ),p.1)‖ ≤ 1 * ‖p‖
  simp [Prod.norm_def]

private theorem interval_jet {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    {L : ℝ} (hL : 0 < L) {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {F : (P × ℝ³) → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((K ×ˢ annulus) ×ˢ Icc 0 L))
    (hjet : ∀ s, JetBound N (K ×ˢ annulus) (F · s) C) :
    JetBound N (K ×ˢ annulus) (fun x ↦ ∫ s in (0:ℝ)..L, F x s) (C*L) := by
  let V := K ×ˢ annulus
  let S : Set (P × ℝ³) := K ×ˢ univ
  let U : Set (P × ℝ³) := univ ×ˢ annulus
  have hSU : S ∩ U = V := by ext p; simp [S,U,V]
  have hU : IsOpen U := isOpen_univ.prod annulus_open
  have hV : UniqueDiffOn ℝ (S ∩ U) := by rw [hSU]; exact hu.prod annulus_open.uniqueDiffOn
  have hF' : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc 0 L) := by rwa [hSU]
  refine ⟨mul_nonneg hC hL.le, ?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun x ↦ ∫ s in (0:ℝ)..L, F x s) V
    rw [← hSU]
    exact interval_integral_contDiffOn (hK.prod convex_univ) hU hV hL hF'
  intro n hn x hx
  have hx' : x ∈ S ∩ U := hSU.symm ▸ hx
  have hFn : ContDiffOn ℝ n (uncurry F) ((S ∩ U) ×ˢ Icc 0 L) := hF'.of_le (by simp)
  have hi := interval_integral_iterated (hK.prod convex_univ) hU hV hL hFn hx'
  rw [hSU] at hi
  rw [hi]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
  · intro s hs
    exact (hjet s).bound n hn x hx
  · rw [sub_zero, abs_of_pos hL]

set_option maxHeartbeats 1500000 in
theorem integrated_bound {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (M : ℕ → ℝ) (N : ℕ)
    {G : Data → ℝ} (hG : ContDiffOn ℝ ∞ G domain) :
    ∃ C ≥ 0, ∀ {K : Set P} {γ : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K →
      IsBoundedFamily (N+2) M K γ → (∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) →
      ∀ μ ∈ Icc 0 (2*ϱ)⁻¹, JetBound N (K ×ˢ annulus) (integrated L γ μ G) C := by
  obtain ⟨B,hB,hJ⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+2) M
  let D := max (5/4:ℝ) (max (2*ϱ)⁻¹ B)
  have hD : 0 ≤ D := (by norm_num : (0:ℝ) ≤ 5/4).trans (le_max_left _ _)
  obtain ⟨C,hC,hCout⟩ := compose_compact_model (H := P × ℝ³) domain_open
    (compactData_compact ϱ B) (compactData_subset hϱ) hG N hD
  refine ⟨C*L,mul_nonneg hC hL.le,?_⟩
  intro K γ hK hu hf hb μ hμ
  let V := K ×ˢ annulus
  have hV : UniqueDiffOn ℝ V := hu.prod annulus_open.uniqueDiffOn
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hu
  have hc := hJ hf
  have hd := spatial_jetBound hu hc
  have hdb (v : P) (hv : v ∈ K) (s : ℝ) : ‖deriv (γ · v) s‖ ≤ B := by
    simpa only [norm_iteratedFDerivWithin_zero,uncurry] using hd.bound 0 (by omega) (s,v) ⟨mem_univ _,hv⟩
  have hm (s : ℝ) : MapsTo (fun p : P × ℝ³ ↦ curveData γ μ s p.1 p.2) V (compactData ϱ B) :=
    fun p hp ↦ data_in_compact hb hdb hμ s hp.1 hp.2
  have hjet (s : ℝ) : JetBound N V (fun p : P × ℝ³ ↦ G (curveData γ μ s p.1 p.2)) C := by
    have hm' : MapsTo (freezeS (P := P) s) V (univ ×ˢ K) := fun _ hp ↦ ⟨mem_univ _,hp.1⟩
    have hγ := (hc.of_le_order (by omega : N ≤ N+2)).affine (freezeS s) hS hV hm' (freezeS_bound s)
    have hγ' := (hd.of_le_order (by omega : N ≤ N+1)).affine (freezeS s) hS hV hm' (freezeS_bound s)
    have hy : JetBound N V (ContinuousLinearMap.snd ℝ P ℝ³) (5/4:ℝ) :=
      JetBound.linear _ hV ((ContinuousLinearMap.norm_snd_le ℝ P ℝ³).trans (by norm_num))
        (fun p hp ↦ hp.2.2.le)
    have hμ' : JetBound N V (fun _ ↦ μ) (2*ϱ)⁻¹ :=
      (JetBound.const (N := N) (S := V) μ).mono (by simpa [Real.norm_eq_abs, abs_of_nonneg hμ.1] using hμ.2)
    have H := hy.pair (hμ'.pair (hγ.pair hγ' hV) hV) hV
    have H' : JetBound N V (fun p : P × ℝ³ ↦ curveData γ μ s p.1 p.2) D := by
      exact H.mono (by simp [D])
    exact hCout hV (hm s) H'
  let F (p : P × ℝ³) (s : ℝ) := G (curveData γ μ s p.1 p.2)
  have hF : ContDiffOn ℝ ∞ (uncurry F) (V ×ˢ Icc 0 L) := by
    exact hG.comp ((data_smooth (W := annulus) hu hf.smooth μ).mono (prod_mono_right (subset_univ _)))
      (fun p hp ↦ compactData_subset hϱ (hm p.2 hp.1))
  exact interval_jet hK hu hL hC (F := F) hF hjet

end GPFilament.FarField
