/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZerosGeometry
public import GPFilament.Phase.Expansion

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology Interval

namespace GPFilament.Exterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem compact_separation {L T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (hL : 0 < L) (hγ : IsEmbeddedFamily L T γ) {K : Set (ℝ³ × ℝ)} (hK : IsCompact K)
    (hKn : K.Nonempty) (hK₀ : ∀ p ∈ K, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ · p.2)) :
    ∃ r > 0, ∃ R ≥ 0, ∀ p ∈ K, ∀ s, 2*r ≤ ‖p.1-γ s p.2‖ ∧ ‖p.1-γ s p.2‖ ≤ R := by
  let S := K ×ˢ Icc (0:ℝ) L
  let g (z : (ℝ³ × ℝ) × ℝ) := ‖z.1.1 - γ z.2 z.1.2‖
  have hS : IsCompact S := hK.prod isCompact_Icc
  have hSn : S.Nonempty := hKn.prod (nonempty_Icc.mpr hL.le)
  have hm : MapsTo (fun z : (ℝ³ × ℝ) × ℝ ↦ (z.2,z.1.2)) S (univ ×ˢ Icc 0 T) :=
    fun z hz ↦ ⟨mem_univ _,(hK₀ z.1 hz.1).1⟩
  have hg : ContinuousOn g S :=
    (continuous_fst.fst.continuousOn.sub (hγ.smooth.continuousOn.comp
      (continuous_snd.prodMk continuous_fst.snd).continuousOn hm)).norm
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hSn hg
  obtain ⟨z',hz',hmax⟩ := hS.exists_isMaxOn hSn hg
  have hpos : 0 < g z := norm_pos_iff.mpr (sub_ne_zero.mpr fun H ↦
    (hK₀ z.1 hz.1).2 ⟨z.2,H.symm⟩)
  refine ⟨g z/2,half_pos hpos,g z',norm_nonneg _,fun p hp s ↦ ?_⟩
  obtain ⟨s',hs',heq⟩ : ∃ s' ∈ Icc 0 L, γ s' p.2 = γ s p.2 := by
    have H := (hγ.periodic p.2 (hK₀ p hp).1).image_Icc hL 0
    rw [zero_add] at H
    have H' : γ s p.2 ∈ (γ · p.2) '' Icc 0 L := H.symm ▸ (mem_range_self s)
    exact H'
  have hl := hmin (show (p,s') ∈ S from ⟨hp,hs'⟩)
  have hu := hmax (show (p,s') ∈ S from ⟨hp,hs'⟩)
  change g z ≤ ‖p.1-γ s' p.2‖ at hl
  change ‖p.1-γ s' p.2‖ ≤ g z' at hu
  rw [heq] at hl hu
  exact ⟨by linarith only [hl],hu⟩

def kernel (z : ℝ³ × ℝ³) : ℝ³ := (‖z.2‖^3)⁻¹ • Field.cross z.1 z.2

theorem kernel_continuousOn {r R : ℝ} (hr : 0 < r) :
    ContinuousOn kernel (closedBall 0 2 ×ˢ (closedBall 0 R ∩ {v | r ≤ ‖v‖})) := by
  let S := closedBall (0:ℝ³) 2 ×ˢ (closedBall (0:ℝ³) R ∩ {v | r ≤ ‖v‖})
  have H : ContinuousOn (fun z : ℝ³ × ℝ³ ↦ ‖z.2‖^3) S :=
    (continuous_snd.norm.pow 3).continuousOn
  exact (H.inv₀ (fun z hz ↦ pow_ne_zero _ (ne_of_gt (hr.trans_le hz.2.2)))).smul
    ((Field.cross.continuous.comp continuous_fst).clm_apply continuous_snd).continuousOn

theorem loop_estimates {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) :
    ∃ A ≥ 0, ∀ q > 0, ∃ d > 0, ∀ {c c₀ : ℝ → ℝ³} {x : ℝ³},
      ContDiff ℝ ∞ c → ContDiff ℝ ∞ c₀ →
      (∀ s ∈ Icc 0 L, ‖deriv c s‖ ≤ 2 ∧ r ≤ ‖x-c s‖ ∧ ‖x-c s‖ ≤ R) →
      (∀ s ∈ Icc 0 L, ‖deriv c₀ s‖ ≤ 2 ∧ r ≤ ‖x-c₀ s‖ ∧ ‖x-c₀ s‖ ≤ R) →
      (∀ s ∈ Icc 0 L, ‖deriv c s-deriv c₀ s‖ < d ∧ ‖c s-c₀ s‖ < d) →
      ‖loopBiotSavart L c x‖ ≤ A ∧ ‖loopBiotSavart L c x-loopBiotSavart L c₀ x‖ ≤ q := by
  let S := closedBall (0:ℝ³) 2 ×ˢ (closedBall (0:ℝ³) R ∩ {v | r ≤ ‖v‖})
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hk : ContinuousOn kernel S := kernel_continuousOn hr
  obtain ⟨M,hM⟩ := (hS.image_of_continuousOn hk).isBounded.exists_norm_le
  let M' := max M 0
  have hn : ∀ z ∈ S, ‖kernel z‖ ≤ M' := fun z hz ↦
    (hM (kernel z) (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  let A := L*M'/2
  refine ⟨A,by dsimp [A,M']; positivity,fun q hq ↦ ?_⟩
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hk) (q/L) (by positivity)
  refine ⟨d,hd,?_⟩
  intro c c₀ x hc hc₀ hcB hc₀B hclose
  let u (f : ℝ → ℝ³) (s : ℝ) := (deriv f s,x-f s)
  let g (f : ℝ → ℝ³) := kernel ∘ u f
  have hu (f : ℝ → ℝ³) (hf : ContDiff ℝ ∞ f) : Continuous (u f) :=
    (hf.continuous_deriv (by simp)).prodMk (continuous_const.sub hf.continuous)
  have hm (f : ℝ → ℝ³)
      (hf : ∀ s ∈ Icc 0 L, ‖deriv f s‖ ≤ 2 ∧ r ≤ ‖x-f s‖ ∧ ‖x-f s‖ ≤ R) :
      MapsTo (u f) (Icc 0 L) S := by
    intro s hs
    exact ⟨mem_closedBall_zero_iff.mpr (hf s hs).1,
      mem_closedBall_zero_iff.mpr (hf s hs).2.2,(hf s hs).2.1⟩
  have hi (f : ℝ → ℝ³) (hf : ContDiff ℝ ∞ f) (hm' : MapsTo (u f) (Icc 0 L) S) :
      IntervalIntegrable (g f) MeasureTheory.volume 0 L :=
    (hk.comp (hu f hf).continuousOn hm').intervalIntegrable_of_Icc hL.le
  have hb (s : ℝ) (hs : s ∈ Icc 0 L) : ‖g c s-g c₀ s‖ ≤ q/L := by
    have H := hclose s hs
    have hdist : dist (u c s) (u c₀ s) < d := by
      rw [Prod.dist_eq, max_lt_iff,dist_eq_norm,dist_eq_norm]
      refine ⟨H.1,?_⟩
      change ‖x-c s-(x-c₀ s)‖ < d
      rw [show x-c s-(x-c₀ s) = c₀ s-c s by abel,norm_sub_rev]
      exact H.2
    change ‖kernel (u c s)-kernel (u c₀ s)‖ ≤ q/L
    exact (hδ (u c s) (hm c hcB hs) (u c₀ s) (hm c₀ hc₀B hs) hdist).le
  change ‖(1/2:ℝ) • ∫ s in (0:ℝ)..L, g c s‖ ≤ A ∧
    ‖(1/2:ℝ) • (∫ s in (0:ℝ)..L, g c s) - (1/2:ℝ) • (∫ s in (0:ℝ)..L, g c₀ s)‖ ≤ q
  constructor
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const (f := g c) (a := 0) (b := L)
      (fun s hs ↦ hn (u c s) (hm c hcB (uIcc_of_le hL.le ▸ uIoc_subset_uIcc hs)))
    rw [sub_zero,abs_of_pos hL] at H
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    dsimp [A]
    linarith only [H]
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ g c s-g c₀ s) (a := 0) (b := L) (C := q/L)
      (fun s hs ↦ hb s (uIcc_of_le hL.le ▸ uIoc_subset_uIcc hs))
    rw [sub_zero,abs_of_pos hL,div_mul_cancel₀ _ hL.ne'] at H
    rw [← smul_sub,← intervalIntegral.integral_sub (hi c hc (hm c hcB)) (hi c₀ hc₀ (hm c₀ hc₀B)),
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans (by linarith)

end GPFilament.Exterior
