/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularCalculus
public import GPFilament.Inner.FarFieldKernel
import GPFilament.Inner.FarField
import GPFilament.Approximation.ModulationTime
import Mathlib.MeasureTheory.Integral.Pi

/-! # The exterior phase and the passage from exterior bounds to slab bounds -/

@[expose] public noncomputable section

open Set MeasureTheory Function Filter Metric ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageRegular

open PhaseKernel FarField

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def exterior (R : ℝ) : Set ℝ³ := {x | R < ‖x‖}

theorem exterior_open (R : ℝ) : IsOpen (exterior R) := isOpen_lt continuous_const continuous_norm

theorem exterior_compl (R : ℝ) : (exterior R)ᶜ = closedBall (0 : ℝ³) R := by
  ext x
  simp [exterior,dist_zero_right]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_jet {W : Set ℝ³} (hW : IsOpen W) {T : ℝ} {f g : Point → E}
    (he : EqOn f g (domain W T)) {p : Point} (hp : p ∈ domain W T) (n : ℕ) :
    iteratedFDerivWithin ℝ n f (domain univ T) p =
      iteratedFDerivWithin ℝ n g (domain W T) p := by
  have hn : domain univ T =ᶠ[𝓝 p] domain W T := by
    filter_upwards [(hW.preimage continuous_fst).mem_nhds (show p ∈ Prod.fst ⁻¹' W from hp.1)] with q hq
    exact ⟨fun h ↦ ⟨hq,h.2⟩,fun h ↦ ⟨mem_univ _,h.2⟩⟩
  rw [iteratedFDerivWithin_congr_set hn n,he.iteratedFDerivWithin n hp]

theorem compact_jets {T : ℝ} (hT : 0 < T) {f : Point → E}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) (R : ℝ) (n : ℕ) :
    ∃ B ≥ 0, ∀ k ≤ n, ∀ p ∈ domain (closedBall 0 R) T,
      ‖iteratedFDerivWithin ℝ k f (domain univ T) p‖ ≤ B := by
  classical
  have hK : IsCompact (domain (closedBall (0:ℝ³) R) T) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hs : domain (closedBall (0:ℝ³) R) T ⊆ domain univ T := prod_mono_left (subset_univ _)
  have he (k : ℕ) : ∃ B ≥ 0, ∀ p ∈ domain (closedBall (0:ℝ³) R) T,
      ‖iteratedFDerivWithin ℝ k f (domain univ T) p‖ ≤ B := by
    have hc := (hf.continuousOn_iteratedFDerivWithin (m := k) (by simp) (unique isOpen_univ hT)).norm
    obtain ⟨B,hB⟩ := hK.bddAbove_image (hc.mono hs)
    exact ⟨max B 0,le_max_right _ _,fun p hp ↦ (hB ⟨p,hp,rfl⟩).trans (le_max_left _ _)⟩
  choose B hB h using he
  refine ⟨∑ k ∈ Finset.range (n+1), B k,Finset.sum_nonneg (fun _ _ ↦ hB _),fun k hk p hp ↦ ?_⟩
  exact (h k p hp).trans (Finset.single_le_sum (fun j _ ↦ hB j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem bounded_glue {T R : ℝ} (hT : 0 < T) {f g : Point → E}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) (hg : Bounded (exterior R) T g)
    (he : EqOn f g (domain (exterior R) T)) : Bounded univ T f := by
  intro n
  obtain ⟨B,hB,hKb⟩ := compact_jets hT hf R n
  obtain ⟨C,hC⟩ := hg n
  refine ⟨max B C,⟨hB.trans (le_max_left _ _),hf,fun k hk p hp ↦ ?_⟩⟩
  by_cases hx : p.1 ∈ exterior R
  · rw [local_jet (exterior_open R) he ⟨hx,hp.2⟩]
    exact (hC.bound k hk p ⟨hx,hp.2⟩).trans (le_max_right _ _)
  · exact (hKb k hk p ⟨exterior_compl R ▸ hx,hp.2⟩).trans (le_max_left _ _)

theorem square_glue {T R : ℝ} (hT : 0 < T) {f g : Point → E}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) (hg : Square (exterior R) T g)
    (he : EqOn f g (domain (exterior R) T)) : Square univ T f := by
  classical
  refine ⟨hf,fun n ↦ ?_⟩
  obtain ⟨B,hB,hKb⟩ := compact_jets hT hf R n
  obtain ⟨C,hC⟩ := hg.2 n
  let W := exterior R
  have hW : MeasurableSet W := (exterior_open R).measurableSet
  have hi : IntegrableOn (fun _ : ℝ³ ↦ B^2) Wᶜ := by
    rw [show Wᶜ = closedBall (0:ℝ³) R from exterior_compl R]
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨C+∫ x in Wᶜ, B^2,fun t ht ↦ ?_⟩
  obtain ⟨a,ha,ha',haa⟩ := hC t ht
  let b := W.piecewise a (fun _ ↦ B)
  have hEq : (fun x ↦ b x ^ 2) = W.indicator (fun x ↦ a x ^ 2) + Wᶜ.indicator (fun _ ↦ B^2) := by
    funext x
    by_cases hx : x ∈ W <;> simp [b,hx]
  have hi₀ := (integrable_indicator_iff hW).mpr ha
  have hi₁ := (integrable_indicator_iff hW.compl).mpr hi
  refine ⟨b,by rw [hEq,integrableOn_univ]; exact hi₀.add hi₁,?_,fun k hk x _ ↦ ?_⟩
  · rw [setIntegral_univ,hEq]
    have hI := integral_add hi₀ hi₁
    rw [integral_indicator hW,integral_indicator hW.compl] at hI
    exact hI.le.trans (add_le_add ha' le_rfl)
  · by_cases hx : x ∈ W
    · rw [local_jet (exterior_open R) he (p := (x,t)) ⟨hx,ht⟩]
      simpa only [b,piecewise_eq_of_mem W a _ hx] using haa k hk x hx
    · rw [show b x = B from piecewise_eq_of_notMem W a _ hx]
      exact hKb k hk (x,t) ⟨exterior_compl R ▸ hx,ht⟩

theorem decay_sq : Integrable (fun x : ℝ³ ↦ ((1 + ‖x‖^2)⁻¹)^2) := by
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ³)) (r := 4) (by norm_num) using 1
  funext x
  rw [inv_pow,show -(4 : ℝ)/2 = -(2:ℕ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast]

set_option maxHeartbeats 1500000 in
theorem phase_exterior {L T B : ℝ} (hL : 0 < L) (hT : 0 < T) (hB : 1 ≤ B)
    {γ : ℝ → ℝ → ℝ³} (hs : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, Periodic (γ · t) L) (hγ : ∀ t ∈ Icc 0 T, ∀ s, ‖γ s t‖ ≤ B) :
    let θ : Point → ℝ := fun p ↦ farPhase L (γ · p.2) p.1
    Bounded (exterior (2*B)) T θ ∧ Square (exterior (2*B)) T θ := by
  intro θ
  let W := exterior (2*B)
  let K := Icc (0:ℝ) T
  have hW := exterior_open (2*B)
  have hu := unique hW hT
  have hK := uniqueDiffOn_Icc hT
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hh : W ⊆ exterior B := fun x hx ↦ (by linarith : B ≤ 2*B).trans_lt hx
  have hθ : ContDiffOn ℝ ∞ θ (domain W T) :=
    (farPhase_eq hL (convex_Icc 0 T) hK hs hper hγ).1.mono (prod_mono_left hh)
  have : Fact (0 < L) := ⟨hL⟩
  have hdecay (n : ℕ) : ∃ C ≥ 0, ∀ k ≤ n, ∀ p ∈ domain W T,
      ‖iteratedFDerivWithin ℝ k θ (domain W T) p‖ ≤ C*(1+‖p.1‖^2)⁻¹ := by
    obtain ⟨M,_,hM⟩ := ModulationTime.compact_family hT (n+2) hs hper
    obtain ⟨C,hC,hModel⟩ := integrated_bound (P := ℝ) hL hB₀ (fun _ ↦ M) n model_smooth
    refine ⟨2*C,by positivity,fun k hk p hp ↦ ?_⟩
    let μ := ‖p.1‖⁻¹
    have hp₁ : 2*B < ‖p.1‖ := hp.1
    have hp₀ : 0 < ‖p.1‖ := by linarith
    have hμ : 0 < μ := inv_pos.mpr hp₀
    have hμ₁ : μ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hμB : μ ∈ Icc 0 (2*B)⁻¹ := ⟨hμ.le,inv_anti₀ (by positivity) hp₁.le⟩
    let O : Set ℝ³ := W ∩ (fun x : ℝ³ ↦ μ • x) ⁻¹' annulus
    have hsc : ContDiff ℝ ∞ (fun x : ℝ³ ↦ μ • x) := contDiff_const_smul μ
    have haOpen : IsOpen ((fun x : ℝ³ ↦ μ • x) ⁻¹' annulus) := annulus_open.preimage hsc.continuous
    have hO : IsOpen O := hW.inter haOpen
    have hx : μ • p.1 ∈ annulus := by
      change 3/4 < ‖μ • p.1‖ ∧ ‖μ • p.1‖ < 5/4
      rw [norm_smul,Real.norm_of_nonneg hμ.le,inv_mul_cancel₀ hp₀.ne']
      norm_num
    have hpO : p ∈ domain O T := ⟨⟨hp.1,hx⟩,hp.2⟩
    let A : Point →L[ℝ] (ℝ × ℝ³) := (snd ℝ ℝ³ ℝ).prod (μ • fst ℝ ℝ³ ℝ)
    have hA : ‖A‖ ≤ 1 := by
      apply A.opNorm_le_bound zero_le_one
      intro q
      change ‖(q.2, μ • q.1)‖ ≤ 1 * ‖q‖
      rw [one_mul,Prod.norm_def,Prod.norm_def,norm_smul,Real.norm_of_nonneg hμ.le]
      exact max_le (le_max_right ‖q.1‖ ‖q.2‖)
        ((mul_le_of_le_one_left (norm_nonneg q.1) hμ₁).trans (le_max_left ‖q.1‖ ‖q.2‖))
    have H := (hModel (convex_Icc 0 T) hK hM hγ μ hμB).affine A.toContinuousAffineMap
      (hK.prod annulus_open.uniqueDiffOn) (unique hO hT) (fun q hq ↦ ⟨hq.2,hq.1.2⟩) hA
    have hEq : EqOn θ (fun q ↦ μ^2 • integrated L γ μ model (A q)) (domain O T) := by
      intro q hq
      exact phase_scaled hμ L (γ · q.2) q.1
    let M : ℝ →L[ℝ] ℝ := (μ^2) • ContinuousLinearMap.id ℝ ℝ
    have hb := (H.clm M (unique hO hT)).congr hEq
    have hn : domain W T =ᶠ[𝓝 p] domain O T := by
      filter_upwards [(haOpen.preimage continuous_fst).mem_nhds
        (show p ∈ Prod.fst ⁻¹' ((fun x : ℝ³ ↦ μ • x) ⁻¹' annulus) from hx)] with q hq
      exact ⟨fun h ↦ ⟨⟨h.1,hq⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩
    rw [iteratedFDerivWithin_congr_set hn k]
    refine (hb.bound k hk p hpO).trans ?_
    have h1 : 1 ≤ ‖p.1‖^2 := one_le_pow₀ (by linarith)
    have hM' : ‖M‖ ≤ μ^2 := by
      rw [show M = (μ^2) • ContinuousLinearMap.id ℝ ℝ from rfl,norm_smul,
        norm_id, mul_one,Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_right hM' hC).trans ?_
    rw [show μ^2 = (‖p.1‖^2)⁻¹ from inv_pow _ _]
    calc
      _ = C / ‖p.1‖^2 := by ring
      _ ≤ (2*C) / (1+‖p.1‖^2) := (div_le_div_iff₀ (sq_pos_of_pos hp₀) (by positivity)).mpr
        (by nlinarith only [mul_nonneg hC (sub_nonneg.mpr h1)])
      _ = _ := by ring
  refine ⟨fun n ↦ ?_,⟨hθ,fun n ↦ ?_⟩⟩
  · obtain ⟨C,hC,h⟩ := hdecay n
    exact ⟨C,⟨hC,hθ,fun k hk p hp ↦ (h k hk p hp).trans
      (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))⟩⟩
  · obtain ⟨C,hC,h⟩ := hdecay n
    let a (x : ℝ³) := (1+‖x‖^2)⁻¹
    have hi := decay_sq.integrableOn (s := W)
    refine ⟨C^2 * ∫ x in W, a x ^ 2,fun t ht ↦
      ⟨fun x ↦ C*a x,Square.scale_majorant hi le_rfl |>.1,Square.scale_majorant hi le_rfl |>.2,
        fun k hk x hx ↦ h k hk (x,t) ⟨hx,ht⟩⟩⟩

end GPFilament.StageRegular
