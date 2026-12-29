/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SobolevJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Completeness of the smooth Sobolev scale on a closed slab -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace GPFilament

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem slabJet_sub {T : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (hG : ContDiffOn ℝ ∞ (uncurry G) (slab T))
    (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabJet T k (F-G) x t = slabJet T k F x t - slabJet T k G x t := by
  let p := (x,t)
  have hp : p ∈ slab T := ⟨mem_univ _,ht⟩
  exact iteratedFDerivWithin_sub_apply ((hF p hp).of_le (by simp)) ((hG p hp).of_le (by simp))
    (slab_uniqueDiff hT) hp

private theorem slab_sub {T : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) : IsSlabSobolev T (F-G) := by
  refine ⟨hF.1.sub hG.1, fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := hF.2 k
  obtain ⟨B,hB⟩ := hG.2 k
  refine ⟨2*(A+B), fun t ht ↦ ?_⟩
  have hh (x : ℝ³) : ‖slabJet T k (F-G) x t‖^2 ≤
      2 * (‖slabJet T k F x t‖^2 + ‖slabJet T k G x t‖^2) := by
    rw [slabJet_sub hT hF.1 hG.1 k x ht]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by
      nlinarith [sq_nonneg (‖slabJet T k F x t‖ - ‖slabJet T k G x t‖)])
  have hi := ((hA t ht).1.add (hB t ht).1).const_mul 2
  obtain ⟨hj,hj'⟩ := square_integral_comparison
    (slice_continuous (F := F-G) hT (hF.1.sub hG.1) k ht).aestronglyMeasurable hi hh
  refine ⟨hj, hj'.trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul]
  rw [integral_add (hA t ht).1 (hB t ht).1]
  linarith [(hA t ht).2, (hB t ht).2]

/-- On a convex set, uniform convergence of derivatives and pointwise convergence of values
preserve the within derivative, including on the boundary. -/
private theorem derivative_of_uniform_limit {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set E} (hs : Convex ℝ s) {f : ℕ → E → V} {g : E → V}
    {D : ℕ → E → E →L[ℝ] V} {d : E → E →L[ℝ] V}
    (hf : ∀ n x, x ∈ s → HasFDerivWithinAt (f n) (D n x) s x)
    (hu : TendstoUniformlyOn D d atTop s) (hd : ContinuousOn d s)
    (hg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt g (d x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hd' : ∀ᶠ y in 𝓝[s] x, dist (d y) (d x) < ε/2 :=
    hd x hx (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp hd'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)]
    with y hy hy'
  let U := ball x r ∩ s
  have hU : Convex ℝ U := (convex_ball x r).inter hs
  have hxU : x ∈ U := ⟨mem_ball_self hr,hx⟩
  have hyU : y ∈ U := ⟨hy',hy⟩
  have he : ∀ᶠ n in atTop, ∀ z ∈ s, dist (D n z) (d z) < ε/2 :=
    ((Metric.tendstoUniformlyOn_iff.mp hu) (ε/2) (half_pos hε)).mono fun n hn z hz ↦
      by simpa only [dist_comm] using hn z hz
  have hest : ∀ᶠ n in atTop, ‖f n y - f n x - d x (y-x)‖ ≤ ε * ‖y-x‖ := by
    filter_upwards [he] with n hn
    have hh := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ f n z - d x z) (f' := fun z ↦ D n z - d x)
      (fun z hz ↦ ((hf n z (inter_subset_right (show z ∈ U from hz))).mono inter_subset_right).sub (d x).hasFDerivAt.hasFDerivWithinAt)
      (C := ε) (fun z hz ↦ by
        rw [← dist_eq_norm]
        exact ((dist_triangle _ (d z) _).trans_lt (add_lt_add (hn z (inter_subset_right (show z ∈ U from hz))) (hr' hz))).le.trans_eq
          (by ring)) hxU hyU
    simpa only [map_sub, sub_sub_sub_comm] using hh
  exact le_of_tendsto (((hg y hy).sub (hg x hx)).sub tendsto_const_nhds).norm hest

private theorem fatou_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {w : X → ℝ} {A : ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hv₀ : ∀ n x, 0 ≤ v n x)
    (hw : AEStronglyMeasurable w μ) (hw₀ : ∀ x, 0 ≤ w x)
    (hl : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 (w x)))
    (hA : ∀ᶠ n in atTop, Integrable (v n) μ ∧ ∫ x, v n x ∂μ ≤ A) :
    Integrable w μ ∧ (∫ x, w x ∂μ) ≤ A := by
  obtain ⟨n,hn⟩ := hA.exists
  have hA₀ : 0 ≤ A := (integral_nonneg (hv₀ n)).trans hn.2
  have hlin : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≤ ENNReal.ofReal A := calc
    _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (v n x)) atTop ∂μ := by
      exact lintegral_congr fun x ↦ ((ENNReal.continuous_ofReal.tendsto (w x)).comp (hl x)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (v n x) ∂μ) atTop :=
      lintegral_liminf_le' (fun n ↦ (hv n).aemeasurable.ennreal_ofReal)
    _ ≤ _ := liminf_le_of_frequently_le' (hA.mono fun n hn ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (.of_forall (hv₀ n))]
      exact ENNReal.ofReal_le_ofReal hn.2).frequently
  have hi : Integrable w μ := by
    refine ⟨hw, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hn (x : X) : ‖w x‖ = w x := Real.norm_of_nonneg (hw₀ x)
    simpa only [hn] using hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hw₀) hw]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hA₀)

/-- The smooth Sobolev class is complete for simultaneous uniform-in-time bounds at every order. -/
theorem sobolev_scale {T : ℝ} (hT : 0 < T) {F : ℕ → ℝ³ → ℝ → ℂ} (hF : ∀ n, IsSlabSobolev T (F n))
    (hc : ∀ k, ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ n' ≥ N, SlabBound T k η (F n - F n')) :
    ∃ G, IsSlabSobolev T G ∧ (∀ k, ∀ η > 0, ∃ N, ∀ n ≥ N, SlabBound T k η (F n - G)) ∧
      ∀ x, ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ F n x t) atTop (𝓝 (G x t)) := by
  let J (k n : ℕ) (p : P) := iteratedFDerivWithin ℝ k (uncurry (F n)) (slab T) p
  obtain ⟨C,hC,h⟩ := slab_jet_sup
  have hCau (k : ℕ) : UniformCauchySeqOn (J k) atTop (slab T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let a := (ε / (2*(C+1)))^2
    have hpos : 0 < ε / (2*(C+1)) := by positivity
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨N₀,h₀⟩ := hc (k+0) a ha
    obtain ⟨N₁,h₁⟩ := hc (k+1) a ha
    obtain ⟨N₂,h₂⟩ := hc (k+2) a ha
    let N := max N₀ (max N₁ N₂)
    refine ⟨N, fun n hn m hm p hp ↦ ?_⟩
    have hbound (j : ℕ) (hj : j ≤ 2) : SlabBound T (k+j) a (F n - F m) := by
      interval_cases j
      · exact h₀ n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
      · exact h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
          m ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
      · exact h₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
          m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
    have hj := h hT (slab_sub hT (hF n) (hF m)) k hbound p.1 p.2 hp.2
    rw [slabJet_sub hT (hF n).1 (hF m).1 k p.1 hp.2] at hj
    change ‖J k n p - J k m p‖ ≤ C*√a at hj
    rw [dist_eq_norm]
    refine hj.trans_lt ?_
    dsimp [a]
    rw [Real.sqrt_sq hpos.le, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  classical
  have hlim (k : ℕ) (p : P) : ∃ L, Tendsto (fun n ↦ J k n p) atTop (𝓝 L) ∨ p ∉ slab T := by
    by_cases hp : p ∈ slab T
    · obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete ((hCau k).cauchySeq hp)
      exact ⟨L,Or.inl hL⟩
    · exact ⟨0,Or.inr hp⟩
  choose L hL using hlim
  have hJ (k : ℕ) : TendstoUniformlyOn (J k) (L k) atTop (slab T) :=
    (hCau k).tendstoUniformlyOn_of_tendsto (fun p hp ↦ (hL k p).resolve_right (not_not_intro hp))
  have hcont (k : ℕ) : ContinuousOn (L k) (slab T) :=
    (hJ k).continuousOn (.of_forall fun n ↦
      (hF n).1.continuousOn_iteratedFDerivWithin (by simp) (slab_uniqueDiff hT))
  let G (x : ℝ³) (t : ℝ) := (L 0 (x,t)).curry0
  let Q (p : P) : FormalMultilinearSeries ℝ P ℂ := fun k ↦ L k p
  have hQ : HasFTaylorSeriesUpToOn ∞ (uncurry G) Q (slab T) := by
    constructor
    · intro p _
      rfl
    · intro k _ p hp
      let U := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ P) ℂ
      have hu : TendstoUniformlyOn (fun n y ↦ U (J (k+1) n y))
          (fun y ↦ U (L (k+1) y)) atTop (slab T) :=
        U.isometry.uniformContinuous.comp_tendstoUniformlyOn (hJ (k+1))
      exact derivative_of_uniform_limit (convex_univ.prod (convex_Icc 0 T))
        (fun n y hy ↦ ((hF n).1.ftaylorSeriesWithin (slab_uniqueDiff hT)).fderivWithin k (by simp) y hy)
        hu (U.continuous.comp_continuousOn (hcont (k+1))) (fun y hy ↦ (hJ k).tendsto_at hy) hp
    · intro k _
      exact hcont k
  have hG := hQ.contDiffOn
  have he (k : ℕ) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : L k (x,t) = slabJet T k G x t :=
    hQ.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) (slab_uniqueDiff hT) ⟨mem_univ _,ht⟩
  have hdiff (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ N, ∀ n ≥ N, SlabBound T k η (F n - G) := by
    obtain ⟨N,hN⟩ := hc k η hη
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    refine fatou_integral (v := fun m x ↦ ‖slabJet T k (F n - F m) x t‖^2)
      (w := fun x ↦ ‖slabJet T k (F n - G) x t‖^2)
      (fun m ↦ ((slice_continuous (F := F n - F m) hT ((hF n).1.sub (hF m).1) k ht).norm.pow 2).aestronglyMeasurable)
      (fun _ _ ↦ sq_nonneg _) ((slice_continuous (F := F n - G) hT ((hF n).1.sub hG) k ht).norm.pow 2).aestronglyMeasurable
      (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
      ((eventually_ge_atTop N).mono (fun m hm ↦ hN n hn m hm t ht))
    have hh : Tendsto (fun m ↦ slabJet T k (F n) x t - J k m (x,t)) atTop
        (𝓝 (slabJet T k (F n) x t - L k (x,t))) :=
      tendsto_const_nhds.sub ((hJ k).tendsto_at ⟨mem_univ x,ht⟩)
    rw [he k x t ht] at hh
    change Tendsto (fun m ↦ ‖slabJet T k (F n-F m) x t‖^2) atTop
      (𝓝 (‖slabJet T k (F n-G) x t‖^2))
    rw [slabJet_sub hT (hF n).1 hG k x ht]
    exact (hh.norm.pow 2).congr' (.of_forall fun m ↦ by
      exact congrArg (fun L ↦ ‖L‖^2) (slabJet_sub hT (hF n).1 (hF m).1 k x ht).symm)
  have hGS : IsSlabSobolev T G := by
    refine ⟨hG, fun k ↦ ?_⟩
    obtain ⟨N,hN⟩ := hdiff k zero_lt_one
    obtain ⟨A,hA⟩ := (hF N).2 k
    refine ⟨2*(A+1), fun t ht ↦ ?_⟩
    have hh (x : ℝ³) : ‖slabJet T k G x t‖^2 ≤
        2 * (‖slabJet T k (F N) x t‖^2 + ‖slabJet T k (F N-G) x t‖^2) := by
      have heq : slabJet T k G x t = slabJet T k (F N) x t - slabJet T k (F N-G) x t := by
        rw [slabJet_sub hT (hF N).1 hG k x ht, sub_sub_cancel]
      rw [heq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by
        nlinarith [sq_nonneg (‖slabJet T k (F N) x t‖ - ‖slabJet T k (F N-G) x t‖)])
    have hi := ((hA t ht).1.add (hN N le_rfl t ht).1).const_mul 2
    obtain ⟨hj,hj'⟩ := square_integral_comparison (slice_continuous hT hG k ht).aestronglyMeasurable hi hh
    refine ⟨hj, hj'.trans ?_⟩
    simp only [Pi.add_apply, integral_const_mul]
    rw [integral_add (hA t ht).1 (hN N le_rfl t ht).1]
    linarith [(hA t ht).2, (hN N le_rfl t ht).2]
  refine ⟨G,hGS,(fun k η hη ↦ hdiff k hη),fun x t ht ↦ ?_⟩
  have hz := (continuousMultilinearCurryFin0 ℝ P ℂ).continuous.tendsto (L 0 (x,t))
  exact hz.comp ((hJ 0).tendsto_at ⟨mem_univ x,ht⟩)

end GPFilament

end
