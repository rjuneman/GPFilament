/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import all Mathlib.Analysis.Normed.Operator.NormedSpace
import all Mathlib.Analysis.Normed.Module.Multilinear.Basic
import all Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! # Smooth compact parameter integrals on convex domains -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Wave

variable {H A E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ H] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedSpace ℝ E] [CompleteSpace E] in
private theorem uniform_on_compact {s : Set H} {K : Set A} (hK : IsCompact K)
    {G : H × A → E} (hG : ContinuousOn G (s ×ˢ K)) {x : H} (hx : x ∈ s)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝[s] x, ∀ z ∈ K, ‖G (y,z)-G (x,z)‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J (p : s × K) := G (p.1,p.2)
  have hc : Continuous J := continuousOn_iff_continuous_domRestrict.mp hG |>.comp
    ((continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal).subtype_mk (fun p ↦ ⟨p.1.2,p.2.2⟩))
  let x₀ : s := ⟨x,hx⟩
  have he : ∀ᶠ y in 𝓝 x₀, ∀ z : K, ‖J (y,z)-J (x₀,z)‖ < ε := by
    have hh := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := x₀) (P := fun y z ↦ ‖J (y,z)-J (x₀,z)‖ < ε)
    simpa only [mem_univ,true_implies] using hh
      (fun z _ ↦ ((hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt.eventually_lt
        continuousAt_const (by simpa using hε) :
          ∀ᶠ p : s × K in 𝓝 (x₀,z), ‖J p-J (x₀,p.2)‖ < ε))
  rw [← map_nhds_subtypeVal x₀]
  rw [Filter.eventually_map]
  exact he.mono fun y hy z hz ↦ hy ⟨z,hz⟩

omit [NormedSpace ℝ A] [CompleteSpace E] in
private theorem compact_integral_derivative {s : Set H} {K : Set A} (hs : Convex ℝ s) (hK : IsCompact K)
    {μ : Measure A} [IsLocallyFiniteMeasure μ] {V : Set A} (hV : V ⊆ K)
    {F : H × A → E} {D : H × A → H →L[ℝ] E}
    (hF : ContinuousOn F (s ×ˢ K)) (hD : ContinuousOn D (s ×ˢ K))
    (hDer : ∀ x ∈ s, ∀ z ∈ K, HasFDerivWithinAt (fun y ↦ F (y,z)) (D (x,z)) s x)
    {x : H} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y ↦ ∫ z in V, F (y,z) ∂μ) (∫ z in V, D (x,z) ∂μ) s x := by
  have hIF {y : H} (hy : y ∈ s) : IntegrableOn (fun z ↦ F (y,z)) V μ :=
    ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ show (y,z) ∈ s ×ˢ K from ⟨hy,hz⟩)).integrableOn_compact hK).mono_set hV
  have hID : IntegrableOn (fun z ↦ D (x,z)) V μ :=
    ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ show (x,z) ∈ s ×ˢ K from ⟨hx,hz⟩)).integrableOn_compact hK).mono_set hV
  have hfinite := (measure_mono hV).trans_lt (hK.measure_lt_top (μ := μ))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := ε / (1 + μ.real V)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (uniform_on_compact hK hD hx hδ)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hN
  let u := s ∩ ball x r
  have hu : Convex ℝ u := hs.inter (convex_ball _ _)
  have hxu : x ∈ u := ⟨hx,mem_ball_self hr⟩
  filter_upwards [inter_mem_nhdsWithin s (ball_mem_nhds x hr)] with y hy
  have hyu : y ∈ u := hy
  have hb (z : A) (hz : z ∈ K) :
      ‖F (y,z)-F (x,z)-D (x,z) (y-x)‖ ≤ δ*‖y-x‖ := by
    let R (w : H) := F (w,z)-D (x,z) w
    have hR (w : H) (hw : w ∈ u) : HasFDerivWithinAt R (D (w,z)-D (x,z)) u w :=
      (((hDer w hw.1 z hz).sub (D (x,z)).hasFDerivWithinAt).mono inter_subset_left)
    have hB (w : H) (hw : w ∈ u) : ‖D (w,z)-D (x,z)‖ ≤ δ :=
      (hsub ⟨hball hw.2,hw.1⟩ z hz).le
    convert hu.norm_image_sub_le_of_norm_hasFDerivWithin_le hR hB hxu hyu using 2
    dsimp [R]
    rw [map_sub]
    abel
  rw [ContinuousLinearMap.integral_apply hID]
  have hdiff : (∫ z in V, F (y,z) ∂μ) - (∫ z in V, F (x,z) ∂μ) -
      (∫ z in V, D (x,z) (y-x) ∂μ) = ∫ z in V, F (y,z)-F (x,z)-D (x,z) (y-x) ∂μ := by
    calc
      _ = (∫ z in V, F (y,z)-F (x,z) ∂μ) - (∫ z in V, D (x,z) (y-x) ∂μ) := by
        rw [integral_sub (hIF hyu.1) (hIF hx)]
      _ = _ := by
        simpa only [Pi.sub_apply] using
          (integral_sub ((hIF hyu.1).sub (hIF hx)) (hID.apply_continuousLinearMap (y-x))).symm
  rw [hdiff]
  exact (norm_setIntegral_le_of_norm_le_const hfinite (fun z hz ↦ hb z (hV hz))).trans
    (by
      have hh : δ * μ.real V ≤ ε := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (y-x))])

private def partialMap (H A E : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((H × A) →L[ℝ] E) →L[ℝ] (H →L[ℝ] E) :=
  ContinuousLinearMap.compL ℝ H (H × A) E |>.flip (ContinuousLinearMap.inl ℝ H A)

omit [MeasurableSpace A] [BorelSpace A] [CompleteSpace E] in
private theorem partial_hasFDeriv {s : Set H} {K : Set A} {F : H × A → E}
    (hF : ContDiffOn ℝ ∞ F (s ×ˢ K)) {x : H} (hx : x ∈ s) {z : A} (hz : z ∈ K) :
    HasFDerivWithinAt (fun y ↦ F (y,z))
      (partialMap H A E (fderivWithin ℝ F (s ×ˢ K) (x,z))) s x := by
  have he : HasFDerivAt (fun y : H ↦ (y,z)) (ContinuousLinearMap.inl ℝ H A) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  have hh : HasFDerivWithinAt F (fderivWithin ℝ F (s ×ˢ K) (x,z)) (s ×ˢ K) (x,z) :=
    ((hF (x,z) ⟨hx,hz⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact hh.comp x (he.hasFDerivWithinAt (s := s)) (fun y hy ↦ show (y,z) ∈ s ×ˢ K from ⟨hy,hz⟩)

omit [CompleteSpace E] in
private theorem smooth_setIntegral_within {s : Set H} {K : Set A} (hs : Convex ℝ s) (hd : UniqueDiffOn ℝ s)
    (hK : IsCompact K) (hKd : UniqueDiffOn ℝ K)
    {μ : Measure A} [IsLocallyFiniteMeasure μ] {V : Set A} (hV : V ⊆ K)
    {F : H × A → E} (hF : ContDiffOn ℝ ∞ F (s ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ z in V, F (x,z) ∂μ) s := by
  let p := ftaylorSeriesWithin ℝ F (s ×ˢ K)
  have hp := hF.ftaylorSeriesWithin (hd.prod hKd)
  let q (x : H) (z : A) (i : ℕ) :=
    (p (x,z) i).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ H A)
  have hq (z : A) (hz : z ∈ K) : HasFTaylorSeriesUpToOn ∞ (fun x ↦ F (x,z)) (q · z) s := by
    let g : H →ᴬ[ℝ] (H × A) :=
      { toFun := fun x ↦ (x,z)
        linear := LinearMap.inl ℝ H A
        map_vadd' := fun _ _ ↦ by simp
        cont := continuous_id.prodMk continuous_const }
    exact (hp.comp_continuousAffineMap g).mono (fun x hx ↦ show (x,z) ∈ s ×ˢ K from ⟨hx,hz⟩)
  have hc (i : ℕ) : ContinuousOn (fun z : H × A ↦ q z.1 z.2 i) (s ×ˢ K) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp_continuousOn (hp.cont i (by simp))
  have hi (i : ℕ) {y : H} (hy : y ∈ s) : IntegrableOn (q y · i) V μ :=
    (((hc i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ show (y,z) ∈ s ×ˢ K from ⟨hy,hz⟩)).integrableOn_compact hK).mono_set hV
  let Q (x : H) (i : ℕ) := ∫ z in V, q x z i ∂μ
  have hQ : HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ z in V, F (x,z) ∂μ) Q s := by
    constructor
    · intro x hx
      simp only [Q, ContinuousMultilinearMap.curry0_apply]
      rw [ContinuousMultilinearMap.integral_apply (hi 0 hx)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hV (ae_restrict_mem hK.measurableSet)] with z hz
      exact (hq z hz).zero_eq x hx
    · intro i hi' x hx
      let L : (H [×i+1]→L[ℝ] E) ≃L[ℝ] (H →L[ℝ] H [×i]→L[ℝ] E) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) ↦ H) E).toContinuousLinearEquiv
      have hD (z : A) (hz : z ∈ K) := (hq z hz).fderivWithin i hi'
      change HasFDerivWithinAt (Q · i) (L (Q x (i+1))) s x
      have hL : L (Q x (i+1)) = ∫ z in V, L (q x z (i+1)) ∂μ := by
        unfold Q
        exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
          (E := H [×i+1]→L[ℝ] E) (F := H →L[ℝ] (H [×i]→L[ℝ] E)) (μ := μ.restrict V) L (q x · (i+1))).symm
      rw [hL]
      exact compact_integral_derivative hs hK hV (hc i)
        (L.continuous.comp_continuousOn (hc (i+1))) (fun y hy z hz ↦ hD z hz y hy) hx
    · intro i _ x hx
      change Tendsto (Q · i) (𝓝[s] x) (𝓝 (Q x i))
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ := ε / (1 + μ.real V)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hu := uniform_on_compact hK (hc i) hx hδ
      filter_upwards [hu, self_mem_nhdsWithin] with y hy hys
      rw [dist_eq_norm]
      change ‖Q y i-Q x i‖ < ε
      rw [show Q y i-Q x i = ∫ z in V, (q y z i-q x z i) ∂μ from
        (integral_sub (hi i hys) (hi i hx)).symm]
      refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hV).trans_lt hK.measure_lt_top)
        (fun z hz ↦ (hy z (hV hz)).le)).trans_lt ?_
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
  exact hQ.contDiffOn

omit [CompleteSpace E] in
private theorem fderivWithin_setIntegral_apply {s : Set H} {K : Set A}
    (hs : Convex ℝ s) (hd : UniqueDiffOn ℝ s) (hK : IsCompact K) (hKd : UniqueDiffOn ℝ K)
    {μ : Measure A} [IsLocallyFiniteMeasure μ] {V : Set A} (hV : V ⊆ K)
    {F : H × A → E} (hF : ContDiffOn ℝ ∞ F (s ×ˢ K)) {x : H} (hx : x ∈ s) (v : H) :
    fderivWithin ℝ (fun y ↦ ∫ z in V, F (y,z) ∂μ) s x v =
      ∫ z in V, fderivWithin ℝ (fun y ↦ F (y,z)) s x v ∂μ := by
  let D (p : H × A) := partialMap H A E (fderivWithin ℝ F (s ×ˢ K) p)
  have hc : ContinuousOn D (s ×ˢ K) :=
    ((partialMap H A E).contDiff.comp_contDiffOn
      (hF.fderivWithin (hd.prod hKd) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞))).continuousOn
  have hh (y : H) (hy : y ∈ s) (z : A) (hz : z ∈ K) :
      HasFDerivWithinAt (fun y ↦ F (y,z)) (D (y,z)) s y := partial_hasFDeriv hF hy hz
  have hI : IntegrableOn (fun z ↦ D (x,z)) V μ :=
    ((hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ show (x,z) ∈ s ×ˢ K from ⟨hx,hz⟩)).integrableOn_compact hK).mono_set hV
  rw [(compact_integral_derivative hs hK hV hF.continuousOn hc hh hx).fderivWithin (hd x hx),
    ContinuousLinearMap.integral_apply hI]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hV (ae_restrict_mem hK.measurableSet)] with z hz
  exact congrArg (fun L : H →L[ℝ] E ↦ L v) ((hh x hx z hz).fderivWithin (hd x hx)).symm


end GPFilament.Wave

end
