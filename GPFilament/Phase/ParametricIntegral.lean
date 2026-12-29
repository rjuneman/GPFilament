/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Derivatives
public import GPFilament.Curve.FinitePartIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation over a compact integration interval on locally convex domains -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function Asymptotics
open scoped Topology ContDiff Interval

namespace GPFilament.PhaseKernel

variable {H E J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
  (μ : Measure J) [IsFiniteMeasure μ]

private def integratePath : C(J,E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t, f t ∂μ
      map_add' := fun f g ↦ integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f ↦ integral_smul r (fun t ↦ f t) }
    (μ.real univ) fun f ↦ by
      exact (norm_integral_le_of_norm_le_const (C := ‖f‖)
        (Filter.Eventually.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm _ _)

omit [NormedSpace ℝ H] [NormedSpace ℝ E] [CompleteSpace E] [CompactSpace J]
  [MeasurableSpace J] [BorelSpace J] in
private theorem curry_continuousOn {S : Set H} {F : H → J → E}
    (hF : ContinuousOn (uncurry F) (S ×ˢ univ)) :
    ∃ G : H → C(J,E), ContinuousOn G S ∧ ∀ x ∈ S, ∀ t, G x t = F x t := by
  classical
  have hc (x : H) (hx : x ∈ S) : Continuous (F x) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hx,mem_univ t⟩
  let G (x : H) : C(J,E) := if hx : x ∈ S then ⟨F x,hc x hx⟩ else 0
  have he (x : H) (hx : x ∈ S) (t : J) : G x t = F x t := by simp [G,hx]
  refine ⟨G, ContinuousMap.continuousOn_of_continuousOn_uncurry G ?_, he⟩
  exact hF.congr fun ⟨x,t⟩ ht ↦ he x ht.1 t

omit [NormedSpace ℝ H] [CompleteSpace E] in
theorem integral_continuousOn {S : Set H} {F : H → J → E}
    (hF : ContinuousOn (uncurry F) (S ×ˢ univ)) :
    ContinuousOn (fun x ↦ ∫ t, F x t ∂μ) S := by
  obtain ⟨G,hG,he⟩ := curry_continuousOn hF
  apply ((integratePath μ).continuous.comp_continuousOn hG).congr
  intro x hx
  change _ = ∫ t, G x t ∂μ
  simp only [he x hx]

omit [CompleteSpace E] in
/-- At each point of a convex set intersected with an open set, compactness of the
integration domain makes the first-order remainder uniform in the integration variable. -/
theorem integral_hasFDerivWithinAt {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    {F : H → J → E} {D : H → J → (H →L[ℝ] E)} {x : H} (hx : x ∈ S ∩ U)
    (hF : ContinuousOn (uncurry F) ((S ∩ U) ×ˢ univ))
    (hD : ContinuousOn (uncurry D) ((S ∩ U) ×ˢ univ))
    (hd : ∀ y ∈ S ∩ U, ∀ t, HasFDerivWithinAt (F · t) (D y t) (S ∩ U) y) :
    HasFDerivWithinAt (fun y ↦ ∫ t, F y t ∂μ) (∫ t, D x t ∂μ) (S ∩ U) x := by
  obtain ⟨G,hG,he⟩ := curry_continuousOn hD
  have intF (y : H) (hy : y ∈ S ∩ U) : Integrable (F y) μ :=
    (hF.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hy,mem_univ t⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have intD : Integrable (D x) μ :=
    (hD.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hx,mem_univ t⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : 0 ≤ μ.real univ := measureReal_nonneg
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  let ε := c / (1 + μ.real univ)
  have heps : 0 < ε := div_pos hc (by positivity)
  have hcont := hG x hx
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ,hδ,huniform⟩ := hcont ε heps
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx.2
  let A := S ∩ Metric.ball x (min δ r)
  have hA : Convex ℝ A := hS.inter (convex_ball _ _)
  have hAs : A ⊆ S ∩ U := fun y hy ↦ ⟨hy.1,hball (Metric.ball_subset_ball (min_le_right _ _) hy.2)⟩
  have hxA : x ∈ A := ⟨hx.1,Metric.mem_ball_self (lt_min hδ hr)⟩
  have hh : ∀ᶠ y in 𝓝[S ∩ U] x, y ∈ A := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (lt_min hδ hr))] with y hy hy'
    exact ⟨hy.1,hy'⟩
  filter_upwards [hh] with y hy
  have coeff (p : H) (hp : p ∈ A) (t : J) : ‖D p t - D x t‖ ≤ ε := by
    have hu := huniform (hAs hp) ((Metric.mem_ball.mp hp.2).trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hu
    have H := (G p - G x).norm_coe_le_norm t
    change ‖G p t - G x t‖ ≤ ‖G p - G x‖ at H
    rw [he p (hAs hp),he x hx] at H
    exact H.trans hu.le
  have rem (t : J) :
      ‖F y t - F x t - D x t (y - x)‖ ≤ ε * ‖y - x‖ :=
    hA.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun p hp ↦ (hd p (hAs hp) t).mono hAs) (fun p hp ↦ coeff p hp t) hxA hy
  have hex :
      (∫ t, F y t - F x t - D x t (y-x) ∂μ) =
        (∫ t, F y t ∂μ) - (∫ t, F x t ∂μ) - (∫ t, D x t ∂μ) (y-x) := by
    rw [ContinuousLinearMap.integral_apply intD]
    have hdiff : Integrable (fun t ↦ F y t - F x t) μ :=
      (intF y (hAs hy)).sub (intF x hx)
    rw [integral_sub hdiff (intD.apply_continuousLinearMap (y-x)),
      integral_sub (intF y (hAs hy)) (intF x hx)]
  rw [← hex]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall rem)).trans (by
    have hεc : ε * μ.real univ ≤ c := by
      dsimp [ε]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hεc (norm_nonneg _))

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
/-- Integration commutes with the Taylor coefficients on the same locally convex domain. -/
theorem integral_taylor {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    {F : H → J → E} {p : H → J → FormalMultilinearSeries ℝ H E} {N : ℕ∞ω}
    (hF : ∀ t, HasFTaylorSeriesUpToOn N (F · t) (p · t) (S ∩ U))
    (hcont : ∀ n : ℕ, n ≤ N → ContinuousOn (uncurry fun x t ↦ p x t n) ((S ∩ U) ×ˢ univ)) :
    HasFTaylorSeriesUpToOn N (fun x ↦ ∫ t, F x t ∂μ)
      (fun x n ↦ ∫ t, p x t n ∂μ) (S ∩ U) := by
  have intP (n : ℕ) (hn : n ≤ N) (x : H) (hx : x ∈ S ∩ U) : Integrable (fun t ↦ p x t n) μ :=
    ((hcont n hn).comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hx,mem_univ t⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro x hx
    change (∫ t, p x t 0 ∂μ) 0 = ∫ t, F x t ∂μ
    rw [ContinuousMultilinearMap.integral_apply (intP 0 (by simp) x hx)]
    apply integral_congr_ae
    exact .of_forall fun t ↦ (hF t).zero_eq x hx
  · intro n hn x hx
    have hn' : (n.succ : ℕ∞ω) ≤ N := ENat.add_one_natCast_le_withTop_of_lt hn
    let C : (H [×n.succ]→L[ℝ] E) ≃L[ℝ] (H →L[ℝ] (H [×n]→L[ℝ] E)) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin n.succ ↦ H) E).toContinuousLinearEquiv
    change HasFDerivWithinAt (fun y ↦ ∫ t, p y t n ∂μ)
      (C (∫ t, p x t n.succ ∂μ)) (S ∩ U) x
    have he : (∫ t, C (p x t n.succ) ∂μ) = C (∫ t, p x t n.succ ∂μ) :=
      ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
        (E := H [×n.succ]→L[ℝ] E) (F := H →L[ℝ] (H [×n]→L[ℝ] E))
        C (fun t : J ↦ p x t n.succ)
    rw [← he]
    apply integral_hasFDerivWithinAt μ hS hU hx (hcont n hn.le)
    · exact C.continuous.comp_continuousOn (hcont n.succ hn')
    · intro y hy t
      exact (hF t).fderivWithin n hn y hy
  · intro n hn
    exact integral_continuousOn μ (hcont n hn)

omit [CompleteSpace E] in
/-- Taylor coefficients of an integral are integrals of the restricted Taylor coefficients. -/
theorem interval_integral_taylor {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSu : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    {n : ℕ} (hF : ContDiffOn ℝ n (uncurry F) ((S ∩ U) ×ˢ Icc a b)) :
    HasFTaylorSeriesUpToOn (n : ℕ∞ω) (fun x ↦ ∫ t in a..b, F x t)
      (fun x j ↦ ∫ t : Icc a b,
        (iteratedFDerivWithin ℝ j (uncurry F) ((S ∩ U) ×ˢ Icc a b) (x,t.val)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ) ∂Field.intervalMeasure) (S ∩ U) := by
  let T := S ∩ U
  let I := Icc a b
  let q (x : H) (t : I) (n : ℕ) :=
    (iteratedFDerivWithin ℝ n (uncurry F) (T ×ˢ I) (x,t.val)).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ)
  have htube : UniqueDiffOn ℝ (T ×ˢ I) := hSu.prod (uniqueDiffOn_Icc hab)
  have hh := hF.ftaylorSeriesWithin htube
  have ht (t : I) : HasFTaylorSeriesUpToOn (n : ℕ∞ω) (F · t.val) (q · t) T := by
    exact (hh.comp_continuousAffineMap (freezeRight t.val)).mono (fun x hx ↦ ⟨hx,t.property⟩)
  have hq (j : ℕ) (hj : j ≤ n) : ContinuousOn (uncurry fun x t ↦ q x t j) (T ×ˢ univ) := by
    let B : ((H × ℝ) [×j]→L[ℝ] E) →L[ℝ] (H [×j]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ)
    let A (p : H × I) : H × ℝ := (p.1,p.2)
    have hA : Continuous A := continuous_id.prodMap continuous_subtypeVal
    have hm : MapsTo A (T ×ˢ univ) (T ×ˢ I) := fun x hx ↦ ⟨hx.1,x.2.property⟩
    have hC := (hh.cont j (by exact_mod_cast hj)).comp hA.continuousOn hm
    exact B.continuous.comp_continuousOn hC
  have h := (integral_taylor (Field.intervalMeasure (a := a) (b := b)) hS hU ht
    (fun j hj ↦ hq j (by exact_mod_cast hj)))
  refine h.congr fun x _ ↦ ?_
  exact (Field.integral_intervalMeasure hab.le (F x)).symm

omit [CompleteSpace E] in
/-- Parametric integration of a jointly smooth kernel on a compact real interval. -/
theorem interval_integral_contDiffOn {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSu : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, F x t) (S ∩ U) :=
  contDiffOn_infty.mpr fun n ↦ (interval_integral_taylor hS hU hSu hab
    (hF.of_le (show (n : ℕ∞ω) ≤ ∞ by simp))).contDiffOn

omit [CompleteSpace E] in
theorem interval_integral_iterated {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSu : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    {n : ℕ} (hF : ContDiffOn ℝ n (uncurry F) ((S ∩ U) ×ˢ Icc a b)) {x : H} (hx : x ∈ S ∩ U) :
    iteratedFDerivWithin ℝ n (fun x ↦ ∫ t in a..b, F x t) (S ∩ U) x =
      ∫ t in a..b, iteratedFDerivWithin ℝ n (F · t) (S ∩ U) x := by
  rw [← (interval_integral_taylor hS hU hSu hab hF).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hSu hx,
    ← Field.integral_intervalMeasure hab.le]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  exact (affine_iterated (freezeRight t.val) (hSu.prod (uniqueDiffOn_Icc hab)) hSu
    (fun _ hp ↦ ⟨hp,t.property⟩) hx hF).symm

section Mixed

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def normalSlice (x : H) (t : ℝ) : Z →ᴬ[ℝ] (H × Z) × ℝ :=
  { toFun := fun z ↦ ((x,z),t)
    linear := (LinearMap.inr ℝ H Z).prod 0
    map_vadd' := fun p q ↦ by simp
    cont := (continuous_const.prodMk continuous_id).prodMk continuous_const }

omit [CompleteSpace E] in
/-- Mixed parameter and normal derivatives commute with the compact-interval integral. -/
theorem interval_integral_mixed {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSu : UniqueDiffOn ℝ (S ∩ U)) {V : Set Z} (hV : IsOpen V) {a b : ℝ} (hab : a < b)
    {F : (H × Z) × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F (((S ∩ U) ×ˢ V) ×ˢ Icc a b))
    (n k : ℕ) {x : H} (hx : x ∈ S ∩ U) {z : Z} (hz : z ∈ V) :
    (iteratedFDerivWithin ℝ n
      (fun p ↦ iteratedFDeriv ℝ k (fun w ↦ ∫ t in a..b, F ((p,w),t)) z) (S ∩ U) x =
    ∫ t in a..b, iteratedFDerivWithin ℝ n
      (fun p ↦ iteratedFDeriv ℝ k (fun w ↦ F ((p,w),t)) z) (S ∩ U) x) ∧
    IntervalIntegrable (fun t ↦ iteratedFDerivWithin ℝ n
      (fun p ↦ iteratedFDeriv ℝ k (fun w ↦ F ((p,w),t)) z) (S ∩ U) x) volume a b := by
  let T := S ∩ U
  let K := (T ×ˢ V) ×ˢ Icc a b
  let D (p : H) (t : ℝ) := iteratedFDeriv ℝ k (fun w ↦ F ((p,w),t)) z
  have hK : UniqueDiffOn ℝ K := (hSu.prod hV.uniqueDiffOn).prod (uniqueDiffOn_Icc hab)
  let A : Z →L[ℝ] (H × Z) × ℝ := (ContinuousLinearMap.inr ℝ H Z).prod 0
  let B : (((H × Z) × ℝ) [×k]→L[ℝ] E) →L[ℝ] (Z [×k]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ A)
  have he (p : H) (hp : p ∈ T) (t : ℝ) (ht : t ∈ Icc a b) :
      D p t = B (iteratedFDerivWithin ℝ k F K ((p,z),t)) := by
    unfold D
    rw [← iteratedFDerivWithin_of_isOpen k hV hz]
    exact affine_iterated (normalSlice p t) hK hV.uniqueDiffOn (fun _ h ↦ ⟨⟨hp,h⟩,ht⟩) hz
      (hF.of_le (by simp))
  have hD : ContDiffOn ℝ ∞ (uncurry D) (T ×ˢ Icc a b) := by
    let j (p : H × ℝ) : (H × Z) × ℝ := ((p.1,z),p.2)
    have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
    have hm : MapsTo j (T ×ˢ Icc a b) K := fun _ h ↦ ⟨⟨h.1,hz⟩,h.2⟩
    exact (B.contDiff.comp_contDiffOn ((iterated_smooth hK hF k).comp hj.contDiffOn hm)).congr
      (fun p hp ↦ he p.1 hp.1 p.2 hp.2)
  have hZ (p : H) (hp : p ∈ T) : ContDiffOn ℝ ∞ (fun w : Z × ℝ ↦ F ((p,w.1),w.2)) (V ×ˢ Icc a b) := by
    let j (q : Z × ℝ) : (H × Z) × ℝ := ((p,q.1),q.2)
    have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
    exact hF.comp hj.contDiffOn (fun _ h ↦ ⟨⟨hp,h.1⟩,h.2⟩)
  have hh : EqOn (fun p ↦ iteratedFDeriv ℝ k (fun w ↦ ∫ t in a..b, F ((p,w),t)) z)
      (fun p ↦ ∫ t in a..b, D p t) T := by
    intro p hp
    have HZ : ContDiffOn ℝ k (uncurry fun (w : Z) (t : ℝ) ↦ F ((p,w),t))
        (((univ : Set Z) ∩ V) ×ˢ Icc a b) :=
      (hZ p hp).of_le (show (k:ℕ∞ω) ≤ ∞ by simp) |>.mono (by rw [univ_inter])
    have hmem : z ∈ (univ : Set Z) ∩ V := ⟨mem_univ _,hz⟩
    have H := interval_integral_iterated (F := fun w t ↦ F ((p,w),t))
      (convex_univ (𝕜 := ℝ) (E := Z)) hV (by simp [hV.uniqueDiffOn]) hab (n := k)
      HZ hmem
    simpa only [univ_inter,iteratedFDerivWithin_of_isOpen k hV hz] using H
  constructor
  · rw [hh.iteratedFDerivWithin n hx]
    exact interval_integral_iterated hS hU hSu hab (hD.of_le (by simp)) hx
  · let A : (((H × ℝ) [×n]→L[ℝ] (Z [×k]→L[ℝ] E))) →L[ℝ]
        (H [×n]→L[ℝ] (Z [×k]→L[ℝ] E)) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ)
    have hTu : UniqueDiffOn ℝ (T ×ˢ Icc a b) := hSu.prod (uniqueDiffOn_Icc hab)
    have hc := (A.continuous.comp_continuousOn (iterated_smooth hTu hD n).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun t : ℝ ↦ (x,t)) (Icc a b) (T ×ˢ Icc a b) from fun _ ht ↦ ⟨hx,ht⟩)
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    refine hc.congr ?_
    intro t ht
    let B := freezeRight (H := H) t
    have hAffine := affine_iterated B hTu hSu (fun _ hx ↦ ⟨hx,ht⟩) hx
        (hD.of_le (show (n:ℕ∞ω) ≤ ∞ by simp))
    change iteratedFDerivWithin ℝ n (D · t) T x =
      (iteratedFDerivWithin ℝ n (uncurry D) (T ×ˢ Icc a b) (x,t)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ) at hAffine
    exact hAffine

end Mixed

end GPFilament.PhaseKernel

end
