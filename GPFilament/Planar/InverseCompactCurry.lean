/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Currying a smooth family over a compact set -/

@[expose] public section

open Set Filter Function Metric
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

variable {P X F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
theorem eventually_uniform_sub_on_compact {U : Set P} {K : Set X} (hK : IsCompact K)
    {G : P × X → F} (hG : ContinuousOn G (U ×ˢ K)) {a : P} (ha : a ∈ U)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in 𝓝[U] a, ∀ x ∈ K, ‖G (b, x) - G (a, x)‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J (p : U × K) := G (p.1, p.2)
  have hc : Continuous J := continuousOn_iff_continuous_domRestrict.mp hG |>.comp
    ((continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal).subtype_mk (fun p ↦ ⟨p.1.2, p.2.2⟩))
  let a₀ : U := ⟨a, ha⟩
  have he : ∀ᶠ b in 𝓝 a₀, ∀ x : K, ‖J (b, x) - J (a₀, x)‖ < ε := by
    have hh := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := a₀) (P := fun b x ↦ ‖J (b, x) - J (a₀, x)‖ < ε)
    simpa only [mem_univ, true_implies] using hh
      (fun x _ ↦ ((hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt.eventually_lt
        continuousAt_const (by simpa using hε) :
          ∀ᶠ p : U × K in 𝓝 (a₀, x), ‖J p - J (a₀, p.2)‖ < ε))
  rw [← map_nhds_subtypeVal a₀, Filter.eventually_map]
  exact he.mono fun b hb x hx ↦ hb ⟨x, hx⟩

/-- Bundle the spatial slices on a compact set, extending the parameter map by zero off its domain. -/
def compactCurry {U : Set P} {K : Set X} {G : P × X → F}
    (hG : ContinuousOn G (U ×ˢ K)) (a : P) : C(K, F) := by
  classical
  exact if ha : a ∈ U then
    ⟨fun x => G (a, x), hG.comp_continuous
      (continuous_const.prodMk continuous_subtypeVal) fun x => ⟨ha, x.2⟩⟩
  else 0

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
@[simp]
theorem compactCurry_apply {U : Set P} {K : Set X} {G : P × X → F}
    (hG : ContinuousOn G (U ×ˢ K)) {a : P} (ha : a ∈ U) (x : K) :
    compactCurry hG a x = G (a, x) := by simp [compactCurry, ha]

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
theorem continuousOn_compactCurry {U : Set P} {K : Set X} (hK : IsCompact K)
    {G : P × X → F} (hG : ContinuousOn G (U ×ˢ K)) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ContinuousOn (compactCurry hG) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  intro a ha
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_uniform_sub_on_compact hK hG ha (half_pos hε), self_mem_nhdsWithin] with b hb hbu
  rw [dist_eq_norm]
  refine ((ContinuousMap.norm_le _ (le_of_lt (half_pos hε))).2 (fun x => ?_)).trans_lt (half_lt_self hε)
  simpa only [sub_apply, compactCurry_apply hG hbu, compactCurry_apply hG ha] using (hb x x.2).le

/-- Applying the operator at each point, as a bounded map into continuous functions. -/
def continuousMapApply {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    C(K, P →L[ℝ] F) →L[ℝ] (P →L[ℝ] C(K, F)) := by
  let L (D : C(K, P →L[ℝ] F)) : P →L[ℝ] C(K, F) :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨fun x => D x v, D.continuous.clm_apply continuous_const⟩
        map_add' := fun u v => by ext x; exact (D x).map_add u v
        map_smul' := fun c v => by ext x; exact (D x).map_smul c v }
      ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
        ((D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm D x) (norm_nonneg v)))
  exact LinearMap.mkContinuous
    { toFun := L
      map_add' := fun D E => by ext v x; rfl
      map_smul' := fun c D => by ext v x; rfl }
    1 (fun D => by
      change ‖L D‖ ≤ 1 * ‖D‖
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg D) _)

@[simp]
theorem continuousMapApply_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (D : C(K, P →L[ℝ] F)) (v : P) (x : K) : continuousMapApply D v x = D x v := rfl

omit [NormedSpace ℝ X] in
theorem hasFDerivWithinAt_compactCurry {U : Set P} {K : Set X} (hU : Convex ℝ U) (hK : IsCompact K)
    {G : P × X → F} {D : P × X → P →L[ℝ] F} (hG : ContinuousOn G (U ×ˢ K))
    (hD : ContinuousOn D (U ×ˢ K))
    (hd : ∀ a ∈ U, ∀ x ∈ K, HasFDerivWithinAt (fun b => G (b, x)) (D (a, x)) U a)
    {a : P} (ha : a ∈ U) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    HasFDerivWithinAt (compactCurry hG) (continuousMapApply (compactCurry hD a)) U a := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (eventually_uniform_sub_on_compact hK hD ha hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let V := U ∩ ball a r
  have hV : Convex ℝ V := hU.inter (convex_ball _ _)
  have haV : a ∈ V := ⟨ha, mem_ball_self hr⟩
  filter_upwards [inter_mem_nhdsWithin U (ball_mem_nhds a hr)] with b hb
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  simp only [sub_apply, compactCurry_apply hG hb.1, compactCurry_apply hG ha,
    continuousMapApply_apply, compactCurry_apply hD ha]
  let R (p : P) := G (p, x) - D (a, x) p
  have hR (p : P) (hp : p ∈ V) : HasFDerivWithinAt R (D (p, x) - D (a, x)) V p :=
    (((hd p hp.1 x x.2).sub (D (a, x)).hasFDerivWithinAt).mono inter_subset_left)
  have hbound (p : P) (hp : p ∈ V) : ‖D (p, x) - D (a, x)‖ ≤ ε :=
    (hsub ⟨hball hp.2, hp.1⟩ x x.2).le
  convert hV.norm_image_sub_le_of_norm_hasFDerivWithin_le hR hbound haV hb using 2
  dsimp [R]
  rw [map_sub]
  abel

theorem contDiffOn_compactCurry {U : Set P} {K : Set X} (hU : Convex ℝ U) (hUd : UniqueDiffOn ℝ U)
    (hK : IsCompact K) (hKd : UniqueDiffOn ℝ K) {G : P × X → F}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ K)) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ContDiffOn ℝ ∞ (compactCurry hG.continuousOn) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr (continuousOn_compactCurry hK hG.continuousOn)
  | succ n ih =>
    let L : ((P × X) →L[ℝ] F) →L[ℝ] (P →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ P (P × X) F).flip (ContinuousLinearMap.inl ℝ P X)
    let D (z : P × X) := L (fderivWithin ℝ G (U ×ˢ K) z)
    have hD : ContDiffOn ℝ ∞ D (U ×ˢ K) :=
      L.contDiff.comp_contDiffOn (hG.fderivWithin (hUd.prod hKd) (by simp))
    have hd (a : P) (ha : a ∈ U) (x : X) (hx : x ∈ K) :
        HasFDerivWithinAt (fun b => G (b, x)) (D (a, x)) U a := by
      have h := ((hG (a, x) ⟨ha, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hi : HasFDerivAt (fun b : P => (b, x)) (ContinuousLinearMap.inl ℝ P X) a :=
        (hasFDerivAt_id a).prodMk (hasFDerivAt_const x a)
      exact h.comp a hi.hasFDerivWithinAt (fun b hb => show (b, x) ∈ U ×ˢ K from ⟨hb, hx⟩)
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hUd]
    refine ⟨by simp, _, continuousMapApply.contDiff.comp_contDiffOn (ih hD), fun a ha => ?_⟩
    exact hasFDerivWithinAt_compactCurry hU hK hG.continuousOn hD.continuousOn hd ha

end GPFilament
