/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyCoefficient

/-! # Preparing slow backgrounds and the fast-time forcing -/

@[expose] public noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology NNReal

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel CurveMap MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {L T μ : ℝ} [Fact (0 < L)] {hT : 0 < T}
variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set P}

def timeMap (μ : ℝ) : (ℝ × (ℝ × P)) →L[ℝ] (ℝ × (ℝ × P)) :=
  (fst ℝ ℝ (ℝ × P)).prod
    ((μ⁻¹ • (fst ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P))).prod (snd ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P)))

theorem timeMap_apply (μ : ℝ) (x : ℝ × (ℝ × P)) :
    timeMap μ x = (x.1,(x.2.1/μ,x.2.2)) := by
  change (x.1,(μ⁻¹*x.2.1,x.2.2)) = _
  rw [div_eq_mul_inv,mul_comm]

theorem timeMap_norm_le (hμ : 1 ≤ μ) : ‖timeMap (P := P) μ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  change max ‖x.1‖ (max ‖μ⁻¹*x.2.1‖ ‖x.2.2‖) ≤ 1*max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
  rw [one_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hμ₀.le)]
  exact max_le_max le_rfl (max_le_max (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hμ)) le_rfl)

theorem timeMap_maps (hμ : 0 < μ) : MapsTo (timeMap (P := P) μ) (familyDomain T μ K) (familyDomain T 1 K) := by
  intro x hx
  rw [timeMap_apply]
  refine ⟨mem_univ _,?_,hx.2.2⟩
  rw [one_mul]
  exact ⟨div_nonneg hx.2.1.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm] using hx.2.1.2)⟩

theorem slow_family_jet (hT : 0 < T) (hμ : 1 ≤ μ) (hu : UniqueDiffOn ℝ K)
    {f : ℝ → ℝ × P → F} {n : ℕ} {B : ℝ} (h : JetBound n (familyDomain T 1 K) (uncurry f) B) :
    JetBound n (familyDomain T μ K) (fun x ↦ f x.1 (x.2.1/μ,x.2.2)) B := by
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  let A := (timeMap (P := P) μ).toContinuousAffineMap
  have hm : MapsTo A (familyDomain T μ K) (familyDomain T 1 K) := timeMap_maps hμ₀
  refine (h.affine A (family_unique hT zero_lt_one hu)
    (family_unique hT hμ₀ hu) hm (timeMap_norm_le hμ)).congr ?_
  intro x hx
  rw [comp_apply,show A x = timeMap μ x from rfl,timeMap_apply]
  rfl

theorem smooth_slow_forcing (hμ : 0 < μ) {f : ℝ → ℝ × P → F}
    (h : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × P) ↦ f x.1 (x.2.1/μ,x.2.2)) (familyDomain T μ K)) :
    ContDiffOn ℝ ∞ (uncurry f) (familyDomain T 1 K) := by
  have hm : MapsTo (timeMap (P := P) μ⁻¹) (familyDomain T 1 K) (familyDomain T μ K) := by
    intro x hx
    rw [timeMap_apply,div_inv_eq_mul]
    have ht : x.2.1 ∈ Icc 0 T := ⟨hx.2.1.1,by simpa only [one_mul] using hx.2.1.2⟩
    refine ⟨mem_univ _,⟨mul_nonneg ht.1 hμ.le,?_⟩,hx.2.2⟩
    exact (mul_le_mul_of_nonneg_right ht.2 hμ.le).trans_eq (mul_comm _ _)
  refine (h.comp (timeMap (P := P) μ⁻¹).contDiff.contDiffOn hm).congr ?_
  intro x hx
  simp only [comp_apply,timeMap_apply,div_inv_eq_mul,uncurry,mul_div_cancel_right₀ _ hμ.ne']

def graphFamily (f : ℝ → ℝ × P → Value)
    (hs : ContDiffOn ℝ ∞ (uncurry f) (familyDomain T 1 K))
    (hf : ∀ v ∈ Icc 0 T ×ˢ K, Periodic (f · v) L ∧ ∀ s, (f s v).2 = (f 0 v).2)
    (q : P) : graphSpace L T := by
  classical
  by_cases hq : q ∈ K
  · apply ofPath (fun s t ↦ f s (t,q))
    · have hmap : MapsTo (fun x : X ↦ (x.1,(x.2,q))) (univ ×ˢ Icc 0 T) (familyDomain T 1 K) :=
        fun x hx ↦ ⟨mem_univ _,by simpa only [one_mul] using hx.2,hq⟩
      exact hs.comp (by fun_prop) hmap
    · exact fun t ht ↦ hf (t,q) ⟨ht,hq⟩
  · exact 0

omit [Fact (0 < L)] in
theorem graphFamily_apply {f : ℝ → ℝ × P → Value}
    {hs : ContDiffOn ℝ ∞ (uncurry f) (familyDomain T 1 K)}
    {hf : ∀ v ∈ Icc 0 T ×ˢ K, Periodic (f · v) L ∧ ∀ s, (f s v).2 = (f 0 v).2}
    {q : P} (hq : q ∈ K) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (graphFamily f hs hf q : ℝ → ℝ → StateValue) s t = split.symm (f s (t,q)) := by
  rw [graphFamily,dite_eq_left hq]
  exact ofPath_apply (f := fun s t ↦ f s (t,q)) s ht

omit [Fact (0 < L)] in
theorem graphFamily_fast_jet (hT : 0 < T) (hμ : 0 < μ) (hu : UniqueDiffOn ℝ K)
    {f : ℝ → ℝ × P → Value} {n : ℕ} {B : ℝ}
    {hs : ContDiffOn ℝ ∞ (uncurry f) (familyDomain T 1 K)}
    {hf : ∀ v ∈ Icc 0 T ×ˢ K, Periodic (f · v) L ∧ ∀ s, (f s v).2 = (f 0 v).2}
    (h : JetBound n (familyDomain T μ K) (fun x ↦ f x.1 (x.2.1/μ,x.2.2)) B) :
    JetBound n (K ×ˢ slab T μ)
      (fun x ↦ fastMixed μ 0 0 (graphFamily f hs hf x.1) x.2)
      (‖split.symm.toContinuousLinearMap‖*B) := by
  have hm : MapsTo (familyOrder P) (K ×ˢ slab T μ) (familyDomain T μ K) :=
    fun x hx ↦ ⟨mem_univ _,hx.2.2,hx.1⟩
  have hU := hu.prod (slab_unique hT hμ)
  refine ((h.affine (familyOrder P).toContinuousAffineMap (family_unique hT hμ hu) hU hm
    norm_familyOrder_le).clm split.symm.toContinuousLinearMap hU).congr ?_
  intro x hx
  have ht : x.2.2/μ ∈ Icc 0 T := by simpa only [slow_apply] using (slow_maps hμ hx.2).2
  change fastMixed μ 0 0 (graphFamily f hs hf x.1) x.2 = split.symm (f x.2.1 (x.2.2/μ,x.1))
  rw [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,graphFamily_apply hx.1 ht]

omit [Fact (0 < L)] in
theorem slice_graphJet (hT : 0 < T) (hμ : 0 < μ) (hu : UniqueDiffOn ℝ K)
    {w : P → graphSpace L T} {n : ℕ} {B : ℝ}
    (h : JetBound n (K ×ˢ slab T μ) (fun x ↦ fastMixed μ 0 0 (w x.1) x.2) B)
    {q : P} (hq : q ∈ K) : ‖jetMap hT hμ n (w q)‖ ≤ B := by
  have hmq : MapsTo (spatialSection q) (slab T μ) (K ×ˢ slab T μ) := fun x hx ↦ by
    rw [spatialSection_apply]
    exact ⟨hq,hx⟩
  have h' := (h.affine (spatialSection q) (hu.prod (slab_unique hT hμ)) (slab_unique hT hμ)
    hmq (by simpa only [spatialSection_linear] using norm_inr_le_one ℝ P X)).congr
        (g := fastMixed μ 0 0 (w q)) (fun x hx ↦ by rw [comp_apply,spatialSection_apply])
  exact norm_jetMap_le hT hμ h.nonneg (fun j hj x hx ↦ h'.bound j hj x ⟨mem_univ _,hx.2⟩)

theorem translatedBase_bound (S : Setup (L := L) hT) {δ 𝔠 : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (hμ : 0 < μ) {z : P → graphSpace L T}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    {U : ℝ → ℝ × P → Value} {D E : ℝ} {n : ℕ}
    (hU : JetBound (n+8) (familyDomain T μ K) (uncurry U) D)
    (hBg : JetBound n (familyDomain T μ K) (fun x ↦ backgroundJet (S.b (x.2.1/μ)) δ 𝔠 x.1) E)
    (hshape : ∀ v ∈ Icc 0 (μ*T) ×ˢ K, Periodic (U · v) L ∧ ∀ s, (U s v).2 = (U 0 v).2)
    (he : ∀ x ∈ familyDomain T μ K, split (fastMixed μ 0 0 (z x.2.2) (x.1,x.2.1)) = U x.1 x.2) :
    JetBound n (familyDomain T μ K) (translatedBase S δ 𝔠 μ z) (max D E) ∧
      (n ≥ 1 → ∀ x ∈ familyDomain T μ K, ∀ a : AddCircle L, ‖translatedBase S δ 𝔠 μ z x a‖ ≤ max D E) ∧
      (n ≥ 1 → ∀ x ∈ familyDomain T μ K, LipschitzWith ⟨max D E, hU.nonneg.trans (le_max_left _ _)⟩
        (translatedBase S δ 𝔠 μ z x)) := by
  let V := Icc 0 (μ*T) ×ˢ K
  have hv := (uniqueDiffOn_Icc (mul_pos hμ hT)).prod hu
  let b₀ (x : ℝ × (ℝ × P)) := backgroundJet (S.b (x.2.1/μ)) δ 𝔠 x.1
  let p₀ (x : ℝ × (ℝ × P)) := (stateFamily U x,b₀ x)
  have hP := (stateFamily_bound hv hU).pair hBg (uniqueDiffOn_univ.prod hv)
  have ht (v : ℝ × P) (hv : v ∈ V) : v.1/μ ∈ Icc 0 T := by
    simpa only [slow_apply] using (slow_maps hμ (x := (0,v.1)) ⟨mem_univ _,hv.1⟩).2
  have hper : PeriodicFamily L V p₀ := fun v hv s ↦ Prod.ext
    (stateFamily_periodic (fun q hq ↦ (hshape q hq).1) v hv s)
    (backgroundFamily_periodic (b := fun q ↦ S.b (q.1/μ)) (fun q hq ↦
      ((S.backgrounds δ hδ 𝔠 h𝔠).slice _ (ht q hq)).1) v hv s)
  have hEq : EqOn (translatedBase S δ 𝔠 μ z) (circleFamily L p₀) (familyDomain T μ K) := by
    intro x hx
    rw [circleFamily_translate hP.smooth hper hx,translatedBase,
      S.decode_base δ 𝔠 (z x.2.2) (ht x.2 hx.2)]
    congr 1
    unfold stateFamily
    congr 1
    funext s
    have H (a : ℝ) : U a x.2 = (graphOf (z x.2.2) (x.2.1/μ) a,meanOf (z x.2.2) (x.2.1/μ)) := by
      rw [← he (a,x.2) ⟨mem_univ _,hx.2⟩,fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,split_graph]
    simp only [H,jetOf]
  have htail := circleFamily_bound ((convex_Icc _ _).prod hK) hv hP hper
  refine ⟨htail.congr hEq,?_ ,?_⟩
  · intro hn x hx a
    rw [hEq hx]
    exact (circleFamily_compact hv (hP.of_le_order hn) hper hx).1 a
  · intro hn x hx
    rw [hEq hx]
    exact (circleFamily_compact hv (hP.of_le_order hn) hper hx).2

end GPFilament.MotionFamily

end
