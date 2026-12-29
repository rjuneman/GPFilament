/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormSupport
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Integration of the localized quadratic fluxes -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- A common integrable bound for a field and its first derivatives to the specified power. -/
structure JetEnvelope (S : Set ℝ³) (p : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) : Prop where
  diff (x) : x ∈ S → DifferentiableAt ℝ f x
  envelope : ∃ K : ℝ³ → ℝ, Integrable K ∧ (∀ x, 0 ≤ K x) ∧
    ∀ x ∈ S, ‖f x‖^p ≤ K x ∧ ∀ i, ‖dx i f x‖^p ≤ K x

namespace JetEnvelope

variable {S : Set ℝ³} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

theorem congr {f g : ℝ³ → E} (hf : JetEnvelope S p f) (hg : ∀ x ∈ S, f =ᶠ[𝓝 x] g) : JetEnvelope S p g := by
  obtain ⟨K,hK,hK₀,hbf⟩ := hf.envelope
  refine ⟨fun x hx ↦ (hf.diff x hx).congr_of_eventuallyEq (hg x hx).symm,K,hK,hK₀,fun x hx ↦ ?_⟩
  rw [← (hg x hx).eq_of_nhds]
  refine ⟨(hbf x hx).1,fun i ↦ ?_⟩
  unfold dx
  rw [← (hg x hx).fderiv_eq]
  exact (hbf x hx).2 i

theorem map (L : E →L[ℝ] F) {f : ℝ³ → E} (hf : JetEnvelope S p f) :
    JetEnvelope S p (fun x ↦ L (f x)) := by
  obtain ⟨K,hK,hK₀,hbf⟩ := hf.envelope
  refine ⟨fun x hx ↦ L.differentiableAt.comp x (hf.diff x hx),fun x ↦ ‖L‖^p * K x,hK.const_mul _,
    fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (hK₀ x),fun x hx ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) p).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hbf x hx).1 (by positivity))
  · have he := congrArg (fun A : ℝ³ →L[ℝ] F ↦ A (e i))
      (L.hasFDerivAt.comp x (hf.diff x hx).hasFDerivAt).fderiv
    change dx i (fun x ↦ L (f x)) x = L (dx i f x) at he
    rw [he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) p).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left ((hbf x hx).2 i) (by positivity))

theorem add {f g : ℝ³ → E} (hf : JetEnvelope S 1 f) (hg : JetEnvelope S 1 g) :
    JetEnvelope S 1 (fun x ↦ f x + g x) := by
  obtain ⟨K,hK,hK₀,hbf⟩ := hf.envelope
  obtain ⟨L,hL,hL₀,hcg⟩ := hg.envelope
  refine ⟨fun x hx ↦ (hf.diff x hx).add (hg.diff x hx),fun x ↦ K x + L x,hK.add hL,
    fun x ↦ add_nonneg (hK₀ x) (hL₀ x),fun x hx ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · simpa only [pow_one] using (norm_add_le _ _).trans
      (add_le_add (by simpa using (hbf x hx).1) (by simpa using (hcg x hx).1))
  · unfold dx
    rw [fderiv_fun_add (hf.diff x hx) (hg.diff x hx)]
    change ‖dx i f x + dx i g x‖^1 ≤ _
    simpa only [pow_one] using (norm_add_le _ _).trans
      (add_le_add (by simpa using (hbf x hx).2 i) (by simpa using (hcg x hx).2 i))

theorem neg {f : ℝ³ → E} (hf : JetEnvelope S p f) : JetEnvelope S p (fun x ↦ -f x) := by
  obtain ⟨K,hK,hK₀,hbf⟩ := hf.envelope
  refine ⟨fun x hx ↦ (hf.diff x hx).neg,K,hK,hK₀,fun x hx ↦ ⟨by simpa using (hbf x hx).1,fun i ↦ ?_⟩⟩
  unfold dx
  rw [fderiv_fun_neg]
  change ‖-dx i f x‖^p ≤ _
  rw [norm_neg]
  exact (hbf x hx).2 i

theorem mul {f g : ℝ³ → ℝ} (hf : JetEnvelope S 2 f) (hg : JetEnvelope S 2 g) :
    JetEnvelope S 1 (fun x ↦ f x * g x) := by
  obtain ⟨K,hK,hK₀,hbf⟩ := hf.envelope
  obtain ⟨L,hL,hL₀,hcg⟩ := hg.envelope
  refine ⟨fun x hx ↦ (hf.diff x hx).mul (hg.diff x hx),fun x ↦ K x+L x,hK.add hL,
    fun x ↦ add_nonneg (hK₀ x) (hL₀ x),fun x hx ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · rw [pow_one,norm_mul]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖),(hbf x hx).1,(hcg x hx).1,hK₀ x,hL₀ x]
  · rw [pow_one,dx_mul_at (hf.diff x hx) (hg.diff x hx)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    nlinarith [sq_nonneg (‖f x‖ - ‖dx i g x‖),sq_nonneg (‖dx i f x‖ - ‖g x‖),
      (hbf x hx).1,(hcg x hx).1,(hbf x hx).2 i,(hcg x hx).2 i]

theorem weighted {K : Type*} [NormedRing K] [NormedAlgebra ℝ K] {a f : ℝ³ → K}
    (ha : Coefficient S a) (hf : JetEnvelope S p f) (hp : p = 1 ∨ p = 2) :
    JetEnvelope S p (fun x ↦ a x * f x) := by
  obtain ⟨M,hM,hba⟩ := ha.bound
  obtain ⟨B,hB,hB₀,hbf⟩ := hf.envelope
  refine ⟨fun x hx ↦ (ha.diff x hx).mul (hf.diff x hx),fun x ↦ (2*M)^p*B x,hB.const_mul _,
    fun x ↦ mul_nonneg (pow_nonneg (by positivity) _) (hB₀ x),fun x hx ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · have hb : ‖a x * f x‖ ≤ (2*M) * ‖f x‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hba x hx).1.trans (by linarith)) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hb p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hbf x hx).1 (pow_nonneg (by positivity) _)
  · rw [dx_mul_at (ha.diff x hx) (hf.diff x hx)]
    have he : ‖a x * dx i f x + dx i a x * f x‖ ≤ M * ‖dx i f x‖ + M * ‖f x‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hba x hx).1 (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hba x hx).2 i) (norm_nonneg _))))
    refine (pow_le_pow_left₀ (norm_nonneg _) he p).trans ?_
    rcases hp with rfl | rfl
    · simp only [pow_one] at hbf ⊢
      calc
        _ ≤ M * B x + M * B x := add_le_add (mul_le_mul_of_nonneg_left ((hbf x hx).2 i) hM)
          (mul_le_mul_of_nonneg_left (hbf x hx).1 hM)
        _ = _ := by ring
    · rw [← mul_add, mul_pow, mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left (hbf x hx).1 (sq_nonneg M),
        mul_le_mul_of_nonneg_left ((hbf x hx).2 i) (sq_nonneg M),
        mul_nonneg (sq_nonneg M) (sq_nonneg (‖dx i f x‖-‖f x‖))]

theorem normSq {f : ℝ³ → ℂ} (hf : JetEnvelope S 2 f) : JetEnvelope S 1 (densityWeight f) := by
  have hr := hf.map Complex.reCLM
  have hi := hf.map Complex.imCLM
  refine ((hr.mul hr).add (hi.mul hi)).congr (fun x _ ↦ .of_forall fun y ↦ ?_)
  simp only [densityWeight,← real_inner_self_eq_norm_sq,real_inner_complex]
  rfl

end JetEnvelope

theorem sobolev_jet {S : Set ℝ³} {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) : JetEnvelope S 2 h := by
  let K (x : ℝ³) := ‖h x‖^2 + ∑ i, ‖dx i h x‖^2
  have hh₀ := (memLp_two_iff_integrable_sq_norm (l2 hh).aestronglyMeasurable).mp (l2 hh)
  have hd (i : Fin 3) := l2 (partial_sobolev hh i)
  have hi : Integrable K := hh₀.add (integrable_finsetSum _ (fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (hd i).aestronglyMeasurable).mp (hd i)))
  refine ⟨fun x _ ↦ hh.1.differentiable (by simp) x,K,hi,fun _ ↦ by dsimp [K]; positivity,fun x _ ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · exact le_add_of_nonneg_right (by positivity)
  · exact (Finset.single_le_sum (f := fun i ↦ ‖dx i h x‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _))

theorem cutoff_weight_integrable {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) {f : ℝ³ → ℝ} (hf : Integrable f) :
    Integrable (fun x ↦ (1-a x) * f x) ∧ Integrable (fun x ↦ a x * f x) := by
  obtain ⟨B,hB⟩ := ha.2 0
  have hb : Bounded a := ⟨ha.1.continuous,B,fun x ↦ (norm_iteratedFDeriv_zero (f := a)).symm.le.trans (hB x)⟩
  exact ⟨(by simpa only [sub_eq_add_neg] using ((Bounded.const (1 : ℝ)).add hb.neg).mulL1 hf),hb.mulL1 hf⟩

/-- Integration by parts with a cutoff supported on the region where the flux is regular. -/
theorem integrate_cutoff_flux {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) {f : ℝ³ → ℝ}
    (hf : JetEnvelope (tsupport a) 1 f) (i : Fin 3) :
    Integrable (fun x ↦ a x * dx i f x) ∧ Integrable (fun x ↦ dx i a x * f x) ∧
      (∫ x, a x * dx i f x) = -(∫ x, dx i a x * f x) := by
  obtain ⟨B,hB,hba⟩ := (cutoff_coefficient (S := tsupport a) ha).bound
  obtain ⟨K,hK,hK₀,hbf⟩ := hf.envelope
  have hzero {x : ℝ³} (hx : x ∉ tsupport a) : a =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hx] with y hy
    exact notMem_support.mp (fun h ↦ hy (subset_tsupport _ h))
  have hza {x : ℝ³} (hx : x ∉ tsupport a) : a x = 0 := (hzero hx).eq_of_nhds
  have hzd {x : ℝ³} (hx : x ∉ tsupport a) : dx i a x = 0 := by
    unfold dx
    rw [(hzero hx).fderiv_eq]
    simp
  have hc : Differentiable ℝ (fun x ↦ a x * f x) := by
    intro x
    by_cases hx : x ∈ tsupport a
    · exact (ha.1.differentiable (by simp) x).mul (hf.diff x hx)
    · apply (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hzero hx] with y hy
      simp [hy]
  have hp (x : ℝ³) : dx i (fun x ↦ a x * f x) x = a x * dx i f x + dx i a x * f x := by
    by_cases hx : x ∈ tsupport a
    · exact dx_mul_at (ha.1.differentiable (by simp) x) (hf.diff x hx) i
    · have he : (fun x ↦ a x * f x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hzero hx] with y hy
        simp [hy]
      simp [dx,he.fderiv_eq,hza hx,show fderiv ℝ a x (e i) = 0 from hzd hx]
  have hbd (x : ℝ³) : ‖dx i a x * f x‖ ≤ B*K x := by
    by_cases hx : x ∈ tsupport a
    · rw [norm_mul]
      exact mul_le_mul ((hba x hx).2 i) (by simpa using (hbf x hx).1) (norm_nonneg _) hB
    · simp [hzd hx,mul_nonneg hB (hK₀ x)]
  have hcont : Continuous fun x ↦ dx i a x * f x := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ tsupport a
    · exact ((smooth_dx ha.1 i).continuous.continuousAt).mul (hf.diff x hx).continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hx] with y hy
      simp [hzd hy]
  have hI₂ := (hK.const_mul B).mono' hcont.aestronglyMeasurable (.of_forall hbd)
  have hI₀ : Integrable (fun x ↦ a x * f x) := (hK.const_mul B).mono' hc.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport a
      · rw [norm_mul]
        exact mul_le_mul (hba x hx).1 (by simpa using (hbf x hx).1) (norm_nonneg _) hB
      · simp [hza hx,mul_nonneg hB (hK₀ x)])
  have hI : Integrable (dx i (fun x ↦ a x * f x)) := by
    refine (hK.const_mul (2*B)).mono' (measurable_fderiv_apply_const (𝕜 := ℝ)
      (fun x ↦ a x * f x) (e i)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [hp x]
    have hmain : ‖a x * dx i f x‖ ≤ B * K x := by
      by_cases hx : x ∈ tsupport a
      · rw [norm_mul]
        exact mul_le_mul (hba x hx).1 (by simpa only [pow_one] using (hbf x hx).2 i) (norm_nonneg _) hB
      · rw [hza hx,zero_mul,norm_zero]
        exact mul_nonneg hB (hK₀ x)
    exact (norm_add_le _ _).trans ((add_le_add hmain (hbd x)).trans_eq (by ring))
  have he : (fun x ↦ a x * dx i f x) = fun x ↦ dx i (fun x ↦ a x * f x) x - dx i a x * f x := by
    funext x
    rw [hp x,add_sub_cancel_right]
  refine ⟨he ▸ hI.sub hI₂,hI₂,?_⟩
  rw [he,integral_sub hI hI₂,integral_partial_zero hc i hI₀ hI,zero_sub]

/-- An integrable density differing on the cutoff support by the divergence of a controlled flux. -/
theorem cutoff_split {a g r : ℝ³ → ℝ} (ha : IsBoundedSmooth a) (hg : Integrable g)
    {f : Fin 3 → ℝ³ → ℝ} (hf : ∀ i, JetEnvelope (tsupport a) 1 (f i))
    (he : ∀ x ∈ tsupport a, g x = r x + ∑ i, dx i (f i) x) :
    Integrable (fun x ↦ a x * r x) ∧ (∫ x, g x) = (∫ x, (1-a x)*g x) + (∫ x, a x*r x) -
      ∫ x, ∑ i, dx i a x * f i x := by
  have hw := cutoff_weight_integrable ha hg
  let A (x : ℝ³) := a x * g x
  let R (x : ℝ³) := a x * r x
  let B (i : Fin 3) (x : ℝ³) := a x * dx i (f i) x
  let C (i : Fin 3) (x : ℝ³) := dx i a x * f i x
  have hs (x : ℝ³) : A x = R x + ∑ i, B i x := by
    by_cases hx : x ∈ tsupport a
    · dsimp [A,R,B]; rw [he x hx,mul_add,Finset.mul_sum]
    · have h₀ : a x = 0 := notMem_support.mp (fun h ↦ hx (subset_tsupport _ h))
      simp [A,R,B,h₀]
  have h₁ (i : Fin 3) := integrate_cutoff_flux ha (hf i) i
  have hsum : Integrable (fun x ↦ ∑ i, B i x) := integrable_finsetSum _ (fun i _ ↦ (h₁ i).1)
  have hR : Integrable R := by
    have h : R = fun x ↦ A x - ∑ i, B i x := funext fun x ↦ by rw [hs x,add_sub_cancel_right]
    rw [h]; exact hw.2.sub hsum
  have hfull : g = fun x ↦ (1-a x)*g x + (R x + ∑ i, B i x) := by
    funext x
    rw [← hs x]
    simp only [A]
    ring
  refine ⟨hR,?_⟩
  change (∫ x, g x) = (∫ x, (1-a x)*g x) + (∫ x, R x) - ∫ x, ∑ i, C i x
  have hs₀ : Integrable (fun x ↦ R x + ∑ i, B i x) := hR.add hsum
  conv_lhs => rw [hfull]
  rw [integral_add hw.1 hs₀,integral_add hR hsum,
    integral_finsetSum _ (fun i _ ↦ (h₁ i).1),integral_finsetSum _ (fun i _ ↦ (h₁ i).2.1)]
  have heq (i : Fin 3) : (∫ x, B i x) = -(∫ x, C i x) := (h₁ i).2.2
  simp only [heq,Finset.sum_neg_distrib,B,C]
  ring

end GPFilament.PhaseForm
