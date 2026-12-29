/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Derivatives
import Mathlib.Topology.Order.Compact

/-! # Uniform derivative bounds for the normalized phase kernels -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace GPFilament.PhaseKernel

variable {H E F G : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common bound for all derivatives through order `N` on a domain. -/
structure JetBound (N : ℕ) (S : Set H) (f : H → E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ContDiffOn ℝ ∞ f S
  bound : ∀ i ≤ N, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ C

namespace JetBound

variable {N : ℕ} {S : Set H} {f : H → E} {g : H → F} {C D : ℝ}

theorem mapsTo_ball (h : JetBound N S f C) : MapsTo f S (Metric.closedBall 0 C) := by
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDerivWithin_zero] using
    h.bound 0 (Nat.zero_le _) x hx

theorem mono (h : JetBound N S f C) (hCD : C ≤ D) : JetBound N S f D :=
  ⟨h.nonneg.trans hCD,h.smooth,fun i hi x hx ↦ (h.bound i hi x hx).trans hCD⟩

theorem congr (h : JetBound N S f C) {g : H → E} (he : EqOn g f S) : JetBound N S g C :=
  ⟨h.nonneg,h.smooth.congr he,fun i hi x hx ↦ by
    rw [he.iteratedFDerivWithin i hx]
    exact h.bound i hi x hx⟩

theorem const (a : E) : JetBound N S (fun _ ↦ a) ‖a‖ := by
  refine ⟨norm_nonneg _,contDiffOn_const,?_⟩
  intro i hi x hx
  by_cases h : i = 0
  · subst i
    rw [norm_iteratedFDerivWithin_zero]
  · rw [iteratedFDerivWithin_const_of_ne h,Pi.zero_apply,norm_zero]
    exact norm_nonneg _

theorem clm (h : JetBound N S f C) (A : E →L[ℝ] F) (hs : UniqueDiffOn ℝ S) :
    JetBound N S (A ∘ f) (‖A‖*C) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg, A.contDiff.comp_contDiffOn h.smooth,?_⟩
  intro i hi x hx
  exact (A.norm_iteratedFDerivWithin_comp_left (h.smooth x hx) hs hx (by simp : (i : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left (h.bound i hi x hx) (norm_nonneg _))

theorem pair (hf : JetBound N S f C) (hg : JetBound N S g D) (hs : UniqueDiffOn ℝ S) :
    JetBound N S (fun x ↦ (f x,g x)) (max C D) := by
  refine ⟨hf.nonneg.trans (le_max_left _ _),hf.smooth.prodMk hg.smooth,?_⟩
  intro i hi x hx
  rw [iteratedFDerivWithin_prodMk (hf.smooth x hx) (hg.smooth x hx) hs hx
    (by simp : (i : ℕ∞ω) ≤ ∞), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.bound i hi x hx) (hg.bound i hi x hx)

theorem bilinear (B : E →L[ℝ] F →L[ℝ] G) (hf : JetBound N S f C) (hg : JetBound N S g D)
    (hs : UniqueDiffOn ℝ S) :
    JetBound N S (fun x ↦ B (f x) (g x)) (‖B‖*(2:ℝ)^N*C*D) := by
  have hC := hf.nonneg
  have hD := hg.nonneg
  refine ⟨by positivity,(B.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth,?_⟩
  intro i hi x hx
  apply (bilinear_iterated_bound B hs hx (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))
    hf.nonneg hg.nonneg (fun j hj ↦ hf.bound j (hj.trans hi) x hx)
    (fun j hj ↦ hg.bound j (hj.trans hi) x hx)).trans
  have hh : (2:ℝ)^i ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hi
  gcongr

theorem affine {V : Set F} (h : JetBound N S f C) (A : F →ᴬ[ℝ] H) (hS : UniqueDiffOn ℝ S)
    (hV : UniqueDiffOn ℝ V) (hm : MapsTo A V S) (hA : ‖A.contLinear‖ ≤ 1) :
    JetBound N V (f ∘ A) C := by
  refine ⟨h.nonneg,h.smooth.comp A.contDiff.contDiffOn hm,?_⟩
  intro i hi x hx
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ i f S (A x)‖ * ‖A.contLinear‖^i :=
      affine_iterated_bound A hS hV hm hx (h.smooth.of_le (by simp))
    _ ≤ ‖iteratedFDerivWithin ℝ i f S (A x)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)
    _ ≤ _ := h.bound i hi _ (hm hx)

theorem of_le_order (h : JetBound N S f C) {n : ℕ} (hn : n ≤ N) : JetBound n S f C :=
  ⟨h.nonneg,h.smooth,fun i hi x hx ↦ h.bound i (hi.trans hn) x hx⟩

theorem add (hf : JetBound N S f C) {g : H → E} (hg : JetBound N S g D)
    (hs : UniqueDiffOn ℝ S) : JetBound N S (fun x ↦ f x + g x) (C+D) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.smooth.add hg.smooth,?_⟩
  intro i hi x hx
  have F := hf.smooth.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)
  have G := hg.smooth.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)
  rw [fun_iteratedFDerivWithin_add_apply (F x hx) (G x hx) hs hx]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound i hi x hx) (hg.bound i hi x hx))

theorem linear (A : H →L[ℝ] E) (hs : UniqueDiffOn ℝ S) (hA : ‖A‖ ≤ C)
    (hx : ∀ x ∈ S, ‖A x‖ ≤ C) :
    JetBound N S A C := by
  refine ⟨(norm_nonneg _).trans hA,A.contDiff.contDiffOn,?_⟩
  have he : EqOn (fderivWithin ℝ A S) (fun _ ↦ A) S :=
    fun x hx ↦ (A.hasFDerivWithinAt).fderivWithin (hs x hx)
  intro i hi x hm
  cases i with
  | zero => rw [norm_iteratedFDerivWithin_zero]; exact hx x hm
  | succ i =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hs hm,he.iteratedFDerivWithin i hm]
    exact (JetBound.const (N := i) (S := S) A).bound i le_rfl x hm |>.trans hA

end JetBound

/-- A smooth finite-dimensional model has uniform derivatives when its arguments
range over a fixed compact subset of its smooth domain. -/
theorem compact_model_bound {V T : Set E} {g : E → F} (hV : IsOpen V) (hT : IsCompact T)
    (hTV : T ⊆ V) (hg : ContDiffOn ℝ ∞ g V) (N : ℕ) :
    ∃ B ≥ 0, ∀ i ≤ N, ∀ x ∈ T, ‖iteratedFDerivWithin ℝ i g V x‖ ≤ B := by
  induction N with
  | zero =>
    have H := hT.bddAbove_image ((iterated_smooth hV.uniqueDiffOn hg 0).continuousOn.norm.mono hTV)
    obtain ⟨C,hC⟩ := H
    exact ⟨max 0 C,le_max_left _ _,fun i hi x hx ↦ by
      have hi' : i = 0 := by omega
      subst i
      exact (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  | succ N ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD⟩ := hT.bddAbove_image
      ((iterated_smooth hV.uniqueDiffOn hg (N+1)).continuousOn.norm.mono hTV)
    refine ⟨max C D,hC.trans (le_max_left _ _),fun i hi x hx ↦ ?_⟩
    by_cases h' : i ≤ N
    · exact (h i h' x hx).trans (le_max_left _ _)
    · have he : i = N+1 := by omega
      subst i
      exact (hD ⟨x,hx,rfl⟩).trans (le_max_right _ _)

/-- Compose rescaled data with a fixed smooth model. The output bound is uniform
over the input domain and the function whose jets are supplied. -/
theorem compose_compact_model {V T : Set E} {g : E → F}
    (hV : IsOpen V) (hT : IsCompact T) (hTV : T ⊆ V) (hg : ContDiffOn ℝ ∞ g V)
    (N : ℕ) {C : ℝ} (_hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ {S : Set H} {f : H → E}, UniqueDiffOn ℝ S → MapsTo f S T →
      JetBound N S f C → JetBound N S (g ∘ f) B := by
  obtain ⟨A,hA,h⟩ := compact_model_bound hV hT hTV hg N
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨N.factorial * A * D^N, by positivity, ?_⟩
  intro S f hs hm hf
  have hmap : MapsTo f S V := fun x hx ↦ hTV (hm hx)
  refine ⟨by positivity,hg.comp hf.smooth hmap,?_⟩
  intro i hi x hx
  apply (norm_iteratedFDerivWithin_comp_le hg hf.smooth
    (by simp : (i : ℕ∞ω) ≤ ∞) hV.uniqueDiffOn hs hmap hx
      (C := A) (D := D) (fun j hj ↦ h j (hj.trans hi) (f x) (hm hx)) ?_).trans
  · gcongr
  · intro j hj hj'
    calc
      _ ≤ C := hf.bound j (hj'.trans hi) x hx
      _ ≤ D := le_max_right _ _
      _ ≤ _ := by
        simpa only [pow_one] using pow_le_pow_right₀ hD hj

/-- The spatial derivative of a family spends one order from the joint jet bound. -/
theorem spatial_jetBound {K : Set H} {f : ℝ → H → E} {N : ℕ} {C : ℝ}
    (hK : UniqueDiffOn ℝ K) (hf : JetBound (N+1) (univ ×ˢ K) (uncurry f) C) :
    JetBound N (univ ×ˢ K) (uncurry fun s v ↦ deriv (f · v) s) C := by
  let S : Set (ℝ × H) := univ ×ˢ K
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  refine ⟨hf.nonneg,spatial_deriv_smooth hK hf.smooth,?_⟩
  let A : ((ℝ × H) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1,0)
  have he : EqOn (uncurry fun s v ↦ deriv (f · v) s)
      (A ∘ fderivWithin ℝ (uncurry f) S) S := spatial_deriv_eq hK hf.smooth
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w (1,0)‖ ≤ 1*‖w‖
    simpa only [one_mul,Prod.norm_def,norm_zero,norm_one,max_eq_left zero_le_one,mul_one] using
      w.le_opNorm ((1,0) : ℝ × H)
  have hD := hf.smooth.fderivWithin hs (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)
  intro i hi x hx
  rw [he.iteratedFDerivWithin i hx]
  calc
    _ ≤ ‖A‖ * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (uncurry f) S) S x‖ :=
      A.norm_iteratedFDerivWithin_comp_left (hD x hx) hs hx (by simp : (i:ℕ∞ω) ≤ ∞)
    _ ≤ ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (uncurry f) S) S x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hA
    _ ≤ _ := by
      rw [norm_iteratedFDerivWithin_fderivWithin hs hx]
      exact hf.bound (i+1) (Nat.add_le_add_right hi 1) x hx

theorem boundedFamily_jetBound (N : ℕ) (M : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ {K : Set H} {f : ℝ → H → E},
      IsBoundedFamily N M K f → JetBound N (univ ×ˢ K) (uncurry f) C := by
  let C := ∑ i ∈ Finset.range (N+1), |M i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C,hC,?_⟩
  intro K f hf
  refine ⟨hC,hf.smooth,fun i hi x hx ↦ ?_⟩
  have hi' : i ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  exact ((hf.bound i hi x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i ↦ |M i|) (fun _ _ ↦ abs_nonneg _) hi')

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1500000 in
/-- A uniformly smooth error which vanishes on the axis obeys the spatial
remainder bounds on a ball of radius at most one. -/
theorem vanishing_symbol {K : Set H} (hu : UniqueDiffOn ℝ K) {ρ C : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {N : ℕ} {f : (ℝ × H) × ℝ² → E}
    (hf : JetBound (N+1) ((univ ×ˢ K) ×ˢ Metric.ball 0 ρ) f C)
    (h0 : ∀ p : ℝ × H, p.2 ∈ K → f (p,0) = 0) :
    IsTubeSymbol N C ρ 1 1 K (fun s v z ↦ f ((s,v),z)) := by
  let S : Set (ℝ × H) := univ ×ˢ K
  let V : Set ℝ² := Metric.ball 0 ρ
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := Metric.isOpen_ball
  refine ⟨hf.smooth.mono (fun _ hx ↦ ⟨hx.1,by simpa only [Metric.mem_ball,dist_zero_right] using hx.2.2⟩),?_⟩
  intro n k hnk s v hv z hz hz'
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hzV : z ∈ V := by change z ∈ Metric.ball 0 ρ; rwa [Metric.mem_ball,dist_zero_right]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mixed_zero_norm (f := fun p w ↦ f (p,w)) hS hp z n]
    let A (w : ℝ²) := iteratedFDerivWithin ℝ n (fun p ↦ f (p,w)) S (s,v)
    have hc : ContDiffOn ℝ ∞ A V := base_iterated_smooth hS hV hp hf.smooth n
    have hd (w : ℝ²) (hw : w ∈ V) : ‖fderiv ℝ A w‖ ≤ C :=
      (reverse_first_bound hS hV hp hw hf.smooth n).trans (hf.bound (n+1) (by omega) _ ⟨hp,hw⟩)
    have hzero : A 0 = 0 := by
      have he : EqOn (fun p ↦ f (p,0)) 0 S := fun p hp ↦ h0 p hp.2
      change iteratedFDerivWithin ℝ n (fun p ↦ f (p,0)) S (s,v) = 0
      rw [he.iteratedFDerivWithin n hp]
      cases n with
      | zero => simp
      | succ n => exact congrFun (iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n) (0:E) S) _
    have hM := (convex_ball (0:ℝ²) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hc w hw).contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp))
      hd (Metric.mem_ball_self hρ) hzV
    simp only [hzero,sub_zero] at hM
    change ‖A z‖ ≤ _
    simp only [Nat.cast_zero,sub_zero,zpow_one,pow_one]
    exact hM.trans (le_mul_of_one_le_right (mul_nonneg hf.nonneg (norm_nonneg z))
      (le_add_of_nonneg_right (abs_nonneg _)))
  · have H := mixed_iterated_bound hS hV hp hzV hf.smooth n k
    have hOne := one_le_zpow_of_nonpos₀ hz (hz'.le.trans hρ₁) (show (1-(k:ℤ)) ≤ 0 by omega)
    simp only [pow_one]
    exact (H.trans (hf.bound (n+k) (hnk.trans (Nat.le_succ _)) _ ⟨hp,hzV⟩)).trans
      (le_trans (le_mul_of_one_le_right hf.nonneg hOne)
        (le_mul_of_one_le_right (mul_nonneg hf.nonneg (zpow_nonneg hz.le _))
          (le_add_of_nonneg_right (abs_nonneg _))))

end GPFilament.PhaseKernel

end
