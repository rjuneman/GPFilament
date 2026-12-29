/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Kernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Derivative estimates for the phase kernels after rescaling the normal coordinates -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace GPFilament.PhaseKernel

variable {H J E F G : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pullback of a within derivative along an affine map. -/
theorem affine_iterated {f : H → E} {S : Set H} {U : Set J} {x : J} {n : ℕ}
    (A : J →ᴬ[ℝ] H) (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffOn ℝ U)
    (hA : MapsTo A U S) (hx : x ∈ U) (hf : ContDiffOn ℝ n f S) :
    iteratedFDerivWithin ℝ n (f ∘ A) U x =
      (iteratedFDerivWithin ℝ n f S (A x)).compContinuousLinearMap (fun _ ↦ A.contLinear) := by
  have ht := ((hf.ftaylorSeriesWithin hS).comp_continuousAffineMap A).mono hA
  exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hU hx).symm

/-- Composition along an affine map costs the norm of its linear part in each slot. -/
theorem affine_iterated_bound {f : H → E} {S : Set H} {U : Set J} {x : J} {n : ℕ}
    (A : J →ᴬ[ℝ] H) (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffOn ℝ U)
    (hA : MapsTo A U S) (hx : x ∈ U) (hf : ContDiffOn ℝ n f S) :
    ‖iteratedFDerivWithin ℝ n (f ∘ A) U x‖ ≤
      ‖iteratedFDerivWithin ℝ n f S (A x)‖ * ‖A.contLinear‖ ^ n := by
  rw [affine_iterated A hS hU hA hx hf]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ n f S (A x)) (fun _ ↦ A.contLinear))

def freezeLeft (p : H) : J →ᴬ[ℝ] H × J :=
  { toFun := fun z ↦ (p,z)
    linear := LinearMap.inr ℝ H J
    map_vadd' := fun x y ↦ by simp
    cont := continuous_const.prodMk continuous_id }

def freezeRight (z : J) : H →ᴬ[ℝ] H × J :=
  { toFun := fun p ↦ (p,z)
    linear := LinearMap.inl ℝ H J
    map_vadd' := fun x y ↦ by simp
    cont := continuous_id.prodMk continuous_const }

/-- The partial derivative in the second variable uses only the corresponding slots
of the joint Taylor series. -/
theorem partial_iterated {f : H × J → E} {S : Set H} {V : Set J} {p : H} {z : J} {k : ℕ}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hp : p ∈ S) (hz : z ∈ V)
    (hf : ContDiffOn ℝ k f (S ×ˢ V)) :
    iteratedFDeriv ℝ k (fun w ↦ f (p,w)) z =
      (iteratedFDerivWithin ℝ k f (S ×ˢ V) (p,z)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ H J) := by
  rw [← iteratedFDerivWithin_of_isOpen k hV hz]
  exact affine_iterated (freezeLeft p) (hS.prod hV.uniqueDiffOn) hV.uniqueDiffOn
    (fun w hw ↦ ⟨hp,hw⟩) hz hf

/-- Bounds for products of kernel coefficients on a fixed rescaled domain. -/
theorem bilinear_iterated_bound (B : E →L[ℝ] F →L[ℝ] G) {f : H → E} {g : H → F}
    {S : Set H} {p : H} {N : ℕ} (hS : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hf : ContDiffOn ℝ N f S) (hg : ContDiffOn ℝ N g S)
    {A D : ℝ} (hA : 0 ≤ A) (_hD : 0 ≤ D)
    (hfb : ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i f S p‖ ≤ A)
    (hgb : ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i g S p‖ ≤ D) :
    ‖iteratedFDerivWithin ℝ N (fun y ↦ B (f y) (g y)) S p‖ ≤ ‖B‖ * (2:ℝ)^N * A * D := by
  apply (B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hS hp (le_refl _)).trans
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (N+1), (N.choose i : ℝ) * A * D := by
      gcongr with i hi
      have hi' : i ≤ N := by simpa using hi
      exacts [hfb i hi',hgb _ (Nat.sub_le _ _)]
    _ = _ := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem spatial_deriv_eq {K : Set H} {f : ℝ → H → E}
    (hK : UniqueDiffOn ℝ K) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K))
    (p : ℝ × H) (hp : p ∈ univ ×ˢ K) :
    deriv (f · p.2) p.1 = fderivWithin ℝ (uncurry f) (univ ×ˢ K) p (1,0) := by
  let S : Set (ℝ × H) := univ ×ˢ K
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  let A := freezeRight (H := ℝ) p.2
  have hh := affine_iterated (f := uncurry f) (S := S) (U := univ) (x := p.1) (n := 1)
    A hs uniqueDiffOn_univ (fun _ _ ↦ ⟨mem_univ _,hp.2⟩) (mem_univ _) (hf.of_le (by simp))
  have ev := congrArg (fun L : ℝ [×1]→L[ℝ] E ↦ L (fun _ ↦ 1)) hh
  rw [iteratedFDerivWithin_univ,iteratedFDeriv_one_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at ev
  change deriv (f · p.2) p.1 =
    iteratedFDerivWithin ℝ 1 (uncurry f) S p (fun _ ↦ (1,0)) at ev
  rwa [iteratedFDerivWithin_one_apply (hs p hp)] at ev

/-- Spatial differentiation of a family remains smooth on its parameter set. -/
theorem spatial_deriv_smooth {K : Set H} {f : ℝ → H → E}
    (hK : UniqueDiffOn ℝ K) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × H ↦ deriv (f · p.2) p.1) (univ ×ˢ K) := by
  have hs : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hK
  have hD := hf.fderivWithin hs (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)
  let evaluation : ((ℝ × H) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1,0)
  exact (evaluation.contDiff.comp_contDiffOn hD).congr (spatial_deriv_eq hK hf)

/-- Every iterated derivative of a smooth map within a set of unique differentiability is smooth there. -/
theorem iterated_smooth {S : Set H} {f : H → E}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k f S) S := by
  have ht := hf.ftaylorSeriesWithin hS
  have hd (j : ℕ) (x : H) (hx : x ∈ S) :
      HasFDerivWithinAt (iteratedFDerivWithin ℝ j f S)
        (iteratedFDerivWithin ℝ (j+1) f S x).curryLeft S x :=
    ht.fderivWithin j (by simp) x hx
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing k with
  | zero => exact contDiffOn_zero.mpr (ht.cont k (by simp))
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hS]
    refine ⟨fun x hx ↦ (hd k x hx).differentiableWithinAt,by simp,?_⟩
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ H) E).toContinuousLinearEquiv
    refine (C.contDiff.comp_contDiffOn (ih (k+1))).congr ?_
    intro x hx
    exact (hd k x hx).fderivWithin (hS x hx)

set_option backward.isDefEq.respectTransparency false in
theorem norm_iterated_iterated {S : Set H} {f : H → E} {x : H}
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) (hf : ContDiffOn ℝ ∞ f S) (n k : ℕ) :
    ‖iteratedFDerivWithin ℝ n (iteratedFDerivWithin ℝ k f S) S x‖ =
      ‖iteratedFDerivWithin ℝ (k + n) f S x‖ := by
  have ht := hf.ftaylorSeriesWithin hS
  induction n generalizing k with
  | zero => exact norm_iteratedFDerivWithin_zero
  | succ n ih =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hx]
    let C : (H [×(k+1)]→L[ℝ] E) ≃ₗᵢ[ℝ] (H →L[ℝ] (H [×k]→L[ℝ] E)) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ H) E
    have he : EqOn (fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S)
        (C ∘ iteratedFDerivWithin ℝ (k+1) f S) S :=
      fun x hx ↦ (ht.fderivWithin k (by simp) x hx).fderivWithin (hS x hx)
    rw [he.iteratedFDerivWithin n hx,
      LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left
        (𝕜 := ℝ) (F := H [×(k+1)]→L[ℝ] E) (G := H →L[ℝ] (H [×k]→L[ℝ] E))
        C (iteratedFDerivWithin ℝ (k+1) f S) hS hx n,
      ih (k+1),Nat.succ_add,Nat.add_succ]

/-- Joint derivative bounds control all mixed derivatives on a product domain,
with each input direction taken in its own factor. -/
theorem mixed_iterated_bound {f : H × J → E} {S : Set H} {V : Set J}
    {p : H} {z : J} (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hp : p ∈ S) (hz : z ∈ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (n k : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ iteratedFDeriv ℝ k (fun y ↦ f (x,y)) z) S p‖ ≤
      ‖iteratedFDerivWithin ℝ (n+k) f (S ×ˢ V) (p,z)‖ := by
  let T := S ×ˢ V
  have hT : UniqueDiffOn ℝ T := hS.prod hV.uniqueDiffOn
  let A : H →ᴬ[ℝ] H × J := freezeRight z
  let B : ((H × J) [×k]→L[ℝ] E) →L[ℝ] (J [×k]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inr ℝ H J)
  let D := iteratedFDerivWithin ℝ k f T
  have hd := iterated_smooth hT hf k
  have he : EqOn (fun x ↦ iteratedFDeriv ℝ k (fun y ↦ f (x,y)) z) (B ∘ D ∘ A) S :=
    fun x hx ↦ partial_iterated hS hV hx hz (hf.of_le (by simp))
  have hmap : MapsTo A S T := fun _ hx ↦ ⟨hx,hz⟩
  have h₁ : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ H J
  have h₂ : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ H J)‖ ≤ 1 * ‖w‖
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    rw [one_mul,Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ H J))
  rw [he.iteratedFDerivWithin n hp]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ n (D ∘ A) S p‖ :=
      (B.norm_iteratedFDerivWithin_comp_left ((hd.comp A.contDiff.contDiffOn hmap) p hp) hS hp
        (by simp : (n : ℕ∞ω) ≤ ∞)).trans (mul_le_of_le_one_left (norm_nonneg _) h₂)
    _ ≤ ‖iteratedFDerivWithin ℝ n D T (p,z)‖ := by
      exact (affine_iterated_bound A hT hS hmap hp (hd.of_le (by simp))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁))
    _ = _ := by
      rw [norm_iterated_iterated hT ⟨hp,hz⟩ hf n k, Nat.add_comm k n]

def dilateAt (d : ℝ) (z : J) : J →ᴬ[ℝ] J :=
  { toFun := fun w ↦ z + d • w
    linear := d • LinearMap.id
    map_vadd' := fun x y ↦ by change z + d • (y+x) = d • y + (z + d • x); rw [smul_add]; abel
    cont := by fun_prop }

theorem iterated_dilateAt {g : J → E} {V : Set J} (hV : IsOpen V) {z : J} (hz : z ∈ V)
    (k : ℕ) (hg : ContDiffOn ℝ k g V) (d : ℝ) :
    iteratedFDeriv ℝ k (g ∘ dilateAt d z) 0 = d^k • iteratedFDeriv ℝ k g z := by
  let A := dilateAt d z
  let U := A ⁻¹' V
  have hU : IsOpen U := hV.preimage A.continuous
  have h₀ : A 0 = z := by change z + d • (0:J) = z; simp
  have hmem : (0 : J) ∈ U := by change A 0 ∈ V; rwa [h₀]
  change iteratedFDeriv ℝ k (g ∘ A) 0 = _
  rw [← iteratedFDerivWithin_of_isOpen k hU hmem,
    affine_iterated A hV.uniqueDiffOn hU.uniqueDiffOn (mapsTo_preimage _ _) hmem hg, h₀,
    iteratedFDerivWithin_of_isOpen k hV hz]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ k g z (fun i ↦ d • m i) = d^k • iteratedFDeriv ℝ k g z m
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ k g z).map_smul_univ (fun _ ↦ d) m

/-- After rescaling only the normal factor, a joint derivative controls the mixed derivative
with the correct power of the normal scale. -/
theorem scaled_mixed_bound {f : H × J → E} {S : Set H} {V : Set J}
    {p : H} {z : J} (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hp : p ∈ S) (hz : z ∈ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (n k : ℕ) {d : ℝ} (hd : 0 < d) :
    d^k * ‖iteratedFDerivWithin ℝ n (fun x ↦ iteratedFDeriv ℝ k (fun y ↦ f (x,y)) z) S p‖ ≤
      ‖iteratedFDerivWithin ℝ (n+k) (fun q : H × J ↦ f (q.1,dilateAt d z q.2))
        (S ×ˢ ((dilateAt d z) ⁻¹' V)) (p,0)‖ := by
  let A := dilateAt d z
  let U := A ⁻¹' V
  have hU : IsOpen U := hV.preimage A.continuous
  have ha : A 0 = z := by change z + d • (0:J) = z; simp
  have h₀ : (0 : J) ∈ U := by change A 0 ∈ V; rwa [ha]
  let g (q : H × J) := f (q.1,A q.2)
  have hc : ContDiff ℝ ∞ (fun q : H × J ↦ (q.1,A q.2)) :=
    contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)
  have hg : ContDiffOn ℝ ∞ g (S ×ˢ U) :=
    hf.comp hc.contDiffOn (fun _ hx ↦ ⟨hx.1,hx.2⟩)
  have hh := mixed_iterated_bound hS hU hp h₀ hg n k
  let R (x : H) := iteratedFDeriv ℝ k (fun y ↦ f (x,y)) z
  have he : EqOn (fun x ↦ iteratedFDeriv ℝ k (fun y ↦ g (x,y)) 0) (d^k • R) S := by
    intro x hx
    have H := hf.comp (freezeLeft x).contDiff.contDiffOn (s := V) (fun _ hy ↦ ⟨hx,hy⟩)
    exact iterated_dilateAt hV hz k (H.of_le (by simp)) d
  have hR : ContDiffOn ℝ ∞ R S := by
    let B : ((H × J) [×k]→L[ℝ] E) →L[ℝ] (J [×k]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inr ℝ H J)
    have hD := iterated_smooth (hS.prod hV.uniqueDiffOn) hf k
    have hA : MapsTo (freezeRight (H := H) z) S (S ×ˢ V) := fun _ hx ↦ ⟨hx,hz⟩
    exact (B.contDiff.comp_contDiffOn (hD.comp (freezeRight z).contDiff.contDiffOn hA)).congr
      (fun x hx ↦ partial_iterated hS hV hx hz (hf.of_le (by simp)))
  rw [he.iteratedFDerivWithin n hp,iteratedFDerivWithin_const_smul_apply ((hR.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)) p hp) hS hp,
    norm_smul,Real.norm_of_nonneg (pow_nonneg hd.le _)] at hh
  exact hh

/-- Differentiating a base derivative once in the normal variables is also
controlled by the joint jet. -/
theorem reverse_first_bound {f : H × J → E} {S : Set H} {V : Set J}
    {p : H} {z : J} (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hp : p ∈ S) (hz : z ∈ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (n : ℕ) :
    ‖fderiv ℝ (fun w ↦ iteratedFDerivWithin ℝ n (fun x ↦ f (x,w)) S p) z‖ ≤
      ‖iteratedFDerivWithin ℝ (n+1) f (S ×ˢ V) (p,z)‖ := by
  let T := S ×ˢ V
  have hT : UniqueDiffOn ℝ T := hS.prod hV.uniqueDiffOn
  let A : J →ᴬ[ℝ] H × J := freezeLeft p
  let B : ((H × J) [×n]→L[ℝ] E) →L[ℝ] (H [×n]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H J)
  let D := iteratedFDerivWithin ℝ n f T
  have hD := iterated_smooth hT hf n
  have he : EqOn (fun w ↦ iteratedFDerivWithin ℝ n (fun x ↦ f (x,w)) S p) (B ∘ D ∘ A) V := by
    intro w hw
    exact affine_iterated (freezeRight w) hT hS (fun _ hx ↦ ⟨hx,hw⟩) hp (hf.of_le (by simp))
  have hmap : MapsTo A V T := fun _ hx ↦ ⟨hp,hx⟩
  have h₁ : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ H J
  have h₂ : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ H J)‖ ≤ 1 * ‖w‖
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    rw [one_mul,Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ H J))
  rw [← norm_iteratedFDeriv_one,← iteratedFDerivWithin_of_isOpen 1 hV hz,he.iteratedFDerivWithin 1 hz]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ 1 (D ∘ A) V z‖ :=
      (B.norm_iteratedFDerivWithin_comp_left
        ((hD.comp A.contDiff.contDiffOn hmap) z hz) hV.uniqueDiffOn hz (by simp : (1:ℕ) ≤ (∞:ℕ∞ω))).trans
        (mul_le_of_le_one_left (norm_nonneg _) h₂)
    _ ≤ ‖iteratedFDerivWithin ℝ 1 D T (p,z)‖ :=
      (affine_iterated_bound A hT hV.uniqueDiffOn hmap hz (hD.of_le (by simp))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁))
    _ = _ := norm_iterated_iterated hT ⟨hp,hz⟩ hf 1 n

theorem scaled_reverse_bound {f : H × J → E} {S : Set H} {V : Set J}
    {p : H} {z : J} (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hp : p ∈ S) (hz : z ∈ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    d * ‖fderiv ℝ (fun w ↦ iteratedFDerivWithin ℝ n (fun x ↦ f (x,w)) S p) z‖ ≤
      ‖iteratedFDerivWithin ℝ (n+1) (fun q : H × J ↦ f (q.1,dilateAt d z q.2))
        (S ×ˢ ((dilateAt d z) ⁻¹' V)) (p,0)‖ := by
  let A := dilateAt d z
  let U := A ⁻¹' V
  have hU : IsOpen U := hV.preimage A.continuous
  have ha : A 0 = z := by change z+d • (0:J) = z; simp
  have h₀ : (0 : J) ∈ U := by change A 0 ∈ V; rwa [ha]
  let g (q : H × J) := f (q.1,A q.2)
  have hc : ContDiff ℝ ∞ (fun q : H × J ↦ (q.1,A q.2)) :=
    contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)
  have hg : ContDiffOn ℝ ∞ g (S ×ˢ U) :=
    hf.comp hc.contDiffOn (fun _ hx ↦ ⟨hx.1,hx.2⟩)
  let R (w : J) := iteratedFDerivWithin ℝ n (fun x ↦ f (x,w)) S p
  have hh := reverse_first_bound hS hU hp h₀ hg n
  have hR : ContDiffOn ℝ ∞ R V := by
    let B : ((H × J) [×n]→L[ℝ] E) →L[ℝ] (H [×n]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H J)
    have hD := iterated_smooth (hS.prod hV.uniqueDiffOn) hf n
    have hA : MapsTo (freezeLeft (J := J) p) V (S ×ˢ V) := fun _ hx ↦ ⟨hp,hx⟩
    exact (B.contDiff.comp_contDiffOn (hD.comp (freezeLeft p).contDiff.contDiffOn hA)).congr
      (fun w hw ↦ affine_iterated (freezeRight w) (hS.prod hV.uniqueDiffOn) hS
        (fun _ hx ↦ ⟨hx,hw⟩) hp (hf.of_le (by simp)))
  change ‖fderiv ℝ (R ∘ A) 0‖ ≤ _ at hh
  rw [← norm_iteratedFDeriv_one,iterated_dilateAt hV hz 1 (hR.of_le (by simp)),
    pow_one,norm_smul,Real.norm_of_nonneg hd.le,norm_iteratedFDeriv_one] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
theorem mixed_zero_norm {f : H → J → E} {S : Set H} {p : H}
    (hS : UniqueDiffOn ℝ S) (hp : p ∈ S) (z : J) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ iteratedFDeriv ℝ 0 (f x) z) S p‖ =
      ‖iteratedFDerivWithin ℝ n (fun x ↦ f x z) S p‖ := by
  let C := (continuousMultilinearCurryFin0 ℝ J E).symm
  have he : (fun x ↦ iteratedFDeriv ℝ 0 (f x) z) = C ∘ (fun x ↦ f x z) := by
    funext x
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  rw [he]
  exact LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left
    (𝕜 := ℝ) (F := E) (G := J [×0]→L[ℝ] E) C _ hS hp n

theorem partial_iterated_smooth {f : H × J → E} {S : Set H} {V : Set J} {z : J}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hz : z ∈ V)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x ↦ iteratedFDeriv ℝ k (fun y ↦ f (x,y)) z) S := by
  let B : ((H × J) [×k]→L[ℝ] E) →L[ℝ] (J [×k]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inr ℝ H J)
  have he : MapsTo (freezeRight (H := H) z) S (S ×ˢ V) := fun _ hx ↦ ⟨hx,hz⟩
  have H := (iterated_smooth (hS.prod hV.uniqueDiffOn) hf k).comp (freezeRight z).contDiff.contDiffOn he
  exact (B.contDiff.comp_contDiffOn H).congr
    (fun p hp ↦ partial_iterated hS hV hp hz (hf.of_le (by simp)))

theorem base_iterated_smooth {f : H × J → E} {S : Set H} {V : Set J} {p : H}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hp : p ∈ S)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ V)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun w ↦ iteratedFDerivWithin ℝ n (fun x ↦ f (x,w)) S p) V := by
  let B : ((H × J) [×n]→L[ℝ] E) →L[ℝ] (H [×n]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H J)
  have he : MapsTo (freezeLeft (J := J) p) V (S ×ˢ V) := fun _ hx ↦ ⟨hp,hx⟩
  have H := (iterated_smooth (hS.prod hV.uniqueDiffOn) hf n).comp (freezeLeft p).contDiff.contDiffOn he
  refine (B.contDiff.comp_contDiffOn H).congr ?_
  intro w hw
  exact affine_iterated (freezeRight w) (hS.prod hV.uniqueDiffOn) hS
    (fun _ hx ↦ ⟨hx,hw⟩) hp (hf.of_le (show (n:ℕ∞ω) ≤ ∞ by simp))

end GPFilament.PhaseKernel

end
