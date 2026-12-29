/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusRules

/-! # Partial derivatives and normal weights -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SymbolCalculus

open PhaseKernel

theorem param_deriv_eq {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (_hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) {v : Q} {y : ℝ²}
    (hv : v ∈ K) (hy : y ∈ D) :
    fderivWithin ℝ (f · y) K v =
      (fderivWithin ℝ (uncurry f) (K ×ˢ D) (v,y)).comp (ContinuousLinearMap.inl ℝ Q ℝ²) := by
  let A := freezeRight (H := Q) y
  have hm : MapsTo A K (K ×ˢ D) := fun x hx ↦ ⟨hx,hy⟩
  have hd := (hf.differentiableOn (by simp)) (v,y) ⟨hv,hy⟩
  have hA : HasFDerivAt A (ContinuousLinearMap.inl ℝ Q ℝ²) v := A.hasFDerivAt
  exact (hd.hasFDerivWithinAt.comp v hA.hasFDerivWithinAt hm).fderivWithin (hK v hv)

theorem normal_deriv_eq {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (_hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) {v : Q} {y : ℝ²}
    (hv : v ∈ K) (hy : y ∈ D) :
    fderiv ℝ (f v) y =
      (fderivWithin ℝ (uncurry f) (K ×ˢ D) (v,y)).comp (ContinuousLinearMap.inr ℝ Q ℝ²) := by
  let A := freezeLeft (J := ℝ²) v
  have hm : MapsTo A D (K ×ˢ D) := fun x hx ↦ ⟨hv,hx⟩
  have hd := (hf.differentiableOn (by simp)) (v,y) ⟨hv,hy⟩
  have hA : HasFDerivAt A (ContinuousLinearMap.inr ℝ Q ℝ²) y := A.hasFDerivAt
  rw [← fderivWithin_of_isOpen hD hy]
  exact (hd.hasFDerivWithinAt.comp y hA.hasFDerivWithinAt hm).fderivWithin (hD.uniqueDiffOn y hy)

theorem projected_deriv_bound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set V} {x : V} {f : V → E}
    (hT : UniqueDiffOn ℝ T) (hx : x ∈ T) (hf : ContDiffOn ℝ ∞ f T)
    (A : W →L[ℝ] V) (hA : ‖A‖ ≤ 1) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ (fderivWithin ℝ f T z).comp A) T x‖ ≤
      ‖iteratedFDerivWithin ℝ (k+1) f T x‖ := by
  let L : (V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E) := (ContinuousLinearMap.compL ℝ W V E).flip A
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    change ‖B.comp A‖ ≤ 1*‖B‖
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le B A).trans
      (mul_le_of_le_one_right (norm_nonneg _) hA)
  have hd := hf.fderivWithin hT (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  calc
    _ ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ f T) T x‖ :=
      L.norm_iteratedFDerivWithin_comp_left (hd x hx) hT hx (by simp : (k:ℕ∞ω) ≤ ∞)
    _ ≤ ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ f T) T x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hL
    _ = _ := norm_iteratedFDerivWithin_fderivWithin hT hx

theorem normal_deriv_rescale {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) (hD : IsOpen D)
    (y : ℝ²) {v : Q} (hv : v ∈ K) {η : ℝ²} (hη : η ∈ dilateAt (scale y) y ⁻¹' D) :
    fderiv ℝ (fun w ↦ f v (dilateAt (scale y) y w)) η =
      scale y • fderiv ℝ (f v) (dilateAt (scale y) y η) := by
  let A := dilateAt (scale y) y
  have hm : MapsTo (freezeLeft (J := ℝ²) v) D (K ×ˢ D) := fun z hz ↦ ⟨hv,hz⟩
  have hs := hf.comp (freezeLeft (J := ℝ²) v).contDiff.contDiffOn hm
  have hd := ((hs.contDiffAt (hD.mem_nhds hη)).differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt A (scale y • ContinuousLinearMap.id ℝ ℝ²) η := A.hasFDerivAt
  rw [show fderiv ℝ (fun w ↦ f v (A w)) η = _ from (hd.comp η hA).fderiv]
  ext w
  change (fderiv ℝ (f v) (A η)) (scale y • w) = _
  simp
  rfl

end SymbolCalculus

open SymbolCalculus PhaseKernel

/-- A derivative in the normal variable gains one power. -/
theorem IsSymbol.fderiv_normal {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    (h : IsSymbol (m+1) B p K D f) :
    IsSymbol m B (p-1) K D (fun v y ↦ fderiv ℝ (f v) y) := by
  let A := ContinuousLinearMap.inr ℝ Q ℝ²
  let L : ((Q × ℝ²) →L[ℝ] E) →L[ℝ] (ℝ² →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ ℝ² (Q × ℝ²) E).flip A
  have hKD := hK.prod hD.uniqueDiffOn
  refine ⟨(L.contDiff.comp_contDiffOn (h.smooth.fderivWithin hKD (by simp))).congr
    (fun z hz ↦ normal_deriv_eq hK hD h.smooth hz.1 hz.2),fun v hv y hy n hn ↦ ?_⟩
  let G := uncurry f ∘ rescale y
  let T := domain K D y
  let V := dilateAt (scale y) y ⁻¹' D
  have hV : IsOpen V := hD.preimage (dilateAt (scale y) y).continuous
  have hT := domain_uniqueDiff hK hD y
  have hx := center_mem hv hy
  have hG := smooth_rescale h.smooth y
  let g (z : Q × ℝ²) := (fderivWithin ℝ G T z).comp A
  have hg : ContDiffOn ℝ ∞ g T :=
    L.contDiff.comp_contDiffOn (hG.fderivWithin hT (by simp))
  have he : EqOn (fun z : Q × ℝ² ↦ fderiv ℝ (f z.1) (dilateAt (scale y) y z.2))
      ((scale y)⁻¹ • g) T := by
    intro z hz
    have H := normal_deriv_eq hK hV (f := fun t w ↦ f t (dilateAt (scale y) y w)) hG hz.1 hz.2
    have H' := normal_deriv_rescale h.smooth hD y hz.1 hz.2
    have H'' : scale y • fderiv ℝ (f z.1) (dilateAt (scale y) y z.2) = g z := H'.symm.trans H
    change _ = (scale y)⁻¹ • g z
    rw [← H'',smul_smul,inv_mul_cancel₀ (scale_pos y).ne',one_smul]
  change ‖iteratedFDerivWithin ℝ n
    (fun z : Q × ℝ² ↦ fderiv ℝ (f z.1) (dilateAt (scale y) y z.2)) T (v,0)‖ ≤ B * scale y ^ (p-1)
  rw [he.iteratedFDerivWithin n hx,
    iteratedFDerivWithin_const_smul_apply ((hg.of_le (by simp : (n:ℕ∞ω) ≤ ∞)) (v,0) hx) hT hx,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos y).le)]
  refine (mul_le_mul_of_nonneg_left ((projected_deriv_bound hT hx hG A
    (ContinuousLinearMap.norm_inr_le_one ℝ Q ℝ²) n).trans
    (symbol_bound h hv hy (Nat.add_le_add_right hn 1))) (inv_nonneg.mpr (scale_pos y).le)).trans_eq ?_
  rw [Real.rpow_sub (scale_pos y), Real.rpow_one,div_eq_mul_inv]
  ring

/-- Derivatives in the parameters keep the order. -/
theorem IsSymbol.fderiv_param {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    (h : IsSymbol (m+1) B p K D f) :
    IsSymbol m B p K D (fun v y ↦ fderivWithin ℝ (f · y) K v) := by
  let A := ContinuousLinearMap.inl ℝ Q ℝ²
  let L : ((Q × ℝ²) →L[ℝ] E) →L[ℝ] (Q →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ Q (Q × ℝ²) E).flip A
  have hKD := hK.prod hD.uniqueDiffOn
  refine ⟨(L.contDiff.comp_contDiffOn (h.smooth.fderivWithin hKD (by simp))).congr
    (fun z hz ↦ param_deriv_eq hK hD h.smooth hz.1 hz.2),fun v hv y hy n hn ↦ ?_⟩
  let G := uncurry f ∘ rescale y
  let T := domain K D y
  let V := dilateAt (scale y) y ⁻¹' D
  have hV : IsOpen V := hD.preimage (dilateAt (scale y) y).continuous
  have hT := domain_uniqueDiff hK hD y
  have hx := center_mem hv hy
  have hG := smooth_rescale h.smooth y
  have he : EqOn (fun z : Q × ℝ² ↦ fderivWithin ℝ (f · (dilateAt (scale y) y z.2)) K z.1)
      (fun z ↦ (fderivWithin ℝ G T z).comp A) T :=
    fun z hz ↦ param_deriv_eq hK hV (f := fun t w ↦ f t (dilateAt (scale y) y w)) hG hz.1 hz.2
  change ‖iteratedFDerivWithin ℝ n
    (fun z : Q × ℝ² ↦ fderivWithin ℝ (f · (dilateAt (scale y) y z.2)) K z.1) T (v,0)‖ ≤
      B * scale y ^ p
  rw [he.iteratedFDerivWithin n hx]
  exact (projected_deriv_bound hT hx hG A (ContinuousLinearMap.norm_inl_le_one ℝ Q ℝ²) n).trans
    (symbol_bound h hv hy (Nat.add_le_add_right hn 1))

theorem SymbolCalculus.mixed_bound {m j k : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (h : IsSymbol m B p K D f)
    (hm : j+k ≤ m) {v : Q} (hv : v ∈ K) {y : ℝ²} (hy : y ∈ D) :
    ‖iteratedFDerivWithin ℝ j (fun v ↦ iteratedFDeriv ℝ k (f v) y) K v‖ ≤
      B * (1 + ‖y‖) ^ (p - k) := by
  have H := (scaled_mixed_bound hK hD hv hy h.smooth j k (scale_pos y)).trans
    (symbol_bound h hv hy hm)
  change _ ≤ B * scale y ^ (p - k)
  rw [Real.rpow_sub (scale_pos y),Real.rpow_natCast,← mul_div_assoc,le_div_iff₀ (pow_pos (scale_pos y) k)]
  rw [mul_comm]
  exact H

end GPFilament
