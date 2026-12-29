/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Conclusion.HigherCommutation
import all GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.FreeEnergy

/-! # Sobolev bounds for the quadratic and cubic correction terms -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace GPFilament.Conclusion

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

private noncomputable def algebraConst (m : ℕ) (hm : 3 ≤ m) : ℝ := max (sobolev_algebra hm).choose 1

private theorem algebra_at {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 3 ≤ m) {F G : U}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hNorm m ((F*G) · t) ≤ algebraConst m hm * (hNorm m (F · t)*hNorm m (G · t)) :=
  ((sobolev_algebra hm).choose_spec (space_slice_smooth hT hF ht) (space_slice_smooth hT hG ht)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hNorm_nonneg _ _) (hNorm_nonneg _ _)))

private theorem add_at {T : ℝ} (hT : 0 < T) {F G : U} (hF : IsSlabSobolev T F)
    (hG : IsSlabSobolev T G) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hNorm m ((F+G) · t) ≤ hNorm m (F · t) + hNorm m (G · t) :=
  hNorm_add (space_slice_smooth hT hF ht) (space_slice_smooth hT hG ht) m

private theorem sub_at {T : ℝ} (hT : 0 < T) {F G : U} (hF : IsSlabSobolev T F)
    (hG : IsSlabSobolev T G) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hNorm m ((F-G) · t) ≤ hNorm m (F · t) + hNorm m (G · t) := by
  have hh := add_at hT hF (slab_neg hT hG) m ht
  change hNorm m ((F · t) + -(G · t)) ≤ hNorm m (F · t) + hNorm m (-(G · t)) at hh
  change hNorm m ((F · t)-(G · t)) ≤ _
  simpa only [← sub_eq_add_neg,hNorm_neg] using hh

private theorem product_diff_at {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 3 ≤ m) {F F' G G' : U}
    (hF : IsSlabSobolev T F) (hF' : IsSlabSobolev T F') (hG : IsSlabSobolev T G)
    (hG' : IsSlabSobolev T G') {t : ℝ} (ht : t ∈ Icc 0 T) :
    hNorm m ((F*G-F'*G') · t) ≤ algebraConst m hm *
      (hNorm m (F · t)*hNorm m ((G-G') · t) + hNorm m ((F-F') · t)*hNorm m (G' · t)) := by
  have he : F*G-F'*G' = F*(G-G')+(F-F')*G' := by ring
  rw [he]
  have hU := slab_sub hT hF hF'
  have hV := slab_sub hT hG hG'
  refine ((add_at hT (slab_mul hT hF hV) (slab_mul hT hU hG') m ht).trans
    (add_le_add (algebra_at hT hm hF hV ht) (algebra_at hT hm hU hG' ht))).trans_eq ?_
  ring

private theorem conjugate_diff (F G : U) : conjugate F - conjugate G = conjugate (F-G) := by
  funext x t
  change conj (F x t) - conj (G x t) = conj (F x t-G x t)
  rw [map_sub]

private theorem conjugate_jet (V : U) (t : ℝ) (k : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k (conjugate V · t) x‖ = ‖iteratedFDeriv ℝ k (V · t) x‖ :=
  Complex.conjLIE.norm_iteratedFDeriv_comp_left (V · t) x k

private theorem twice_jet {T : ℝ} (_hT : 0 < T) {V : U} (hV : IsSlabBounded T V)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k ((((fun _ _ ↦ (2:ℂ)) : U)*V) · t) x‖ = 2*‖iteratedFDeriv ℝ k (V · t) x‖ := by
  have hh : ContDiff ℝ ∞ (V · t) := contDiffOn_univ.mp
    (hV.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y _ ↦ ⟨mem_univ y,ht⟩))
  change ‖iteratedFDeriv ℝ k ((2:ℂ) • (V · t)) x‖ = _
  rw [iteratedFDeriv_const_smul_apply (hh.of_le (by simp)).contDiffAt,norm_smul]
  norm_num

private theorem remainder_diff_norm {m : ℕ} (hm : 3 ≤ m) :
    ∃ C ≥ 0, ∀ {T K R : ℝ} {V W Z : U}, 0 < T → 1 ≤ K → IsSlabBounded T V →
      IsSlabSobolev T W → IsSlabSobolev T Z → ∀ t ∈ Icc 0 T,
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (V · t) x‖ ≤ K) →
      hNorm m (W · t) ≤ R → hNorm m (Z · t) ≤ R →
      hNorm m ((remainder V W-remainder V Z) · t) ≤
        C*K*(R+R^2)*hNorm m ((W-Z) · t) := by
  let D := algebraConst m hm
  let M := multiplierConst m
  have hD : 0 ≤ D := zero_le_one.trans (le_max_right _ _)
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨6*M*D+3*D^2,by positivity,?_⟩
  intro T K R V W Z hT hK hV hW hZ t ht hKv hWR hZR
  have hK₀ := zero_le_one.trans hK
  have hR := (hNorm_nonneg _ _).trans hWR
  let δ := hNorm m ((W-Z) · t)
  have hδ : 0 ≤ δ := hNorm_nonneg _ _
  let a := conjugate V
  let b := (fun _ _ ↦ (2:ℂ))*V
  let p (X : U) := X*X
  let q (X : U) := conjugate X*X
  have ha := bounded_conj hT hV
  have hb := bounded_mul hT (scale_bounded T 2) hV
  have hWbar := slab_conj hT hW
  have hZbar := slab_conj hT hZ
  have hpW := slab_mul hT hW hW
  have hpZ := slab_mul hT hZ hZ
  have hqW := slab_mul hT hWbar hW
  have hqZ := slab_mul hT hZbar hZ
  have hp : hNorm m ((p W-p Z) · t) ≤ 2*D*R*δ := by
    refine (product_diff_at hT hm hW hZ hW hZ ht).trans ?_
    change D * (hNorm m (W · t)*δ+δ*hNorm m (Z · t)) ≤ _
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hWR hδ)
      (mul_le_mul_of_nonneg_left hZR hδ)) hD).trans_eq (by ring)
  have hbar : hNorm m ((conjugate W-conjugate Z) · t) = δ := by
    rw [conjugate_diff]
    exact hNorm_conj m _
  have hq : hNorm m ((q W-q Z) · t) ≤ 2*D*R*δ := by
    refine (product_diff_at hT hm hWbar hZbar hW hZ ht).trans ?_
    rw [hbar,show hNorm m (conjugate W · t) = hNorm m (W · t) from hNorm_conj m _]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hWR hδ)
      (mul_le_mul_of_nonneg_left hZR hδ)) hD).trans_eq (by ring)
  have hq₀ : hNorm m (q W · t) ≤ D*R^2 := by
    refine (algebra_at hT hm hWbar hW ht).trans ?_
    rw [show hNorm m (conjugate W · t) = hNorm m (W · t) from hNorm_conj m _,← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hNorm_nonneg _ _) hWR _) hD
  have h₃ : hNorm m ((q W*W-q Z*Z) · t) ≤ 3*D^2*R^2*δ := by
    refine (product_diff_at hT hm hqW hqZ hW hZ ht).trans ?_
    change D*(hNorm m (q W · t)*δ+hNorm m ((q W-q Z) · t)*hNorm m (Z · t)) ≤ _
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hq₀ hδ)
      (mul_le_mul hq hZR (hNorm_nonneg _ _) (by positivity))) hD).trans_eq ?_
    ring
  have h₁ : hNorm m ((a*(p W-p Z)) · t) ≤ M*K*(2*D*R*δ) := by
    refine (multiplier_at hT m ha (slab_sub hT hpW hpZ) ht (fun k hk x ↦
      (conjugate_jet V t k x).trans_le (hKv k hk x))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hK₀) hM).trans_eq (by ring)
  have h₂ : hNorm m ((b*(q W-q Z)) · t) ≤ M*(2*K)*(2*D*R*δ) := by
    refine (multiplier_at hT m hb (slab_sub hT hqW hqZ) ht (fun k hk x ↦
      (twice_jet hT hV ht k x).trans_le (mul_le_mul_of_nonneg_left (hKv k hk x) (by norm_num)))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) hM).trans_eq (by ring)
  have he : remainder V W-remainder V Z =
      -(a*(p W-p Z)+b*(q W-q Z)+(q W*W-q Z*Z)) := by
    change -(a*p W+b*q W+q W*W) - -(a*p Z+b*q Z+q Z*Z) = _
    ring
  rw [he]
  change hNorm m (-( (a*(p W-p Z)+b*(q W-q Z)+(q W*W-q Z*Z)) · t)) ≤ _
  rw [hNorm_neg]
  have hx := (slab_products hT ha (slab_sub hT hpW hpZ) hW).1
  have hy := (slab_products hT hb (slab_sub hT hqW hqZ) hW).1
  have hz := slab_sub hT (slab_mul hT hqW hW) (slab_mul hT hqZ hZ)
  refine ((add_at hT (slab_add hT hx hy) hz m ht).trans
    (add_le_add ((add_at hT hx hy m ht).trans (add_le_add h₁ h₂)) h₃)).trans ?_
  have h' := mul_le_mul_of_nonneg_right hK (show 0 ≤ 3*D^2*R^2*δ by positivity)
  have h'' : 0 ≤ K*δ*(6*M*D*R^2+3*D^2*R) := by positivity
  nlinarith only [h',h'']

private theorem remainder_zero (V : U) : remainder V 0 = 0 := by
  funext x t
  simp [remainder]

private theorem remainder_tame {m : ℕ} (hm : 5 ≤ m) :
    ∃ C ≥ 0, ∀ {T K R : ℝ} {V W : U}, 0 < T → 1 ≤ K → IsSlabBounded T V → IsSlabSobolev T W →
      ∀ t ∈ Icc 0 T, (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (V · t) x‖ ≤ K) →
      hNorm (m-1) (W · t) ≤ R →
      hNorm m (remainder V W · t) ≤ C*K*(R+R^2)*hNorm m (W · t) := by
  let D := algebraConst (m-1) (by omega)
  let L := max (tame_products hm).choose 0
  let M := multiplierConst m
  have hD : 0 ≤ D := zero_le_one.trans (le_max_right _ _)
  have hL : 0 ≤ L := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨6*M*L+L*(D+2*L),by positivity,?_⟩
  intro T K R V W hT hK hV hW t ht hKv hWR
  have hK₀ := zero_le_one.trans hK
  have hR := (hNorm_nonneg _ _).trans hWR
  let δ := hNorm m (W · t)
  have hδ : 0 ≤ δ := hNorm_nonneg _ _
  let a := conjugate V
  let b := (fun _ _ ↦ (2:ℂ))*V
  let P := W*W
  let Q := conjugate W*W
  have hWbar := slab_conj hT hW
  have hp := slab_mul hT hW hW
  have hq := slab_mul hT hWbar hW
  have hTame {F G : U} (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) :
      hNorm m ((F*G) · t) ≤ L*(hNorm m (F · t) * hNorm (m-1) (G · t) +
        hNorm (m-1) (F · t)*hNorm m (G · t)) := by
    exact (((tame_products hm).choose_spec (space_slice_smooth hT hF ht) (space_slice_smooth hT hG ht)).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (mul_nonneg (hNorm_nonneg _ _) (hNorm_nonneg _ _))
        (mul_nonneg (hNorm_nonneg _ _) (hNorm_nonneg _ _))))
  have hP : hNorm m (P · t) ≤ 2*L*R*δ := by
    refine (hTame hW hW).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hWR hδ)
      (mul_le_mul_of_nonneg_right hWR hδ)) hL).trans_eq (by ring)
  have hQ : hNorm m (Q · t) ≤ 2*L*R*δ := by
    refine (hTame hWbar hW).trans ?_
    rw [show hNorm m (conjugate W · t) = hNorm m (W · t) from hNorm_conj m _,
      show hNorm (m-1) (conjugate W · t) = hNorm (m-1) (W · t) from hNorm_conj (m-1) _]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hWR hδ)
      (mul_le_mul_of_nonneg_right hWR hδ)) hL).trans_eq (by ring)
  have hQ₀ : hNorm (m-1) (Q · t) ≤ D*R^2 := by
    refine (algebra_at hT (by omega : 3 ≤ m-1) hWbar hW ht).trans ?_
    rw [show hNorm (m-1) (conjugate W · t) = hNorm (m-1) (W · t) from hNorm_conj (m-1) _,← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hNorm_nonneg _ _) hWR _) hD
  have h₃ : hNorm m ((Q*W) · t) ≤ L*(D+2*L)*R^2*δ := by
    refine (hTame hq hW).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hQ hWR (hNorm_nonneg _ _) (by positivity))
      (mul_le_mul_of_nonneg_right hQ₀ hδ)) hL).trans_eq (by ring)
  have ha := bounded_conj hT hV
  have hb := bounded_mul hT (scale_bounded T 2) hV
  have h₁ : hNorm m ((a*P) · t) ≤ M*K*(2*L*R*δ) := by
    refine (multiplier_at hT m ha hp ht (fun k hk x ↦ (conjugate_jet V t k x).trans_le (hKv k hk x))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hK₀) hM).trans_eq (by ring)
  have h₂ : hNorm m ((b*Q) · t) ≤ M*(2*K)*(2*L*R*δ) := by
    refine (multiplier_at hT m hb hq ht (fun k hk x ↦
      (twice_jet hT hV ht k x).trans_le (mul_le_mul_of_nonneg_left (hKv k hk x) (by norm_num)))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity)) hM).trans_eq (by ring)
  change hNorm m (-((a*P+b*Q+Q*W) · t)) ≤ _
  rw [hNorm_neg]
  have hx := (slab_products hT ha hp hW).1
  have hy := (slab_products hT hb hq hW).1
  have hz := slab_mul hT hq hW
  refine ((add_at hT (slab_add hT hx hy) hz m ht).trans
    (add_le_add ((add_at hT hx hy m ht).trans (add_le_add h₁ h₂)) h₃)).trans ?_
  have h' := mul_le_mul_of_nonneg_right hK (show 0 ≤ L*(D+2*L)*R^2*δ by positivity)
  have h'' : 0 ≤ K*δ*(6*M*L*R^2+L*(D+2*L)*R) := by positivity
  nlinarith only [h',h'']

end GPFilament.Conclusion

end
