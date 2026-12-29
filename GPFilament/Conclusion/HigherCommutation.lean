/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Evolution
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerCauchy

/-! # Spatial commutators for the linear Schrödinger estimate -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate Laplacian

noncomputable section

namespace GPFilament.Conclusion

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "U" => ℝ³ → ℝ → ℂ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem norm_mono {l m : ℕ} (h : l ≤ m) (f : ℝ³ → ℂ) : hNorm l f ≤ hNorm m f :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun _ _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)))

private theorem component_eq {T : ℝ} {a b : U} (h : SlabEq T a b) {l : ℕ} (u : Fin l → Fin 3) :
    SlabEq T (component T l u a) (component T l u b) := by
  induction l generalizing a b with
  | zero => exact h
  | succ l ih => exact ih (h.dir (spaceDir (u (Fin.last l)))) (Fin.init u)

private theorem component_add {T : ℝ} (hT : 0 < T) {a b : U} (ha : ContDiffOn ℝ ∞ (uncurry a) (slab T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (slab T)) {l : ℕ} (u : Fin l → Fin 3) :
    SlabEq T (component T l u (a+b)) (component T l u a + component T l u b) := by
  induction l generalizing a b with
  | zero => exact fun _ _ _ ↦ rfl
  | succ l ih =>
    let v := spaceDir (u (Fin.last l))
    have h := component_eq (dir_add_eq hT v ha hb) (Fin.init u)
    exact fun x t ht ↦ (h x t ht).trans (ih (dir_smooth hT v ha) (dir_smooth hT v hb) (Fin.init u) x t ht)

private theorem component_sub {T : ℝ} (hT : 0 < T) {a b : U} (ha : ContDiffOn ℝ ∞ (uncurry a) (slab T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (slab T)) {l : ℕ} (u : Fin l → Fin 3) :
    SlabEq T (component T l u (a-b)) (component T l u a - component T l u b) := by
  induction l generalizing a b with
  | zero => exact fun _ _ _ ↦ rfl
  | succ l ih =>
    let v := spaceDir (u (Fin.last l))
    have h := component_eq (dir_sub_eq hT v ha hb) (Fin.init u)
    exact fun x t ht ↦ (h x t ht).trans (ih (dir_smooth hT v ha) (dir_smooth hT v hb) (Fin.init u) x t ht)

private theorem component_conjugate {T : ℝ} (hT : 0 < T) {W : U}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T)) {l : ℕ} (u : Fin l → Fin 3) :
    SlabEq T (component T l u (conjugate W)) (conjugate (component T l u W)) := by
  induction l generalizing W with
  | zero => exact fun _ _ _ ↦ rfl
  | succ l ih =>
    let v := spaceDir (u (Fin.last l))
    have h := component_eq (dir_conj_eq hT v hW) (Fin.init u)
    exact fun x t ht ↦ (h x t ht).trans (ih (dir_smooth hT v hW) (Fin.init u) x t ht)

private theorem direction_slice_bound {T : ℝ} (hT : 0 < T) {F : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (i : Fin 3) (l : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ℝ³) : ‖iteratedFDeriv ℝ l (dir T (spaceDir i) F · t) x‖ ≤
      ‖iteratedFDeriv ℝ (l+1) (F · t) x‖ := by
  let v := spaceBasis i
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have he : (dir T (spaceDir i) F · t) = L ∘ fderiv ℝ (F · t) :=
    funext fun y ↦ (congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v)
      (space_hasFDeriv hT hF y ht).fderiv).symm
  have hs : ContDiff ℝ ∞ (F · t) := contDiffOn_univ.mp
    (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y _ ↦ ⟨mem_univ y,ht⟩))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    exact (A.le_opNorm v).trans_eq (by simp [v,spaceBasis.norm_eq_one])
  have hd : ContDiff ℝ ∞ (fderiv ℝ (F · t)) := hs.fderiv_right (by simp)
  rw [he]
  refine (L.norm_iteratedFDeriv_comp_left hd.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hL

private theorem component_slice_bound {T : ℝ} (hT : 0 < T) {F : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {l : ℕ} (u : Fin l → Fin 3) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k (component T l u F · t) x‖ ≤ ‖iteratedFDeriv ℝ (k+l) (F · t) x‖ := by
  induction l generalizing F with
  | zero => exact le_rfl
  | succ l ih =>
    exact (ih (dir_smooth hT _ hF) (Fin.init u)).trans
      (direction_slice_bound hT hF _ (k+l) ht x)

private theorem component_norm {T : ℝ} (hT : 0 < T) {F : U} (hF : IsSlabSobolev T F)
    {l : ℕ} (u : Fin l → Fin 3) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hNorm k (component T l u F · t) ≤ ((k:ℝ)+1)*hNorm (k+l) (F · t) := by
  have hV := space_slice_smooth hT (component_sobolev hT hF u) ht
  apply hNorm_le_of_jets (hNorm_nonneg _ _)
  intro j hj
  exact (integral_mono (hV.2 j) ((space_slice_smooth hT hF ht).2 (j+l))
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (component_slice_bound hT hF.1 u j ht x) 2)).trans
    (jet_integral_le_hNorm_sq (by omega) _)

private def commutator (T : ℝ) {l : ℕ} (u : Fin l → Fin 3) (a W : U) : U :=
  component T l u (a*W) - a*component T l u W

private theorem commutator_sobolev {T : ℝ} (hT : 0 < T) {a W : U} (ha : IsSlabBounded T a)
    (hW : IsSlabSobolev T W) {l : ℕ} (u : Fin l → Fin 3) :
    IsSlabSobolev T (commutator T u a W) := by
  have hV := component_sobolev hT hW u
  exact slab_sub hT (component_sobolev hT (slab_products hT ha hW hW).1 u)
    (slab_products hT ha hV hV).1

private noncomputable def multiplierConst (k : ℕ) : ℝ := max (sobolev_multiplier k).choose 0

private theorem multiplier_at {T K : ℝ} (hT : 0 < T) (l : ℕ) {a W : U}
    (ha : IsSlabBounded T a) (hW : IsSlabSobolev T W) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hK : ∀ k ≤ l, ∀ x, ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ K) :
    hNorm l ((a*W) · t) ≤ multiplierConst l * (K * hNorm l (W · t)) := by
  have hs : ContDiff ℝ ∞ (a · t) := contDiffOn_univ.mp
    (ha.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ ↦ ⟨mem_univ x,ht⟩))
  have hK₀ := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  exact ((sobolev_multiplier l).choose_spec hs hK (space_slice_smooth hT hW ht)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hK₀ (hNorm_nonneg _ _)))

private theorem commutator_norm (l : ℕ) :
    ∃ C ≥ 0, ∀ {T K : ℝ} {a W : U}, 0 < T → 0 ≤ K → IsSlabBounded T a → IsSlabSobolev T W →
      ∀ (u : Fin l → Fin 3) (t : ℝ), t ∈ Icc 0 T →
        (∀ k ≤ l+1, ∀ x, ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ K) →
        hNorm 1 (commutator T u a W · t) ≤ C * K * hNorm l (W · t) := by
  induction l with
  | zero =>
    refine ⟨0,le_rfl,fun {T K a W} _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [commutator,component,hNorm]
  | succ l ih =>
    obtain ⟨C,hC,h⟩ := ih
    let D := multiplierConst (l+1)
    have hD : 0 ≤ D := le_max_right _ _
    refine ⟨2*D+C*((l:ℝ)+1),by dsimp [D]; positivity,?_⟩
    intro T K a W hT hK ha hW u t ht hb
    let v := spaceDir (u (Fin.last l))
    let i := Fin.init u
    let A := dir T v a
    let V := dir T v W
    have hA := dir_bounded hT v ha
    have hV := dir_sobolev hT v (spaceDir_norm _).le hW
    have hprod := (slab_products hT hA hW hW).1
    have hcom := commutator_sobolev hT ha hV i
    have he := component_eq (dir_mul_eq hT v ha.1 hW.1) i
    have he' := component_add hT hprod.1 (slab_products hT ha hV hV).1.1 i
    have heq : (commutator T u a W · t) = (component T l i (A*W) · t) + (commutator T i a V · t) := by
      funext x
      have hh := (he x t ht).trans (he' x t ht)
      change component T l i (dir T v (a*W)) x t - a x t * component T l i V x t =
        component T l i (A*W) x t + (component T l i (a*V) x t - a x t * component T l i V x t)
      rw [hh]
      change component T l i (A*W) x t + component T l i (a*V) x t - a x t * component T l i V x t =
        component T l i (A*W) x t + (component T l i (a*V) x t - a x t * component T l i V x t)
      ring
    rw [heq]
    have hAa (k : ℕ) (hk : k ≤ l+1) (x : ℝ³) : ‖iteratedFDeriv ℝ k (A · t) x‖ ≤ K :=
      (direction_slice_bound hT ha.1 _ k ht x).trans (hb (k+1) (by omega) x)
    have h₁ := ((component_norm hT hprod i 1 ht).trans_eq (by rw [Nat.add_comm 1 l])).trans
      (mul_le_mul_of_nonneg_left (multiplier_at hT (l+1) hA hW ht hAa) (by norm_num))
    have h₂ := (h hT hK ha hV i t ht (fun k hk ↦ hb k (by omega))).trans
      (mul_le_mul_of_nonneg_left (component_norm hT hW (fun _ : Fin 1 ↦ u (Fin.last l)) l ht)
        (mul_nonneg hC hK))
    refine ((hNorm_add (space_slice_smooth hT (component_sobolev hT hprod i) ht)
      (space_slice_smooth hT hcom ht) 1).trans (add_le_add h₁ h₂)).trans_eq ?_
    norm_num only [Nat.cast_one]
    dsimp [D]
    ring

private theorem as_free {c T : ℝ} {a b F W : U}
    (h : IsSchrodingerSolution c T a b F W) :
    IsSchrodingerSolution c T 0 0 (F-zeroth a b W) W := by
  intro x t ht
  have hh := h x t ht
  simp only [Pi.zero_apply,zero_mul,add_zero]
  change _ = F x t - (a x t * W x t + b x t * conj (W x t))
  linear_combination hh

private theorem from_free {c T : ℝ} {a b F W : U}
    (h : IsSchrodingerSolution c T 0 0 (F-zeroth a b W) W) :
    IsSchrodingerSolution c T a b F W := by
  intro x t ht
  have hh := h x t ht
  simp only [Pi.zero_apply,zero_mul,add_zero] at hh
  change _ = F x t - (a x t * W x t + b x t * conj (W x t)) at hh
  linear_combination hh

private theorem component_linear {c T : ℝ} (hT : 0 < T) {a b F W : U}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hF : IsSlabSobolev T F) (hW : IsSlabSobolev T W)
    (he : IsSchrodingerSolution c T a b F W) {l : ℕ} (u : Fin l → Fin 3) :
    IsSchrodingerSolution c T a b
      (component T l u F - (commutator T u a W + commutator T u b (conjugate W))) (component T l u W) := by
  apply from_free
  have hfw := component_free hT hW (as_free he) u
  have hZ : IsSlabSobolev T (conjugate W) := (slab_products hT ha hW hW).2.2.1
  have h₁ := component_sub hT hF.1 (zeroth_sobolev hT ha hb hW).1 u
  have h₂ := component_add hT (slab_products hT ha hW hW).1.1
    (slab_products hT hb hZ hZ).1.1 u
  have h₃ := component_conjugate hT hW.1 u
  intro x t ht
  refine (hfw x t ht).trans ?_
  rw [h₁ x t ht]
  change component T l u F x t - component T l u (a*W+b*conjugate W) x t = _
  rw [h₂ x t ht]
  have h' := h₃ x t ht
  change component T l u (conjugate W) x t = conj (component T l u W x t) at h'
  change component T l u F x t - (component T l u (a*W) x t+component T l u (b*conjugate W) x t) =
    component T l u F x t -
      ((component T l u (a*W) x t - a x t * component T l u W x t) +
       (component T l u (b*conjugate W) x t - b x t * component T l u (conjugate W) x t)) -
      (a x t * component T l u W x t + b x t * conj (component T l u W x t))
  rw [h']
  ring

end GPFilament.Conclusion

end
