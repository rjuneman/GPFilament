/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.HigherCommutation
import all GPFilament.Conclusion.HigherCommutation
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerCauchy

/-! # Higher-order linear estimates on the closed slab -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff

noncomputable section

namespace GPFilament

open Sobolev Schrodinger Conclusion

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

/-- An estimate in the spatial Sobolev norm for the linear equation with zero initial value. -/
def HasLinearBound (c T : ℝ) (a b : U) (m : ℕ) (A : ℝ) : Prop :=
  ∀ {F Φ : U} {B : ℝ}, IsSlabSobolev T F → IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) →
    IsSchrodingerSolution c T a b F Φ → (∀ t ∈ Icc 0 T, hNorm m (F · t) ≤ B) →
    ∀ t ∈ Icc 0 T, hNorm m (Φ · t) ≤ A*B

private theorem component_zero {T : ℝ} (hT : 0 < T) {W : U} (hW : IsSlabSobolev T W)
    (h₀ : ∀ x, W x 0 = 0) {l : ℕ} (u : Fin l → Fin 3) (x : ℝ³) :
    component T l u W x 0 = 0 := by
  rw [component_eval hT hW.1 u x ⟨le_rfl,hT.le⟩,show (W · 0) = 0 from funext h₀]
  simp

private theorem component_recover {T B : ℝ} (hT : 0 < T) {W : U} (hW : IsSlabSobolev T W)
    {t : ℝ} (ht : t ∈ Icc 0 T) (m : ℕ)
    (hb : ∀ u : Fin m → Fin 3, hNorm 1 (component T m u W · t) ≤ B) :
    (∫ x, ‖iteratedFDeriv ℝ (m+1) (W · t) x‖^2) ≤ (((3:ℝ)^(2*(m+1)))*B)^2 := by
  let L (x : ℝ³) := iteratedFDeriv ℝ (m+1) (W · t) x
  let N := (Fintype.card (Fin (m+1) → Fin 3) : ℝ)
  let Y (u : Fin (m+1) → Fin 3) (x : ℝ³) := ‖L x (spaceBasis ∘ u)‖^2
  have hh (u : Fin (m+1) → Fin 3) (x : ℝ³) :
      L x (spaceBasis ∘ u) = fderiv ℝ (component T m (Fin.tail u) W · t) x (spaceBasis (u 0)) := by
    change iteratedFDeriv ℝ (m+1) (W · t) x (spaceBasis ∘ u) = _
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
      ((space_slice_smooth hT hW ht).1.differentiable_iteratedFDeriv (by simp) x)]
    have he : (fun y ↦ iteratedFDeriv ℝ m (W · t) y (Fin.tail (spaceBasis ∘ u))) =
        (component T m (Fin.tail u) W · t) :=
      funext fun y ↦ (component_eval hT hW.1 _ y ht).symm
    rw [he]
    rfl
  have hY (u : Fin (m+1) → Fin 3) : Integrable (Y u) ∧ (∫ x, Y u x) ≤ B^2 := by
    let V := component T m (Fin.tail u) W
    have hV := space_slice_smooth hT (component_sobolev hT hW (Fin.tail u)) ht
    have hdom (x : ℝ³) : Y u x ≤ ‖iteratedFDeriv ℝ 1 (V · t) x‖^2 := by
      change ‖L x (spaceBasis ∘ u)‖^2 ≤ _
      rw [hh u x,norm_iteratedFDeriv_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (V · t) x).le_opNorm _).trans_eq (by simp [spaceBasis.norm_eq_one])) _
    have hL : Continuous L := (space_slice_smooth hT hW ht).1.continuous_iteratedFDeriv (by simp)
    have hc : Continuous (fun x ↦ L x (spaceBasis ∘ u)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m+1) ↦ ℝ³) ℂ (spaceBasis ∘ u)).continuous.comp hL
    have h := square_integral_comparison hc.aestronglyMeasurable (hV.2 1) hdom
    exact ⟨h.1,h.2.trans ((jet_integral_le_hNorm_sq le_rfl _).trans
      (pow_le_pow_left₀ (hNorm_nonneg _ _) (hb _) _))⟩
  have hdom (x : ℝ³) : ‖L x‖^2 ≤ N^2 * ∑ u, Y u x := norm_jet_sq_le_basis _
  calc
    _ ≤ ∫ x, N^2 * ∑ u, Y u x := integral_mono ((space_slice_smooth hT hW ht).2 _)
      ((integrable_finsetSum Finset.univ fun u _ ↦ (hY u).1).const_mul _) hdom
    _ ≤ (N^2*B)^2 := by
      rw [integral_const_mul,integral_finsetSum Finset.univ (fun u _ ↦ (hY u).1)]
      have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Fintype.card_pos
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ ↦ (hY u).2)) (sq_nonneg _)).trans ?_
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change N^2*(N*B^2) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right hN (show 0 ≤ N^3*B^2 by positivity)]
    _ = _ := by
      have hN : N = (3:ℝ)^(m+1) := by simp [N]
      rw [hN,← pow_mul,Nat.mul_comm]

private theorem higher_linear_aux (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ 1, ∀ {c T K A : ℝ} {a b : U}, 0 < c → 0 < T → IsSlabBounded T a → IsSlabBounded T b →
      1 ≤ K → (∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k (b · t) x‖ ≤ K) →
      1 ≤ A → HasLinearBound c T a b 1 A → HasLinearBound c T a b m (C*K^(m-1)*A^m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1,le_rfl,?_⟩
    intro c T K A a b _ _ _ _ _ _ _ h
    rw [show (1:ℝ)*K^(1-1)*A^1 = A by simp]
    exact h
  | succ m hm ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,hD'⟩ := commutator_norm m
    let E := 2+2*D*C
    let N := (3:ℝ)^(2*(m+1))
    let J := C+N*E
    have hC₀ := zero_le_one.trans hC
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    refine ⟨((m:ℝ)+2)*J, ?_, ?_⟩
    · have hJ₁ : 1 ≤ J := hC.trans (le_add_of_nonneg_right (mul_nonneg hN hE))
      exact one_le_mul_of_one_le_of_one_le (by have := Nat.cast_nonneg (α := ℝ) m; linarith) hJ₁
    · intro c T K A a b hc hT ha hb hK hbK hA h1 F W B hF hW h₀ he hFB t ht
      have hB := (hNorm_nonneg _ _).trans (hFB t ht)
      have hA₀ := zero_le_one.trans hA
      have hK₀ := zero_le_one.trans hK
      let P := C*K^(m-1)*A^m*B
      have hprev : ∀ s ∈ Icc 0 T, hNorm m (W · s) ≤ P :=
        h hc hT ha hb hK (fun k hk ↦ hbK k (by omega)) hA h1 hF hW h₀ he
          (fun s hs ↦ (norm_mono (Nat.le_succ m) _).trans (hFB s hs))
      let X := K^m*A^(m+1)*B
      have hX : 0 ≤ X := by dsimp [X]; positivity
      have hPrev (s : ℝ) (hs : s ∈ Icc 0 T) : hNorm m (W · s) ≤ C*X := by
        refine (hprev s hs).trans ?_
        have hK' := pow_le_pow_right₀ hK (Nat.sub_le m 1)
        have hA' := pow_le_pow_right₀ hA (Nat.le_succ m)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hK' hC₀) hA' (by positivity) (by positivity)) hB).trans_eq
          (by dsimp [P,X]; ring)
      have hw (u : Fin m → Fin 3) : hNorm 1 (component T m u W · t) ≤ E*X := by
        let Wbar := conjugate W
        let R := commutator T u a W + commutator T u b Wbar
        let Y := component T m u F - R
        have hbar : IsSlabSobolev T Wbar := (slab_products hT ha hW hW).2.2.1
        have hFa := component_sobolev hT hF u
        have hca := commutator_sobolev hT ha hW u
        have hcb := commutator_sobolev hT hb hbar u
        have hcc := slab_add hT hca hcb
        have hY := slab_sub hT hFa hcc
        have hWa := component_sobolev hT hW u
        have hYY (s : ℝ) (hs : s ∈ Icc 0 T) : hNorm 1 (Y · s) ≤ 2*B+2*D*K*P := by
          have hx := (hNorm_add (space_slice_smooth hT hca hs) (space_slice_smooth hT hcb hs) 1)
          have h₂ := hD' hT hK₀ ha hW u s hs (fun l hl x ↦ (hbK l hl s hs x).1)
          have h₃ := hD' hT hK₀ hb hbar u s hs (fun l hl x ↦ (hbK l hl s hs x).2)
          change hNorm 1 (commutator T u b Wbar · s) ≤ D*K*hNorm m (Wbar · s) at h₃
          rw [show hNorm m (Wbar · s) = hNorm m (W · s) from hNorm_conj m _] at h₃
          have h₁ : hNorm 1 (component T m u F · s) ≤ 2*B := by
            have hh := component_norm hT hF u 1 hs
            rw [Nat.add_comm 1 m,show ((1:ℕ):ℝ)+1 = 2 by norm_num] at hh
            exact hh.trans (mul_le_mul_of_nonneg_left (hFB s hs) (by norm_num))
          have hR : hNorm 1 (R · s) ≤ 2*D*K*P := by
            refine (hx.trans (add_le_add h₂ h₃)).trans ?_
            exact (add_le_add (mul_le_mul_of_nonneg_left (hprev s hs) (by positivity))
              (mul_le_mul_of_nonneg_left (hprev s hs) (by positivity))).trans_eq (by ring)
          change hNorm 1 ((component T m u F · s) - (R · s)) ≤ _
          rw [sub_eq_add_neg]
          have hneg : IsSobolevSmooth (-(R · s)) := by
            change IsSobolevSmooth ((-R) · s)
            simpa only [zero_sub] using (space_slice_smooth hT (slab_sub hT (zero_sobolev T) hcc) hs)
          refine (hNorm_add (space_slice_smooth hT hFa hs) hneg 1).trans ?_
          rw [hNorm_neg]
          exact add_le_add h₁ hR
        have hh := h1 hY hWa (component_zero hT hW h₀ u) (component_linear hT ha hb hF hW he u) hYY t ht
        have hp : 1 ≤ K^m*A^m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hA)
        have hr : K^(m-1)*K = K^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
        refine hh.trans ?_
        have hterm : A * (2*B+2*D*K*P) = 2*A*B+2*D*C*X := by
          dsimp [P,X]
          rw [← hr,pow_succ A]
          ring
        rw [hterm]
        have hh' := mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*A*B by positivity)
        dsimp [E,X]
        rw [pow_succ A]
        nlinarith only [hh']
      have htop := component_recover hT hW ht m hw
      have hCJ : C ≤ J := le_add_of_nonneg_right (mul_nonneg hN hE)
      have hNJ : N*E ≤ J := le_add_of_nonneg_left hC₀
      change hNorm (m+1) (W · t) ≤ ((m:ℝ)+2)*J*K^(m+1-1)*A^(m+1)*B
      rw [Nat.add_sub_cancel]
      have hfinal (k : ℕ) (hk : k ≤ m+1) : (∫ x, ‖iteratedFDeriv ℝ k (W · t) x‖^2) ≤ (J*X)^2 := by
        by_cases hkm : k ≤ m
        · exact (jet_integral_le_hNorm_sq hkm _).trans (pow_le_pow_left₀ (hNorm_nonneg _ _)
            ((hPrev t ht).trans (mul_le_mul_of_nonneg_right hCJ hX)) _)
        · have hk' : k = m+1 := by omega
          subst k
          exact htop.trans (pow_le_pow_left₀ (by positivity)
            ((show N*(E*X) = (N*E)*X by ring).trans_le (mul_le_mul_of_nonneg_right hNJ hX)) _)
      exact (hNorm_le_of_jets (mul_nonneg hJ hX) hfinal).trans_eq (by push_cast; dsimp [X]; ring)

/-- An order-one bound gives the higher-order estimate for smooth sources. -/
theorem higher_linear {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, ∀ {c T K A : ℝ} {a b : U}, 0 < c → 0 < T →
    IsSlabBounded T a → IsSlabBounded T b → 1 ≤ K →
    (∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ K ∧
        ‖iteratedFDeriv ℝ k (b · t) x‖ ≤ K) →
    1 ≤ A → HasLinearBound c T a b 1 A → HasLinearBound c T a b m (C*K^(m-1)*A^m) := by
  obtain ⟨C,_,h⟩ := higher_linear_aux m hm
  exact ⟨C,h⟩

end GPFilament

end
