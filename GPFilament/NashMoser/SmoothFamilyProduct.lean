/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyMultilinear

/-! # The uniform product rule for graded multilinear evaluation -/

@[expose] public section

open Function Filter Asymptotics
open scoped Topology BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {P X Y I ι : Type*} [NormedAddCommGroup P] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [Fintype ι] [DecidableEq ι]
variable {p : Seminorm ℝ X} {q : Seminorm ℝ Y}

theorem uniform_multilinear_product {a : P}
    {F : P → MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ X) Y}
    {G : P → MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ X) Y}
    {f df : ι → P → I → X} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ v, q (F a v) ≤ B * ∏ i, p (v i))
    (hG : ∀ h v, q (G h v) ≤ (B*‖h‖) * ∏ i, p (v i))
    {e : P → ℝ} (he : e =o[𝓝 0] fun h ↦ ‖h‖)
    (hE : ∀ᶠ h in 𝓝 0, ∀ v, q ((F (a+h) - F a - G h) v) ≤ e h * ∏ i, p (v i))
    (hf : ∀ i, UniformDeriv p a (f i) (df i)) :
    UniformDeriv q a (fun b v ↦ F b (fun i ↦ f i b v)) (fun h v ↦
      G h (fun i ↦ f i a v) + ∑ j, F a (update (fun i ↦ f i a v) j (df j h v))) := by
  let x (b : P × I) (i : ι) := f i a b.2
  let y (b : P × I) (i : ι) := f i (a+b.1) b.2
  let δ (b : P × I) := y b-x b
  let v (b : P × I) (i : ι) := df i b.1 b.2
  let g (b : P × I) := ‖b.1‖
  let l := 𝓝 (0 : P) ×ˢ (⊤ : Filter I)
  have hg : g =o[l] fun _ ↦ (1 : ℝ) := norm_fst_isLittleO_one
  have hx (i : ι) : (fun b ↦ p (x b i)) =O[l] fun _ ↦ (1 : ℝ) := (hf i).base_isBigO
  have hy (i : ι) : (fun b ↦ p (y b i)) =O[l] fun _ ↦ (1 : ℝ) := (hf i).near_isBigO
  have hδ (i : ι) : (fun b ↦ p (δ b i)) =O[l] g := (hf i).sub_isBigO
  have hv (i : ι) : (fun b ↦ p (v b i)) =O[⊤] g := (hf i).deriv
  have hδv (i : ι) : (fun b ↦ p (δ b i-v b i)) =o[l] g := (hf i).error
  have hF' : ∀ᶠ _ in l, ∀ v, q (F a v) ≤ B * ∏ i, p (v i) := Eventually.of_forall fun _ ↦ hF
  have hG' : ∀ᶠ b in l, ∀ v, q (G b.1 v) ≤ (B*g b) * ∏ i, p (v i) :=
    Eventually.of_forall fun b ↦ hG b.1
  have hG₁ : (fun b ↦ B*g b) =O[l] g := (isBigO_refl g l).const_mul_left _
  have hG₀ : (fun b ↦ B*g b) =O[l] fun _ ↦ (1 : ℝ) := hG₁.trans hg.isBigO
  have hB₀ : (fun _ : P × I ↦ B) =O[l] fun _ ↦ (1 : ℝ) := isBigO_const_const B one_ne_zero l
  have hE₁ : (fun b ↦ e b.1) =o[l] g := he.comp_tendsto tendsto_fst
  have hP₀ : (fun b ↦ ∏ i, p (y b i)) =O[l] fun _ ↦ (1 : ℝ) := by
    simpa only [Finset.prod_const_one] using scalar_prod_isBigO Finset.univ (fun i _ ↦ hy i)
  have hE' : (fun b ↦ q ((F (a+b.1)-F a-G b.1) (y b))) =o[l] g := by
    have h := hE₁.mul_isBigO hP₀
    simp only [mul_one] at h
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO h
    filter_upwards [tendsto_fst.eventually hE] with b hb
    rw [Real.norm_of_nonneg (apply_nonneg _ _),one_mul]
    exact (hb (y b)).trans (le_abs_self _)
  have hHigherG := multilinear_higher_terms hG' hG₀ hx hδ hg
  have hHigherF := multilinear_higher_terms hF' hB₀ hx hδ hg
  have hGs (j : ι) :
      (fun b ↦ q (G b.1 (update (x b) j (δ b j)))) =o[l] g := by
    have ho := multilinear_isLittleO (j := j) (g := fun _ ↦ (1 : ℝ))
      (x := fun b ↦ update (x b) j (δ b j)) hG' hG₁
      (by simpa only [update_self] using (hδ j).trans_isLittleO hg)
      (fun i hi ↦ by simpa only [update_of_ne hi] using hx i)
    simpa only [mul_one] using ho
  have hGDiff : (fun b ↦ q (G b.1 (y b)-G b.1 (x b))) =o[l] g := by
    have H (b : P × I) :
        G b.1 (y b)-G b.1 (x b) =
          (∑ j, G b.1 (update (x b) j (δ b j))) +
          ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ 1 < s.card), G b.1 (s.piecewise (δ b) (x b)) := by
      have hxy : x b + δ b = y b := by unfold δ; abel
      have h := multilinear_add_expansion (G b.1) (x b) (δ b)
      rw [hxy] at h
      rw [h]
      abel
    simpa only [H] using seminorm_isLittleO_add
      (seminorm_sum_isLittleO Finset.univ fun j _ ↦ hGs j) hHigherG
  have hFs (j : ι) :
      (fun b ↦ q (F a (update (x b) j (δ b j-v b j)))) =o[l] g := by
    have ho := multilinear_isLittleO (j := j) (g := g)
      (x := fun b ↦ update (x b) j (δ b j-v b j)) hF' hB₀
      (by simpa only [update_self] using hδv j)
      (fun i hi ↦ by simpa only [update_of_ne hi] using hx i)
    simpa only [one_mul] using ho
  have hFDiff : (fun b ↦ q (F a (y b)-F a (x b)-∑ j, F a (update (x b) j (v b j)))) =o[l] g := by
    have H (b : P × I) :
        F a (y b)-F a (x b)-(∑ j, F a (update (x b) j (v b j))) =
          (∑ j, F a (update (x b) j (δ b j-v b j))) +
          ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ 1 < s.card), F a (s.piecewise (δ b) (x b)) := by
      have hxy : x b + δ b = y b := by unfold δ; abel
      have h := multilinear_add_expansion (F a) (x b) (δ b)
      rw [hxy] at h
      rw [h]
      simp_rw [MultilinearMap.map_update_sub]
      rw [Finset.sum_sub_distrib]
      abel
    simpa only [H] using seminorm_isLittleO_add
      (seminorm_sum_isLittleO Finset.univ fun j _ ↦ hFs j) hHigherF
  refine ⟨?_,?_,?_⟩
  · choose L hL hL' using fun i ↦ (hf i).value
    refine ⟨B*∏ i, L i,mul_nonneg hB (Finset.prod_nonneg fun i _ ↦ hL i),fun v ↦ ?_⟩
    exact (hF _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) (fun i _ ↦ hL' i v)) hB)
  · have hx₀ (i : ι) : (fun b ↦ p (x b i)) =O[⊤] fun _ ↦ (1 : ℝ) := by
      obtain ⟨L,_,hL⟩ := (hf i).value
      refine IsBigO.of_bound L (Eventually.of_forall fun b ↦ ?_)
      simpa only [Real.norm_of_nonneg (apply_nonneg p _), norm_one, mul_one] using hL b.2
    have hg₀ := (isBigO_refl g (⊤ : Filter (P × I))).const_mul_left B
    have h₁ := multilinear_isBigO (F := fun b ↦ G b.1) (x := x)
      (Eventually.of_forall fun b ↦ hG b.1) hg₀ hx₀
    simp only [Finset.prod_const_one,mul_one] at h₁
    have h₂ (j : ι) : (fun b ↦ q (F a (update (x b) j (v b j)))) =O[⊤] g := by
      let a' (i : ι) (b : P × I) := if i=j then g b else 1
      have ha' (i : ι) : (fun b ↦ p (update (x b) j (v b j) i)) =O[⊤] a' i := by
        by_cases hi : i=j
        · subst i; simpa only [a',ite_true,update_self] using hv j
        · simpa only [a',ite_eq_right hi,update_of_ne hi] using hx₀ i
      have h := multilinear_isBigO (F := fun _ ↦ F a) (Eventually.of_forall fun _ ↦ hF)
        (isBigO_const_const B one_ne_zero ⊤) ha'
      simp only [a',Finset.prod_ite_eq',Finset.mem_univ,ite_true,one_mul] at h
      exact h
    exact seminorm_isBigO_add h₁ (seminorm_sum_isBigO Finset.univ fun j _ ↦ h₂ j)
  · have H (b : P × I) :
        F (a+b.1) (y b)-F a (x b)-(G b.1 (x b)+∑ j, F a (update (x b) j (v b j))) =
          ((F (a+b.1)-F a-G b.1) (y b))+(G b.1 (y b)-G b.1 (x b))+
            (F a (y b)-F a (x b)-∑ j, F a (update (x b) j (v b j))) := by
      simp only [sub_apply]
      abel
    change (fun b ↦ q (F (a+b.1) (y b)-F a (x b)-
      (G b.1 (x b)+∑ j, F a (update (x b) j (v b j))))) =o[l] g
    simpa only [H] using seminorm_isLittleO_add (seminorm_isLittleO_add hE' hGDiff) hFDiff

end GPFilament.NashMoser.SmoothFamily

end
