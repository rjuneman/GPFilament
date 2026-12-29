/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusRules
public import GPFilament.Phase.Quantitative

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.PullbackSymbol

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compLinear_sub_le {n : ℕ} (u : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Q) E)
    (A A₀ : Q →L[ℝ] Q) (hA : ‖A‖ ≤ 2) (hA₀ : ‖A₀‖ ≤ 2) {b : ℝ} (hb : 0 ≤ b)
    (hD : ‖A-A₀‖ ≤ b) :
    ‖u.compContinuousLinearMap (fun _ ↦ A) - u.compContinuousLinearMap (fun _ ↦ A₀)‖ ≤
      ‖u‖*((n:ℝ)*2^n*b) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro w
  refine (u.norm_image_sub_le' (fun i ↦ A (w i)) (fun i ↦ A₀ (w i))).trans ?_
  have H (i : Fin n) : (∏ j, if j = i then ‖A (w i)-A₀ (w i)‖ else
        max ‖A (w j)‖ ‖A₀ (w j)‖) ≤ (2:ℝ)^n*b*(∏ j, ‖w j‖) := by
    let c (j : Fin n) := if j = i then b else (2:ℝ)
    calc
      _ ≤ ∏ j, c j * ‖w j‖ := by
        apply Finset.prod_le_prod₀ (fun j _ ↦ by split <;> positivity)
        intro j _
        by_cases hj : j = i
        · subst j
          simp only [c,ite_true]
          exact ((A-A₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
        · simp only [c,ite_eq_right hj]
          exact max_le
            ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
            ((A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA₀ (norm_nonneg _)))
      _ = (∏ j, c j) * (∏ j, ‖w j‖) := Finset.prod_mul_distrib
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        have he : (∏ j ∈ Finset.univ.erase i, c j) = (2:ℝ)^(n-1) := by
          rw [Finset.prod_congr rfl (g := fun _ ↦ (2:ℝ)) (fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj))]
          simp
        rw [he,show c i = b by simp [c]]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hb
  calc
    _ ≤ ‖u‖ * ∑ _ : Fin n, (2:ℝ)^n*b*(∏ j, ‖w j‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ H i)) (norm_nonneg _)
    _ = _ := by simp; ring

def normalLinear (b : ℝ) : Q × ℝ² →L[ℝ] Q × ℝ² :=
  (ContinuousLinearMap.fst ℝ Q ℝ²).prod (b • ContinuousLinearMap.snd ℝ Q ℝ²)

def normalAffine (z : ℝ²) (b : ℝ) : Q × ℝ² →ᴬ[ℝ] Q × ℝ² :=
  ContinuousAffineMap.const ℝ (Q × ℝ²) ((0:Q),z) + (normalLinear b).toContinuousAffineMap

theorem normalAffine_apply (z : ℝ²) (b : ℝ) (x : Q × ℝ²) :
    normalAffine z b x = (x.1,z+b • x.2) := by
  change ((0:Q)+x.1,z+b • x.2) = _
  rw [zero_add]

theorem normalAffine_contLinear (z : ℝ²) (b : ℝ) :
    (normalAffine (Q := Q) z b).contLinear = normalLinear b := by
  rw [normalAffine,ContinuousAffineMap.add_contLinear,ContinuousAffineMap.const_contLinear,
    ContinuousLinearMap.toContinuousAffineMap_contLinear,zero_add]

theorem normalLinear_le {b : ℝ} (hb : |b| ≤ 2) : ‖normalLinear (Q := Q) b‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖(x.1,b • x.2)‖ ≤ _
  rw [Prod.norm_def,norm_smul,Real.norm_eq_abs]
  exact max_le ((norm_fst_le x).trans (by linarith [norm_nonneg x]))
    (mul_le_mul hb (norm_snd_le x) (norm_nonneg _) (by norm_num))

theorem normalLinear_sub_le {b : ℝ} (hb : 0 ≤ b) :
    ‖normalLinear (Q := Q) b-normalLinear 0‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  change ‖(x.1-x.1,b • x.2-(0:ℝ) • x.2)‖ ≤ _
  rw [sub_self,zero_smul,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    norm_smul,Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (norm_snd_le x) hb

theorem jet_lipschitz {S : Set Q} {g : Q → E} {k n : ℕ} {H : ℝ} (h : JetBound (k+1) S g H)
    (hc : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hn : n ≤ k) {x z : Q} (hx : x ∈ S) (hz : z ∈ S) :
    ‖iteratedFDerivWithin ℝ n g S z-iteratedFDerivWithin ℝ n g S x‖ ≤ H*‖z-x‖ := by
  have hd := h.smooth.differentiableOn_iteratedFDerivWithin
    (by simp : (n:ℕ∞ω) < ∞) hu
  refine hc.norm_image_sub_le_of_norm_fderivWithin_le hd (fun w hw ↦ ?_) hx hz
  rw [norm_fderivWithin_iteratedFDerivWithin]
  exact h.bound (n+1) (by omega) w hw

set_option maxHeartbeats 650000 in

theorem rescale_symbols {K : Set Q} {g : Q × ℝ² → E} {k : ℕ} {ε d R H : ℝ}
    (hc : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hd : d ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : ε*R ≤ d) (hg : JetBound (k+1) (K ×ˢ ball 0 d) g H) :
    IsSymbol k (2^k*H) 0 K (ball 0 R) (fun v y ↦ g (v,ε • y)) ∧
    IsSymbol k (((k:ℝ)+1)*2^k*H*ε) 1 K (ball 0 R) (fun v y ↦ g (v,ε • y)-g (v,0)) := by
  let S := K ×ˢ ball (0:ℝ²) d
  let D := ball (0:ℝ²) R
  have hS : UniqueDiffOn ℝ S := hu.prod isOpen_ball.uniqueDiffOn
  have hH : 0 ≤ H := hg.nonneg
  have hSc : Convex ℝ S := hc.prod (convex_ball _ _)
  have hmap (y : ℝ²) (hy : y ∈ D) : ε • y ∈ ball (0:ℝ²) d := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε).trans_le hR
  by_cases hr : 0 < R
  swap
  · have hD : ball (0:ℝ²) R = ∅ := ball_eq_empty.mpr (le_of_not_gt hr)
    have hKD : K ×ˢ ball (0:ℝ²) R = ∅ := by rw [hD,prod_empty]
    refine ⟨⟨by rw [hKD]; exact contDiffOn_empty,?_⟩,
      ⟨by rw [hKD]; exact contDiffOn_empty,?_⟩⟩ <;>
      intro v hv y hy <;> rw [hD] at hy <;> exact hy.elim
  have h0 : (0:ℝ²) ∈ ball 0 d := by
    simpa only [smul_zero] using hmap 0 (mem_ball_self hr)
  have hs : ContDiffOn ℝ ∞ (fun x : Q × ℝ² ↦ g (x.1,ε • x.2)) (K ×ˢ D) :=
    hg.smooth.comp (show ContDiff ℝ ∞ (fun x : Q × ℝ² ↦ (x.1,ε • x.2)) by fun_prop).contDiffOn
      (fun x hx ↦ ⟨hx.1,hmap x.2 hx.2⟩)
  have hs₀ : ContDiffOn ℝ ∞ (fun x : Q × ℝ² ↦ g (x.1,0)) (K ×ˢ D) :=
    hg.smooth.comp (contDiff_fst.prodMk contDiff_const).contDiffOn (fun x hx ↦ ⟨hx.1,h0⟩)
  have hmain (v : Q) (hv : v ∈ K) (y : ℝ²) (hy : y ∈ D) (n : ℕ) (hn : n ≤ k) :
      let T := K ×ˢ {η : ℝ² | y + (1+‖y‖) • η ∈ D}
      let f (z : Q × ℝ²) := g (z.1,ε • (y + (1+‖y‖) • z.2))
      let f₀ (z : Q × ℝ²) := g (z.1,0)
      ‖iteratedFDerivWithin ℝ n f T (v,0)‖ ≤ 2^k*H ∧
      ‖iteratedFDerivWithin ℝ n (fun z ↦ f z-f₀ z) T (v,0)‖ ≤ (((k:ℝ)+1)*2^k*H*ε)*(1+‖y‖) := by
    dsimp only
    let T := domain K D y
    let a := ε*(1+‖y‖)
    let A := normalAffine (Q := Q) (ε • y) a
    let A₀ := normalAffine (Q := Q) 0 0
    have hT : UniqueDiffOn ℝ T := domain_uniqueDiff hu isOpen_ball y
    have hx : (v,0) ∈ T := center_mem hv hy
    have hA (x : Q × ℝ²) : A x = (x.1,ε • (y+(1+‖y‖) • x.2)) := by
      rw [normalAffine_apply,smul_add,smul_smul]
    have hA₀ (x : Q × ℝ²) : A₀ x = (x.1,0) := by simp [A₀,normalAffine_apply]
    have hAT : MapsTo A T S := fun x hx ↦ by rw [hA]; exact ⟨hx.1,hmap _ hx.2⟩
    have hAT₀ : MapsTo A₀ T S := fun x hx ↦ by rw [hA₀]; exact ⟨hx.1,h0⟩
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hay : ε*‖y‖ ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hε.le).trans hR).trans hd
    have hAn : ‖A.contLinear‖ ≤ 2 := by
      rw [show A.contLinear = normalLinear a from normalAffine_contLinear _ _]
      apply normalLinear_le
      rw [abs_of_nonneg ha]
      dsimp [a]
      linarith only [hay,hε₁]
    have hA₀L : A₀.contLinear = normalLinear 0 := normalAffine_contLinear _ _
    have hAn₀ : ‖A₀.contLinear‖ ≤ 2 := by
      rw [hA₀L]
      exact normalLinear_le (by norm_num)
    have hAd : ‖A.contLinear-A₀.contLinear‖ ≤ a := by
      rw [hA₀L,show A.contLinear = normalLinear a from normalAffine_contLinear _ _]
      exact normalLinear_sub_le ha
    have hp : (‖A.contLinear‖:ℝ)^n ≤ (2:ℝ)^k :=
      (pow_le_pow_left₀ (norm_nonneg _) hAn _).trans (pow_le_pow_right₀ (by norm_num) hn)
    have hG := hg.smooth.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)
    have hf : ContDiffOn ℝ n (g ∘ A) T := hG.comp A.contDiff.contDiffOn hAT
    have hf₀ : ContDiffOn ℝ n (g ∘ A₀) T := hG.comp A₀.contDiff.contDiffOn hAT₀
    have heq : (fun z : Q × ℝ² ↦ g (z.1,ε • (y+(1+‖y‖) • z.2))) = g ∘ A :=
      funext fun x ↦ congrArg g (hA x).symm
    have heq₀ : (fun z : Q × ℝ² ↦ g (z.1,0)) = g ∘ A₀ :=
      funext fun x ↦ congrArg g (hA₀ x).symm
    have heq' : (fun z : Q × ℝ² ↦ g (z.1,ε • (y+(1+‖y‖) • z.2))-g (z.1,0)) =
        fun z ↦ (g ∘ A) z-(g ∘ A₀) z :=
      funext fun z ↦ congrArg₂ (· - ·) (congrFun heq z) (congrFun heq₀ z)
    rw [heq,heq']
    change ‖iteratedFDerivWithin ℝ n (g ∘ A) T (v,0)‖ ≤ _ ∧
      ‖iteratedFDerivWithin ℝ n (fun z ↦ (g ∘ A) z-(g ∘ A₀) z) T (v,0)‖ ≤ _
    refine ⟨(affine_iterated_bound A hS hT hAT hx hG).trans
      ((mul_le_mul (hg.bound n (by omega) _ (hAT hx)) hp (by positivity) hg.nonneg).trans_eq (mul_comm _ _)),?_⟩
    rw [fun_iteratedFDerivWithin_sub_apply (hf _ hx) (hf₀ _ hx) hT hx,
      affine_iterated A hS hT hAT hx hG,affine_iterated A₀ hS hT hAT₀ hx hG]
    let V := iteratedFDerivWithin ℝ n g S (A (v,0))
    let V₀ := iteratedFDerivWithin ℝ n g S (A₀ (v,0))
    let U := fun _ : Fin n ↦ A.contLinear
    let U₀ := fun _ : Fin n ↦ A₀.contLinear
    have hV : ‖V-V₀‖ ≤ H*a := by
      refine (jet_lipschitz hg hSc hS hn (hAT₀ hx) (hAT hx)).trans ?_
      rw [hA,hA₀,smul_zero,add_zero]
      change H * ‖(v-v,ε • y-0)‖ ≤ _
      rw [sub_self,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
        norm_smul,Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (by dsimp [a]; linarith only [hε.le]) hg.nonneg
    have hU : ‖(V-V₀).compContinuousLinearMap U‖ ≤ H*a*2^k := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [U,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_mul hV hp (by positivity) (mul_nonneg hg.nonneg ha)
    have hU₀ : ‖V₀.compContinuousLinearMap U-V₀.compContinuousLinearMap U₀‖ ≤
        H*((k:ℝ)*2^k*a) := by
      refine (compLinear_sub_le V₀ A.contLinear A₀.contLinear hAn hAn₀ ha hAd).trans ?_
      have H₀ : ‖V₀‖ ≤ H := hg.bound n (by omega) _ (hAT₀ hx)
      have hn' : (n:ℝ) ≤ k := by exact_mod_cast hn
      have hp' : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hn
      gcongr
    have He : V.compContinuousLinearMap U-V₀.compContinuousLinearMap U₀ =
        (V-V₀).compContinuousLinearMap U+(V₀.compContinuousLinearMap U-V₀.compContinuousLinearMap U₀) := by
      ext w
      change V (fun i ↦ U i (w i)) - V₀ (fun i ↦ U₀ i (w i)) =
        (V (fun i ↦ U i (w i))-V₀ (fun i ↦ U i (w i))) +
          (V₀ (fun i ↦ U i (w i))-V₀ (fun i ↦ U₀ i (w i)))
      abel
    change ‖V.compContinuousLinearMap U-V₀.compContinuousLinearMap U₀‖ ≤ _
    rw [He]
    exact (norm_add_le _ _).trans ((add_le_add hU hU₀).trans_eq (by dsimp [a]; ring))
  refine ⟨⟨hs,fun v hv y hy n hn ↦ ?_⟩,⟨hs.sub hs₀,fun v hv y hy n hn ↦ ?_⟩⟩
  · simpa only [Real.rpow_zero,mul_one] using (hmain v hv y hy n hn).1
  · simpa only [Real.rpow_one] using (hmain v hv y hy n hn).2

end GPFilament.PullbackSymbol
