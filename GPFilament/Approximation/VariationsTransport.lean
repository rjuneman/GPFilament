/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationsTransportBounds

/-! # The uniform Sobolev reserve for two material derivatives of a family -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.Variations

open StageResidualFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" a => EuclideanSpace.single (a : Fin 3) (1 : ℝ)
local notation "Field" => ℝ³ → ℝ → ℂ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ}

private theorem jet_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P → ℝ³ → ℝ → E} (hV : IsOpen V) (hF : Smooth V T F) (L : E →L[ℝ] ℂ)
    {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin j → P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V (fun q y s ↦ L (F q y s)) j u p x t = L (jet V F j u p x t) := by
  have H := L.iteratedFDerivWithin_comp_left
    (by exact (hF.parameter x ht p hp).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    hV.uniqueDiffOn hp (i := j) le_rfl
  exact congrArg (fun A : P [×j]→L[ℝ] ℂ ↦ A u) H

private theorem component_sup {Y : P → ℝ³ → ℝ → ℝ³} {B : ℝ} {q n : ℕ}
    (hV : IsOpen V) (hT : 0 < T) (hY : Smooth V T Y)
    (hy : ∀ i ≤ q, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T,
      ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ jet V Y i v p y t) x‖ ≤ B)
    (a : Fin 3) : ComplexJetBound V T q (SpatialSup T n B)
      (fun p x t ↦ velComponent a (Y p x t)) := by
  refine ⟨(velComponent a).contDiff.comp_contDiffOn hY,?_⟩
  intro i hi p hp v hv
  apply SpatialSup.congr (f := fun x t ↦ velComponent a (jet V Y i v p x t))
  · intro t ht
    have hs := slice_smooth (hY.jet hV.uniqueDiffOn hT i v) hp ht
    refine ⟨(velComponent a).contDiff.comp hs,fun k hk x ↦ ?_⟩
    exact ((velComponent a).norm_iteratedFDeriv_comp_left hs.contDiffAt
      (by simp : (k : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (velComponent_norm a)).trans (hy i hi p hp v hv t ht k hk x))
  · intro x t ht
    exact jet_linear hV hY (velComponent a) hp i v x ht

private theorem square_family_lower {F : P → Field} {q n m : ℕ} {B C : ℝ}
    (hF : ComplexJetBound V T q (SpatialSquare T n B) F) (hBC : B ≤ C) (hm : m ≤ n) :
    ComplexJetBound V T q (SpatialSquare T m C) F :=
  hF.mono (fun _ h ↦ h.mono hBC hm)

private theorem square_family_space {F : P → Field} {q n : ℕ} {B : ℝ} {w : ℝ³}
    (hV : IsOpen V) (hT : 0 < T) (hw : ‖w‖ ≤ 1)
    (hF : ComplexJetBound V T q (SpatialSquare T (n+1) B) F) :
    ComplexJetBound V T q (SpatialSquare T n B) (spaceDir w F) := by
  refine ⟨hF.1.space hV.uniqueDiffOn hT w,?_⟩
  intro i hi p hp v hv
  exact ((hF.2 i hi p hp v hv).spaceDir hw).congr
    (fun x t ht ↦ jet_spaceDir hF.1 hV hT i v hp x w ht)

private theorem square_family_add {f g : P → Field} {q n : ℕ} {A B : ℝ}
    (hV : IsOpen V) (hf : ComplexJetBound V T q (SpatialSquare T n A) f)
    (hg : ComplexJetBound V T q (SpatialSquare T n B) g) :
    ComplexJetBound V T q (SpatialSquare T n (2*(A+B))) (f+g) :=
  hf.add hV hg (fun hf' hg' ↦ hf'.add hg') (fun hh he ↦ hh.congr he)

private theorem square_family_mul {f g : P → Field} {q n : ℕ} {A B : ℝ}
    (hV : IsOpen V) (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ComplexJetBound V T q (SpatialSup T n A) f)
    (hg : ComplexJetBound V T q (SpatialSquare T n B) g) :
    ComplexJetBound V T q (SpatialSquare T n ((4:ℝ)^q*((2:ℝ)^n*A*B))) (f*g) :=
  complex_jet_product (L := SpatialSup T n A) (M := SpatialSquare T n B)
    (N := SpatialSquare T n) (b := (2:ℝ)^n*A*B) hV hT (by norm_num : (1:ℝ) ≤ 4)
    (fun hf' he ↦ hf'.congr he) (fun hg' he ↦ hg'.congr he) (fun h he ↦ h.congr he)
    (fun hf' hg' ↦ by
      convert hf'.add hg' using 1
      ring)
    (fun hc hh ↦ hh.mono hc le_rfl) (fun hf' hg' ↦ SpatialSquare.mul hA hf' hg')
    (by positivity) q hf hg

private def driftCost (q : ℕ) (A : ℝ) : ℝ := 10 * (4:ℝ)^q * (2:ℝ)^(q+1) * A

private theorem adv_bound {Y : P → ℝ³ → ℝ → ℝ³} {F : P → Field} {q n : ℕ} {A B : ℝ}
    (hV : IsOpen V) (hT : 0 < T) (hn : n ≤ q+1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hY : ∀ i : Fin 3, ComplexJetBound V T q (SpatialSup T (q+1) A)
      (fun p x t ↦ velComponent i (Y p x t)))
    (hF : ComplexJetBound V T q (SpatialSquare T (n+1) B) F) :
    ComplexJetBound V T q (SpatialSquare T n (driftCost q A * B)) (adv Y F) := by
  let C := (4:ℝ)^q*((2:ℝ)^n*A*B)
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  let f (i : Fin 3) : P → Field :=
    (fun p x t ↦ velComponent i (Y p x t)) * spaceDir (e i) F
  have hf (i : Fin 3) : ComplexJetBound V T q (SpatialSquare T n C) (f i) :=
    square_family_mul hV hT hA hB
      ((hY i).mono fun _ hh t ht ↦ ⟨(hh t ht).1,fun k hk ↦ (hh t ht).2 k (hk.trans hn)⟩)
      (square_family_space hV hT (by simp : ‖e i‖ ≤ 1) hF)
  have H := square_family_add hV (hf 0) (square_family_add hV (hf 1) (hf 2))
  refine (square_family_lower H ?_ le_rfl).congr SpatialSquare.congr (fun p hp x t ht ↦ ?_)
  · rw [show 2*(C+2*(C+C)) = 10*C by ring]
    calc
      _ = 10*(4:ℝ)^q*(2:ℝ)^n*(A*B) := by dsimp only [C]; ring
      _ ≤ 10*(4:ℝ)^q*(2:ℝ)^(q+1)*(A*B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hn) (by positivity)) (mul_nonneg hA hB)
      _ = _ := by unfold driftCost; ring
  · simp only [adv,Fin.sum_univ_three,f,Pi.add_apply,Pi.mul_apply,add_assoc]

set_option maxHeartbeats 1500000 in
/-- Uniformly bound the first two material derivatives using separate parameter and spatial orders. -/
theorem transport_reserve (n : ℕ) (κ : ℝ) :
    ∃ C ≥ 0, ∀ {V : Set P} {T B : ℝ} {F : P → Field} {Y : P → ℝ³ → ℝ → ℝ³},
      IsOpen V → 0 < T → 0 ≤ B → Smooth V T F → Smooth V T Y →
      (∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ l ≤ n+1, ∀ x,
        ‖iteratedFDeriv ℝ l (fun x ↦ jet V Y i v p x t) x‖ ≤ κ ∧
        ‖iteratedFDeriv ℝ l (fun x ↦ jet V (fun q ↦ rate T (Y q)) i v p x t) x‖ ≤ κ) →
      (∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
        hNorm (n+2) (fun x ↦ jet V (timeJet T j F) i v p x t) ≤ B ∧
        ∀ l ≤ n+2, Integrable fun x ↦ ‖iteratedFDeriv ℝ l
          (fun x ↦ jet V (timeJet T j F) i v p x t) x‖ ^ 2) →
      ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
        let f : ℝ³ → ℂ := fun x ↦ jet V
          (fun q ↦ (fun f : Field ↦ backgroundDefect T f (Y q) 0)^[j] (F q)) i v p x t
        ContDiff ℝ ∞ f ∧ (∀ l ≤ n, Integrable fun x ↦ ‖iteratedFDeriv ℝ l f x‖ ^ 2) ∧ hNorm n f ≤ C*B := by
  let A := max 1 κ
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  let d := driftCost n A
  have hd : 0 ≤ d := by unfold d driftCost; positivity
  let C₀ := 32 * (1+d+d^2)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨(n+1)*C₀,by positivity,?_⟩
  intro V T B F Y hV hT hB hF hY hYb hFb
  let Rt (f : P → Field) : P → Field := fun p ↦ rate T (f p)
  have hY₀ := component_sup (B := A) (q := n) (n := n+1) hV hT hY
    (fun i hi p hp v hv t ht k hk x ↦ (hYb i hi p hp v hv t ht k hk x).1.trans (le_max_right _ _))
  have hY₁ := component_sup (B := A) (q := n) (n := n+1) hV hT (hY.rate hV.uniqueDiffOn hT)
    (fun i hi p hp v hv t ht k hk x ↦ (hYb i hi p hp v hv t ht k hk x).2.trans (le_max_right _ _))
  have hbase (j : ℕ) (hj : j ≤ 2) :
      ComplexJetBound V T n (SpatialSquare T (n+2) B) (timeJet T j F) := by
    have hs := hF.timeJet hV.uniqueDiffOn hT j
    refine ⟨hs,fun i hi p hp v hv ↦ SpatialSquare.of_hNorm hB fun t ht ↦ ?_⟩
    exact ⟨slice_smooth (hs.jet hV.uniqueDiffOn hT i v) hp ht,hFb i hi p hp v hv t ht j hj⟩
  have hTime₀ : timeJet T 0 F = F := by
    funext p x t
    change iteratedDerivWithin 0 (F p x) (Icc 0 T) t = F p x t
    rw [iteratedDerivWithin_zero]
  have hTime (j : ℕ) : timeJet T (j+1) F = Rt (timeJet T j F) := by
    funext p x t
    change iteratedDerivWithin (j+1) (F p x) (Icc 0 T) t =
      derivWithin (iteratedDerivWithin j (F p x) (Icc 0 T)) (Icc 0 T) t
    rw [iteratedDerivWithin_succ]
  have hF₀ : ComplexJetBound V T n (SpatialSquare T (n+2) B) F := by
    simpa only [hTime₀] using hbase 0 (by omega)
  have hF₁ : ComplexJetBound V T n (SpatialSquare T (n+2) B) (Rt F) := by
    rw [← hTime₀,← hTime 0]
    exact hbase 1 (by omega)
  have hF₂ : ComplexJetBound V T n (SpatialSquare T (n+2) B) (Rt (Rt F)) := by
    rw [← hTime₀,← hTime 0,← hTime 1]
    exact hbase 2 le_rfl
  have hAd₀ := adv_bound hV hT (n := n+1) le_rfl hA hB hY₀ hF₀
  have hAd₁ := adv_bound hV hT (n := n+1) le_rfl hA hB hY₀ hF₁
  have hAdt := adv_bound hV hT (n := n+1) le_rfl hA hB hY₁ hF₀
  have hAdAd := adv_bound hV hT (Nat.le_succ n) hA (mul_nonneg hd hB) hY₀ hAd₀
  have hn : n ≤ n+2 := by omega
  have stay (G : P → Field) (b : ℝ) (h : ComplexJetBound V T n (SpatialSquare T (n+1) b) G) :
      ComplexJetBound V T n (SpatialSquare T n b) G := square_family_lower h le_rfl (Nat.le_succ _)
  have hFirst := square_family_add hV (square_family_lower hF₁ le_rfl hn) (stay _ _ hAd₀)
  have hSecond := square_family_add hV
    (square_family_add hV (square_family_lower hF₂ le_rfl hn)
      (square_family_add hV (stay _ _ hAdt) (stay _ _ hAd₁)))
    (square_family_add hV (stay _ _ hAd₁) hAdAd)
  have cost0 : B ≤ C₀*B := by
    dsimp only [C₀]
    nlinarith only [hB,mul_nonneg hd hB,mul_nonneg (sq_nonneg d) hB]
  have cost1 : 2*(B+d*B) ≤ C₀*B := by
    dsimp only [C₀]
    nlinarith only [hB,mul_nonneg hd hB,mul_nonneg (sq_nonneg d) hB]
  have cost2 : 2*(2*(B+2*(d*B+d*B))+2*(d*B+d*(d*B))) ≤ C₀*B := by
    dsimp only [C₀]
    nlinarith only [hB,mul_nonneg hd hB,mul_nonneg (sq_nonneg d) hB]
  have hAll (j : ℕ) (hj : j ≤ 2) :
      ComplexJetBound V T n (SpatialSquare T n (C₀*B))
        (fun p ↦ (fun f : Field ↦ backgroundDefect T f (Y p) 0)^[j] (F p)) := by
    interval_cases j
    · exact square_family_lower hF₀ cost0 hn
    · refine (square_family_lower hFirst cost1 le_rfl).congr SpatialSquare.congr (fun p hp x t ht ↦ ?_)
      exact defect_eq p x t
    · refine (square_family_lower hSecond cost2 le_rfl).congr SpatialSquare.congr (fun p hp x t ht ↦ ?_)
      let G := fun p ↦ backgroundDefect T (F p) (Y p) 0
      have he (p : P) (x : ℝ³) (t : ℝ) : G p x t = (Rt F + adv Y F) p x t := defect_eq p x t
      have hG : G = Rt F + adv Y F := by funext p x t; exact he p x t
      change backgroundDefect T (G p) (Y p) 0 x t = _
      rw [defect_eq p x t, hG]
      have hdiff {f : Field} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
          DifferentiableWithinAt ℝ (f x) (Icc 0 T) t := by
        have H := hf.comp (show ContDiff ℝ ∞ (fun t' : ℝ ↦ (x,t')) by fun_prop).contDiffOn
          (show MapsTo (fun t' : ℝ ↦ (x,t')) (Icc 0 T) (univ ×ˢ Icc 0 T) from
            fun s hs ↦ ⟨mem_univ _,hs⟩)
        exact (H t ht).differentiableWithinAt (by simp)
      have hr : rate T ((Rt F + adv Y F) p) x t = Rt (Rt F) p x t + rate T (adv Y F p) x t := by
        change derivWithin (Rt F p x + adv Y F p x) (Icc 0 T) t = _
        exact derivWithin_add (hdiff (hF₁.1.slice hp)) (hdiff (hAd₀.1.slice hp))
      have hsp : adv Y (Rt F + adv Y F) p x t =
          adv Y (Rt F) p x t + adv Y (adv Y F) p x t := by
        unfold adv
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        have h₁ := (slice_smooth hF₁.1 hp ht).differentiable (by simp) x
        have h₂ := (slice_smooth hAd₀.1 hp ht).differentiable (by simp) x
        change velComponent a (Y p x t) * (fderiv ℝ ((Rt F p · t)+(adv Y F p · t)) x) (e a) = _
        rw [fderiv_add h₁ h₂]
        exact mul_add _ _ _
      rw [hr,hsp,rate_adv hV hT hY hF hp x ht]
      rfl
  intro i hi p hp v hv t ht j hj
  obtain ⟨hs,hint,hno⟩ := ((hAll j hj).2 i hi p hp v hv).hNorm_le ht
  exact ⟨hs,hint,hno.trans_eq (by ring)⟩

end GPFilament.Variations
