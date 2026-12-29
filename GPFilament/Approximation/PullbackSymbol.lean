/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.PullbackSymbolRescale
public import GPFilament.Approximation.TransferSymbolTube

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament

open PhaseKernel TransferSymbol PullbackSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A6, A7: a function on space with bounded derivatives, in the tube and at the scale of the core, is a symbol of order zero. After subtraction of its value on
the curve it has order one and the factor `ε`. The derivatives are those in the point and in all parameters. -/
theorem pullback_symbol {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (M : ℕ → ℝ) (k : ℕ) : ∃ C : ℝ, ∀ {d ε R B : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {F : ℝ³ → P → E},
      Convex ℝ K → UniqueDiffOn ℝ K → d ≤ 1 → 0 < ε → ε ≤ 1 → ε * R ≤ d → IsTubeFamily L (k + 3) M m K lam γ e₁ e₂ → ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) →
      (∀ n ≤ k + 1, ∀ s, ∀ v ∈ K, ∀ z : ℝ², ‖z‖ < d → ‖iteratedFDerivWithin ℝ n (uncurry F) (univ ×ˢ K) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z, v)‖ ≤ B) →
      IsSymbol k (C * B) 0 (univ ×ˢ K) (Metric.ball 0 R) (fun v y ↦ F (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2) ∧
        IsSymbol k (C * ε * B) 1 (univ ×ˢ K) (Metric.ball 0 R)
          (fun v y ↦ F (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2 - F (γ v.1 v.2) v.2) := by
  -- Forward tube-jet bounds are uniform in the period and lower speed.
  have _ := And.intro hL hm
  obtain ⟨A,hA,hTube⟩ := tubeMap_jet (P := P) (k+3) M (d := 1) le_rfl
  let J := max A 1
  let D := ((k+1).factorial : ℝ)*J^(k+1)
  let C := ((k:ℝ)+1)*2^k*D
  have hJ : 1 ≤ J := le_max_right _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C,?_⟩
  intro d ε R B K lam γ e₁ e₂ F hK hKu hd hε hε₁ hdR hframe hF hB
  have hQu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hKu
  let g (x : (ℝ × P) × ℝ²) := F (tubePoint (γ · x.1.2) (e₁ · x.1.2) (e₂ · x.1.2) x.1.1 x.2) x.1.2
  let S := ((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) d
  have hS : UniqueDiffOn ℝ S := hQu.prod isOpen_ball.uniqueDiffOn
  have hOut : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K) := uniqueDiffOn_univ.prod hKu
  let Q := ℝ × P
  let I := ℝ × ℝ²
  let p := (fst ℝ Q ℝ²)
  let T : Q × ℝ² →L[ℝ] I × P :=
    (((fst ℝ ℝ P).comp p).prod (snd ℝ Q ℝ²)).prod ((snd ℝ ℝ P).comp p)
  have hT : ‖T‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change ‖((x.1.1,x.2),x.1.2)‖ ≤ 1*‖x‖
    simp only [Prod.norm_def,one_mul]
    exact max_le (max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
  have hDom : UniqueDiffOn ℝ (tubeDomain 1 ×ˢ K) :=
    (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hKu
  have hTS : MapsTo T S (tubeDomain 1 ×ˢ K) := by
    intro x hx
    refine ⟨⟨mem_univ _,?_⟩,hx.1.2⟩
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le hd)
  have hTube' := (hTube hKu hframe).affine T.toContinuousAffineMap hDom hS hTS hT
  let V := (snd ℝ ℝ P).comp p
  have hV : ‖V‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one (fun x ↦ ?_)
    rw [one_mul]
    exact (norm_snd_le x.1).trans (norm_fst_le x)
  let U (x : Q × ℝ²) := (tubeMap γ e₁ e₂ (T x),V x)
  have hU : ContDiffOn ℝ ∞ U S := hTube'.smooth.prodMk V.contDiff.contDiffOn
  have hUT : MapsTo U S (univ ×ˢ K) := fun x hx ↦ ⟨mem_univ _,hx.1.2⟩
  have hG : ContDiffOn ℝ ∞ g S := hF.comp hU hUT
  have hGjet {n : ℕ} (hn : n ≤ k+1) (x : Q × ℝ²) (hx : x ∈ S) :
      ‖iteratedFDerivWithin ℝ n g S x‖ ≤ D*B := by
    have hBn : 0 ≤ B := (norm_nonneg _).trans
      (hB 0 (Nat.zero_le _) x.1.1 x.1.2 hx.1.2 x.2 (mem_ball_zero_iff.mp hx.2))
    have hVn (i : ℕ) (hi : 1 ≤ i) : ‖iteratedFDerivWithin ℝ i V S x‖ ≤ 1 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [← norm_iteratedFDerivWithin_fderivWithin hS hx]
      have hEq : EqOn (fderivWithin ℝ V S) (fun _ ↦ V) S :=
        fun z hz ↦ V.hasFDerivWithinAt.fderivWithin (hS z hz)
      rw [hEq.iteratedFDerivWithin i hx]
      by_cases hi₀ : i = 0
      · subst i
        simpa only [norm_iteratedFDerivWithin_zero] using hV
      · simp [iteratedFDerivWithin_const_of_ne hi₀]
    have H := norm_iteratedFDerivWithin_comp_le hF hU (by simp : (n:ℕ∞ω) ≤ ∞)
      hOut hS hUT hx (C := B) (D := J)
      (fun i hi ↦ hB i (hi.trans hn) x.1.1 x.1.2 hx.1.2 x.2 (mem_ball_zero_iff.mp hx.2))
      (fun i hi hi' ↦ by
        change ‖iteratedFDerivWithin ℝ i (fun x ↦ ((tubeMap γ e₁ e₂ ∘ ⇑T.toContinuousAffineMap) x, V x)) S x‖ ≤ _
        rw [iteratedFDerivWithin_prodMk (hTube'.smooth x hx) (V.contDiff.contDiffOn x hx) hS hx
          (by simp : (i:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
        have Hp : J ≤ J^i := le_self_pow₀ hJ (by omega)
        exact max_le ((hTube'.bound i (by omega) x hx).trans ((le_max_left _ _).trans Hp))
          ((hVn i hi).trans (hJ.trans Hp)))
    change ‖iteratedFDerivWithin ℝ n g S x‖ ≤ _ at H
    refine H.trans ?_
    dsimp [D]
    have Hf : (n.factorial:ℝ) ≤ ((k+1).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le hn
    rw [mul_right_comm _ B]
    gcongr
  by_cases hBn : 0 ≤ B
  · have hG' : JetBound (k+1) S g (D*B) := ⟨mul_nonneg hD hBn,hG,fun n hn x hx ↦ hGjet hn x hx⟩
    obtain ⟨h₀,h₁⟩ := rescale_symbols (convex_univ.prod hK) hQu hd hε hε₁ hdR hG'
    have h₀' : 2^k*(D*B) ≤ C*B := by
      have H : 0 ≤ 2^k*(D*B) := by positivity
      have H' := le_mul_of_one_le_left H (show (1:ℝ) ≤ (k:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp [C]
      nlinarith only [H']
    refine ⟨h₀.mono le_rfl h₀',?_⟩
    have heq : (((k:ℝ)+1)*2^k*(D*B)*ε) = C*ε*B := by dsimp [C]; ring
    rw [← heq]
    have H₀ (v : ℝ × P) : g (v,0) = F (γ v.1 v.2) v.2 := by simp [g,tubePoint]
    convert h₁ using 1
    funext v y
    rw [H₀]
  · have hEmpty : ((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have H : ε • x.2 ∈ ball (0:ℝ²) d := by
        rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hε.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.2) hε).trans_le hdR
      exact hBn ((norm_nonneg _).trans (hB 0 (Nat.zero_le _) x.1.1 x.1.2 hx.1.2 (ε • x.2)
        (mem_ball_zero_iff.mp H)))
    refine ⟨⟨by rw [hEmpty]; exact contDiffOn_empty,?_⟩,
      ⟨by rw [hEmpty]; exact contDiffOn_empty,?_⟩⟩ <;>
      intro v hv y hy <;>
      exact False.elim (by have H : (v,y) ∈ (univ ×ˢ K) ×ˢ ball (0:ℝ²) R := ⟨hv,hy⟩; simp [hEmpty] at H)

end GPFilament
