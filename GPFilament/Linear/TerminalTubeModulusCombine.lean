/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeModulus
public import GPFilament.Linear.TerminalTubeLinearJet
import GPFilament.Approximation.ModulationTime
import GPFilament.Linear.TerminalTubeRates

/-! # The seed and split profile weights in the terminal logarithmic amplitude -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate InnerField SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem annulus_scale_pow {r a : ℝ} (hr : 1 ≤ r) (ha : a ≤ 0) :
    (1+r)^a ≤ r^a :=
  Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr) (le_add_of_nonneg_left zero_le_one) ha

theorem batch_ratio_jets {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {T T' c ε R A : ℝ} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c) (hcT : c*T' = T)
    (hε : 0 < ε) (he₁ : ε ≤ 1) (hInv : c⁻¹ ≤ 2*ε⁻¹) (hA : 0 ≤ A) (heR : ε*R ≤ 1)
    {m : ℕ} (hm : 5 ≤ m) {Ξ : (ℝ × ℝ) → ℝ² → ℂ}
    (hΞ : IsSplitSymbol w m (A*ε^(9/4:ℝ)) ε (uSet (Icc 0 T')) R Ξ) :
    let C := (‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖)*A
    ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < R →
      ‖tubeJet T (fun s y t ↦ Ξ (s,t/c) y / GLSolvability.vortex w y) i k q s y t‖ ≤
        if q=0 then (3*C)*ε^2*‖y‖^(-(i:ℝ)) else (8*C)*ε^(9/4-q:ℝ)*
          (‖y‖^(-2-i:ℝ)+(if i=0 then 1 else ε*‖y‖^(1-i:ℝ))) := by
  intro C
  obtain ⟨f,g,he,hf,hg⟩ := hΞ
  let D := profileAnnulus R
  let W := GLSolvability.vortex w
  have hD := profileAnnulus_open R
  have hU := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod (uniqueDiffOn_Icc hT')
  have hf' := ratio_symbol hw hU (by positivity : 0 ≤ A*ε^(9/4:ℝ)) (by norm_num : (-2:ℝ) ≤ -2) hf
  have hg' := ratio_symbol hw hU (by positivity : 0 ≤ ε*(A*ε^(9/4:ℝ))) (by norm_num : (0:ℝ) ≤ 1) hg
  let F (p : ℝ × ℝ) (y : ℝ²) := f (p.1,p.2/c) y / W y
  let G (p : ℝ × ℝ) (y : ℝ²) := g (p.1,p.2/c) y / W y
  let J (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.1.2/c),p.2)
  have hJ : ContDiff ℝ ∞ J := by unfold J; fun_prop
  have hMap : MapsTo J (uSet (Icc 0 T) ×ˢ D) (uSet (Icc 0 T') ×ˢ D) :=
    fun p hp ↦ ⟨⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,hp.2⟩
  have hF : ContDiffOn ℝ ∞ (uncurry F) (uSet (Icc 0 T) ×ˢ D) :=
    hf'.smooth.comp hJ.contDiffOn hMap
  have hG : ContDiffOn ℝ ∞ (uncurry G) (uSet (Icc 0 T) ×ˢ D) :=
    hg'.smooth.comp hJ.contDiffOn hMap
  have hEq : EqOn (uncurry (fun p y ↦ Ξ (p.1,p.2/c) y / W y))
      (uncurry (fun p y ↦ F p y + G p y)) (uSet (Icc 0 T) ×ˢ D) := by
    intro p hp
    change Ξ (p.1.1,p.1.2/c) p.2 / W p.2 = _
    rw [he (p.1.1,p.1.2/c) ⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,add_div]
    rfl
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro i k q hik hq s t ht y hyr hyR
  let r := ‖y‖
  let z := scale y
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr₀ := zero_lt_one.trans_le hr
  have hy : y ∈ D := ⟨by linarith,hyR⟩
  have hj : i+k+q ≤ m := by omega
  have hfj := slow_symbol_bound hT hT' hc hcT hε hInv hD hf' hj ht s hy
  have hgj := slow_symbol_bound hT hT' hc hcT hε hInv hD hg' hj ht s hy
  have w (i : ℕ) : ε*z^(1-i:ℝ) ≤ 2*(if i=0 then 1 else ε*r^(1-i:ℝ)) := by
    by_cases h : i=0
    · subst i
      simp only [Nat.cast_zero,sub_zero,Real.rpow_one,ite_true,mul_one]
      have h := mul_le_mul_of_nonneg_left (le_of_lt hyR) hε.le
      change ε*(1+r) ≤ 2
      nlinarith only [h,heR,he₁]
    · have hp : (1:ℝ)-i ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (show 1 ≤ i by omega))
      have e := annulus_scale_pow hr hp
      rw [ite_eq_right h]
      exact (mul_le_mul_of_nonneg_left e hε.le).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have cz : (2*ε⁻¹)^q*ε^(9/4:ℝ) = (2:ℝ)^q*ε^(9/4-q:ℝ) := by
    rw [mul_pow,mul_assoc,inv_pow, ← Real.rpow_natCast ε, ← Real.rpow_neg hε.le,← Real.rpow_add hε]
    congr 1
    ring_nf
  have hj₁ : ‖tubeJet T (fun s y t ↦ F (s,t) y) i k q s y t‖ ≤
      C*(2:ℝ)^q*ε^(9/4-q:ℝ)*r^(-2-i:ℝ) := by
    refine hfj.trans ?_
    change (2*ε⁻¹)^q*((‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖)*(A*ε^(9/4:ℝ)))*
      z^(-2-i:ℝ) ≤ _
    calc
      _ = C*((2*ε⁻¹)^q*ε^(9/4:ℝ))*z^(-2-i:ℝ) := by dsimp only [C]; ring
      _ ≤ _ := by
        rw [cz]
        have hN : 0 ≤ C*((2:ℝ)^q*ε^(9/4-q:ℝ)) := by positivity
        have h := mul_le_mul_of_nonneg_left
          (annulus_scale_pow (a := -2-i) hr (by linarith [Nat.cast_nonneg (α := ℝ) i])) hN
        exact h.trans_eq (by ring)
  have hj₂ : ‖tubeJet T (fun s y t ↦ G (s,t) y) i k q s y t‖ ≤
      C*(2:ℝ)^q*ε^(9/4-q:ℝ)*(ε*z^(1-i:ℝ)) := by
    refine hgj.trans_eq ?_
    calc
      _ = C*((2*ε⁻¹)^q*ε^(9/4:ℝ))*(ε*z^(1-i:ℝ)) := by dsimp only [C]; ring
      _ = _ := by rw [cz, mul_assoc C ((2:ℝ)^q) _]
  rw [tubeJet_eqOn ht hD hy hEq, tubeJet_add hT hD hF hG ht hy]
  refine (norm_add_le _ _).trans ((add_le_add hj₁ hj₂).trans ?_)
  by_cases hq₀ : q=0
  · subst q
    simp only [pow_zero,mul_one,Nat.cast_zero,sub_zero,ite_true]
    have hεp : ε^(9/4:ℝ) ≤ ε^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num)
    have h₁ : r^(-2-i:ℝ) ≤ r^(-(i:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have h₂ : ε*z^(1-i:ℝ) ≤ 2*r^(-(i:ℝ)) := by
      have hh : ε*z ≤ 2 := by
        change ε*(1+r) ≤ 2
        nlinarith only [he₁,heR,mul_le_mul_of_nonneg_left hyR.le hε.le]
      rw [sub_eq_add_neg,Real.rpow_add (scale_pos y),Real.rpow_one,← mul_assoc]
      exact mul_le_mul hh (annulus_scale_pow (a := -(i:ℝ)) hr (neg_nonpos.mpr (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (scale_pos y).le _) (by norm_num)
    calc
      _ ≤ C*ε^2*r^(-(i:ℝ)) + C*ε^2*(2*r^(-(i:ℝ))) := by
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hεp hC) h₁ (Real.rpow_nonneg hr₀.le _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hεp hC) h₂ (mul_nonneg hε.le (Real.rpow_nonneg (scale_pos y).le _)) (by positivity))
      _ = _ := by ring
  · rw [ite_eq_right hq₀]
    have hq' : (2:ℝ)^q ≤ 4 := by
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hq
    have h₁ : C*(2:ℝ)^q*ε^(9/4-q:ℝ) ≤ (8*C)*ε^(9/4-q:ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hq' hC,hC]
    have h₂ : C*(2:ℝ)^q*ε^(9/4-q:ℝ)*2 ≤ (8*C)*ε^(9/4-q:ℝ) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hC)
        (Real.rpow_nonneg hε.le (9/4-q:ℝ))
      linarith only [h]
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_left (w i) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by split <;> positivity)

end GPFilament.TerminalTube
