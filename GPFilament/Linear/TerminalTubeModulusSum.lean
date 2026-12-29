/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeModulusCombine

/-! # Adding the first profile, exterior amplitude, and radiative bounds -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem add_bound {T s t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {f g : (ℝ × ℝ) → ℝ² → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T) ×ˢ D))
    (i k q : ℕ) {A B : ℝ}
    (ha : ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤ A)
    (hb : ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ ≤ B) :
    ‖tubeJet T (fun s y t ↦ f (s,t) y + g (s,t) y) i k q s y t‖ ≤ A+B := by
  rw [tubeJet_add hT hD hf hg ht hy]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem modulus_sum {T t s ε R₁ A B C D₀ D₁ : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hε : 0 < ε) (_he₁ : ε ≤ 1) (_hA : 0 ≤ A) (hB : 0 ≤ B) (hD₁ : 0 ≤ D₁)
    {V : Set ℝ²} (hV : IsOpen V) {y : ℝ²} (hy : y ∈ V) (hr : 4 ≤ ‖y‖)
    (her : ε*‖y‖ ≤ 1) {P i k q : ℕ}
    {f₁ f₂ f₃ f₄ f₅ μ : (ℝ × ℝ) → ℝ² → ℂ}
    (hs₁ : ContDiffOn ℝ ∞ (uncurry f₁) (uSet (Icc 0 T) ×ˢ V))
    (hs₂ : ContDiffOn ℝ ∞ (uncurry f₂) (uSet (Icc 0 T) ×ˢ V))
    (hs₃ : ContDiffOn ℝ ∞ (uncurry f₃) (uSet (Icc 0 T) ×ˢ V))
    (hs₄ : ContDiffOn ℝ ∞ (uncurry f₄) (uSet (Icc 0 T) ×ˢ V))
    (hs₅ : ContDiffOn ℝ ∞ (uncurry f₅) (uSet (Icc 0 T) ×ˢ V))
    (he : EqOn (uncurry μ) (uncurry (fun p y ↦
      (f₁ p y + f₂ p y) + ((f₃ p y + f₄ p y) + f₅ p y))) (uSet (Icc 0 T) ×ˢ V))
    (h₁ : ‖tubeJet T (fun s y t ↦ f₁ (s,t) y) i k q s y t‖ ≤ C*ε^2*‖y‖^(-(i:ℝ)))
    (h₂ : ‖tubeJet T (fun s y t ↦ f₂ (s,t) y) i k q s y t‖ ≤
      B*ε^i*ε^(if q=0 then 2 else 9/4-q:ℝ))
    (h₃ : ‖tubeJet T (fun s y t ↦ f₃ (s,t) y) i k q s y t‖ ≤
      A*ε*profileWeight R₁ P y*‖y‖^(-(i:ℝ)))
    (h₄ : ‖tubeJet T (fun s y t ↦ f₄ (s,t) y) i k q s y t‖ ≤ D₀*ε^2*‖y‖^(-(i:ℝ)))
    (h₅ : ‖tubeJet T (fun s y t ↦ f₅ (s,t) y) i k q s y t‖ ≤
      if q=0 then 3*D₁*ε^2*‖y‖^(-(i:ℝ)) else 8*D₁*ε^(9/4-q:ℝ)*
        (‖y‖^(-2-i:ℝ)+(if i=0 then 1 else ε*‖y‖^(1-i:ℝ))))
    (hGate₀ : (C+B+D₀+3*D₁+A*R₁⁻¹*(1+Real.log R₁)^P/ε)*ε^(1/8:ℝ) ≤ 1)
    (hGate₁ : (B+8*D₁)*ε^(1/8:ℝ) ≤ 1) :
    ‖tubeJet T (fun s y t ↦ μ (s,t) y) i k q s y t‖ ≤
      A*ε*(1+Real.log ‖y‖)^P*‖y‖^(-1-i:ℝ) + ε^(15/8:ℝ)*‖y‖^(-(i:ℝ)) +
        if q=0 then 0 else ε^(17/8-q:ℝ)*(‖y‖^(-2-i:ℝ)+(if i=0 then 1 else ε*‖y‖^(1-i:ℝ))) := by
  let r := ‖y‖
  let R := r^(-(i:ℝ))
  let J := if i=0 then 1 else ε*r^(1-i:ℝ)
  let W := r^(-2-i:ℝ) + J
  let E := A*R₁⁻¹*(1+Real.log R₁)^P/ε
  let leading := A*ε*(1+Real.log r)^P*r^(-1-i:ℝ)
  have hr₁ : 1 ≤ r := by dsimp [r]; linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  have hR : 0 ≤ R := Real.rpow_nonneg hr₀.le _
  have hE : E*ε^2*R + leading = A*ε*profileWeight R₁ P y*r^(-(i:ℝ)) := by
    unfold E leading profileWeight R r
    rw [sub_eq_add_neg,Real.rpow_add hr₀,Real.rpow_neg_one]
    field_simp [hε.ne',hr₀.ne']
    ring
  have h₃' : ‖tubeJet T (fun s y t ↦ f₃ (s,t) y) i k q s y t‖ ≤ leading + E*ε^2*R :=
    h₃.trans_eq (hE.symm.trans (add_comm _ _))
  have hs₁₂ : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ f₁ p y+f₂ p y)) (uSet (Icc 0 T) ×ˢ V) :=
    hs₁.add hs₂
  have hs₃₄ : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ f₃ p y+f₄ p y)) (uSet (Icc 0 T) ×ˢ V) :=
    hs₃.add hs₄
  have hs₃₄₅ : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ (f₃ p y+f₄ p y)+f₅ p y))
      (uSet (Icc 0 T) ×ˢ V) := hs₃₄.add hs₅
  have R₀ : 0 ≤ J := by unfold J; split <;> positivity
  have hJ : J ≤ W := le_add_of_nonneg_left (Real.rpow_nonneg hr₀.le _)
  have h := add_bound hT ht hV hy hs₁₂ hs₃₄₅ i k q
    (add_bound hT ht hV hy hs₁ hs₂ i k q h₁ h₂)
    (add_bound hT ht hV hy hs₃₄ hs₅ i k q (add_bound hT ht hV hy hs₃ hs₄ i k q h₃' h₄) h₅)
  rw [tubeJet_eqOn ht hV hy he]
  refine h.trans ?_
  refine le_trans ?_ (modulus_budget hε hr₁ hGate₀ hGate₁ (i := i) (q := q) (P := P) (A := A))
  change C*ε^2*R + B*ε^i*ε^(if q=0 then 2 else 9/4-q:ℝ) +
    ((leading+E*ε^2*R+D₀*ε^2*R) + if q=0 then 3*D₁*ε^2*R else 8*D₁*ε^(9/4-q:ℝ)*W) ≤
    leading + ((C+B+D₀+3*D₁+E)*ε^2*R + if q=0 then 0 else (B+8*D₁)*ε^(9/4-q:ℝ)*W)
  by_cases hq₀ : q=0
  · simp only [hq₀,ite_true,add_zero]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    have hβ : B*ε^i*ε^2 ≤ B*ε^2*R := by
      have hh := modulus_scale_le hε hr₁ her i
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hB) (by positivity)).trans_eq (by ring)
    nlinarith only [hβ]
  · simp only [ite_eq_right hq₀]
    have hβ : B*ε^i*ε^(9/4-q:ℝ) ≤ B*ε^(9/4-q:ℝ)*W := by
      have hh := (modulus_scale_le_rate hε hr₁ her i).trans hJ
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hB) (by positivity)).trans_eq (by ring)
    have hResid : 0 ≤ (B+3*D₁)*ε^2*R := by positivity
    nlinarith only [hβ,hResid]

end GPFilament.TerminalTube
