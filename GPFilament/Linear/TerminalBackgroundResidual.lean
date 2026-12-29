/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalBackgroundMixed
public import GPFilament.Conclusion.Scaling
import GPFilament.Linear.TerminalTubeScales

/-! # The residual estimate after rescaling the terminal field -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalBackground

open Sobolev PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem rescaled_residual_jet {ε T : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hT : 0 < T)
    {u : ℝ³ → ℝ → ℂ} (hu : ContDiffOn ℝ ∞ (uncurry u) (Slab T))
    (hf : ContDiffOn ℝ ∞ (uncurry (gpResidual ε T u)) (Slab T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n
      (uncurry (rescaledResidual (ε^2*|Real.log ε|) T (fun x t ↦ u (ε • x) t))) (Slab T) (x,t)‖ ≤
      ‖iteratedFDerivWithin ℝ n (uncurry (gpResidual ε T u)) (Slab T) (ε • x,t)‖ := by
  let A : Q →L[ℝ] Q := (ε • fst ℝ ℝ³ ℝ).prod (snd ℝ ℝ³ ℝ)
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun p ↦ by
    change ‖(ε • p.1,p.2)‖ ≤ 1 * ‖p‖
    rw [one_mul,Prod.norm_def,Prod.norm_def,norm_smul,Real.norm_of_nonneg he.le]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) he₁).trans (le_max_left _ _)) (le_max_right _ _)
  have hm : MapsTo A.toContinuousAffineMap (Slab T) (Slab T) := fun _ p ↦ ⟨mem_univ _,p.2⟩
  have heq : EqOn
      (uncurry (rescaledResidual (ε^2*|Real.log ε|) T (fun x t ↦ u (ε • x) t)))
      (uncurry (gpResidual ε T u) ∘ A.toContinuousAffineMap) (Slab T) := fun p hp ↦
    (scaled_residual he he₁ hT hu).1 p.1 p.2 hp.2
  have hp : (x,t) ∈ Slab T := ⟨mem_univ _,ht⟩
  have H := affine_iterated_bound A.toContinuousAffineMap (slab_uniqueDiff hT) (slab_uniqueDiff hT)
    hm hp (hf.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
  rw [← heq.iteratedFDerivWithin n hp,ContinuousLinearMap.toContinuousAffineMap_contLinear] at H
  exact H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg A) hA))

theorem terminal_residual_gate {K : ℕ} (hK : 87 ≤ K) (J : ℝ) (q : ℕ) (C : ℝ) (p : ℕ) :
    ∃ η > 0, ∀ {ε : ℝ}, 0 < ε → ε < η → ε ≤ 1 → 1 ≤ C * |Real.log ε|^p →
      let G := C * |Real.log ε|^p
      let A := ε^((K+5)/4:ℝ)
      J * G^q * ε^(1/4:ℝ) ≤ 1 ∧
      ∀ {T : ℝ} {u : ℝ³ → ℝ → ℂ}, 0 < T → IsSlabBounded T u →
        IsSlabSobolev T (gpResidual ε T u) →
        (∀ t ∈ Icc 0 T, ∀ j ≤ 5, hNorm 5
          (fun x ↦ iteratedDerivWithin j (gpResidual ε T u x) (Icc 0 T) t) ≤
            J*G^q*A / ε^(5+j+2)) →
        ∀ t ∈ Icc 0 T, ∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n
          (uncurry (rescaledResidual (ε^2*|Real.log ε|) T (fun x t ↦ u (ε • x) t)))
          (Slab T) (x,t)‖ ≤ ε^10 := by
  obtain ⟨M,hM,hSup⟩ := Sobolev.spatial_jet_sup
  let D := max |J| (8*M*|J|)
  have hD : 0 ≤ D := (abs_nonneg J).trans (le_max_left _ _)
  obtain ⟨η,hη,hSmall⟩ := TerminalTube.pow_log_small (a := 1/4)
    (by norm_num) (D*C^q) (p*q) (b := 1) zero_lt_one
  refine ⟨η,hη,?_⟩
  intro ε he hε he₁ hG G A
  have hGn : 0 ≤ G := zero_le_one.trans hG
  have hGate : D*G^q*ε^(1/4:ℝ) ≤ 1 := by
    dsimp only [G]
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact hSmall ε ⟨he,hε⟩
  have hJ : J ≤ D := (le_abs_self J).trans (le_max_left _ _)
  refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (by positivity))
    (by positivity)).trans hGate,?_⟩
  intro T u hT hu hf hNorm t ht n hn x
  let F := gpResidual ε T u
  have hKa : (23:ℝ) ≤ (K+5)/4 := by
    have H : (87:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hA : A ≤ ε^23 := by
    rw [← Real.rpow_natCast ε 23]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ hKa
  have hGate' : 8*M*|J| * G^q*ε ≤ 1 := by
    have hεpow : ε ≤ ε^(1/4:ℝ) := by
      nth_rw 1 [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      hεpow he.le (by positivity)).trans hGate
  let B := M*(|J| * G^q*ε^11)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hMix (x : ℝ³) (i j : ℕ) (hij : i+j ≤ n) :
      ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin j (F x) (Icc 0 T) t) x‖ ≤ B := by
    have H := hSup (time_jet_sobolev hT hf j ht) i 5 (by omega) x
    refine H.trans (mul_le_mul_of_nonneg_left ((hNorm t ht j (by omega)).trans ?_) hM)
    have hDenom : ε^12 ≤ ε^(5+j+2) := pow_le_pow_of_le_one he.le he₁ (by omega)
    calc
      _ ≤ |J| * G^q*A / ε^(5+j+2) := by gcongr; exact le_abs_self _
      _ ≤ |J| * G^q*ε^23 / ε^12 := div_le_div₀ (by positivity) (by gcongr)
        (pow_pos he _) hDenom
      _ = |J| * G^q*ε^11 := by field_simp
  have H := joint_time_spatial_le hT hf.1 ht (ε • x) n hB (hMix (ε • x))
  refine (rescaled_residual_jet he he₁ hT hu.1 hf.1 ht x n).trans (H.trans ?_)
  calc
    _ ≤ 8*B := mul_le_mul_of_nonneg_right (by
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
      norm_num at hh
      exact hh) hB
    _ = (8*M*|J| * G^q*ε)*ε^10 := by dsimp [B]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hGate'

end GPFilament.TerminalBackground
