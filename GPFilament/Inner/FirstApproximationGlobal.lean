/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationMixed
public import GPFilament.Inner.FirstApproximationProduct
import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Approximation.FarResidualTime
import GPFilament.Approximation.SlowSourceTime

/-! # The mixed residual bound for the dressed carrier -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel StageRegular FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

theorem dressed_mixed (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε T G : ℝ} {a b : Field} {u : ℝ³ → ℝ → ℂ},
      0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      let c := FarResidual.scale ε
      ε ≤ c → ε^2*(C*G^2) ≤ 1 →
      Bounded (T/c) (n+2) (ε^2*G) a → Bounded (T/c) (n+2) (ε^2*G) b →
      ScaledJet ε T (n+2) (uncurry u) G →
      ScaledJet ε T n (uncurry (gpResidual ε T u)) (ε^2*G) →
      let V := outerCorrection u (FarResidual.rescale c a) (FarResidual.rescale c b)
      ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T) ∧
        ∀ i j, i+j ≤ n → ∀ x τ, τ ∈ Icc 0 (T/c) →
          ‖iteratedFDeriv ℝ j (fun y ↦ iteratedDerivWithin i (fun q ↦ gpResidual ε T V y (c*q))
            (Icc 0 (T/c)) τ) x‖ ≤ ε^2*(C*G^(n+5))/ε^j := by
  obtain ⟨D,hD,hExp⟩ := TerminalField.exp_sub_one_jet (E := P) (n+2) (B := 1) zero_le_one
  obtain ⟨K,hK,hPerturb⟩ := perturbed_residual_jet n
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let J := 2*D*‖L‖*(2:ℝ)^(n+2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let C := 2 + J + K*(1+J)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ K*(1+J) by positivity]
  refine ⟨C,hC,?_⟩
  intro ε T G a b u hε hε₁ hT hG hlog c hcε hGate ha hb hu hR V
  have hc : 0 < c := hε.trans_le hcε
  let S := domain univ (T/ε)
  have hS := unique isOpen_univ (div_pos hT hε)
  let A (p : P) := a (ε • p.1) ((ε*p.2)/c)
  let B (p : P) := b (ε • p.1) ((ε*p.2)/c)
  let I := Complex.I • Complex.ofRealCLM
  let N := -Complex.ofRealCLM
  have hA : JetBound (n+2) S A (ε^2*G) := ScaledJet.fast_to_slow hε hc hT hε₁ hcε ha
  have hB : JetBound (n+2) S B (ε^2*G) := ScaledJet.fast_to_slow hε hc hT hε₁ hcε hb
  let Z := I ∘ A + N ∘ B
  have hZ : JetBound (n+2) S Z (2*ε^2*G) := by
    have H := (hA.clm I hS).add (hB.clm N hS) hS
    refine (H.mono ?_).congr (fun p _ ↦ rfl)
    simp only [I,N,norm_neg,norm_smul,Complex.norm_I,Complex.ofRealCLM_norm,one_mul]
    ring_nf
    rfl
  have hG₀ : 0 ≤ G := by linarith
  have hZGate : 2*ε^2*G ≤ 1 := by
    refine le_trans ?_ hGate
    have hC2 : 2 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ K*(1+J) by positivity]
    rw [show 2*ε^2*G = ε^2*(2*G) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hC2 (by simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 2))
        hG₀ (by linarith)) (sq_nonneg _)
  have hZre (p : P) (hp : p ∈ S) : |(Z p).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((by
      simpa only [norm_iteratedFDerivWithin_zero] using hZ.bound 0 (Nat.zero_le _) p hp :
      ‖Z p‖ ≤ 2*ε^2*G).trans hZGate)
  have hSmall := hExp (D := 1) hS hZGate le_rfl hZ hZre
  let q (x : ℝ³) (t : ℝ) :=
    u x t * (Complex.exp (Complex.I * (a x (t/c) : ℂ) - b x (t/c)) - 1)
  have hq : ScaledJet ε T (n+2) (uncurry q) (ε^2*(J*G^2)) := by
    refine ((hu.bilinear L hSmall hS).mono ?_).congr ?_
    · dsimp [J]
      rw [one_pow]
      ring_nf
      rfl
    · intro p _
      simp [q,Z,I,N,A,B,L,Pi.add_apply,sub_eq_add_neg,smul_eq_mul,uncurry, mul_add]
  have hq1 : ε^2*(J*G^2) ≤ 1 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [show 0 ≤ K*(1+J) by positivity])
      (sq_nonneg _)) (sq_nonneg _)).trans hGate
  have hEq : u+q = V := by
    funext x t
    change u x t + u x t * (Complex.exp (Complex.I * (a x (t/c) : ℂ) - b x (t/c)) - 1) =
      u x t * Complex.exp (Complex.I * (a x (t/c) : ℂ) - b x (t/c))
    ring
  have hP := hPerturb hε hε₁ hT hG hlog hG hq1 hu hq hR
  rw [hEq] at hP
  have hCoef : K*G*G^2*(ε^2*G+ε^2*(J*G^2)) ≤ ε^2*(C*G^5) := by
    have hh : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
    calc
      _ ≤ K*G*G^2*(ε^2*G^2+ε^2*(J*G^2)) := by gcongr
      _ = ε^2*(K*(1+J)*G^5) := by ring
      _ ≤ _ := by gcongr; dsimp [C]; linarith
  have hV : ContDiffOn ℝ ∞ (uncurry V) (domain univ T) := by
    rw [← hEq]
    exact (hu.smooth hε hT).add (hq.smooth hε hT)
  have hR' := (scaled_jet_iff hε hT).mp hP
  refine ⟨hV,?_⟩
  intro i j hij x τ hτ
  have ht := SlowExterior.physical_mem hc hτ
  have hb' := (hR'.2.2 (j+i) (by omega) (x,c*τ) ⟨mem_univ _,ht⟩).trans
    (div_le_div_of_nonneg_right hCoef (by positivity))
  refine (fast_mixed_of_slow_jet hε hc hT hτ hR'.2.1 i j x hb').trans ?_
  have hratio : c/ε ≤ G := by
    have hs : (1:ℝ) ≤ √2 := by norm_num
    calc
      c/ε = |Real.log ε|/√2 := by dsimp [c]; field_simp
      _ ≤ _ := (div_le_self (abs_nonneg _) hs).trans hlog
  have hpow : (c/ε)^i ≤ G^n := (pow_le_pow_left₀ (by positivity) hratio _).trans
    (pow_le_pow_right₀ hG (by omega))
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ G^n*(ε^2*(C*G^5)) := by gcongr
    _ = _ := by rw [pow_add]; ring

end GPFilament.FirstApproximation
