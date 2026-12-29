/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyCutIdentity
public import GPFilament.Approximation.StageResidualFamilyDrift
public import GPFilament.Approximation.StageResidualFamilyAssembly

/-! # Square estimates for the real and imaginary cut residuals of the stage family -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Topology ComplexConjugate

namespace GPFilament.StageResidualFamily

open PhaseKernel FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ComplexField" => ℝ³ → ℝ → ℂ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem cut_family_square {s Bmax : ℝ} (hs : 0 < s) (n q : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {ε T A G D B B₁ : ℝ} {U : P → ComplexField}
      {χ a b : P → Field},
      IsOpen V → 0 < ε → ε < 1 → 0 < T → 0 ≤ A → 1 ≤ G → 1 ≤ D → 0 ≤ B → B ≤ A*G →
      let c := FarResidual.scale ε
      let S : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 (c*T)
      let H₁ (p : P) := CycleWave.realResidual ε T c (χ p) (U p)
      let H₂ (p : P) := CycleWave.imagResidual ε T c (χ p) (U p)
      let F (p : P) := CycleWave.source ε T c (χ p) (U p)
      let Uₙ (p : P) (x : ℝ³) (τ : ℝ) := U p (ε • x) (c*τ)
      (∀ p ∈ V, ContDiffOn ℝ ∞ (uncurry (U p)) S ∧ ContDiffOn ℝ ∞ (uncurry (χ p)) S) →
      (∀ p ∈ V, ∀ x t, t ∈ Icc 0 (c*T) → U p x t = 0 →
        ∀ᶠ z in 𝓝[S] (x,t), uncurry (χ p) z = 1) →
      (∀ p ∈ V, ∀ x t, t ∈ Icc 0 (c*T) →
        ‖U p x t‖ ≤ Bmax ∧ (‖U p x t‖^2 < s → χ p x t = 1)) →
      JetBound (q+n+1) (V ×ˢ slab T) (fun z : P × ℝ³ × ℝ ↦ Uₙ z.1 z.2.1 z.2.2) D →
      IsOuterWaveFamily V q ε T (n+1) A B B₁ F H₂ a b →
      IsSmoothSlabFamily V T F → IsSmoothSlabFamily V T H₂ →
      FarSourceFamily.JetBound V T q (Square T n (C*D^(q+n+2)*G*A/ε^2))
        (fun p ↦ StageResidual.scaledSpace ε (H₁ p)) ∧
      FarSourceFamily.JetBound V T q (Square T n (C*D^(q+n+2)*G*A/ε^2))
        (fun p ↦ StageResidual.scaledSpace ε (H₂ p)) := by
  obtain ⟨J,hJ,hDrift⟩ := normalized_family_drift (P := P) (B := Bmax) hs n q
  let L : ℝ := 8*(n+2)
  let C := 24*(L+30*(n+2)+(4:ℝ)^q*((2:ℝ)^n*J*L))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCL : L ≤ C := by dsimp [C]; nlinarith [show 0 ≤ (4:ℝ)^q*((2:ℝ)^n*J*L) by positivity]
  refine ⟨C,hL.trans hCL,?_⟩
  intro V ε T A G D B B₁ U χ a b ho he he₁ hT hA hG hD hB hBA c S H₁ H₂ F Uₙ hU hZero hVal hJ' hw hF hH
  have hc : 0 < c := FarResidual.scale_pos he he₁
  let K (i : Fin 3) (p : P) (x : ℝ³) (τ : ℝ) := ε * StageResidual.regularReciprocal s (Uₙ p x τ) *
    (conj (Uₙ p x τ) * fderiv ℝ (Uₙ p · τ) x (EuclideanSpace.single i 1)).im
  have hK := hDrift ho he he₁.le hT hD hJ' (fun p hp x τ hτ ↦
    (hVal p hp _ _ (FarResidual.mul_mem hc hτ)).1)
  obtain ⟨hOne,hTwo⟩ := wave_cut_square ho he he₁.le hT
    (show 0 ≤ J*D^(q+n+2) by positivity) hA hB hw hF hH hK
  let Q := 2 * ((2:ℝ)*(n+2)*B + (√2*ε)*(n+2)*A)
  have hQ : Q ≤ L*(G*A) := by
    have hgA : A ≤ G*A := le_mul_of_one_le_left hA hG
    have hs2 : (√2:ℝ) ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
    have hh : √2*ε ≤ 2 := by
      simpa only [mul_one] using mul_le_mul hs2 he₁.le he.le (by norm_num : (0:ℝ) ≤ 2)
    dsimp [Q,L]
    nlinarith only [mul_le_mul_of_nonneg_left hBA (show 0 ≤ (2:ℝ)*(n+2) by positivity),
      mul_le_mul hh (mul_le_mul_of_nonneg_left hgA (show 0 ≤ (n:ℝ)+2 by positivity))
        (by positivity : 0 ≤ ((n:ℝ)+2)*A) (by norm_num : (0:ℝ) ≤ 2)]
  have hP : 1 ≤ D^(q+n+2) := one_le_pow₀ hD
  have hP' : 1 ≤ D^(q+n+2)*G := one_le_mul_of_one_le_of_one_le hP hG
  have hImag : ε⁻¹^2*Q ≤ C*D^(q+n+2)*G*A/ε^2 := by
    rw [inv_pow,div_eq_mul_inv,mul_comm (ε^2)⁻¹]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      Q ≤ L*(G*A) := hQ
      _ ≤ C*(D^(q+n+2)*(G*A)) :=
        mul_le_mul hCL (le_mul_of_one_le_left (by positivity) hP) (by positivity) (hL.trans hCL)
      _ = _ := by ring
  have hReal : 24*(ε⁻¹^2*Q+ε⁻¹^2*(30*(n+2)*A)+(4:ℝ)^q*((2:ℝ)^n*(J*D^(q+n+2))*(ε⁻¹^2*Q))) ≤
      C*D^(q+n+2)*G*A/ε^2 := by
    have hh₁ := mul_le_mul_of_nonneg_left
      (hQ.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (show 0 ≤ G*A by positivity) hP) hL))
      (sq_nonneg ε⁻¹)
    have hh₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hA hP') (show 0 ≤ (30:ℝ)*(n+2) by positivity))
      (sq_nonneg ε⁻¹)
    have hh₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ (sq_nonneg ε⁻¹))
        (show 0 ≤ (2:ℝ)^n*(J*D^(q+n+2)) by positivity))
      (show 0 ≤ (4:ℝ)^q by positivity)
    rw [div_eq_mul_inv,← inv_pow]
    dsimp only [C]
    nlinarith only [hh₁,hh₂,hh₃]
  refine ⟨?_,hTwo.mono (fun _ h ↦ h.mono le_rfl hImag)⟩
  apply (hOne.mono (fun _ h ↦ h.mono le_rfl hReal)).congr (fun h e ↦ h.congr e)
  intro p hp x τ hτ
  have H := normalized_cut_identity hs he he₁ hT (hU p hp).1 (hU p hp).2
    (hZero p hp) (fun x t ht hx ↦ (hVal p hp x t ht).2 hx) x τ hτ
  rw [H,Fin.sum_univ_three]
  change _ = (ε / √2) * StageResidual.scaledSpace ε (slabRate T (H₂ p)) x τ +
    (-ε^2) * StageResidual.scaledSpace ε (F p) x τ +
    ((K 0 p x τ * StageResidual.scaledSpace ε (fun x τ ↦ slabDeriv (H₂ p) 0 x τ) x τ +
      K 1 p x τ * StageResidual.scaledSpace ε (fun x τ ↦ slabDeriv (H₂ p) 1 x τ) x τ) +
      K 2 p x τ * StageResidual.scaledSpace ε (fun x τ ↦ slabDeriv (H₂ p) 2 x τ) x τ)
  ring

end GPFilament.StageResidualFamily

end
