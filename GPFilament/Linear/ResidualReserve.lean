/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ResidualReserveStage
public import GPFilament.Linear.ResidualReserveJets
import GPFilament.Linear.TerminalTubeScales
import GPFilament.Approximation.CutSource

/-! # The reserve in the last-stage residual under material differentiation -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament

open ResidualReserve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 900000 in
/-- L5 (Lemma 8.4): for each number `Λ` the number of stages can be taken so large that the residual of the last stage and its first two derivatives along a bounded velocity field `Y` are at most `ε^Λ`
in the Sobolev norm of order `n`. With `Y = 0` these are the derivatives in time at fixed points. -/
theorem residual_reserve {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ (n : ℕ) (Λ κ : ℝ), ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ {S : StageSetting} {X : StageData}, S.ε < ε₀ →
      S.ϱ = ϱ → S.δ ≤ d → IsStageSetting L T₀ r₀ ρ₁ N b m (C * |Real.log S.ε| ^ p) S → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * |Real.log S.ε| ^ p) (S.ε ^ ((K + 5) / 4 : ℝ)) X →
        ∀ Y : ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (uncurry Y) (univ ×ˢ Icc 0 T₀) →
          (∀ i ≤ n + 1, ∀ t ∈ Icc 0 T₀, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧ ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T₀) t) x‖ ≤ κ) →
            let D : (ℝ³ → ℝ → ℂ) → ℝ³ → ℝ → ℂ := fun f ↦ backgroundDefect T₀ f Y 0
            ∀ t ∈ Icc 0 T₀, ∀ j ≤ 2, hNorm n (D^[j] (gpResidual S.ε T₀ X.U) · t) ≤ S.ε ^ Λ := by
  obtain ⟨r₁,hr₁,hStage⟩ := stage_majorant hw hT₀ h𝔾 hb hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀ N ρ₀ hρ C₀
  obtain ⟨d,hd,hStage'⟩ := hStage r₀ hr₀ N ρ₀ hρ C₀
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n Λ κ
  obtain ⟨m,q,A,hA,hStage''⟩ := hStage' ϱ hϱ (n+2)
  obtain ⟨K₀,hK₀⟩ := exists_nat_ge (4 * (Λ + ((n+2+2 : ℕ) : ℝ) + 1))
  refine ⟨K₀,?_⟩
  intro K hK
  have hK' : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have hα : Λ + ((n+2+2 : ℕ) : ℝ) + 1 ≤ ((K+5 : ℝ) / 4) := by
    linarith only [hK₀,hK']
  let M := 1 + max κ 0
  let D := 1 + (2:ℝ)^n*M + (2:ℝ)^n*(M+(2:ℝ)^n*M^2) + (2:ℝ)^(n+n)*M^2
  have hD : 0 ≤ D := by dsimp only [D,M]; positivity
  refine ⟨m,?_⟩
  intro p C
  let J := A * (max C 0)^q
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  obtain ⟨e₁,he₁,hGate⟩ := TerminalTube.pow_log_small (a := 1/4) (by norm_num) J (p*q)
    (b := 1) zero_lt_one
  obtain ⟨e₂,he₂,hReserve⟩ := TerminalTube.pow_log_small (a := 1) zero_lt_one
    ((n+1)*D*J) (p*q) (b := 1) zero_lt_one
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro S X hε hϱS hδ hS hX Y hY hYb _D t ht j hj
  let ε := S.ε
  let G := C * |Real.log ε|^p
  let E := ε^((K+5 : ℝ)/4)
  have he : 0 < ε := hS.scale.1
  have he₁' : ε ≤ 1 := hS.scale.2.1.trans (by norm_num)
  have hG : 0 ≤ G := zero_le_one.trans hS.logs.1
  have hE : 0 < E := Real.rpow_pos_of_pos he _
  have hconv : A * G^q ≤ J * |Real.log ε|^(p*q) := by
    calc
      _ ≤ A * ((max C 0)*|Real.log ε|^p)^q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) q) hA
      _ = _ := by dsimp only [J]; rw [mul_pow,pow_mul]; ring
  have hGate' : A*G^q*ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hconv (Real.rpow_nonneg he.le _)).trans
      (hGate ε ⟨he,hε.trans_le (min_le_left _ _)⟩)
  have hE' : E ≤ ε^(5/4:ℝ) := Real.rpow_le_rpow_of_exponent_ge he he₁'
    (by linarith only [Nat.cast_nonneg (α := ℝ) K])
  obtain ⟨a,ha,haB,haJ⟩ := hStage'' hϱS hδ hE hE' hS hGate' hX t ht
  have hF : ContDiffOn ℝ ∞ (uncurry (gpResidual ε T₀ X.U)) (univ ×ˢ Icc 0 T₀) := by
    have H := hX.field.1.1
    rw [hS.scale.2.2.2.1] at H
    exact CutSource.residual_smooth (ε := ε) hT₀ H
  let B := A*G^q*E/ε^(n+2+2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hnorm := material_jet_reserve hT₀ hY ht hF hB ha haB n (fun i hi x ↦ hYb i hi t ht x)
    haJ j hj
  change _ ≤ ε^Λ
  refine hnorm.trans ?_
  have hExp : E/ε^(n+2+2) ≤ ε^(Λ+1) := by
    dsimp only [E]
    rw [← Real.rpow_natCast,← Real.rpow_sub he]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁' (by linarith only [hα])
  have hsmall : (n+1)*D*(J*|Real.log ε|^(p*q))*ε ≤ 1 := by
    have H := hReserve ε ⟨he,hε.trans_le (min_le_right _ _)⟩
    rw [Real.rpow_one] at H
    exact (le_of_eq (by ring)).trans H
  change (n+1)*D*B ≤ ε^Λ
  calc
    _ = (n+1)*D*(A*G^q)*(E/ε^(n+2+2)) := by dsimp only [B]; ring
    _ ≤ (n+1)*D*(J*|Real.log ε|^(p*q))*ε^(Λ+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hconv (by positivity)) hExp
        (div_nonneg hE.le (by positivity)) (by positivity)
    _ = ε^Λ * ((n+1)*D*(J*|Real.log ε|^(p*q))*ε) := by
      rw [Real.rpow_add he,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg he.le _) hsmall

end GPFilament

end
