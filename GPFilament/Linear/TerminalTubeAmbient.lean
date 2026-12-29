/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeRates
import GPFilament.Linear.AmplitudeTimeSlab
import GPFilament.Approximation.ModulationTime

/-! # The accumulated amplitude and phase pulled back by the terminal tube map -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate TransferSymbol AmplitudeTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "H" => ℝ × ℝ²
local notation "Q" => (ℝ × ℝ) × ℝ²
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem stage_ambient_amplitude {w : ℝ → ℝ} {hw : IsVortexProfile w} {L T r₀ ρ₀ ρ₁ ϱ : ℝ}
    [Fact (0 < L)] {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {C₀ : ℕ → ℝ} {b : ℝ → Background} {S : StageSetting} {m K : ℕ} {G B V : ℝ}
    {X : ℕ → StageData} (hT : 0 < T) (hT' : 0 < S.T) (hc : 0 < S.c) (hcT : S.c*S.T = T)
    (hε : 0 < S.ε) (he₁ : S.ε ≤ 1) (hInv : S.c⁻¹ ≤ 2*S.ε⁻¹)
    (hG : 0 ≤ G) (hB : 1 ≤ B) (hV : 0 ≤ V) (hm : 5 ≤ m) (hCore : 9*S.ε ≤ ϱ)
    (hX : ∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (S.ε^((k+5)/4:ℝ)) (X k))
    (hzero : (X 0).β = 0)
    (hstep : ∀ k < K, (X (k+1)).β = (X k).β + (X k).b) :
    let γ (s t : ℝ) := (stageGeometry L b S (X K) s t).1
    let e₁ (s t : ℝ) := (stageGeometry L b S (X K) s t).2.1
    let e₂ (s t : ℝ) := (stageGeometry L b S (X K) s t).2.2
    let D := uSet (Icc 0 S.T) ×ˢ ball (0 : ℝ²) ϱ
    let D' := ball (0 : ℝ²) (ϱ/S.ε)
    ContDiffOn ℝ ∞ (spacetimeTube γ e₁ e₂) D →
    (∀ i, 1 ≤ i → i ≤ 5 → ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ i (spacetimeTube γ e₁ e₂) D p‖ ≤ B^i) →
    JetBound 4 (tubeDomain ϱ ×ˢ Icc 0 S.T)
      (fun p ↦ S.c⁻¹ • fderivWithin ℝ (tubeMap γ e₁ e₂) (tubeDomain ϱ ×ˢ Icc 0 S.T) p (0,1)) V →
    let A := (120*B^5 + 24*B^4 + 16*(24*B^4)*V)*(K:ℝ)*G
    let F (p : ℝ × ℝ) (y : ℝ²) := (X K).β (stagePoint L b S (X K) (p.1,p.2/S.c) y) (p.2/S.c)
    ContDiffOn ℝ ∞ (uncurry F) (uSet (Icc 0 T) ×ˢ D') ∧
    TimeJets T (univ ×ˢ ball (0 : ℝ²) 9) 3 (fun p t ↦ F (p.1,t) p.2)
      (A*S.ε^2) (3*A*S.ε^(5/4:ℝ)) (6*A*S.ε^(1/4:ℝ)) ∧
    ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D',
      ‖tubeJet T (fun s y t ↦ F (s,t) y) i k q s y t‖ ≤
        (8*A)*S.ε^i*S.ε^(if q=0 then 2 else 9/4-q:ℝ) := by
  intro γ e₁ e₂ D D' hF hFb hVel A F
  obtain ⟨hβ,hβt⟩ := stage_sum hε he₁ hT' hG hX hzero hstep K le_rfl
  obtain ⟨H₀,H₁⟩ := fast_amplitude_jets (n := 4) hT' hc hB hF hFb hVel
    (hβ.of_le_order hm) (hβt.of_le_order (by omega))
  let C := 120*B^5 + 24*B^4 + 16*(24*B^4)*V
  let f (p : ℝ × ℝ) (y : ℝ²) := uncurry (X K).β (spacetimeTube γ e₁ e₂ (p,y))
  have h₀ : JetBound 5 D (uncurry f) (A*S.ε^2) := H₀.mono (by
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd]
    change 120*B^5*(↑K*(S.ε^2*G)) ≤ C*↑K*G*S.ε^2
    have hC₀ : 120*B^5 ≤ C := by
      dsimp only [C]
      have hB₀ : 0 ≤ B := zero_le_one.trans hB
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ 24*B^4)).trans
        (le_add_of_nonneg_right (by positivity))
    have hh := mul_le_mul_of_nonneg_right hC₀ (by positivity : 0 ≤ (K:ℝ)*G*S.ε^2)
    convert hh using 1 <;> ring)
  have he : S.ε * S.ε^(5/4:ℝ) = S.ε^(9/4:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one S.ε]
    rw [← Real.rpow_add hε]
    norm_num
  have h₁ : JetBound 4 D (uncurry (timeOp S.T f)) (A*(S.ε^(9/4:ℝ)+S.c*S.ε^2)) := H₁.mono (by
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] 
    rw [he]
    change 24*B^4*(↑K*(S.ε^(9/4:ℝ)*G)) +
      (16*(24*B^4*(↑K*(S.ε^2*G)))*(S.c*V)) ≤ C*↑K*G*(S.ε^(9/4:ℝ)+S.c*S.ε^2)
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    have hc₁ : 24*B^4 ≤ C := by
      unfold C
      exact (le_add_of_nonneg_left (by positivity : 0 ≤ 120*B^5)).trans
        (le_add_of_nonneg_right (by positivity))
    have hc₂ : 16*(24*B^4)*V ≤ C := by
      unfold C
      exact le_add_of_nonneg_left (by positivity)
    rw [show C*↑K*G*(S.ε^(9/4:ℝ)+S.c*S.ε^2) =
      C*↑K*G*S.ε^(9/4:ℝ) + C*↑K*G*(S.c*S.ε^2) by ring]
    refine add_le_add ?_ ?_
    · have h := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ (K:ℝ)*G*S.ε^(9/4:ℝ))
      convert h using 1 <;> ring
    · have h := mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ (K:ℝ)*G*S.c*S.ε^2)
      convert h using 1 <;> ring)
  let J (p : Q) := ((p.1.1,p.1.2/S.c), S.ε • p.2)
  have hJ : ContDiff ℝ ∞ J := by unfold J; fun_prop
  have hm' (y : ℝ²) (hy : y ∈ D') : S.ε • y ∈ ball 0 ϱ := by
    rw [mem_ball_zero_iff, norm_smul,Real.norm_of_nonneg hε.le,mul_comm]
    exact (lt_div_iff₀ hε).mp (mem_ball_zero_iff.mp hy)
  have mapJ : MapsTo J (uSet (Icc 0 T) ×ˢ D') D := fun p hp ↦
    ⟨⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,hm' _ hp.2⟩
  have hFs : ContDiffOn ℝ ∞ (uncurry F) (uSet (Icc 0 T) ×ˢ D') :=
    (h₀.smooth.comp hJ.contDiffOn mapJ).congr (fun _ _ ↦ rfl)
  exact ⟨hFs,amplitude_tube_rates hT hT' hc hcT hε he₁ hInv hCore h₀ h₁,
    fun i k q hik hq s t ht y hy ↦ slow_amplitude_jets hT hT' hc hcT hε he₁ hInv h₀ h₁
      i k q hik hq s t ht y (hm' y hy)⟩

end GPFilament.TerminalTube
