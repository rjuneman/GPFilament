/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSource
public import GPFilament.Curve.Area
import GPFilament.Approximation.CurveStepBounds

/-! # Cubic decay of the exterior wave data when the vector area is constant -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FirstApproximation

open FarPhase FarSource PhaseKernel SlowExterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem momentRate_zero {L T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, Periodic (γ · t) L)
    {A : ℝ³} (harea : ∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    momentRate L (γ · t) (timeRate T γ · t) = 0 := by
  have H := (hasDerivWithinAt_vectorArea hT hγ hper ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [derivWithin_congr harea (harea t ht),derivWithin_fun_const] at H
  unfold momentRate
  have he : (fun s ↦ Field.cross (deriv (γ · t) s) (timeRate T γ s t)) =
      fun s ↦ -Field.cross (timeRate T γ s t) (deriv (γ · t) s) :=
    funext fun _ ↦ Field.cross_flip _ _
  change (0 : ℝ³) = ∫ s in (0:ℝ)..L,
    Field.cross (timeRate T γ s t) (deriv (γ · t) s) at H
  rw [he,intervalIntegral.integral_neg, ← H,neg_zero,smul_zero]

set_option maxHeartbeats 650000 in
theorem cubic_phase_data {L ρ D : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ : ℝ → ℝ → ℝ³} {A : ℝ³}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) D →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
      Bounds n (FarPhase.slab T) (uncurry (regularV ρ L γ)) (fun q ↦ C * Wave.weight q.1) ∧
        Cubic T n C (regularP ρ L γ (timeRate T γ)) := by
  obtain ⟨a,ha,ha'⟩ := potential_gradient_exterior
  obtain ⟨C,hC,h⟩ := regular_weighted hρ hL hD ha n ha'
  refine ⟨C,hC,?_⟩
  intro T γ A hT hγ hper harea
  have hv : JetBound n ((univ : Set ℝ) ×ˢ Icc 0 T) (uncurry (timeRate T γ)) D :=
    CurveStep.family_rate hT hγ
  obtain ⟨hV,_,hR⟩ := h hT hγ hv hper
  refine ⟨hV,hR.congr (fun x t ht ↦ ?_)⟩
  have hm := momentRate_zero hT hγ.smooth hper harea ht
  simp [regularR,coefficient,hm]

theorem cubic_exterior_amplitude {L ρ D : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T ε G : ℝ} {γ : ℝ → ℝ → ℝ³} {A : ℝ³}, 0 < T →
      1 ≤ G → |Real.log ε| ≤ G →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) D →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
      let V := regularV ρ L γ
      let P := regularP ρ L γ (timeRate T γ)
      Cubic T n (C*G*ε^2) (ε^2 • regularH |Real.log ε| V P) := by
  obtain ⟨K,hK,h⟩ := cubic_phase_data hL hρ hD n
  let C := K+3*((2:ℝ)^n*K*K)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T ε G γ A hT hG hlog hγ hper harea V P
  obtain ⟨hV,hP⟩ := h hT hγ hper harea
  have hHp : Cubic T n (C*G) (regularH |Real.log ε| V P) := by
    refine (weighted_add hT (weighted_scale hT |Real.log ε| hP)
      (normField_cubic hT hK hV)).mono le_rfl ?_ Wave.weight_nonneg
    rw [abs_of_nonneg (abs_nonneg _)]
    dsimp [C]
    rw [add_mul]
    exact add_le_add (by rw [mul_comm K]; gcongr)
      (le_mul_of_one_le_right (by positivity) hG)
  exact ((weighted_scale hT (ε^2) hHp).congr (fun _ _ _ ↦ rfl)).mono le_rfl
    (by rw [abs_of_nonneg (sq_nonneg ε),mul_comm]) Wave.weight_nonneg

/-- The transition of the wave cutoff lies entirely in the pure-phase exterior. -/
def cutAmplitude (ρ L T ε : ℝ) (γ : ℝ → ℝ → ℝ³) (ζ : Field) : Field :=
  ζ * (ε^2 • regularH |Real.log ε| (regularV ρ L γ) (regularP ρ L γ (timeRate T γ)))

def cutWaveSource (ρ L T ε : ℝ) (γ : ℝ → ℝ → ℝ³) (ζ : Field) : Field :=
  let H := cutAmplitude ρ L T ε γ ζ
  (|Real.log ε|/2) • rate T H + regularTransport (regularV ρ L γ) H

set_option maxHeartbeats 650000 in
theorem cubic_cut_source {L ρ D Z : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D)
    (hZ : 0 ≤ Z) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T ε G : ℝ} {γ : ℝ → ℝ → ℝ³} {ζ : Field} {A : ℝ³}, 0 < T →
      1 ≤ G → |Real.log ε| ≤ G →
      JetBound (n+2) (univ ×ˢ Icc 0 T) (uncurry γ) D →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
      Bounded T (n+1) Z ζ →
      Cubic T (n+1) (C * G * ε^2) (cutAmplitude ρ L T ε γ ζ) ∧
        Cubic T n (C * G^2 * ε^2) (cutWaveSource ρ L T ε γ ζ) := by
  obtain ⟨K,hK,h⟩ := cubic_exterior_amplitude hL hρ hD (n+1)
  obtain ⟨V,hV,hv⟩ := cubic_phase_data hL hρ hD (n+1)
  let N := (2:ℝ)^(n+1)*Z*K
  let C := N+3*((2:ℝ)^n*V*N)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : N ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hN.trans hC,?_⟩
  intro T ε G γ ζ A hT hG hl hγ hp harea hζ
  have hraw := h (ε := ε) hT hG hl hγ hp harea
  obtain ⟨hVj,_⟩ := hv hT hγ hp harea
  have hH : Cubic T (n+1) (N*G*ε^2) (cutAmplitude ρ L T ε γ ζ) := by
    have H := weighted_mul hT hζ hraw (fun _ ↦ zero_le_one) Wave.weight_nonneg
    exact (H.weight_mono (fun x ↦ by simp)).mono le_rfl (by dsimp [N]; ring_nf; rfl)
      Wave.weight_nonneg
  have hH₁ : Bounded T (n+1) (N*G*ε^2) (cutAmplitude ρ L T ε γ ζ) :=
    hH.weight_mono weight_le_one
  have hTr := transport_cubic hT hV (hVj.of_le_order (Nat.le_succ n)) hH₁
  refine ⟨hH.mono le_rfl (by gcongr) Wave.weight_nonneg,?_⟩
  refine (weighted_add hT (weighted_scale hT (|Real.log ε|/2) (hH.rate hT)) hTr).mono
    le_rfl ?_ Wave.weight_nonneg
  rw [abs_of_nonneg (by positivity : 0 ≤ |Real.log ε|/2)]
  have hG₀ : 0 ≤ G := by linarith
  have hG₂ : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have hrate : |Real.log ε|/2 ≤ G := by linarith [abs_nonneg (Real.log ε)]
  calc
    _ ≤ G*(N*G*ε^2) + 3*((2:ℝ)^n*V*(N*G^2*ε^2)) := by gcongr
    _ = _ := by dsimp [C]; ring

end GPFilament.FirstApproximation
