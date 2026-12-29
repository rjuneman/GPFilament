/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleHigher
import all GPFilament.Wave.DipoleHigher
import all GPFilament.Wave.DipoleSignal
import all GPFilament.Wave.Energy

/-! # The full space-time Sobolev energy estimate -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff

noncomputable section

namespace GPFilament.Wave


local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "J" => Fin 3 ⊕ Unit
local notation "future" => Set.prod (Set.univ : Set ℝ³) (Ioi (0 : ℝ))

private theorem potentialWave_jet_canonical {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (j : Fin 3) (k : ℕ) (u : Fin k → J) :
    ∃ ζ : ℝ³ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ ∃ b ≤ k,
      ∀ {c : ℝ → ℝ}, ContDiff ℝ ∞ c →
      EqOn (fun p ↦ iteratedFDeriv ℝ k (potentialWave (densityDir η j) c) p (energyCoordinates ∘ u))
        (timePower b (potentialWave (densityDir ζ j) c)) future := by
  induction k with
  | zero =>
    exact ⟨η,hη,hs,0,le_rfl,fun _ _ _ ↦ by simp [timePower,iteratedFDeriv_zero_apply]⟩
  | succ k ih =>
    obtain ⟨ζ,hζ,hζs,b,hb,h⟩ := ih (Fin.tail u)
    have htail : Fin.tail (energyCoordinates ∘ u) = energyCoordinates ∘ Fin.tail u := rfl
    have hh {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
        EqOn (fun p ↦ iteratedFDeriv ℝ (k+1) (potentialWave (densityDir η j) c) p (energyCoordinates ∘ u))
          (dir (energyCoordinates (u 0)) (timePower b (potentialWave (densityDir ζ j) c))) future := by
      simp_rw [jet_step (potentialWave_smooth (densityDir_smooth hη j) (densityDir_compact hs j) hc),htail]
      exact eqOn_dir_future (h hc) _
    cases he : u 0 with
    | inl i =>
      refine ⟨densityDir ζ i,densityDir_smooth hζ i,densityDir_compact hζs i,b,by omega,?_⟩
      intro c hc
      have hh' := hh hc
      rw [he] at hh'
      change EqOn _ (dir (spatial i) (timePower b (potentialWave (densityDir ζ j) c))) future at hh'
      rw [← timePower_dir (potentialWave_smooth (densityDir_smooth hζ j) (densityDir_compact hζs j) hc)] at hh'
      exact hh'.trans (eqOn_timePower_future (fun p hp ↦
        (potentialWave_space (densityDir_smooth hζ j) (densityDir_compact hζs j) hc i hp.2.le).trans
          (by rw [densityDir_comm hζ i j])) b)
    | inr i =>
      refine ⟨ζ,hζ,hζs,b+1,by omega,?_⟩
      intro c hc
      have hh' := hh hc
      rw [he] at hh'
      exact hh'

private theorem potentialWave_coordinate_energy {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (j : Fin 3) (k : ℕ) (u : Fin (k+1) → J) :
    ∃ C ≥ 0, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T → ContDiff ℝ ∞ c →
      (∀ l ≤ k, ∀ t ∈ Icc 0 T, |iteratedDeriv l c t| ≤ A) → ∀ t ∈ Icc 0 T,
      L2Bound (fun x ↦ iteratedFDeriv ℝ (k+1) (potentialWave (densityDir η j) c)
        (x,t) (energyCoordinates ∘ u)) (C*√(1+T)*A) := by
  obtain ⟨ζ,hζ,hζs,b,hb,h⟩ := potentialWave_jet_canonical hη hs j k (Fin.tail u)
  obtain ⟨C,hC,hCb⟩ := controlled_timePower b hζ hζs j (u 0)
  refine ⟨C,hC,fun {T A c} hT hc hAc t ht ↦ ?_⟩
  have hh (x : ℝ³) :
      iteratedFDeriv ℝ (k+1) (potentialWave (densityDir η j) c) (x,t) (energyCoordinates ∘ u) =
      dir (energyCoordinates (u 0)) (timePower b (potentialWave (densityDir ζ j) c)) (x,t) := by
    let W := potentialWave (densityDir η j) c
    let W' := potentialWave (densityDir ζ j) c
    have hW := potentialWave_smooth (densityDir_smooth hη j) (densityDir_compact hs j) hc
    have hW' := potentialWave_smooth (densityDir_smooth hζ j) (densityDir_compact hζs j) hc
    rw [jet_step hW]
    exact extend_future_eq (p := (x,t))
      (dir_smooth ((ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp
        (hW.iteratedFDeriv_right (by simp))) _).continuous
      (dir_smooth (timePower_smooth hW' b) _).continuous
      (eqOn_dir_future (h hc) (energyCoordinates (u 0))) ht.1
  simp_rw [hh]
  exact hCb hT hc (fun l hl ↦ hAc l (hl.trans hb)) t ht

private theorem potentialWave_tensor_energy {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (j : Fin 3) (m : ℕ) :
    ∃ C ≥ 0, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T → ContDiff ℝ ∞ c →
      (∀ l ≤ m, ∀ t ∈ Icc 0 T, |iteratedDeriv l c t| ≤ A) → ∀ k, 1 ≤ k → k ≤ m+1 → ∀ t ∈ Icc 0 T,
      L2Bound (fun x ↦ ‖iteratedFDeriv ℝ k (potentialWave (densityDir η j) c) (x,t)‖) (C*√(1+T)*A) := by
  have h (l : ℕ) (u : Fin (l+1) → J) := potentialWave_coordinate_energy hη hs j l u
  choose D hD hDb using h
  let N (l : ℕ) : ℝ := Fintype.card (Fin (l+1) → J)
  let B (l : ℕ) := ∑ u, D l u
  let C := ∑ l ∈ Finset.range (m+1), N l^2*B l
  have hB (l : ℕ) : 0 ≤ B l := Finset.sum_nonneg fun u _ ↦ hD l u
  have hC : 0 ≤ C := Finset.sum_nonneg fun l _ ↦ mul_nonneg (sq_nonneg _) (hB l)
  refine ⟨C,hC,fun {T A c} hT hc hAc k hk hkm t ht ↦ ?_⟩
  cases k with
  | zero => omega
  | succ l =>
    let W := potentialWave (densityDir η j) c
    let Q (x : ℝ³) := iteratedFDeriv ℝ (l+1) W (x,t)
    let f (u : Fin (l+1) → J) (x : ℝ³) := Q x (energyCoordinates ∘ u)
    have hA := (abs_nonneg _).trans (hAc 0 (Nat.zero_le _) t ht)
    have hW := potentialWave_smooth (densityDir_smooth hη j) (densityDir_compact hs j) hc
    have hQ : Continuous Q := (hW.continuous_iteratedFDeriv (by simp)).comp
      (continuous_id.prodMk continuous_const)
    have hI (u : Fin (l+1) → J) : L2Bound (f u) (B l*√(1+T)*A) := by
      have hDB : D l u ≤ B l := Finset.single_le_sum (f := D l) (fun u _ ↦ hD l u) (Finset.mem_univ _)
      exact (hDb l u hT hc (fun k hk ↦ hAc k (by omega)) t ht).mono (mul_nonneg (mul_nonneg (hD l u) (Real.sqrt_nonneg _)) hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDB (Real.sqrt_nonneg _)) hA)
    have hb (x : ℝ³) : ‖Q x‖^2 ≤ N l^2*∑ u, f u x^2 := norm_jet_sq_le_coordinates (Q x)
    have hi := (integrable_finsetSum Finset.univ (fun u _ ↦ (hI u).1)).const_mul (N l^2)
    have hi' := hi.mono' (hQ.norm.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hb x))
    refine ⟨hi',(integral_mono hi' hi hb).trans ?_⟩
    rw [integral_const_mul,integral_finsetSum Finset.univ (fun u _ ↦ (hI u).1)]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ ↦ (hI u).2)) (sq_nonneg _)).trans ?_
    have hN : 1 ≤ N l := by dsimp [N]; exact_mod_cast Fintype.card_pos
    have hC' : N l^2*B l ≤ C := Finset.single_le_sum (f := fun l ↦ N l^2*B l)
      (fun l _ ↦ mul_nonneg (sq_nonneg _) (hB l)) (Finset.mem_range.mpr (by omega))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (N l)^2 * (N l * (B l*√(1+T)*A)^2) ≤ _
    calc
      _ ≤ ((N l)^2*(B l*√(1+T)*A))^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hN
          (show 0 ≤ (N l)^3*(B l*√(1+T)*A)^2 by positivity)]
      _ ≤ (C*√(1+T)*A)^2 := by
        rw [← mul_assoc,← mul_assoc]
        exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hB l)) (Real.sqrt_nonneg _)) hA) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)) hA) _

end GPFilament.Wave

end
