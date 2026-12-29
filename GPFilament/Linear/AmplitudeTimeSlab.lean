/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Phase.Quantitative
import GPFilament.Approximation.FarSourceDerivatives
import GPFilament.Approximation.ModulationTime

/-! # The accumulated amplitude and its time derivatives on the slow slab -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.AmplitudeTime

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

/-- Uniform spatial jets on each time slice. -/
def SpatialJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (n : ℕ) (f : ℝ³ → ℝ → E) (C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, JetBound n univ (f · t) C

theorem SpatialJet.bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T C : ℝ} {n i : ℕ} {f : ℝ³ → ℝ → E}
    (h : SpatialJet T n f C) (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    ‖iteratedFDeriv ℝ i (f · t) x‖ ≤ C := by
  simpa only [iteratedFDerivWithin_univ] using (h t ht).bound i hi x (mem_univ x)

theorem slab_slice {T C : ℝ} {n : ℕ} {f : ℝ³ → ℝ → ℝ} (hT : 0 < T)
    (hf : JetBound n (Slab T) (uncurry f) C) : SpatialJet T n f C := by
  intro t ht
  exact hf.affine (freezeRight t) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    uniqueDiffOn_univ (fun _ _ ↦ ⟨mem_univ _, ht⟩)
    (ContinuousLinearMap.norm_inl_le_one ℝ ℝ³ ℝ)

private theorem slab_jet {T C : ℝ} {m : ℕ} {f : ℝ³ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) (h : HasSlabBound T m C f) :
    JetBound m (Slab T) (uncurry f) C :=
  ⟨h.1, hf, fun i hi p hp ↦ h.2 i hi p.1 p.2 hp.2⟩

private theorem rate_jet {T C : ℝ} {n : ℕ} {f : ℝ³ → ℝ → ℝ} (hT : 0 < T)
    (hf : JetBound (n + 1) (Slab T) (uncurry f) C) :
    JetBound n (Slab T) (uncurry (slabRate T f)) C := by
  refine ⟨hf.nonneg, FarSource.smooth_rate hT hf.smooth, ?_⟩
  intro i hi p hp
  change FarSource.jet T (slabRate T f) i p.1 p.2 ≤ C
  rw [FarSource.jet_congr (fun x _ ht ↦ FarSource.rate_direction hT hf.smooth x ht) i p.1 hp.2]
  exact (FarSource.dir_jet hT Wave.norm_temporal.le hf.smooth i p.1 hp.2).trans
    (hf.bound (i + 1) (Nat.add_le_add_right hi 1) p hp)

theorem stage_sum {w : ℝ → ℝ} {hw : IsVortexProfile w} {L r₀ ρ₀ ρ₁ : ℝ}
    [Fact (0 < L)] {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {C₀ : ℕ → ℝ} {b : ℝ → Background} {S : StageSetting} {m K : ℕ} {G : ℝ}
    {X : ℕ → StageData} (hε : 0 < S.ε) (hε₁ : S.ε ≤ 1) (hT : 0 < S.T) (hG : 0 ≤ G)
    (hX : ∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (S.ε ^ ((k + 5) / 4 : ℝ)) (X k))
    (hzero : (X 0).β = 0) (hstep : ∀ k < K, (X (k + 1)).β = (X k).β + (X k).b)
    (k : ℕ) (hk : k ≤ K) :
    JetBound m (Slab S.T) (uncurry (X k).β) ((k : ℝ) * (S.ε ^ 2 * G)) ∧
    JetBound m (Slab S.T) (uncurry (slabRate S.T (X k).β))
      ((k : ℝ) * (S.ε * S.ε ^ (5 / 4 : ℝ) * G)) := by
  have hu : UniqueDiffOn ℝ (Slab S.T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  induction k with
  | zero =>
    have h : JetBound m (Slab S.T) (fun _ ↦ (0 : ℝ)) 0 := by
      simpa only [norm_zero] using JetBound.const (0 : ℝ)
    rw [hzero, Nat.cast_zero, zero_mul, zero_mul]
    refine ⟨h, h.congr ?_⟩
    intro p _
    change derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 S.T) p.2 = 0
    simp
  | succ k ih =>
    have hk' : k < K := Nat.lt_of_succ_le hk
    obtain ⟨hβ, hβt⟩ := ih hk'.le
    obtain ⟨B, β₀, _, hB, _, _, _, _, _, hwave⟩ := (hX k hk'.le).wave.2.2
    have hA : S.ε ^ ((k + 5) / 4 : ℝ) ≤ S.ε ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hb := (slab_jet hwave.smooth.2 hwave.size.1).mono hB
    have hbt := (slab_jet (FarSource.smooth_rate hT hwave.smooth.2) hwave.size_rate.1).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hε.le) hG)
    rw [hstep k hk', Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    refine ⟨hβ.add hb hu, (hβt.add hbt hu).congr ?_⟩
    intro p hp
    change derivWithin (fun t ↦ (X k).β p.1 t + (X k).b p.1 t) (Icc 0 S.T) p.2 = _
    exact ((FarSource.time_derivative hT hβ.smooth p.1 hp.2).add
      (FarSource.time_derivative hT hb.smooth p.1 hp.2)).derivWithin (uniqueDiffOn_Icc hT _ hp.2)

private theorem rate_div {T T' c : ℝ} {f : ℝ³ → ℝ → ℝ} (hT : 0 < T) (hc : 0 < c)
    (he : c * T' = T) (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T'))
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabRate T (fun x t ↦ f x (t / c)) x t = c⁻¹ * slabRate T' f x (t / c) := by
  have hτ := ModulationTime.div_mem hc he ht
  have h := ModulationTime.rate_div hc hT he hτ
    ((ModulationTime.time_slice hf x _ hτ).differentiableWithinAt (by simp))
  have hct : c * (t / c) = t := by field_simp
  simpa only [hct, slabRate, smul_eq_mul] using h

private theorem slice_rescale {T T' c A d : ℝ} {n : ℕ} {f : ℝ³ → ℝ → ℝ}
    (hc : 0 < c) (he : c * T' = T) (hd : 0 ≤ d)
    (hf : SpatialJet T' n f A) :
    SpatialJet T n (fun x t ↦ d * f x (t / c)) (d * A) := by
  intro t ht
  have h := hf (t / c) (ModulationTime.div_mem hc he ht)
  let L : ℝ →L[ℝ] ℝ := d • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ ≤ d := by
    refine L.opNorm_le_bound hd (fun v ↦ ?_)
    change ‖d • v‖ ≤ d * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg hd]
  exact (h.clm L uniqueDiffOn_univ).mono (mul_le_mul_of_nonneg_right hL h.nonneg)

theorem slow_jets {T T' c A D : ℝ} {n : ℕ} {f : ℝ³ → ℝ → ℝ} (hT' : 0 < T')
    (hc : 0 < c) (he : c * T' = T)
    (hf : JetBound (n + 2) (Slab T') (uncurry f) A)
    (hft : JetBound (n + 1) (Slab T') (uncurry (slabRate T' f)) D) :
    let B : ℝ³ → ℝ → ℝ := fun x t ↦ f x (t / c)
    ContDiffOn ℝ ∞ (uncurry B) (Slab T) ∧ SpatialJet T (n + 2) B A ∧
      SpatialJet T (n + 1) (slabRate T B) (c⁻¹ * D) ∧
      SpatialJet T n (slabRate T (slabRate T B)) (c⁻¹ ^ 2 * D) := by
  intro B
  have hT : 0 < T := he ▸ mul_pos hc hT'
  have hb : ContDiffOn ℝ ∞ (uncurry B) (Slab T) := ModulationTime.smooth_div hc he hf.smooth
  have h₁ (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
      slabRate T B x t = c⁻¹ * slabRate T' f x (t / c) :=
    rate_div hT hc he hf.smooth x ht
  refine ⟨hb, fun t ht ↦ slab_slice hT' hf (t / c) (ModulationTime.div_mem hc he ht), ?_, ?_⟩
  · intro t ht
    exact (slice_rescale hc he (inv_nonneg.mpr hc.le) (slab_slice hT' hft) t ht).congr
      (fun x _ ↦ h₁ x ht)
  · intro t ht
    apply (slice_rescale hc he (sq_nonneg c⁻¹) (slab_slice hT' (rate_jet hT' hft)) t ht).congr
    intro x _
    change slabRate T (slabRate T B) x t = c⁻¹ ^ 2 * slabRate T' (slabRate T' f) x (t / c)
    have heq : slabRate T (slabRate T B) x t =
        slabRate T (fun y s ↦ c⁻¹ * slabRate T' f y (s / c)) x t :=
      FarSource.rate_congr (f := slabRate T B) (fun y _ hs ↦ h₁ y hs) x ht
    rw [heq]
    change derivWithin (fun s ↦ c⁻¹ * slabRate T' f x (s / c)) (Icc 0 T) t = _
    have hs := ModulationTime.smooth_div hc he hft.smooth
    rw [derivWithin_const_mul _ ((ModulationTime.time_slice hs x t ht).differentiableWithinAt (by simp))]
    change c⁻¹ * slabRate T (fun x s ↦ slabRate T' f x (s / c)) x t = _
    rw [rate_div hT hc he hft.smooth x ht, pow_two, mul_assoc]

end GPFilament.AmplitudeTime
