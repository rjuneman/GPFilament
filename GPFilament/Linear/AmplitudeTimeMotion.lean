/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.AmplitudeTimeSlab
public import GPFilament.Linear.PhaseFormData
import GPFilament.Linear.MovingCalculus
import GPFilament.Approximation.FarSourceDerivatives
import GPFilament.Approximation.ModulationTime

/-! # Spatial bounds for the material derivatives of the outer amplitude -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.AmplitudeTime

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

private def advection (Y : ℝ³ → ℝ → ℝ³) (f : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  fderiv ℝ (f · t) x (Y x t)

private def velocityRate (T : ℝ) (Y : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  derivWithin (Y x) (Icc 0 T) t

/-- A uniform operator bound for transport on spatial jets of order at most `n + 1`. -/
def transportConstant (n : ℕ) (κ : ℝ) : ℝ :=
  (2 : ℝ) ^ (n + 1) * max 1 κ

theorem transportConstant_nonneg (n : ℕ) (κ : ℝ) : 0 ≤ transportConstant n κ := by
  unfold transportConstant
  exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))

set_option synthInstance.maxSize 512 in
private theorem advection_jet {n j : ℕ} {κ C : ℝ} {Y : ℝ³ → ℝ → ℝ³} {f : ℝ³ → ℝ → ℝ} {t : ℝ}
    (hj : j ≤ n + 1) (hY : JetBound j univ (Y · t) (max 1 κ))
    (hf : JetBound (j + 1) univ (f · t) C) :
    JetBound j univ (advection Y f · t) (transportConstant n κ * C) := by
  have hd : JetBound j univ (fderiv ℝ (f · t)) C := by
    refine ⟨hf.nonneg, (contDiffOn_univ.mp hf.smooth |>.fderiv_right (by simp)).contDiffOn, ?_⟩
    intro i hi x _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_fderiv]
    simpa only [iteratedFDerivWithin_univ] using
      hf.bound (i + 1) (Nat.add_le_add_right hi 1) x (mem_univ x)
  apply (hY.bilinear (B := ContinuousLinearMap.apply ℝ ℝ) hd uniqueDiffOn_univ).mono
  unfold transportConstant
  have hC := hf.nonneg
  have hκ := hY.nonneg
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have happly := (ContinuousLinearMap.apply ℝ ℝ (E' := ℝ³)).opNorm_le_bound₂ zero_le_one
    (fun x A ↦ by
      simpa only [ContinuousLinearMap.apply_apply, one_mul, mul_comm] using A.le_opNorm x)
  calc
    _ ≤ 1 * (2 : ℝ) ^ (n + 1) * max 1 κ * C := by gcongr
    _ = _ := by rw [one_mul]

private theorem smooth_velocityRate {T : ℝ} {Y : ℝ³ → ℝ → ℝ³} (hT : 0 < T)
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (Slab T)) :
    ContDiffOn ℝ ∞ (uncurry (velocityRate T Y)) (Slab T) := by
  have hu : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hD := (hY.fderivWithin hu (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0, 1) : ℝ³ × ℝ)))
  refine hD.congr ?_
  rintro ⟨x, t⟩ hp
  have hA := ((hY (x,t) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hx : HasDerivWithinAt (fun s : ℝ ↦ (x,s)) (0,1) (Icc 0 T) t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  exact (hA.comp_hasDerivWithinAt_of_eq t hx (fun _ hs ↦ ⟨mem_univ _,hs⟩) rfl).derivWithin
    (uniqueDiffOn_Icc hT t hp.2)

private theorem time_advection {T : ℝ} {Y : ℝ³ → ℝ → ℝ³} {f : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hY : ContDiffOn ℝ ∞ (uncurry Y) (Slab T))
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (advection Y f x)
      (advection Y (slabRate T f) x t + advection (velocityRate T Y) f x t) (Icc 0 T) t := by
  have hy : HasDerivWithinAt (Y x) (velocityRate T Y x t) (Icc 0 T) t :=
    ((ModulationTime.time_slice hY x _ ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hcoord (i : Fin 3) : HasDerivWithinAt (fun s ↦ Y x s i) (velocityRate T Y x t i)
      (Icc 0 T) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hdx (i : Fin 3) := FarSource.time_derivative hT (FarSource.smooth_dx hT hf i) x ht
  have hprod (i : Fin 3) := (hcoord i).mul (hdx i)
  have hsum := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    (fun i _ ↦ hprod i)
  have ha (V : ℝ³ → ℝ → ℝ³) (g : ℝ³ → ℝ → ℝ) (s : ℝ) :
      advection V g x s = ∑ i : Fin 3, V x s i * slabDeriv g i x s :=
    Moving.along_eq_sum (fderiv ℝ (g · s) x) (V x s)
  have he : advection Y f x = fun s ↦ ∑ i : Fin 3, Y x s i * slabDeriv f i x s :=
    funext (ha Y f)
  rw [he]
  simpa only [FarSource.rate_dx hT hf _ x ht, ha, Finset.sum_add_distrib, add_comm,
    Pi.mul_apply] using hsum

/-- Spatial estimates for the first two derivatives along the velocity. -/
theorem material_jets {T A D E κ : ℝ} {n : ℕ} {f : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T))
    (hA : SpatialJet T (n + 2) f A) (hD : SpatialJet T (n + 1) (slabRate T f) D)
    (hE : SpatialJet T n (slabRate T (slabRate T f)) E)
    {Y : ℝ³ → ℝ → ℝ³} (hY : ContDiffOn ℝ ∞ (uncurry Y) (Slab T))
    (hκ : ∀ i ≤ n + 1, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧
      ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T) t) x‖ ≤ κ) :
    let d := transportConstant n κ
    SpatialJet T (n + 1) (scalarMotion T Y f) (D + d * A) ∧
      SpatialJet T n (scalarMotion T Y (scalarMotion T Y f))
        (E + d * D + d * A + d * (D + d * A)) := by
  intro d
  have hκ₀ : 0 ≤ max 1 κ := zero_le_one.trans (le_max_left _ _)
  have hV : SpatialJet T (n + 1) Y (max 1 κ) := by
    intro t ht
    refine ⟨hκ₀, (ModulationTime.space_slice hY ht).contDiffOn, ?_⟩
    intro i hi x _
    rw [iteratedFDerivWithin_univ]
    exact (hκ i hi t ht x).1.trans (le_max_right _ _)
  have hVt : SpatialJet T (n + 1) (velocityRate T Y) (max 1 κ) := by
    intro t ht
    refine ⟨hκ₀, (ModulationTime.space_slice (smooth_velocityRate hT hY) ht).contDiffOn, ?_⟩
    intro i hi x _
    rw [iteratedFDerivWithin_univ]
    exact (hκ i hi t ht x).2.trans (le_max_right _ _)
  have hM : SpatialJet T (n + 1) (scalarMotion T Y f) (D + d * A) := by
    intro t ht
    exact (hD t ht).add (advection_jet le_rfl (hV t ht) (hA t ht)) uniqueDiffOn_univ
  refine ⟨hM, ?_⟩
  intro t ht
  have hVn := (hV t ht).of_le_order (Nat.le_succ n)
  have hadvD := advection_jet (Nat.le_succ n) hVn (hD t ht)
  have hadvYt := advection_jet (Nat.le_succ n) ((hVt t ht).of_le_order (Nat.le_succ n))
    ((hA t ht).of_le_order (Nat.le_succ (n + 1)))
  have htime := ((hE t ht).add hadvD uniqueDiffOn_univ).add hadvYt uniqueDiffOn_univ
  have hadvM := advection_jet (Nat.le_succ n) hVn (hM t ht)
  refine (htime.add hadvM uniqueDiffOn_univ).congr ?_
  intro x _
  have h := (FarSource.time_derivative hT (FarSource.smooth_rate hT hf) x ht).add
    (time_advection hT hY hf x ht)
  change derivWithin (scalarMotion T Y f x) (Icc 0 T) t +
    advection Y (scalarMotion T Y f) x t = _
  have h' : HasDerivWithinAt (scalarMotion T Y f x)
      (slabRate T (slabRate T f) x t + (advection Y (slabRate T f) x t +
        advection (velocityRate T Y) f x t)) (Icc 0 T) t := h
  rw [h'.derivWithin (uniqueDiffOn_Icc hT _ ht)]
  simp only [add_assoc]

end GPFilament.AmplitudeTime
