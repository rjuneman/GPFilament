/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateJetRates

/-! # Time differentiation of spatial jets on the closed slab -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

variable {L T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use the given path on the time interval and its zero extension outside the interval. -/
def restrictPath (f : ℝ → ℝ → E) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) : pathSpace L T E := by
  let g (s t : ℝ) := if t ∈ Icc 0 T then f s t else 0
  refine ⟨g, ⟨hf.congr (fun p hp' ↦ ?_), fun t ↦ ?_, fun t ht s ↦ ?_⟩⟩
  · change (if p.2 ∈ Icc 0 T then f p.1 p.2 else 0) = f p.1 p.2
    exact ite_eq_left hp'.2
  · by_cases ht : t ∈ Icc 0 T
    · simpa only [g,ite_eq_left ht] using hp t ht
    · intro s
      change (if t ∈ Icc 0 T then f (s+L) t else 0) = if t ∈ Icc 0 T then f s t else 0
      simp only [ite_eq_right ht]
  · exact ite_eq_right ht

theorem restrictPath_eq {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (restrictPath f hf hp : ℝ → ℝ → E) s t = f s t := by
  change (if t ∈ Icc 0 T then f s t else 0) = _
  exact ite_eq_left ht

theorem restrictPath_derivWithin {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    derivWithin ((restrictPath f hf hp : ℝ → ℝ → E) s) (Icc 0 T) t = derivWithin (f s) (Icc 0 T) t :=
  derivWithin_congr (fun _ hx ↦ restrictPath_eq hf hp hx s) (restrictPath_eq hf hp ht s)

theorem spatialSlice_time_derivative (hT : 0 < T) {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) (i : ℕ) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ iteratedDeriv i (f · τ) s)
      (iteratedDeriv i (fun x ↦ derivWithin (f x) (Icc 0 T) t) s) (Icc 0 T) t := by
  let z := restrictPath f hf hp
  let Z : pathSpace L T E := ⟨mixedDeriv T 0 i z, mixedDeriv_path hT 0 i z⟩
  have he (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      (Z : ℝ → ℝ → E) s τ = iteratedDeriv i (f · τ) s := by
    change mixedDeriv T 0 i _ s τ = _
    rw [mixedDeriv,iteratedDerivWithin_zero]
    exact congrArg (fun w : ℝ → E ↦ iteratedDeriv i w s) (funext (restrictPath_eq hf hp hτ))
  have hD : HasDerivWithinAt ((Z : ℝ → ℝ → E) s)
      (mixedDeriv T 1 i (z : ℝ → ℝ → E) s t) (Icc 0 T) t := by
    have h := (pathSpace.smooth_time Z s t ht).differentiableWithinAt (by simp)
    rw [mixedDeriv_succ_time 0 i]
    exact h.hasDerivWithinAt
  have h' := hD.congr_of_mem (fun τ hτ ↦ (he τ hτ).symm) ht
  rw [mixedDeriv_commute hT 1, show (fun x ↦ iteratedDerivWithin 1 ((z : ℝ → ℝ → E) x) (Icc 0 T) t) =
    fun x ↦ derivWithin (f x) (Icc 0 T) t from funext fun x ↦ by
      rw [iteratedDerivWithin_one,restrictPath_derivWithin hf hp ht]] at h'
  exact h'

theorem timeSlice_derivative_smooth (hT : 0 < T) {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSmoothPeriodic L (fun s ↦ derivWithin (f s) (Icc 0 T) t) := by
  have h := pathSpace.smooth_space (pathSpace.derivTime hT (restrictPath f hf hp)) t
  simpa only [pathSpace.derivTime_apply,restrictPath_derivWithin hf hp ht] using h

theorem spatialSlice_time_rate_contDiffOn (hT : 0 < T) {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv i (fun s ↦ derivWithin (f s) (Icc 0 T) p.2) p.1)
      (univ ×ˢ Icc 0 T) := by
  let z := restrictPath f hf hp
  refine (mixedDeriv_smooth hT 1 i z).congr fun p hp' ↦ ?_
  change _ = mixedDeriv T 1 i (z : ℝ → ℝ → E) p.1 p.2
  rw [mixedDeriv_commute hT 1]
  have he (s : ℝ) : iteratedDerivWithin 1 ((z : ℝ → ℝ → E) s) (Icc 0 T) p.2 =
      derivWithin (f s) (Icc 0 T) p.2 := by rw [iteratedDerivWithin_one,restrictPath_derivWithin hf hp hp'.2]
  simp_rw [he]

end GPFilament.Coordinate
