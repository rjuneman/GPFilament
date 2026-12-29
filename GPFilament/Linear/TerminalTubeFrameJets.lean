/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeTimeModels
import GPFilament.Curve.CoordinateTimeDerivatives
import GPFilament.Approximation.ChartMotionModel
public import GPFilament.Approximation.UpdateDifferential
import GPFilament.Approximation.ChartMotionRates
public import GPFilament.Approximation.MotionTaylorLift

/-! # Spatial jets of the moving frame and its circle-valued input -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate MotionTaylor ChartMotion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem time_rate_slice {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T))) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    parameterRate (Icc 0 T) 1 (uncurry g) (s,t) = timeRate T g s t := by
  rw [parameterRate_slice (uniqueDiffOn_Icc hT) hg 1 ⟨mem_univ _,ht⟩]
  exact fderivWithin_derivWithin

private theorem rate_iterate_space {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T)
    (k : ℕ) (s : ℝ) :
    timeRate T (fun s t ↦ iteratedDeriv k (g · t) s) s t =
      iteratedDeriv k (timeRate T g · t) s := by
  let G (s t : ℝ) := iteratedDeriv k (g · t) s
  have hG : ContDiffOn ℝ ∞ (uncurry G) (uSet (Icc 0 T)) := spatial_iterate_smooth (uniqueDiffOn_Icc hT) hg k
  have H := spatial_iterate_rate (uniqueDiffOn_Icc hT) hg 1 k ht s
  have he : (fun s ↦ parameterRate (Icc 0 T) 1 (uncurry g) (s,t)) = (timeRate T g · t) :=
    funext (fun _ ↦ time_rate_slice hT hg ht)
  change parameterRate (Icc 0 T) 1 (uncurry G) (s,t) =
    iteratedDeriv k (fun s ↦ parameterRate (Icc 0 T) 1 (uncurry g) (s,t)) s at H
  rwa [he, time_rate_slice (g := G) hT hG ht] at H

private theorem rate_periodic {L T : ℝ} {g : ℝ → ℝ → E}
    (hg : ∀ t ∈ Icc 0 T, Periodic (g · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Periodic (timeRate T g · t) L := by
  intro s
  exact derivWithin_congr (fun _ hu ↦ hg _ hu s) (hg _ ht s)

theorem timeJets_spatial_iterate {T A₀ A₁ A₂ : ℝ} {g : ℝ → ℝ → E} {n k : ℕ}
    (hT : 0 < T) (hg : TimeJets T univ (n+k) g A₀ A₁ A₂) :
    TimeJets T univ n (fun s t ↦ iteratedDeriv k (g · t) s) A₀ A₁ A₂ := by
  let J (s t : ℝ) := iteratedDeriv k (g · t) s
  have hu := uniqueDiffOn_Icc hT
  have hj : ContDiffOn ℝ ∞ (uncurry J) (uSet (Icc 0 T)) := spatial_iterate_smooth hu hg.smooth k
  have hr := timeRate_smooth hT uniqueDiffOn_univ hg.smooth
  have hSlice (f : ℝ → E) (C : ℝ) (hf : JetBound (n+k) univ f C) :
      JetBound n univ (iteratedDeriv k f) C := by
    refine ⟨hf.nonneg, ?_, ?_⟩
    · have hfc : ContDiff ℝ ∞ f := contDiffOn_univ.mp hf.smooth
      have hfc' (l : ℕ) : ContDiff ℝ ∞ (iteratedDeriv l f) := by
        induction l with
        | zero => simpa only [iteratedDeriv_zero] using hfc
        | succ l ih => exact iteratedDeriv_succ (n := l) (f := f) ▸ ih.deriv' (n := ∞)
      exact (hfc' k).contDiffOn
    · intro i hi s hs
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
      simpa only [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        using hf.bound (i+k) (Nat.add_le_add_right hi _) s hs
  have hJrate : ∀ s t, t ∈ Icc 0 T → timeRate T J s t = iteratedDeriv k (timeRate T g · t) s :=
    fun s _ ht ↦ rate_iterate_space hT hg.smooth ht k s
  refine ⟨hj,fun t ht ↦ hSlice _ _ (hg.value t ht), ?_, ?_⟩
  · intro t ht
    exact (hSlice _ _ (hg.rate t ht)).congr (fun s _ ↦ hJrate s t ht)
  · intro t ht
    refine (hSlice _ _ (hg.accel t ht)).congr fun s _ ↦ ?_
    have he : EqOn (timeRate T J s) (fun u ↦ iteratedDeriv k (timeRate T g · u) s) (Icc 0 T) :=
      fun u hu ↦ hJrate s u hu
    exact (derivWithin_congr he (he ht)).trans (rate_iterate_space hT hr ht k s)

theorem timeJets_from_mixed {T A : ℝ} {g : ℝ → ℝ → E} {n : ℕ} (hT : 0 < T) (hA : 0 ≤ A)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T)))
    (hb : ∀ k ≤ n, ∀ q ≤ 2, ∀ s t, t ∈ Icc 0 T →
      ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (g · t) s) (Icc 0 T) t‖ ≤ A) :
    TimeJets T univ n g A A A := by
  have h₁ := timeRate_smooth hT uniqueDiffOn_univ hg
  have h₂ := timeRate_smooth hT uniqueDiffOn_univ h₁
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hA,(slice_smooth hg ht).contDiffOn,?_⟩
    intro k hk s _
    simpa only [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDerivWithin_zero] using hb k hk 0 (by decide) s t ht
  · intro t ht
    refine ⟨hA,(slice_smooth h₁ ht).contDiffOn,?_⟩
    intro k hk s _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ← rate_iterate_space hT hg ht k s, timeRate]
    simpa only [iteratedDerivWithin_one] using hb k hk 1 (by decide) s t ht
  · intro t ht
    refine ⟨hA,(slice_smooth h₂ ht).contDiffOn,?_⟩
    intro k hk s _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ← rate_iterate_space hT h₁ ht k s]
    let J (u : ℝ) := iteratedDeriv k (g · u) s
    have he : EqOn (fun u ↦ iteratedDeriv k (timeRate T g · u) s)
        (derivWithin J (Icc 0 T)) (Icc 0 T) :=
      fun _ hu ↦ (rate_iterate_space hT hg hu k s).symm
    change ‖derivWithin (fun u ↦ iteratedDeriv k (timeRate T g · u) s) (Icc 0 T) t‖ ≤ A
    rw [derivWithin_congr he (he ht)]
    simpa only [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one] using
      hb k hk 2 le_rfl s t ht

private theorem circle_time_rate {L T : ℝ} [Fact (0 < L)] {g : ℝ → ℝ → E} (hT : 0 < T)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T))) (hp : ∀ t ∈ Icc 0 T, Periodic (g · t) L)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    timeRate T (curry (circleFamily L (uncurry g))) s t =
      circleFamily L (uncurry (timeRate T g)) (s,t) := by
  have hu := uniqueDiffOn_Icc hT
  have H := circleFamily_rate (convex_Icc 0 T) hu hg hp 1 (x := (s,t)) ⟨mem_univ _,ht⟩
  have he : EqOn (parameterRate (Icc 0 T) 1 (uncurry g)) (uncurry (timeRate T g)) (uSet (Icc 0 T)) :=
    fun _ hu ↦ time_rate_slice hT hg hu.2
  have hc : circleFamily L (parameterRate (Icc 0 T) 1 (uncurry g)) (s,t) =
      circleFamily L (uncurry (timeRate T g)) (s,t) := by
    unfold circleFamily
    congr 1
    funext u
    exact he (x := (u+s,t)) ⟨mem_univ _,ht⟩
  rw [hc] at H
  have hsm := circleFamily_smooth (convex_Icc 0 T) hu hg hp
  exact (time_rate_slice (g := curry (circleFamily L (uncurry g))) hT hsm ht).symm.trans H

private theorem circle_spatial_slice {L T : ℝ} [Fact (0 < L)] {g : ℝ → ℝ → E} {n : ℕ} {A : ℝ}
    (hp : ∀ t ∈ Icc 0 T, Periodic (g · t) L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hb : JetBound n univ (g · t) A) :
    JetBound n univ (fun s ↦ circleFamily L (uncurry g) (s,t)) A := by
  let J (s : ℝ) (_ : ℝ) := g s t
  have hJ : JetBound n (Domain (univ : Set ℝ)) (uncurry J) A := by
    let A₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    exact hb.affine A₁ uniqueDiffOn_univ (uniqueDiffOn_univ.prod uniqueDiffOn_univ)
      (fun _ _ ↦ mem_univ _) (ContinuousLinearMap.norm_fst_le ..)
  have hc := circleFamily_bound (convex_univ (𝕜 := ℝ) (E := ℝ)) uniqueDiffOn_univ hJ
    (fun _ _ ↦ hp t ht)
  have hslice := hc.affine (freezeRight (0 : ℝ)) (uniqueDiffOn_univ.prod uniqueDiffOn_univ)
    uniqueDiffOn_univ (fun _ _ ↦ ⟨mem_univ _,mem_univ _⟩)
    (ContinuousLinearMap.norm_inl_le_one ℝ ℝ ℝ)
  exact hslice.congr (fun s _ ↦ rfl)

theorem lift_timeJets {L T : ℝ} [Fact (0 < L)] {g : ℝ → ℝ → E} {n : ℕ} {A B C : ℝ} (hT : 0 < T)
    (hg : TimeJets T univ n g A B C) (hp : ∀ t ∈ Icc 0 T, Periodic (g · t) L) :
    TimeJets T univ n (curry (circleFamily L (uncurry g))) A B C := by
  let J := curry (circleFamily L (uncurry g))
  have hI := uniqueDiffOn_Icc hT
  have hs : ContDiffOn ℝ ∞ (uncurry J) (uSet (Icc 0 T)) :=
    circleFamily_smooth (convex_Icc 0 T) hI hg.smooth hp
  have h₁ := timeRate_smooth hT uniqueDiffOn_univ hg.smooth
  have h₂ := timeRate_smooth hT uniqueDiffOn_univ h₁
  have hP₁ (t : ℝ) (ht : t ∈ Icc 0 T) := rate_periodic hp ht
  have hP₂ (t : ℝ) (ht : t ∈ Icc 0 T) := rate_periodic hP₁ ht
  have he (s : ℝ) : EqOn (timeRate T J s)
      (fun u ↦ circleFamily L (uncurry (timeRate T g)) (s,u)) (Icc 0 T) :=
    fun _ hu ↦ circle_time_rate hT hg.smooth hp hu s
  refine ⟨hs, fun t ht ↦ circle_spatial_slice hp ht (hg.value t ht), ?_, ?_⟩
  · intro t ht
    exact (circle_spatial_slice hP₁ ht (hg.rate t ht)).congr (fun s _ ↦ he s ht)
  · intro t ht
    refine (circle_spatial_slice hP₂ ht (hg.accel t ht)).congr (fun s _ ↦ ?_)
    exact (derivWithin_congr (he s) (he s ht)).trans (circle_time_rate hT h₁ hP₁ ht s)

end GPFilament.TerminalTube
