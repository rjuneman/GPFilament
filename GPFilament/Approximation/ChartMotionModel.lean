/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionRates

/-! # The input jets and rates of a chart family -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ChartMotion

open MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set P}

theorem familyJet (hK : K.Nonempty) {n : ℕ} {B : ℝ} {f : ℝ → P → X}
    (h : IsBoundedFamily n (fun _ ↦ B) K f) : JetBound n (Domain K) (uncurry f) B :=
  ⟨by
    obtain ⟨v,hv⟩ := hK
    exact (norm_nonneg _).trans (h.bound 0 (Nat.zero_le n) (0,v) ⟨mem_univ _,hv⟩),
    h.smooth,h.bound⟩

theorem parameterRate_clm (hK : UniqueDiffOn ℝ K) {f : ℝ × P → X}
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (A : X →L[ℝ] Y) (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e (A ∘ f) x = A (parameterRate K e f x) := by
  unfold parameterRate
  rw [(A.hasFDerivAt.comp_hasFDerivWithinAt x
    ((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
    ((uniqueDiffOn_univ.prod hK) x hx)]
  rfl

theorem parameterRate_comp {O : Set X} (hK : UniqueDiffOn ℝ K) (hO : IsOpen O)
    {F : X → Y} (hF : ContDiffOn ℝ ∞ F O) {f : ℝ × P → X}
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (hm : MapsTo f (Domain K) O)
    (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e (F ∘ f) x = fderiv ℝ F (f x) (parameterRate K e f x) := by
  unfold parameterRate
  rw [((hF.contDiffAt (hO.mem_nhds (hm hx))).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasFDerivWithinAt x ((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
    |>.fderivWithin ((uniqueDiffOn_univ.prod hK) x hx)]
  rfl

theorem spatial_iterate_smooth (hK : UniqueDiffOn ℝ K) {f : ℝ × P → X}
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun x ↦ iteratedDeriv j (fun s ↦ f (s,x.2)) x.1) (Domain K) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      spatial_deriv_smooth (f := fun s v ↦ iteratedDeriv j (fun t ↦ f (t,v)) s) hK ih

theorem spatial_iterate_rate (hK : UniqueDiffOn ℝ K) {f : ℝ × P → X}
    (hf : ContDiffOn ℝ ∞ f (Domain K)) (e : P) (i : ℕ) {v : P} (hv : v ∈ K) (s : ℝ) :
    parameterRate K e (fun x ↦ iteratedDeriv i (fun s ↦ f (s,x.2)) x.1) (s,v) =
      iteratedDeriv i (fun s ↦ parameterRate K e f (s,v)) s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    let g (x : ℝ × P) := iteratedDeriv i (fun s ↦ f (s,x.2)) x.1
    have hg : ContDiffOn ℝ ∞ g (Domain K) := spatial_iterate_smooth hK hf i
    have h := (spatial_parameterRate_comm hK hg e hv s).symm
    rw [show (fun s ↦ parameterRate K e g (s,v)) =
      (fun s ↦ iteratedDeriv i (fun s ↦ parameterRate K e f (s,v)) s) from funext ih] at h
    simpa only [g,iteratedDeriv_succ] using h

theorem stateFamily_rate (hK : UniqueDiffOn ℝ K) {f : ℝ → P → ℝ² × ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Domain K)) (e : P) {x : ℝ × P} (hx : x ∈ Domain K) :
    parameterRate K e (stateFamily f) x =
      stateFamily (fun s v ↦ parameterRate K e (uncurry f) (s,v)) x := by
  let A := ContinuousLinearMap.fst ℝ ℝ² ℝ
  let C := ContinuousLinearMap.snd ℝ ℝ² ℝ
  have hf₁ := A.contDiff.comp_contDiffOn hf
  have hg : ContDiffOn ℝ ∞ (stateFamily f) (Domain K) := by
    refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun i ↦ ?_) (C.contDiff.comp_contDiffOn hf)
    let g (x : ℝ × P) := A (f x.1 x.2)
    change ContDiffOn ℝ ∞ (fun x ↦ iteratedDeriv i (fun s ↦ g (s,x.2)) x.1) (Domain K)
    have H (j : ℕ) : ContDiffOn ℝ ∞ (fun x ↦ iteratedDeriv j (fun s ↦ g (s,x.2)) x.1) (Domain K) := by
      induction j with
      | zero => exact hf₁
      | succ j ih =>
        simpa only [iteratedDeriv_succ] using
          spatial_deriv_smooth (f := fun s v ↦ iteratedDeriv j (fun t ↦ g (t,v)) s) hK ih
    exact H i
  apply Prod.ext
  · funext i
    let B : StateJet →L[ℝ] ℝ² := (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin 9 → ℝ²) ℝ)
    change B (parameterRate K e (stateFamily f) x) = _
    rw [← parameterRate_clm hK hg B e hx]
    have H := spatial_iterate_rate (X := ℝ²) hK hf₁ e i hx.2 x.1
    change parameterRate K e (fun x ↦ iteratedDeriv i (fun s ↦ (f s x.2).1) x.1) x = _
    change parameterRate K e (fun x ↦ iteratedDeriv i (fun s ↦ (f s x.2).1) x.1) (x.1,x.2) = _
    change parameterRate K e (fun x ↦ iteratedDeriv i (fun s ↦ (f s x.2).1) x.1) (x.1,x.2) = _ at H
    rw [H]
    change iteratedDeriv i (fun s ↦ parameterRate K e (A ∘ uncurry f) (s,x.2)) x.1 =
      iteratedDeriv i (fun s ↦ (parameterRate K e (uncurry f) (s,x.2)).1) x.1
    congr 1
    funext s
    exact parameterRate_clm hK hf A e ⟨mem_univ _,hx.2⟩
  · let D := ContinuousLinearMap.snd ℝ (Fin 9 → ℝ²) ℝ
    change D (parameterRate K e (stateFamily f) x) = _
    rw [← parameterRate_clm hK hg D e hx]
    exact parameterRate_clm hK hf C e hx

end GPFilament.ChartMotion
