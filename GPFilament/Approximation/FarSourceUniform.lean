/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceDerivatives
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform estimates for exterior source terms -/

@[expose] public noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace GPFilament.FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Uniform

variable {ι : Type} {T : ι → ℝ} {m : ℕ}

def UW (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (w : ℝ³ → ℝ) (f : ι → Field) : Prop :=
  ∃ C ≥ 0, ∀ i, Weighted (T i) m (C*u i) w (f i)

def US (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (f : ι → Field) : Prop :=
  ∃ C ≥ 0, ∀ i, Square (T i) m (C*u i) (f i)

abbrev UB (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (f : ι → Field) := UW T m u 1 f
abbrev UY (T : ι → ℝ) (m : ℕ) (u : ι → ℝ) (f : ι → Field) := UW T m u Wave.weight f

variable {u v z : ι → ℝ} {f g : ι → Field} {w w' : ℝ³ → ℝ}

theorem UW.congr (h : UW T m u w f) (he : ∀ i x t, t ∈ Icc 0 (T i) → g i x t = f i x t) :
    UW T m u w g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).congr (he i)⟩

theorem US.congr (h : US T m u f) (he : ∀ i x t, t ∈ Icc 0 (T i) → g i x t = f i x t) :
    US T m u g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).congr (he i)⟩

theorem UW.le (h : UW T m u w f) (hw : ∀ x, 0 ≤ w x) (huz : ∀ i, u i ≤ z i) :
    UW T m z w f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono le_rfl (mul_le_mul_of_nonneg_left (huz i) hC) hw⟩

theorem US.le (h : US T m u f) (huz : ∀ i, u i ≤ z i) : US T m z f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono le_rfl (mul_le_mul_of_nonneg_left (huz i) hC)⟩

theorem UY.bounded (h : UY T m u f) : UB T m u f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).weight_mono weight_le_one⟩

theorem UW.lower (h : UW T (m+1) u w f) (hw : ∀ x, 0 ≤ w x) : UW T m u w f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono (by omega) le_rfl hw⟩

theorem US.lower (h : US T (m+1) u f) : US T m u f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono (by omega) le_rfl⟩

theorem UW.restrict {n : ℕ} (h : UW T m u w f) (hn : n ≤ m) (hw : ∀ x, 0 ≤ w x) :
    UW T n u w f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono hn le_rfl hw⟩

theorem US.restrict {n : ℕ} (h : US T m u f) (hn : n ≤ m) : US T n u f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).mono hn le_rfl⟩

theorem UW.weight_mono (h : UW T m u w f) (hw : ∀ x, w x ≤ w' x) : UW T m u w' f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i ↦ (h i).weight_mono hw⟩

theorem US.add (hT : ∀ i, 0 < T i) (hf : US T m u f) (hg : US T m u g) : US T m u (f+g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨2*(A+B),by positivity,fun i ↦ (square_add (hT i) (hf i) (hg i)).mono le_rfl ?_⟩
  apply le_of_eq
  ring

theorem UW.scale (hT : ∀ i, 0 < T i) (hf : UW T m u w f) (c : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) : UW T m (fun i ↦ |c i| * u i) w (fun i ↦ c i • f i) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i ↦ (weighted_scale (hT i) (c i) (hf i)).mono le_rfl (by dsimp only; rw [mul_left_comm]) hw⟩

theorem US.scale (hT : ∀ i, 0 < T i) (hf : US T m u f) (c : ι → ℝ) :
    US T m (fun i ↦ |c i| * u i) (fun i ↦ c i • f i) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i ↦ (square_scale (hT i) (c i) (hf i)).mono le_rfl (by dsimp only; rw [mul_left_comm])⟩

theorem UW.mul (hT : ∀ i, 0 < T i) (hf : UW T m u w f) (hg : UW T m v w' g)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x) : UW T m (u*v) (w*w') (f*g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  exact ⟨(2:ℝ)^m*A*B,by positivity,fun i ↦ (weighted_mul (hT i) (hf i) (hg i) hw hw').mono
    le_rfl (by simp only [Pi.mul_apply]; apply le_of_eq; ring) (fun x ↦ mul_nonneg (hw x) (hw' x))⟩

theorem US.mul (hT : ∀ i, 0 < T i) (hf : UB T m u f) (hg : US T m v g) : US T m (u*v) (f*g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  exact ⟨(2:ℝ)^m*A*B,by positivity,fun i ↦ (square_mul (hT i) (hf i) (hg i)).mono
    le_rfl (by simp only [Pi.mul_apply]; apply le_of_eq; ring)⟩

theorem UW.rate (hT : ∀ i, 0 < T i) (hf : UW T (m+1) u w f) :
    UW T m u w (fun i ↦ rate (T i) (f i)) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i ↦ (hf i).rate (hT i)⟩

theorem US.rate (hT : ∀ i, 0 < T i) (hf : US T (m+1) u f) :
    US T m u (fun i ↦ rate (T i) (f i)) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i ↦ (hf i).rate (hT i)⟩

theorem UW.dx (hT : ∀ i, 0 < T i) (hf : UW T (m+1) u w f) (j : Fin 3) :
    UW T m u w (fun i ↦ dx j (f i)) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i ↦ (hf i).dx (hT i) j⟩

theorem US.dx (hT : ∀ i, 0 < T i) (hf : US T (m+1) u f) (j : Fin 3) :
    US T m u (fun i ↦ dx j (f i)) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i ↦ (hf i).dx (hT i) j⟩

theorem UW.square (hf : UW T m u w f) (hi : Integrable (fun x ↦ w x^2)) : US T m u f := by
  obtain ⟨C,hC,hf⟩ := hf
  let K := √(∫ x, w x^2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hwi : (∫ x, w x^2) ≤ K^2 := (Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))).symm.le
  exact ⟨C*K,by positivity,fun i ↦ (square_of_weighted hi hK hwi (hf i)).mono le_rfl (by apply le_of_eq; ring)⟩

end Uniform

def quadraticWeight (x : ℝ³) : ℝ := (1+‖x‖^2)⁻¹

theorem quadratic_pos (x : ℝ³) : 0 < quadraticWeight x := by unfold quadraticWeight; positivity

theorem quadratic_le_one (x : ℝ³) : quadraticWeight x ≤ 1 :=
  inv_le_one_of_one_le₀ (show (1:ℝ) ≤ 1+‖x‖^2 from le_add_of_nonneg_right (sq_nonneg _))

theorem quadratic_integrable : Integrable (fun x ↦ quadraticWeight x^2) := by
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ³)) (r := 4) (by norm_num) using 1
  funext x
  simp only [quadraticWeight,inv_pow, show -(4:ℝ)/2 = -(2:ℕ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2),Real.rpow_natCast]

theorem cubic_integrable : Integrable (fun x ↦ Wave.weight x^2) := by
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ³)) (r := 6) (by norm_num) using 1
  funext x
  unfold Wave.weight
  rw [inv_pow, ← pow_mul, show (3 : ℕ)*2 = 2*3 by norm_num,pow_mul,Wave.bracket_sq,
    show -(6:ℝ)/2 = -(3:ℕ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast]

end GPFilament.FarSource
