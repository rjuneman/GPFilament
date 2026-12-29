/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualDriftBounds
public import GPFilament.Approximation.InnerResidualCoreBounds
public import GPFilament.Approximation.TubeOperatorExpansion
public import GPFilament.Approximation.WaveResidualVortex
public import GPFilament.Approximation.InnerFieldSymbol

/-! # The vortex drift and its lowest-order term -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.InnerField

open ProfileUpdate SymbolCalculus WaveResidual TubeOperator PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem vortex_opError_drift {K : Set (ℝ × P)} {u : ℝ × (ℝ × P) → Data}
    {w : ℝ → ℝ} (ε a : ℝ) (v : ℝ × (ℝ × P)) (y : ℝ²) :
    let T := coefficients ε a u
    let W := vortexFamily (P := ℝ × P) w
    let k : ℝ² := !₂[TubeOperator.curvature (u v) 0,TubeOperator.curvature (u v) 1]
    let X : ℝ² := !₂[⟪velocity (u v),firstFrame (u v)⟫_ℝ,⟪velocity (u v),secondFrame (u v)⟫_ℝ]
    opError T K W v y + (ε : ℂ)*fderiv ℝ (vortex w) y k +
      Complex.I * ε * fderiv ℝ (vortex w) y (|Real.log ε| • X) =
        (∑ j : Fin 2, ∑ l : Fin 2, (T.a₂ j l v y : ℂ)*normalDeriv j (normalDeriv l W) v y) +
          ∑ j : Fin 2, driftRemainder ε (u v) y j * normalDeriv j W v y := by
  dsimp only
  have he (j : Fin 2) : alongDeriv (normalDeriv j (vortexFamily w)) v y = 0 := by
    change deriv (fun _ : ℝ ↦ fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)) v.1 = 0
    simp
  have hS : alongDeriv (vortexFamily (P := ℝ × P) w) = 0 := by
    funext x z
    simp [alongDeriv,vortexFamily]
  have hP (τ : ℝ × P) : paramDeriv K τ (vortexFamily w) v y = 0 := by simp [paramDeriv,vortexFamily]
  have hZ : alongDeriv (0 : Family (ℝ × P)) v y = 0 := by simp [alongDeriv]
  rw [opError_formula]
  unfold nonTimeOp secondTail paramTail driftTail
  simp only [D,he,hP,Pi.zero_apply,hS,hZ,mul_zero,add_zero,zero_add,Finset.sum_const_zero]
  rw [fderiv_coordinates,fderiv_coordinates]
  simp only [Fin.sum_univ_two,PiLp.smul_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    smul_eq_mul,Complex.real_smul,coefficients,driftRemainder]
  have hD (j : Fin 2) : normalDeriv j (vortexFamily w) v y =
      fderiv ℝ (vortex w) y (EuclideanSpace.single j 1) := rfl
  simp only [hD]
  push_cast
  ring

theorem core_fixed_symbol {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ² → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set Q}, UniqueDiffOn ℝ S →
      IsSymbol n B 0 S (ball 0 5) (fun _ y ↦ f y) := by
  obtain ⟨B,hB,h⟩ := PhaseKernel.compact_model_bound isOpen_univ (isCompact_closedBall (0:ℝ²) 5)
    (subset_univ _) hf.contDiffOn n
  refine ⟨B*(6:ℝ)^n,by positivity,fun hS ↦ Envelope.toSymbol
    ((normal_envelope hS isOpen_ball hf.contDiffOn (fun i hi y hy ↦ ?_)).mono
      (fun y hy ↦ by rw [Real.rpow_zero,mul_one]))⟩
  have H := h i hi y (ball_subset_closedBall hy)
  rw [iteratedFDerivWithin_univ] at H
  have hs : scale y ≤ 6 := by unfold scale; linarith [mem_ball_zero_iff.mp hy]
  exact mul_le_mul H ((pow_le_pow_left₀ (scale_pos y).le hs i).trans
    (pow_le_pow_right₀ (by norm_num) hi)) (by positivity [scale_pos y]) hB

theorem vortex_opError_drift_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) {m A : ℝ}
    (hm : 0 < m) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set (ℝ × P)} {ε R G a J : ℝ} {u : ℝ × (ℝ × P) → Data},
      UniqueDiffOn ℝ K → JetBound n (uSet K) u A → 0 < ε → ε ≤ 1/2 → ε*R ≤ 1 →
      20 ≤ R → 1 ≤ G → |Real.log ε| ≤ G → 0 ≤ J →
      (∀ v ∈ uSet K, m ≤ ‖tangent (u v)‖) →
      (∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u v) (ε • y)) →
      IsSmallOperator n (J*G) ε K R (coefficients ε a u) →
      let T := coefficients ε a u
      let W := vortexFamily (P := ℝ × P) w
      let k (v : ℝ × (ℝ × P)) : ℝ² := !₂[TubeOperator.curvature (u v) 0,TubeOperator.curvature (u v) 1]
      let X (v : ℝ × (ℝ × P)) : ℝ² := !₂[⟪velocity (u v),firstFrame (u v)⟫_ℝ,
        ⟪velocity (u v),secondFrame (u v)⟫_ℝ]
      IsSymbol n (B*(J+1)*ε^2*G) 0 (uSet K) (ball 0 5) (fun v y ↦
        opError T K W v y + (ε : ℂ)*fderiv ℝ (vortex w) y (k v) +
          Complex.I * ε * fderiv ℝ (vortex w) y (|Real.log ε| • X v)) := by
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  let W₁ (i : Fin 2) (y : ℝ²) := fderiv ℝ (vortex w) y (e i)
  let W₂ (i j : Fin 2) (y : ℝ²) := fderiv ℝ (W₁ j) y (e i)
  have hW₁ (i : Fin 2) : ContDiff ℝ ∞ (W₁ i) :=
    (hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const
  have hW₂ (i j : Fin 2) : ContDiff ℝ ∞ (W₂ i j) :=
    ((hW₁ j).fderiv_right (by simp)).clm_apply contDiff_const
  choose D hD hD' using fun i ↦ core_fixed_symbol (Q := ℝ × (ℝ × P)) (hW₁ i) n
  choose E hE hE' using fun i j ↦ core_fixed_symbol (Q := ℝ × (ℝ × P)) (hW₂ i j) n
  choose F hF hF' using fun i ↦ driftRemainder_symbol (Q := ℝ × (ℝ × P)) (A := A) hm n i
  let b₁ := max (D 0) (D 1)
  let b₂ := max (max (E 0 0) (E 0 1)) (max (E 1 0) (E 1 1))
  let b₃ := max (F 0) (F 1)
  let B := (2:ℝ)^n*(4*36*‖Complex.ofRealCLM‖*b₂+2*6*b₃*b₁)
  have hB₁ : 0 ≤ b₁ := (hD 0).trans (le_max_left _ _)
  have hB₂ : 0 ≤ b₂ := ((hE 0 0).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB₃ : 0 ≤ b₃ := (hF 0).trans (le_max_left _ _)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K ε R G a J u hK hu hε hε' hεR hR hG hLog hJ ht hFactor hOp
  dsimp only
  let S := uSet K
  let V := ball (0:ℝ²) 5
  let T := coefficients ε a u
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  have hSub : V ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hB₁' (j : Fin 2) : D j ≤ b₁ := by fin_cases j; exact le_max_left _ _; exact le_max_right _ _
  have hB₂' (j l : Fin 2) : E j l ≤ b₂ := by
    fin_cases j <;> fin_cases l
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hB₃' (j : Fin 2) : F j ≤ b₃ := by fin_cases j; exact le_max_left _ _; exact le_max_right _ _
  have sb₁ (j : Fin 2) : IsSymbol n b₁ 0 S V (fun _ y ↦ W₁ j y) := (hD' j hS).mono le_rfl (hB₁' j)
  have sb₂ (j l : Fin 2) : IsSymbol n b₂ 0 S V (fun _ y ↦ W₂ j l y) :=
    (hE' j l hS).mono le_rfl (hB₂' j l)
  have sc₁ (j : Fin 2) : IsSymbol n (6*b₃*ε^2*G) 0 S V (fun v y ↦ driftRemainder ε (u v) y j) := by
    have H := restrict_normal (hF' j hS hu hε hε' hεR hG hLog ht hFactor) hV hSub
    refine Envelope.toSymbol ((Envelope.ofSymbol H).mono ?_)
    intro y hy
    rw [Real.rpow_one,Real.rpow_zero,mul_one]
    have hs : scale y ≤ 6 := by unfold scale; linarith [mem_ball_zero_iff.mp hy]
    calc
      _ = (F j*(ε^2*G))*scale y := by ring
      _ ≤ (b₃*(ε^2*G))*6 := mul_le_mul (mul_le_mul_of_nonneg_right (hB₃' j) (by positivity))
        hs (scale_pos y).le (by positivity)
      _ = _ := by ring
  let C := ‖Complex.ofRealCLM‖*(ε^2*(J*G))
  have sc₂ (j l : Fin 2) : IsSymbol n (36*C) 0 S V (fun v y ↦ (T.a₂ j l v y : ℂ)) := by
    have H := SymbolCalculus.linear Complex.ofRealCLM hS hV (restrict_normal (hOp.normal j l) hV hSub)
    refine Envelope.toSymbol ((Envelope.ofSymbol H).mono ?_)
    intro y hy
    rw [Real.rpow_zero,mul_one]
    have hs : scale y ≤ 6 := by unfold scale; linarith [mem_ball_zero_iff.mp hy]
    have hh := pow_le_pow_left₀ (scale_pos y).le hs 2
    rw [Real.rpow_two]
    have he : (6:ℝ)^2 = 36 := by norm_num
    rw [← he,mul_comm ((6:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hh (show 0 ≤ C by unfold C; positivity)
  have hN := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV (fun j _ ↦
    symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV (fun l _ ↦ symbol_mul₀ hS hV (sc₂ j l) (sb₂ j l)))
  have hDr := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV (fun j _ ↦ symbol_mul₀ hS hV (sc₁ j) (sb₁ j))
  refine symbol_congr ((hN.add hS hV hDr).mono le_rfl ?_) (fun z hz ↦
    (vortex_opError_drift (K := K) (u := u) (w := w) ε a z.1 z.2).symm)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,C]
  unfold B
  nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^n*ε^2*G by positivity)
    (show 0 ≤ 4*36*‖Complex.ofRealCLM‖*b₂ + J*(2*6*b₃*b₁) by positivity)]

end GPFilament.InnerField
