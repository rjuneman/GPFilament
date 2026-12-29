/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Corrected
import GPFilament.Curve.CorrectedGraphSpatial
import GPFilament.Curve.CorrectedGraphRates
import GPFilament.Curve.CorrectedGraphBounds

/-! # The corrected curve in the graph coordinates of Theorem 2 -/

@[expose] public noncomputable section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

open CorrectedGraph

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem eq_tangential_gauge {L T δ ε : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {γ₀ γ γ' : ℝ → ℝ → ℝ³} {a a' : ℝ → ℝ → ℝ}
    (h : SolvesRefinedLaw L T δ ε w γ₀ γ a) (h' : SolvesRefinedLaw L T δ ε w γ₀ γ' a')
    {t : ℝ} (ht : t ∈ Icc 0 T) (he : (γ' · t) = (γ · t)) (s : ℝ) :
    a' s t = a s t := by
  have hep (x : ℝ) : γ' x t = γ x t := congrFun he x
  have hd (x : ℝ) : deriv (a' · t) x = deriv (a · t) x := by
    rw [h'.gauge t ht x,h.gauge t ht x]
    simp only [speed,correctedVelocity,unitTangent,curvature,finitePart,finitePartIntegrand,hep]
  have ha := (contDiff_slice h.smooth ht).differentiable (by simp)
  have ha' := (contDiff_slice h'.smooth ht).differentiable (by simp)
  have hc : (fun x ↦ a' x t-a x t) = fun _ ↦ a' 0 t-a 0 t := by
    funext x
    exact is_const_of_deriv_eq_zero (ha'.sub ha) (fun y ↦ by
      rw [deriv_sub (ha' y) (ha y),hd,sub_self]) x 0
  have H := congrArg (circleMean L) hc
  rw [ChartPrimitive.mean_sub ha'.continuous ha.continuous,CurveExistence.mean_eq_average (a' · t),
    CurveExistence.mean_eq_average (a · t),h'.mean_zero t ht,h.mean_zero t ht,sub_zero,
    ChartPrimitive.mean_const] at H
  exact sub_eq_zero.mp ((congrFun hc s).trans H.symm)

set_option maxHeartbeats 650000 in
/-- C12, in the coordinates of the paper: Theorem 2 with the coefficients `f₁`, `f₂`, `f₃` of `γ - γ⁰` in a frame of constant connection `𝔞`. They vanish at time zero, are
`O(1/|log ε|)` in every Sobolev norm, and solve (4.19) and the constraint (4.13). Here `k₁`, `k₂` are the curvatures of `γ⁰` in the frame and `μ` is the rotation of the frame in time. -/
theorem corrected_graph {L T δ 𝔞 : ℝ} {γ₀ e₁ e₂ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) (he : IsOrientedNormalFrame L T γ₀ e₁ e₂)
    (h𝔞 : ∀ t ∈ Icc 0 T, ∀ s, frameConnection (e₁ · t) (e₂ · t) s = 𝔞) {w : ℝ → ℝ} (hw : IsVortexProfile w) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ε₀ < Real.exp (-2) ∧ ∃ C : ℕ → ℝ, ∀ ε ∈ Ioc 0 ε₀, ∃ (γ : ℝ → ℝ → ℝ³) (a f₁ f₂ f₃ : ℝ → ℝ → ℝ),
      SolvesRefinedLaw L T δ ε w γ₀ γ a ∧
      (∀ γ' a', SolvesRefinedLaw L T δ ε w γ₀ γ' a' → ∀ t ∈ Icc 0 T, ∀ s, γ' s t = γ s t ∧ a' s t = a s t) ∧
      (∀ f ∈ ({f₁, f₂, f₃} : Set (ℝ → ℝ → ℝ)), ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T) ∧ (∀ t ∈ Icc 0 T, Periodic (f · t) L) ∧ (∀ s, f s 0 = 0) ∧
        ∀ t ∈ Icc 0 T, ∀ m, circleNorm L m (f · t) ≤ C m * |Real.log ε|⁻¹) ∧
      speed γ 0 = 1 ∧ ∀ t ∈ Icc 0 T, |speed γ t - 1| ≤ C 0 * |Real.log ε|⁻¹ ∧ ∀ s,
        γ s t = γ₀ s t + f₃ s t • deriv (γ₀ · t) s + f₁ s t • e₁ s t + f₂ s t • e₂ s t ∧
        let k₁ : ℝ → ℝ := fun s ↦ ⟪deriv (deriv (γ₀ · t)) s, e₁ s t⟫_ℝ
        let k₂ : ℝ → ℝ := fun s ↦ ⟪deriv (deriv (γ₀ · t)) s, e₂ s t⟫_ℝ
        let q₁ := deriv k₁ s - 𝔞 * k₂ s
        let q₂ := deriv k₂ s + 𝔞 * k₁ s
        let μ := ⟪derivWithin (e₁ s) (Icc 0 T) t, e₂ s t⟫_ℝ
        let G := a s t • unitTangent γ s t + correctedVelocity L δ ε w γ s t
        derivWithin (f₁ s) (Icc 0 T) t = ⟪G, e₁ s t⟫_ℝ + k₂ s + f₃ s t * q₂ + μ * f₂ s t ∧
        derivWithin (f₂ s) (Icc 0 T) t = ⟪G, e₂ s t⟫_ℝ - k₁ s - f₃ s t * q₁ - μ * f₁ s t ∧
        derivWithin (f₃ s) (Icc 0 T) t = ⟪G, deriv (γ₀ · t) s⟫_ℝ - f₁ s t * q₂ + f₂ s t * q₁ ∧
        deriv (f₃ · t) s = k₁ s * f₁ s t + k₂ s * f₂ s t - 1 + √(speed γ t ^ 2 - (deriv (f₁ · t) s - 𝔞 * f₂ s t + k₁ s * f₃ s t) ^ 2
          - (deriv (f₂ · t) s + 𝔞 * f₁ s t + k₂ s * f₃ s t) ^ 2) := by
  have : Fact (0 < L) := ⟨hγ₀.length_pos⟩
  have hL := hγ₀.length_pos
  have hT := hγ₀.time_pos
  obtain ⟨ε₁,hε₁,hε₁e,C,hC⟩ := corrected_curve hγ₀ hw hδ
  let τ (s t : ℝ) := deriv (γ₀ · t) s
  have hτ : ContDiffOn ℝ ∞ (uncurry τ) (univ ×ˢ Icc 0 T) := contDiffOn_deriv hT hγ₀.embedded.smooth
  have hτp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (τ · t) L :=
    FieldChart.periodic_deriv (hγ₀.embedded.periodic t ht)
  obtain ⟨B₁,hB₁,hbound₁⟩ := inner_norm_bound hT he.smooth.1 (fun t ht ↦ (he.periodic t ht).1) C
  obtain ⟨B₂,hB₂,hbound₂⟩ := inner_norm_bound hT he.smooth.2 (fun t ht ↦ (he.periodic t ht).2) C
  obtain ⟨B₃,hB₃,hbound₃⟩ := inner_norm_bound hT hτ hτp C
  obtain ⟨D,hD⟩ := norm_le_circleNorm hL
  let K := |D| * |C 2|
  let ε₀ := min (ε₁/2) (Real.exp (-(2+K)))
  let B (m : ℕ) := |C m|+B₁ m+B₂ m+B₃ m
  have hε₀₁ : ε₀ < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  refine ⟨ε₀,lt_min (half_pos hε₁) (Real.exp_pos _),hε₀₁.trans hε₁e,B,?_⟩
  intro ε hε
  obtain ⟨γ,a,hγ,hunique,hest⟩ := hC ε ⟨hε.1,hε.2.trans_lt hε₀₁⟩
  let ξ (s t : ℝ) := γ s t-γ₀ s t
  let f₁ (s t : ℝ) := ⟪ξ s t,e₁ s t⟫_ℝ
  let f₂ (s t : ℝ) := ⟪ξ s t,e₂ s t⟫_ℝ
  let f₃ (s t : ℝ) := ⟪ξ s t,τ s t⟫_ℝ
  have hξ : ContDiffOn ℝ ∞ (uncurry ξ) (univ ×ˢ Icc 0 T) :=
    hγ.constant_speed.embedded.smooth.sub hγ₀.embedded.smooth
  have hξp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (ξ · t) L :=
    (hγ.constant_speed.embedded.periodic t ht).sub (hγ₀.embedded.periodic t ht)
  have hξn (t : ℝ) (ht : t ∈ Icc 0 T) (m : ℕ) : circleNorm L m (ξ · t) ≤ C m * |Real.log ε|⁻¹ := by
    simpa only [ξ,iteratedDerivWithin_zero,Nat.mul_zero,add_zero] using (hest t ht).2 m 0
  have hlogs := (Real.log_le_iff_le_exp hε.1).2 (hε.2.trans (min_le_right _ _))
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hlog : Real.log ε < 0 := by linarith
  have hα : 0 ≤ |Real.log ε|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hsmall : K * |Real.log ε|⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (abs_pos.mpr hlog.ne),abs_of_neg hlog]
    linarith
  have hcoeff {e : ℝ → ℝ → ℝ³} {D : ℕ → ℝ}
      (heS : ContDiffOn ℝ ∞ (uncurry e) (univ ×ˢ Icc 0 T))
      (heP : ∀ t ∈ Icc 0 T, Periodic (e · t) L) (hDB : ∀ m, D m ≤ B m)
      (hDb : ∀ t ∈ Icc 0 T, ∀ m, circleNorm L m (fun s ↦ ⟪ξ s t,e s t⟫_ℝ) ≤ D m * |Real.log ε|⁻¹) :
      ContDiffOn ℝ ∞ (uncurry fun s t ↦ ⟪ξ s t,e s t⟫_ℝ) (univ ×ˢ Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, Periodic (fun s ↦ ⟪ξ s t,e s t⟫_ℝ) L) ∧
        (∀ s, ⟪ξ s 0,e s 0⟫_ℝ = 0) ∧
        ∀ t ∈ Icc 0 T, ∀ m, circleNorm L m (fun s ↦ ⟪ξ s t,e s t⟫_ℝ) ≤ B m * |Real.log ε|⁻¹ := by
    refine ⟨hξ.inner ℝ heS,fun t ht s ↦ ?_,fun s ↦ ?_,fun t ht m ↦ ?_⟩
    · change ⟪ξ (s+L) t,e (s+L) t⟫_ℝ = ⟪ξ s t,e s t⟫_ℝ
      exact congrArg₂ (fun x y : ℝ³ ↦ ⟪x,y⟫_ℝ) (hξp t ht s) (heP t ht s)
    · simp [ξ,hγ.initial s]
    · exact (hDb t ht m).trans (mul_le_mul_of_nonneg_right (hDB m) hα)
  have hf₁ := hcoeff he.smooth.1 (fun t ht ↦ (he.periodic t ht).1)
    (fun m ↦ by dsimp [B]; linarith [hB₂ m,hB₃ m,abs_nonneg (C m)]) (hbound₁ hα hξ hξp hξn)
  have hf₂ := hcoeff he.smooth.2 (fun t ht ↦ (he.periodic t ht).2)
    (fun m ↦ by dsimp [B]; linarith [hB₁ m,hB₃ m,abs_nonneg (C m)]) (hbound₂ hα hξ hξp hξn)
  have hf₃ := hcoeff hτ hτp
    (fun m ↦ by dsimp [B]; linarith [hB₁ m,hB₂ m,abs_nonneg (C m)]) (hbound₃ hα hξ hξp hξn)
  have hgraph (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      γ s t = γ₀ s t+f₃ s t • τ s t+f₁ s t • e₁ s t+f₂ s t • e₂ s t := by
    have H := (framed_slice hγ₀ he ht).expand s (ξ s t)
    simp only [framedTangent,inv_one,one_smul] at H
    change f₃ s t • τ s t+f₁ s t • e₁ s t+f₂ s t • e₂ s t = γ s t-γ₀ s t at H
    calc
      _ = γ₀ s t+(γ s t-γ₀ s t) := by abel
      _ = _ := by rw [← H]; abel
  refine ⟨γ,a,f₁,f₂,f₃,hγ,?_,?_,?_,?_⟩
  · intro γ' a' h' t ht s
    have H := hunique γ' a' h' t ht
    exact ⟨H s,eq_tangential_gauge hγ h' ht (funext H) s⟩
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hf₁
    · exact hf₂
    · exact hf₃
  · unfold speed
    rw [funext hγ.initial]
    exact hγ₀.unit_speed 0 ⟨le_rfl,hT.le⟩ 0
  · intro t ht
    refine ⟨(hest t ht).1.trans (mul_le_mul_of_nonneg_right ?_ hα),?_⟩
    · dsimp [B]
      linarith [le_abs_self (C 0),hB₁ 0,hB₂ 0,hB₃ 0]
    intro s
    refine ⟨hgraph t ht s,?_⟩
    dsimp only
    have hF := framed_slice hγ₀ he ht
    have hb : IsFramedLoop L 1 𝔞 (γ₀ · t) (e₁ · t) (e₂ · t) :=
      ⟨hF,hγ₀.embedded.periodic t ht,(he.periodic t ht).1,(he.periodic t ht).2,h𝔞 t ht⟩
    have hξd : IsSmoothPeriodic L (deriv (ξ · t)) :=
      (show IsSmoothPeriodic L (ξ · t) from ⟨contDiff_slice hξ ht,hξp t ht⟩).deriv
    have hdb : ‖deriv (ξ · t) s‖ ≤ K * |Real.log ε|⁻¹ := by
      calc
        _ ≤ D * circleNorm L 1 (deriv (ξ · t)) := hD hξd s
        _ ≤ |D| * circleNorm L 1 (deriv (ξ · t)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (circleNorm_nonneg ..)
        _ ≤ |D| * circleNorm L 2 (ξ · t) :=
          mul_le_mul_of_nonneg_left (circleNorm_deriv_le hL.le 1) (abs_nonneg _)
        _ ≤ |D| * (|C 2| * |Real.log ε|⁻¹) :=
          mul_le_mul_of_nonneg_left ((hξn t ht 2).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) hα)) (abs_nonneg _)
        _ = _ := by dsimp [K]; ring
    have hclose : ‖deriv (γ · t) s-deriv (γ₀ · t) s‖ < 1 := by
      rw [← deriv_sub ((contDiff_slice hγ.constant_speed.embedded.smooth ht).differentiable (by simp) s)
        ((contDiff_slice hγ₀.embedded.smooth ht).differentiable (by simp) s)]
      exact hdb.trans_lt hsmall
    have hpos : 0 < ⟪deriv (γ · t) s,deriv (γ₀ · t) s⟫_ℝ := by
      have H := neg_le_of_abs_le (abs_real_inner_le_norm
        (deriv (γ · t) s-deriv (γ₀ · t) s) (deriv (γ₀ · t) s))
      rw [inner_sub_left,real_inner_self_eq_norm_sq,hγ₀.unit_speed t ht s,one_pow,mul_one] at H
      linarith
    have hspace := spatial_constraint hb (contDiff_slice hf₁.1 ht) (contDiff_slice hf₂.1 ht)
      (contDiff_slice hf₃.1 ht) (hgraph t ht) (hγ.constant_speed.norm_deriv t ht) s hpos
    obtain ⟨h₁,h₂,h₃⟩ := graph_rates hγ₀ he h𝔞 hγ.constant_speed.embedded.smooth ht s (hγ.velocity t ht s)
    exact ⟨h₁,h₂,h₃,hspace⟩

end GPFilament
