/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSymbol
public import GPFilament.Approximation.WaveResidualVortex

/-! # Bounds for the logarithmic modulus in the matching region -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.InnerField

open LeadingProfile SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem profile_log_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-2) (fun r ↦ Real.log (w r)) := by
  obtain ⟨_,A,hA,hD⟩ := profile_defect_order hw 0
  obtain ⟨_,B,hB,hI⟩ := profile_inv_order hw 0
  obtain ⟨hQ,C,hC,hJ⟩ := profile_deriv_ratio_order hw n
  let f := fun r ↦ Real.log (w r)
  have he : EqOn (deriv f) (fun r ↦ deriv w r / w r) (Ioi 0) := by
    intro r hr
    exact (((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt.log (hw.pos hr).ne').deriv
  refine ⟨hw.contDiffOn_infty.log (fun _ hr ↦ (hw.pos hr).ne'),max (A*B) C,
    hC.trans (le_max_right _ _),?_⟩
  intro i hi r hr
  have hr₀ := zero_lt_one.trans_le hr
  cases i with
  | zero =>
    simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero]
    have h₁ := hD 0 le_rfl r hr
    have h₂ := hI 0 le_rfl r hr
    simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one] at h₁ h₂
    have hw₀ := hw.pos hr₀
    have hw₁ := (hw.lt_one hr₀).le
    rw [abs_of_nonpos (Real.log_nonpos hw₀.le hw₁),← Real.log_inv]
    calc
      _ ≤ (w r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hw₀)
      _ = |1-w r| * |(w r)⁻¹| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hw₁),abs_of_nonneg (inv_nonneg.mpr hw₀.le)]
        field_simp
      _ ≤ (A*r^(-2:ℝ))*B := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  | succ i =>
    have H : deriv f =ᶠ[𝓝 r] fun t ↦ deriv w t / w t := (show ∀ᶠ t in 𝓝 r, t ∈ Ioi (0:ℝ) from Ioi_mem_nhds hr₀).mono he
    rw [iteratedDeriv_succ',(H.iteratedDeriv i).eq_of_nhds]
    refine (hJ i (Nat.le_of_succ_le hi) r hr).trans ?_
    rw [show (-2:ℝ) - ((i+1:ℕ):ℝ) = -3 - i by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem modulus_envelope {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {R : ℝ}, 20 ≤ R → ∀ {S : Set Q}, UniqueDiffOn ℝ S →
      IsSymbol n B (-2) S (ball 0 R)
        (fun _ y ↦ -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)) ∧
      ∀ {ε G : ℝ}, 0 < ε → 1 ≤ G*ε*R →
        IsSymbol n (4*B*ε*G) (-1) S (ball 0 R)
          (fun _ y ↦ -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)) := by
  obtain ⟨A,hA,hLog⟩ := radial_fixed (Q := Q) (by norm_num) (profile_log_order hw n).1 (profile_log_order hw n)
  obtain ⟨J,hJ,hCut⟩ := matching_envelope (Q := Q) n
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let B := ‖L‖*(2:ℝ)^n*(J+1)*A
  refine ⟨B,by unfold B; positivity,?_⟩
  intro R hR S hS
  let D := ball (0:ℝ²) R
  let V := {y : ℝ² | R/4 < ‖y‖ ∧ ‖y‖ < R}
  let U := ball (0:ℝ²) (7/16*R)
  let f : Q → ℝ² → ℝ := fun _ y ↦ -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVD : V ⊆ D := fun y hy ↦ mem_ball_zero_iff.mpr hy.2
  have hC := hCut hR hS hV hVD
  have hE := hC.add hS hV (Envelope.const (Q := Q) (m := n) (S := S) (D := V) (-1:ℝ))
  have hE' := Envelope.bilinear hS hV L hE (Envelope.ofSymbol (hLog hS hV (fun y hy ↦ by
    have := hy.1
    linarith)))
  have HV : IsSymbol n B (-2) S V f := Envelope.toSymbol
    ((hE'.congr (g := f) (by
        intro z hz
        change (matchingCutoff (R/2) z.2 + -1) * Real.log (w ‖z.2‖) =
          -(1-matchingCutoff (R/2) z.2)*Real.log (w ‖z.2‖)
        ring)).mono
      (by intro y hy; norm_num [B]; ring_nf; rfl))
  have zero_on_U (b p : ℝ) (hb : 0 ≤ b) : IsSymbol n b p S U f := by
    refine Envelope.toSymbol (((Envelope.const (Q := Q) (m := n) (S := S) (D := U) (0:ℝ)).congr
      (g := f) (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_))
    · have h := mem_ball_zero_iff.mp hz.2
      have hc := Matching.cutoff_one (show 0 < R/2 by linarith)
        (show ‖z.2‖ ≤ 7/8*(R/2) by linarith [show ‖z.2‖ < 7/16*R from h])
      change (0:ℝ) = -(1-matchingCutoff (R/2) z.2)*Real.log (w ‖z.2‖)
      simp [hc]
    · rw [norm_zero]
      exact mul_nonneg hb (Real.rpow_nonneg (scale_pos y).le _)
  have hSub : D ⊆ U ∪ V := by
    intro y hy
    by_cases h : ‖y‖ < 7/16*R
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact Or.inr ⟨by linarith [le_of_not_gt h],mem_ball_zero_iff.mp hy⟩
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨restrict_normal (union_normal (zero_on_U B (-2) hB) HV hU hV) isOpen_ball hSub,?_⟩
  intro ε G hε hh
  have hG : 0 ≤ G := by
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h.le hε.le) (show 0 ≤ R by linarith)
    linarith
  have HV' : IsSymbol n (4*B*ε*G) (-1) S V f := Envelope.toSymbol
    ((Envelope.ofSymbol HV).mono (by
      intro y hy
      have hs := scale_pos y
      have h : 1 ≤ 4*ε*G*scale y := by
        calc
          _ ≤ ε*G*R := by simpa [mul_comm G ε] using hh
          _ ≤ 4*ε*G*scale y := by
            have hy' := hy.1
            have h' : R ≤ 4*scale y := by unfold scale; linarith
            exact (mul_le_mul_of_nonneg_left h' (mul_nonneg hε.le hG)).trans_eq (by ring)
      rw [show (-2:ℝ) = -(1+1) by norm_num,Real.rpow_neg hs.le,Real.rpow_add hs,Real.rpow_one,
        Real.rpow_neg_one]
      calc
        _ = B*(scale y)⁻¹*(scale y)⁻¹ := by rw [mul_inv]; ring
        _ ≤ _ := by
          have h' : (scale y)⁻¹ ≤ 4*ε*G := (inv_le_iff_one_le_mul₀ hs).mpr h
          exact (mul_le_mul_of_nonneg_left h' (mul_nonneg hB (inv_nonneg.mpr hs.le))).trans_eq (by ring)))
  exact restrict_normal (union_normal (zero_on_U _ _ (by positivity)) HV' hU hV) isOpen_ball hSub

end GPFilament.InnerField
