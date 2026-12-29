/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldRescale

/-! # Cutoff of the scaled phase symbols at the axis -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set P}

theorem phaseCutoff_envelope (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      Envelope n K D (fun _ y ↦ phaseCutoff y) (fun _ ↦ B) := by
  let f (y : ℝ²) := phaseCutoff y - 1
  obtain ⟨B,hB,h⟩ := compact_normal_envelope (Q := P) n 0
    (cutoff_smooth.sub contDiff_const : ContDiff ℝ ∞ f) (by norm_num : (0:ℝ) ≤ 2)
    (fun y hy ↦ by simp [cutoff_one hy])
  refine ⟨B+1,by positivity,?_⟩
  intro K D hK hD
  have H := (h hK hD).add hK hD (Envelope.const (Q := P) (m := n) (S := K) (D := D) (1:ℝ))
  exact (H.mono (by intro y hy; simp)).congr (by intro z hz; simp)

theorem scaled_log_bound {ε G r : ℝ} (hε : 0 < ε) (hG : 1 ≤ G)
    (hlog : |Real.log ε| ≤ G) (hr : 1/2 ≤ r) (h : ε*r ≤ 1) :
    1+|Real.log (ε*r)| ≤ 3*G := by
  have hr₀ : 0 < r := by linarith
  have hp : 0 < ε*r := mul_pos hε hr₀
  have hL : Real.log (ε/2) ≤ Real.log (ε*r) :=
    Real.log_le_log (by positivity) (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hr)])
  rw [Real.log_div hε.ne' (by norm_num)] at hL
  rw [abs_of_nonpos (Real.log_nonpos hp.le h)]
  have h₂ : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  linarith [neg_le_abs (Real.log ε)]

theorem phaseCutoff_tube_symbol {n : ℕ} {a : ℕ} {b : ℕ} {ε C ρ R G : ℝ}
    {f : ℝ → P → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hε : 0 < ε) (_hR : 20 ≤ R)
    (hρ : ε*R ≤ ρ) (hρ₁ : ρ ≤ 1) (hG : 1 ≤ G) (hlog : |Real.log ε| ≤ G)
    (hf : IsTubeSymbol n C ρ (a : ℤ) b K f) :
    ∃ B ≥ 0, IsSymbol n (B * ε^a * G^b) a (univ ×ˢ K) (ball 0 R)
      (fun v y ↦ phaseCutoff y • f v.1 v.2 (ε • y)) ∧ B = (max 0 C)*(6:ℝ)^n*(3:ℝ)^b *
        (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ * (2:ℝ)^n) *
        (Classical.choose (phaseCutoff_envelope (P := ℝ × P) n)) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {y | 1/2 < ‖y‖ ∧ ‖y‖ < R}
  let U := ball (0:ℝ²) 1
  let g (v : ℝ × P) (y : ℝ²) := phaseCutoff y • f v.1 v.2 (ε • y)
  let A := Classical.choose (phaseCutoff_envelope (P := ℝ × P) n)
  have hA := Classical.choose_spec (phaseCutoff_envelope (P := ℝ × P) n)
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let B := max 0 C*(6:ℝ)^n*(3:ℝ)^b*(‖L‖*(2:ℝ)^n)*A
  have hA₀ : 0 ≤ A := hA.1
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_,rfl⟩
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have H := scaled_tube_envelope (D := V) hK hV hε (fun _ hy ↦ hy.1.le)
    (fun y hy ↦ (mul_lt_mul_of_pos_left hy.2 hε).trans_le hρ) hf
  have HB : Envelope n S V (fun v y ↦ f v.1 v.2 (ε • y))
      (fun y ↦ (max 0 C)*(6:ℝ)^n*(3:ℝ)^b * ε^a * G^b * scale y ^ (a:ℝ)) := by
    refine H.mono (fun y hy ↦ ?_)
    have hy' : ε*‖y‖ ≤ 1 :=
      ((mul_lt_mul_of_pos_left hy.2 hε).le.trans hρ).trans hρ₁
    have Hlog := scaled_log_bound hε hG hlog hy.1.le hy'
    rw [norm_smul,Real.norm_of_nonneg hε.le,zpow_natCast,mul_pow, Real.rpow_natCast]
    calc
      _ ≤ (6:ℝ)^n * ((max 0 C) * (ε^a * scale y^a) * ((3*G)^b)) := by
        have hs : ‖y‖ ≤ scale y := le_add_of_nonneg_left zero_le_one
        have hprod : 0 ≤ max 0 C * (ε^a * scale y^a) := by positivity [scale_pos y]
        gcongr
        exact le_max_right _ _
      _ = _ := by rw [mul_pow]; ring
  have HV : IsSymbol n (B * ε^a * G^b) a S V g := by
    apply ((Envelope.bilinear hS hV L (show Envelope n S V (fun _ y ↦ phaseCutoff y) (fun _ ↦ A) from hA.2 hS hV) HB).mono ?_).toSymbol
    intro y _
    unfold B
    ring_nf
    rfl
  have HU : IsSymbol n (B * ε^a * G^b) a S U g := by
    apply (Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := U) (0:E)).mono
      (C := fun y ↦ (B*ε^a*G^b)*scale y ^ (a:ℝ)) (by
        intro y _
        rw [norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (scale_pos y).le _))
      |>.congr (g := g) (fun z hz ↦ by
        change 0 = phaseCutoff z.2 • f z.1.1 z.1.2 (ε • z.2)
        rw [cutoff_zero (mem_ball_zero_iff.mp hz.2).le,zero_smul])
      |>.toSymbol
  have hsub : ball (0:ℝ²) R ⊆ U ∪ V := by
    intro y hy
    by_cases h : ‖y‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact Or.inr ⟨(by norm_num : (1:ℝ)/2 < 1).trans_le (le_of_not_gt h),mem_ball_zero_iff.mp hy⟩
  exact restrict_normal (union_normal HU HV isOpen_ball hV) isOpen_ball hsub

end GPFilament.InnerField
