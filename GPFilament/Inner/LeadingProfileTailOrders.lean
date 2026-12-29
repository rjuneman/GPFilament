/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailFormula
public import GPFilament.Inner.LeadingProfileRadialBounds
public import GPFilament.Inner.LeadingProfileTailSplit
public import GPFilament.Basic.CoreConstant

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem exists_radialPhase_order (n : ℕ) :
    ∃ B ≥ 0, ∀ {F : ℝ → ℝ} {A s : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ F (Ioi 0) →
      HasRadialOrder n A s F → ∀ a : ℝ², ∀ j ≤ n, ∀ y, 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ j (radialPhase F a) y‖ ≤ B*A*‖a‖*‖y‖^(s-j) := by
  obtain ⟨D,hD,hι⟩ := exists_rpow_radialOrder n (-1)
  have he (r : ℝ) : r ^ (-1:ℝ) = r⁻¹ := Real.rpow_neg_one r
  have hi : HasRadialOrder n D (-1) (fun r ↦ r⁻¹) := by simpa only [he] using hι
  have his : ContDiffOn ℝ ∞ (fun r : ℝ ↦ r⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun _ hr ↦ ne_of_gt hr)
  choose C hC hC' using fun j : Fin (n+1) ↦ exists_radial_to_cartesian_bound (j:ℕ)
  let P := ∑ j : Fin (n+1), C j
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ ↦ hC _)
  let B := (2:ℝ)^n * P * (2^n*D)
  refine ⟨B, by positivity, fun {F A s} hA hs hF a j hj y hy ↦ ?_⟩
  let f (z : ℝ²) := F ‖z‖ * ‖z‖⁻¹
  let L : ℝ² →L[ℝ] ℝ := innerSL ℝ a
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hyU : y ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy))
  have hfn : ContDiffOn ℝ ∞ (F * fun r ↦ r⁻¹) (Ioi 0) := hs.mul his
  have hfo := radialOrder_mul hF hi hs his hA hD
  have hfs : ContDiffOn ℝ ∞ f U := by
    intro x hx
    have hx' := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx)
    exact ((hfn.contDiffAt (Ioi_mem_nhds hx')).comp x (contDiffAt_norm ℝ (norm_pos_iff.mp hx'))).contDiffWithinAt
  have hf (i : ℕ) (hin : i ≤ j) :
      ‖iteratedFDeriv ℝ i f y‖ ≤ (P*(2:ℝ)^n*A*D)*‖y‖^(s+(-1)-i) := by
    let l : Fin (n+1) := ⟨i, Nat.lt_succ_of_le (hin.trans hj)⟩
    have H := hC' l hfn (fun k hk ↦ hfo k (hk.trans (hin.trans hj))) y hy
    refine H.trans ?_
    have hCP : C l ≤ P := Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ l)
    calc
      _ ≤ P * ((2:ℝ)^n*A*D)*‖y‖^(s+(-1)-i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP (by positivity)) (by positivity)
      _ = _ := by ring
  have hL (i : ℕ) (_ : i ≤ j) :
      ‖iteratedFDeriv ℝ i L y‖ ≤ ‖a‖*‖y‖^(1-i:ℝ) := by
    cases i with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero,Real.rpow_one,L,innerSL_apply_apply] using
        norm_inner_le_norm (𝕜 := ℝ) a y
    | succ i =>
      have HH : (fderiv ℝ L) = fun _ ↦ L := funext (fun z ↦ L.fderiv)
      rw [← norm_iteratedFDeriv_fderiv,HH]
      cases i with
      | zero => simp [L, innerSL_apply_norm]
      | succ i => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity
  have hP' : 0 ≤ P*(2:ℝ)^n*A*D := by positivity
  have HF := Matching.product_jet (n := j) hU hfs L.contDiff.contDiffOn hyU
    (zero_lt_one.trans_le hy) hP' (norm_nonneg a) hf hL
  have heq : radialPhase F a = fun z ↦ f z * L z := by
    funext z
    simp only [radialPhase,f,L,innerSL_apply_apply,div_eq_mul_inv]
    ring
  rw [heq]
  refine HF.trans ?_
  have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
  calc
    _ ≤ (2:ℝ)^n * (P*2^n*A*D) * ‖a‖ * ‖y‖ ^ (s + (-1) + 1 - j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hP') (norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [show s + (-1) + 1 - j = s - j by ring]
      dsimp [B]
      ring

theorem exists_uniform_remainder_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ A ≥ 0, ∀ R ≥ 8,
      HasRadialOrder n A (-3) (remainderPhase w (coreConstant w R)) ∧
      HasRadialOrder n A (-1) (remainderAmplitude w (coreConstant w R)) := by
  obtain ⟨D,hD⟩ := coreConstant_bounded hw
  obtain ⟨hu,A,hA,hU⟩ := remainderPhase_radial_zero hw n
  obtain ⟨hv,B,hB,hV⟩ := remainderAmplitude_radial_zero hw n
  obtain ⟨ha,C,hC,hW⟩ := profile_deriv_ratio_order hw n
  obtain ⟨hb,E,hE,hX⟩ := inv_nat_pow_order n 1
  simp only [Nat.cast_one, pow_one] at hb hX
  let P := A + max 0 D * C + (B + max 0 D * E)
  refine ⟨P,by positivity,fun R hR ↦ ?_⟩
  let c := coreConstant w R
  have hc : |c| ≤ max 0 D := (hD R (by linarith)).trans (le_max_right ..)
  have hneg : |-c| ≤ max 0 D := by rwa [abs_neg]
  have h₁ : HasRadialOrder n (A+|-c| * C) (-3)
      (remainderPhase w 0 + fun r ↦ (-c)*(deriv w r / w r)) :=
    radialOrder_add hU (radialOrder_const_mul hW (-c)) hu (contDiffOn_const.mul ha)
  have h₂ : HasRadialOrder n (B+|-c| * E) (-1)
      (remainderAmplitude w 0 + fun r ↦ (-c)*r⁻¹) :=
    radialOrder_add hV (radialOrder_const_mul hX (-c)) hv (contDiffOn_const.mul hb)
  have hEq : remainderPhase w c = remainderPhase w 0 + fun r ↦ (-c)*(deriv w r / w r) := by
    funext r
    simp only [remainderPhase_affine w c, Pi.add_apply]
    ring
  have hEq' : remainderAmplitude w c = remainderAmplitude w 0 + fun r ↦ (-c)*r⁻¹ := by
    funext r
    simp only [remainderAmplitude_affine w c, Pi.add_apply]
    ring
  refine ⟨?_,?_⟩
  · rw [hEq]
    intro j hj r hr
    exact (h₁ j hj r hr).trans (mul_le_mul_of_nonneg_right ((add_le_add_right (mul_le_mul_of_nonneg_right hneg hC) A).trans
      (show A + max 0 D * C ≤ P by dsimp [P]; exact le_add_of_nonneg_right (by positivity))) (by positivity))
  · rw [hEq']
    intro j hj r hr
    exact (h₂ j hj r hr).trans (mul_le_mul_of_nonneg_right ((add_le_add_right (mul_le_mul_of_nonneg_right hneg hE) B).trans
      (show B + max 0 D * E ≤ P by dsimp [P]; exact le_add_of_nonneg_left (by positivity))) (by positivity))

theorem remainderRadial_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (c : ℝ) :
    ContDiffOn ℝ ∞ (remainderPhase w c) (Ioi 0) ∧
      ContDiffOn ℝ ∞ (remainderAmplitude w c) (Ioi 0) := by
  have hq := (profile_deriv_ratio_order hw 0).1
  have hU := (remainderPhase_radial_zero hw 0).1.sub ((contDiffOn_const (c := c)).mul hq)
  have hV := (remainderAmplitude_radial_zero hw 0).1.sub
    ((contDiffOn_const (c := c)).mul (contDiffOn_id.inv (fun _ hr ↦ ne_of_gt hr)))
  exact ⟨hU.congr (fun r _ ↦ remainderPhase_affine w c r),
    hV.congr (fun r _ ↦ remainderAmplitude_affine w c r)⟩

theorem remainder_psi_at {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k y : ℝ²) (hy : 2 < ‖y‖) :
    (GLSolvability.psi w (tailRemainder w R k) y).re =
      radialPhase (remainderPhase w (coreConstant w R)) (rotPlane k) y ∧
    (GLSolvability.psi w (tailRemainder w R k) y).im =
      radialPhase (remainderAmplitude w (coreConstant w R)) k y := by
  obtain ⟨θ,hθ⟩ := EuclideanSpace.exists_polar y
  have hr : 2 < ‖y‖ := hy
  generalize he : ‖y‖ = r at hθ hr
  have hp : 0 < r := by linarith
  rw [← hθ, remainder_polar hw R k hr θ, radialPhase_polar _ _ hp, radialPhase_polar _ _ hp]
  simp

end LeadingProfile
end GPFilament
