/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ProfileDegree

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.TrueProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem core_compare {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {ε G J R β : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    {f e : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e)
    (hf₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ G/ε)
    (hf₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ G/ε^2)
    (he₀ : ∀ x, ‖e x‖ ≤ ε^3) (he₁ : ∀ x, ‖fderiv ℝ e x‖ ≤ ε^3)
    {c c' a a' b b' : ℝ³} (hc : ‖c'-c‖ ≤ J*ε^2)
    (ha : ‖a'-a‖ ≤ 12*(J*ε^2)) (hb : ‖b'-b‖ ≤ 12*(J*ε^2))
    (hna : ‖a'‖ = 1) (hnb : ‖b'‖ = 1) (y : ℝ²) (hy : ‖y‖ ≤ R) :
    let x z := tubePoint (fun _ ↦ c) (fun _ ↦ a) (fun _ ↦ b) 0 (ε • z)
    let x' z := tubePoint (fun _ ↦ c') (fun _ ↦ a') (fun _ ↦ b') 0 (ε • z)
    firstOrder (fun z ↦ f (x' z) + e (x' z) - rotation β * vortex w z) y ≤
      (27+72*R)*J*(G*ε) + 3*ε^3 +
        firstOrder (fun z ↦ rotation (-β) * f (x z) - vortex w z) y := by
  dsimp only
  let A := ε • normalLinear a b
  let A' := ε • normalLinear a' b'
  let X (z : ℝ²) := c + A z
  let X' (z : ℝ²) := c' + A' z
  have HX (z : ℝ²) (C a b : ℝ³) : C + (ε • normalLinear a b : ℝ² →L[ℝ] ℝ³) z =
      tubePoint (fun _ ↦ C) (fun _ ↦ a) (fun _ ↦ b) 0 (ε • z) := by
    change C + ε • normalLinear a b z = _
    simp only [normalLinear_apply,tubePoint,PiLp.smul_apply,smul_add,smul_smul]
    abel
  simp_rw [← HX]
  change firstOrder (fun z ↦ f (X' z) + e (X' z) - rotation β * vortex w z) y ≤
    _ + _ + firstOrder (fun z ↦ rotation (-β) * f (X z) - vortex w z) y
  have hA' : ‖A'‖ ≤ 2*ε := by
    change ‖ε • normalLinear a' b'‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    have H := normalLinear_le a' b'
    rw [hna,hnb] at H
    linarith only [mul_le_mul_of_nonneg_left H hε.le]
  have hA : ‖A'-A‖ ≤ ε*(24*(J*ε^2)) := by
    have H : A'-A = ε • (normalLinear a' b' - normalLinear a b) :=
      (smul_sub ε (normalLinear a' b') (normalLinear a b)).symm
    rw [H,normalLinear_sub,norm_smul,Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left ((normalLinear_le _ _).trans (by linarith)) hε.le
  have hx : ‖X' y-X y‖ ≤ (1+24*R)*(J*ε^2) := by
    have H : X' y-X y = (c'-c)+(A'-A) y := by
      change c'+A' y-(c+A y) = (c'-c)+(A' y-A y)
      abel
    rw [H]
    have hAy : ‖(A'-A) y‖ ≤ (ε*(24*(J*ε^2)))*R :=
      ((A'-A).le_opNorm y).trans (mul_le_mul hA hy (norm_nonneg _) (by positivity))
    refine ((norm_add_le _ _).trans (add_le_add hc hAy)).trans ?_
    have H' := mul_le_mul_of_nonneg_right hε' (show 0 ≤ 24*(J*ε^2)*R by positivity)
    nlinarith only [H']
  let d (z : ℝ²) := f (X' z) - f (X z)
  let q (z : ℝ²) := e (X' z)
  let k (z : ℝ²) := rotation (-β) * f (X z) - vortex w z
  let k' (z : ℝ²) := rotation β * k z
  have hd : firstOrder d y ≤ (27+72*R)*J*(G*ε) := by
    refine (compare_compositions hf hf₁ hf₂ c c' A A' y).trans ?_
    calc
      _ ≤ G/ε*((1+24*R)*(J*ε^2)) +
          G/ε^2*((1+24*R)*(J*ε^2))*(2*ε) + G/ε*(ε*(24*(J*ε^2))) := by gcongr
      _ = (3+72*R)*J*(G*ε) + 24*J*G*ε^2 := by
        field_simp [hε.ne']
        ring
      _ ≤ _ := by
        have hsq : ε^2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε' hε.le]
        nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 24*J*G by positivity)]
  have hq : firstOrder q y ≤ 3*ε^3 := by
    refine (affine_perturbation he he₀ he₁ c' A' y).trans ?_
    have H : ‖A'‖ ≤ 2 := hA'.trans (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ ε^3 by positivity)]
  have hX : ContDiff ℝ ∞ X := contDiff_const.add A.contDiff
  have hX' : ContDiff ℝ ∞ X' := contDiff_const.add A'.contDiff
  have hds := ((hf.comp hX').sub (hf.comp hX)).differentiable (by simp) y
  have hqs := (he.comp hX').differentiable (by simp) y
  have hks : DifferentiableAt ℝ k y :=
    (((hf.comp hX).differentiable (by simp) y).const_mul _).sub
      (hw.contDiff_vortex.differentiable (by simp) y)
  have heq : (fun z ↦ f (X' z) + e (X' z) - rotation β * vortex w z) =
      fun z ↦ d z + q z + k' z := by
    funext z
    dsimp [d,q,k',k]
    rw [mul_sub,← mul_assoc,rotation_cancel,one_mul]
    ring
  rw [heq]
  have H := firstOrder_add (hds.add hqs) (hks.const_mul (rotation β))
  have H' := firstOrder_add hds hqs
  have HK : firstOrder k' y = firstOrder k y := firstOrder_rotation hks β
  change firstOrder (fun z ↦ d z + q z + k' z) y ≤
    firstOrder (fun z ↦ d z + q z) y + firstOrder k' y at H
  change firstOrder (fun z ↦ d z + q z) y ≤ firstOrder d y + firstOrder q y at H'
  change firstOrder (fun z ↦ d z + q z + k' z) y ≤ _ + _ + firstOrder k y
  linarith only [H,H',HK,hd,hq]

end GPFilament.TrueProfile
