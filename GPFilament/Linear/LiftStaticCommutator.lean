/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTubeOperator
public import GPFilament.Linear.ExteriorPullback
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The constant-normal commutator in the unadjusted Jacobi source -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

def normalRotation : ℝ² →L[ℝ] ℝ² :=
  (-(EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

theorem normalRotation_eq (y : ℝ²) : normalRotation y = Exterior.quarterTurn y := by
  ext i
  fin_cases i <;> simp [normalRotation,Exterior.quarterTurn,EuclideanSpace.single]

/-- The horizontal commutator has one curvature and one frame-rotation term. -/
theorem normal_tangent_bracket {w K B t} (H : IsStaticBackground w K B t) {p : Q}
    (hp : ‖p.2‖ ≤ Regional.radius B) (v : ℝ²) :
    directionBracket (vertical v) (tangentDirection B t) p =
      (⟪normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1,v⟫_ℝ /
        tubeMetric B t p) • tangentDirection B t p -
      ((Regional.lam B t * tubeMetric B t p)⁻¹ * frameConnection (B.e₁ · t) (B.e₂ · t) p.1) •
        vertical (normalRotation v) p := by
  let h := tubeMetric B t p
  let l := Regional.lam B t
  let k := normalCurvature l (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1
  let α := frameConnection (B.e₁ · t) (B.e₂ · t) p.1
  let g := (l * h)⁻¹
  let d := horizontal (B.e₁ · t) (B.e₂ · t) p
  let b := ⟪k,v⟫_ℝ
  have hn := (tubeMetric_pos H hp).ne'
  have hl := H.tube.framed.pos.ne'
  have hn' := mul_ne_zero hl hn
  have hy : HasDerivAt (fun r : ℝ ↦ p.2 + r • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.2
  have hd : HasDerivAt (fun r : ℝ ↦ horizontal (B.e₁ · t) (B.e₂ · t) (p.1,p.2 + r • v))
      (0,-α • normalRotation v) 0 := by
    have H := (normalRotation.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy).const_smul (-α)
    have H' := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk H
    simpa only [horizontal,Function.comp_apply,Pi.smul_apply,α,normalRotation_eq,Exterior.quarterTurn] using H'
  have hmetric : HasDerivAt (fun r : ℝ ↦ tubeMetric B t (p.1,p.2 + r • v)) (-b) 0 := by
    have H₀ := (hasDerivAt_const (0 : ℝ) k).inner ℝ hy
    simpa only [tubeMetric,tubeFactor,k,b,inner_zero_left,zero_add,add_zero] using H₀.const_sub (1 : ℝ)
  have hg : HasDerivAt (fun r : ℝ ↦ (l * tubeMetric B t (p.1,p.2 + r • v))⁻¹)
      ((b / h) * g) 0 := by
    have h' : l * tubeMetric B t (p.1,p.2 + (0 : ℝ) • v) ≠ 0 := by
      simpa only [zero_smul,add_zero] using hn'
    have hh := (hmetric.const_mul l).inv h'
    change HasDerivAt _ _ _ at hh
    convert hh using 1
    simp only [zero_smul,add_zero]
    change (b / h) * (l * h)⁻¹ = -(l * -b) / (l * h) ^ 2
    field_simp [hl,hn]
  have hf : ContDiffAt ℝ ∞ (tangentDirection B t) p := by
    have hd₁ := H.tube.framed.smooth_fst.deriv' (n := ∞)
    have hα : ContDiff ℝ ∞ (frameConnection (B.e₁ · t) (B.e₂ · t)) :=
      hd₁.inner ℝ H.tube.framed.smooth_snd
    have hk : ContDiff ℝ ∞ (normalCurvature l (B.curve t) (B.e₁ · t) (B.e₂ · t)) := by
      have hcc := (H.tube.framed.smooth.deriv' (n := ∞)).deriv' (n := ∞)
      apply PiLp.contDiff_toLp.comp
      exact contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact (hcc.inner ℝ H.tube.framed.smooth_fst).div_const _
        · exact (hcc.inner ℝ H.tube.framed.smooth_snd).div_const _
    have hh : ContDiff ℝ ∞ (tubeMetric B t) :=
      contDiff_const.sub ((hk.comp contDiff_fst).inner ℝ contDiff_snd)
    have hg : ContDiffAt ℝ ∞ (fun p ↦ (l * tubeMetric B t p)⁻¹) p :=
      (contDiff_const.mul hh).contDiffAt.inv hn'
    have hr : ContDiff ℝ ∞ (horizontal (B.e₁ · t) (B.e₂ · t)) := by
      unfold horizontal
      refine contDiff_const.prodMk ?_
      have hR : ContDiff ℝ ∞ (fun p : Q ↦ -(frameConnection (B.e₁ · t) (B.e₂ · t) p.1) •
          normalRotation p.2) := (hα.comp contDiff_fst).neg.smul (normalRotation.contDiff.comp contDiff_snd)
      simpa only [normalRotation_eq,Exterior.quarterTurn] using hR
    exact hg.smul hr.contDiffAt
  have hcurve : HasDerivAt (fun r : ℝ ↦ (p.1,p.2 + r • v)) (vertical v p) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk hy
  have hfp := (hf.differentiableAt (by simp)).hasFDerivAt
  have hline :=
    (hfp.comp_hasDerivAt_of_eq 0 hcurve (by simp)).deriv
  have hprod := (hg.smul hd).deriv
  have hline' : deriv (fun r : ℝ ↦ tangentDirection B t (p.1,p.2 + r • v)) 0 =
      along (vertical v) (tangentDirection B t) p := hline
  have hprod' : deriv (fun r : ℝ ↦ tangentDirection B t (p.1,p.2 + r • v)) 0 =
      g • (0,-α • normalRotation v) + ((b / h) * g) • d := by
    have H : (fun r : ℝ ↦ tangentDirection B t (p.1,p.2 + r • v)) =
        (fun r : ℝ ↦ (l * tubeMetric B t (p.1,p.2 + r • v))⁻¹) •
          (fun r ↦ horizontal (B.e₁ · t) (B.e₂ · t) (p.1,p.2 + r • v)) := by
      funext r
      rw [Pi.smul_apply']
      rfl
    rw [H]
    simpa only [zero_smul,add_zero,g,d,l,h] using hprod
  have hconst : along (tangentDirection B t) (vertical v) p = 0 := by unfold along vertical; simp
  unfold directionBracket
  rw [hconst,sub_zero,← hline',hprod']
  change g • ((0,-α • normalRotation v) : Q) + ((b / h) * g) • d =
    (b / h) • (g • d) - (g * α) • ((0,normalRotation v) : Q)
  rw [smul_smul]
  have hneg : g • ((0,-α • normalRotation v) : Q) = -((g * α) • ((0,normalRotation v) : Q)) := by
    simp [Prod.smul_def,smul_smul,neg_smul]
  rw [hneg,add_comm]
  rfl

theorem normal_curvature_bracket {w K B t} (H : IsStaticBackground w K B t) {p : Q}
    (hp : ‖p.2‖ ≤ Regional.radius B) (v : ℝ²) :
    directionBracket (vertical v) (curvatureDirection B t) p =
      (⟪normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1,v⟫_ℝ /
        tubeMetric B t p) • curvatureDirection B t p := by
  let k := normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1
  let h := tubeMetric B t p
  let b := ⟪k,v⟫_ℝ
  have hn := (tubeMetric_pos H hp).ne'
  have hy : HasDerivAt (fun r : ℝ ↦ p.2 + r • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.2
  have hm : HasDerivAt (fun r : ℝ ↦ tubeMetric B t (p.1,p.2 + r • v)) (-b) 0 := by
    have H₀ := (hasDerivAt_const (0 : ℝ) k).inner ℝ hy
    simpa only [tubeMetric,tubeFactor,k,b,inner_zero_left,zero_add,add_zero] using H₀.const_sub (1 : ℝ)
  have hn' : tubeMetric B t (p.1,p.2 + (0 : ℝ) • v) ≠ 0 := by
    simpa only [zero_smul,add_zero] using hn
  have hc : HasDerivAt (fun r : ℝ ↦ curvatureDirection B t (p.1,p.2 + r • v))
      ((b / h) • curvatureDirection B t p) 0 := by
    have he := ((hm.inv hn').neg).smul_const ((0,k) : Q)
    convert he using 1
    · funext r
      simp [curvatureDirection,k,Prod.smul_def]
    · have hCeq : curvatureDirection B t p = -(h⁻¹) • ((0,k) : Q) := by
        simp [curvatureDirection,h,k,Prod.smul_def]
      rw [hCeq,smul_smul]
      simp only [zero_smul,add_zero]
      congr 1
      dsimp only [h]
      field_simp [hn]
  have hk : ContDiff ℝ ∞ (normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t)) := by
    have hcc := (H.tube.framed.smooth.deriv' (n := ∞)).deriv' (n := ∞)
    apply PiLp.contDiff_toLp.comp
    exact contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hcc.inner ℝ H.tube.framed.smooth_fst).div_const _
      · exact (hcc.inner ℝ H.tube.framed.smooth_snd).div_const _
  have hh : ContDiff ℝ ∞ (tubeMetric B t) :=
    contDiff_const.sub ((hk.comp contDiff_fst).inner ℝ contDiff_snd)
  have hC : ContDiffAt ℝ ∞ (curvatureDirection B t) p := by
    have hc : ContDiff ℝ ∞ (fun z : Q ↦ ((0,normalCurvature (Regional.lam B t) (B.curve t)
      (B.e₁ · t) (B.e₂ · t) z.1) : Q)) := contDiff_const.prodMk (hk.comp contDiff_fst)
    have hh' : ContDiffAt ℝ ∞ (fun z ↦ -(tubeMetric B t z)⁻¹) p := (hh.contDiffAt.inv hn).neg
    convert hh'.smul hc.contDiffAt using 1
    funext z
    simp [curvatureDirection,Prod.smul_def]
  have hcurve : HasDerivAt (fun r : ℝ ↦ (p.1,p.2 + r • v)) (vertical v p) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk hy
  have H' := ((hC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)).deriv
  have hconst : along (curvatureDirection B t) (vertical v) p = 0 := by unfold along vertical; simp
  unfold directionBracket
  rw [hconst,sub_zero]
  exact H'.symm.trans hc.deriv

end GPFilament.LiftStatic

end
