/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundScalar
public import GPFilament.Linear.LiftBackgroundStrain
import GPFilament.Approximation.CutSourceCalculus
import GPFilament.Approximation.ModulationTime
import GPFilament.Phase.Derivatives

/-! # The time derivative of the velocity divergence -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem divergence_time {B : FilamentData} {K t : ℝ}
    (hg : IsGaugeBackground K B t) (hT : 0 < B.T) (ht : t ∈ Icc 0 B.T) (x : ℝ³) :
    derivWithin (fun t ↦ fieldDivergence (B.Y · t) x) (Icc 0 B.T) t =
      fieldDivergence (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x := by
  let I := Icc 0 B.T
  let R (x : ℝ³) (t : ℝ) := derivWithin (B.Y x) I t
  have hY := velocity_smooth hg
  have hR := CutSource.rate_smooth hT hY
  have hd (i : Fin 3) : HasDerivWithinAt (fun u ↦ fderiv ℝ (B.Y · u) x (e i))
      (fderiv ℝ (R · t) x (e i)) I t := by
    let l (s : ℝ) := x + s • e i
    let g (s u : ℝ) := B.Y (l s) u
    have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hG : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ I) :=
      hY.comp ((hl.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
    have hld : HasDerivAt l (e i) 0 :=
      by
        change HasDerivAt (fun s : ℝ ↦ x + s • e i) (e i) 0
        simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (e i)).const_add x
    have hl₀ : l 0 = x := by simp [l]
    have hGs (u : ℝ) (hu : u ∈ I) :
        deriv (g · u) 0 = fderiv ℝ (B.Y · u) x (e i) := by
      have hd := ((ModulationTime.space_slice hY hu).differentiable (by simp) (l 0)).hasFDerivAt
      have H := hd.comp_hasDerivAt 0 hld
      change HasDerivAt (g · u) _ 0 at H
      rw [H.deriv,hl₀]
    have hGr : deriv (fun s ↦ derivWithin (g s) I t) 0 = fderiv ℝ (R · t) x (e i) := by
      have hd := ((ModulationTime.space_slice hR ht).differentiable (by simp) (l 0)).hasFDerivAt
      have H := hd.comp_hasDerivAt 0 hld
      change HasDerivAt (fun s ↦ derivWithin (g s) I t) _ 0 at H
      rw [H.deriv,hl₀]
    have hGt : ContDiffOn ℝ ∞ (fun u ↦ deriv (g · u) 0) I :=
      ModulationTime.time_slice (f := fun s t ↦ deriv (g · t) s)
        (PhaseKernel.spatial_deriv_smooth (uniqueDiffOn_Icc hT) hG) 0
    have H := ((hGt t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    rw [← hGr, time_space_comm hT hG ht]
    exact H.congr (fun u hu ↦ (hGs u hu).symm) (hGs t ht).symm
  let A (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) i
  have hA (i : Fin 3) : HasDerivWithinAt (fun u ↦ fderiv ℝ (B.Y · u) x (e i) i)
      (fderiv ℝ (R · t) x (e i) i) I t :=
    (A i).hasFDerivAt.comp_hasDerivWithinAt t (hd i)
  have H := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) (fun i _ ↦ hA i)
  exact H.derivWithin (uniqueDiffOn_Icc hT t ht)

theorem divergence_material_bound {B : FilamentData} {K t : ℝ}
    (hg : IsGaugeBackground K B t) (hT : 0 < B.T) (ht : t ∈ Icc 0 B.T) (he : 0 < B.ε) (x : ℝ³) :
    |scalarMotion B.T B.Y (fun x t ↦ fieldDivergence (B.Y · t) x) x t| ≤ 3*K + 3*K^2 := by
  have hV := velocity_low hg he x
  have hK := (norm_nonneg _).trans hV.2.1
  unfold scalarMotion
  rw [divergence_time hg hT ht]
  have hD₁ : |fieldDivergence (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x| ≤ 3*K := by
    rw [← Real.norm_eq_abs, show fieldDivergence (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x =
      traceMap (fderiv ℝ (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x) from (traceMap_eq _).symm]
    exact (traceMap.le_opNorm _).trans (mul_le_mul norm_traceMap hV.2.2.2.2 (norm_nonneg _) (by norm_num))
  have hD₂ : |fderiv ℝ (fieldDivergence (B.Y · t)) x (B.Y x t)| ≤ 3*K^2 := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fieldDivergence (B.Y · t)) x).le_opNorm _).trans ?_
    exact (mul_le_mul (divergence_spatial hg ht he x).2 hV.1 (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp)
  exact (abs_add_le ..).trans (add_le_add hD₁ hD₂)

end GPFilament.LiftBackground
