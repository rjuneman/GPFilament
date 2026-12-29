/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilySource
public import GPFilament.Approximation.CurveStepFamilyRates
public import GPFilament.Linear.StageSlowPhase
public import GPFilament.Approximation.FarPhaseFamilySlab

/-! # Time rescaling for the family of seed curves and fields -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedFamily

open ProfileUpdate SymbolCalculus PhaseKernel TubeStep TubeComparison FarResidual FarPhase FarPhaseFamily

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def timeMap (c : ℝ) : (ℝ × P) →L[ℝ] (ℝ × P) :=
  (c • fst ℝ ℝ P).prod (snd ℝ ℝ P)

theorem timeMap_norm {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    ‖timeMap (P := P) c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change max ‖c*x.1‖ ‖x.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
  rw [one_mul,norm_mul,Real.norm_eq_abs c,abs_of_nonneg hc]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hc₁) le_rfl

theorem timeMap_maps {T T' c : ℝ} {V : Set P} (hc : 0 < c) (ht : c*T' = T) :
    MapsTo (timeMap c) (Icc 0 T' ×ˢ V) (Icc 0 T ×ˢ V) :=
  fun _ hz ↦ ⟨ModulationTime.mul_mem hc ht hz.1,hz.2⟩

theorem timeMap_maps_axial {T T' c : ℝ} {V : Set P} (hc : 0 < c) (ht : c*T' = T) :
    MapsTo (paramAffine (timeMap c).toContinuousAffineMap) (uSet (Icc 0 T' ×ˢ V)) (uSet (Icc 0 T ×ˢ V)) :=
  fun _ hz ↦ ⟨hz.1,timeMap_maps hc ht hz.2⟩

theorem time_family_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E} {n : ℕ} {B : ℝ}
    (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    (hf : JetBound (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) B) :
    JetBound n (univ ×ˢ (Icc 0 T ×ˢ V))
      (uncurry fun s v ↦ fderivWithin ℝ (f s) (Icc 0 T ×ˢ V) v (1,0)) B :=
  (CurveStep.family_time_jet hT hu hf).congr
    (fun z hz ↦ (CurveStep.family_time_deriv_eq hT hu hf.smooth z.1 hz.2.1 hz.2.2).symm)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def spatialTimeMap (c : ℝ) : (ℝ³ × (ℝ × P)) →L[ℝ] (ℝ³ × (ℝ × P)) :=
  (fst ℝ ℝ³ (ℝ × P)).prod ((timeMap c).comp (snd ℝ ℝ³ (ℝ × P)))

set_option maxHeartbeats 600000 in
theorem spatialTimeMap_norm {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    ‖spatialTimeMap (P := P) c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change max ‖x.1‖ ‖timeMap c x.2‖ ≤ 1*‖x‖
  rw [one_mul]
  exact max_le (norm_fst_le x) (le_trans
    (((timeMap c).le_opNorm x.2).trans (mul_le_of_le_one_left (norm_nonneg _) (timeMap_norm hc hc₁)))
    (norm_snd_le x))

theorem slab_time_deriv_eq {T : ℝ} {V : Set P} {f : ℝ³ → ℝ × P → ℝ}
    (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (x : ℝ³) {t : ℝ} {p : P} (ht : t ∈ Icc 0 T) (hp : p ∈ V) :
    derivWithin (fun τ ↦ f x (τ,p)) (Icc 0 T) t =
      fderivWithin ℝ (f x) (Icc 0 T ×ˢ V) (t,p) (1,0) := by
  have H : ContDiffOn ℝ ∞ (uncurry fun (_ : ℝ) v ↦ f x v) (univ ×ˢ (Icc 0 T ×ˢ V)) :=
    hf.comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ hz ↦ ⟨mem_univ _,hz.2⟩)
  exact CurveStep.family_time_deriv_eq hT hu H 0 ht hp

theorem fast_slab_rate_eq {T T' c : ℝ} {V : Set P} {f : ℝ³ → ℝ × P → ℝ}
    (hT : 0 < T) (hc : 0 < c) (he : c*T' = T) (hu : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T') :
    slabRate T' (fun y τ ↦ f y (c*τ,p)) x t =
      c * fderivWithin ℝ (f x) (Icc 0 T ×ˢ V) (c*t,p) (1,0) := by
  have ht' : c*t ∈ Icc 0 T := (timeMap_maps hc he (V := V)) (show (t,p) ∈ _ from ⟨ht,hp⟩) |>.1
  have hSt : ContDiffOn ℝ ∞ (fun τ ↦ f x (τ,p)) (Icc 0 T) :=
    hf.comp (show ContDiffOn ℝ ∞ (fun τ : ℝ ↦ (x,τ,p)) _ by fun_prop)
      (fun _ hz ↦ ⟨mem_univ _,hz,hp⟩)
  have hT' : 0 < T' := pos_of_mul_pos_right (he ▸ hT) hc.le
  have hr := ModulationTime.rate_mul hc hT' he ht ((hSt _ ht').differentiableWithinAt (by simp))
  change derivWithin (fun τ ↦ f x (c*τ,p)) (Icc 0 T') t = _
  rw [hr,slab_time_deriv_eq hT hu hf x ht' hp,smul_eq_mul]

end GPFilament.SeedFamily

end
