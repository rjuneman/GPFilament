/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyRates

/-! # Rescaling the geometry of the first-stage family -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap

namespace GPFilament.FirstStageFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The fast-time substitution acting on the time and parameter coordinates. -/
def timeMap (c : ℝ) : (ℝ × P) →L[ℝ] (ℝ × P) :=
  (c • fst ℝ ℝ P).prod (snd ℝ ℝ P)

/-- The parameter is unchanged by the time substitution. -/
theorem timeMap_apply (c : ℝ) (v : ℝ × P) : timeMap c v = (c*v.1,v.2) := rfl

/-- Fast-time substitution contracts the joint domain when the time scale is at most one. -/
theorem timeMap_norm {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) : ‖timeMap (P := P) c‖ ≤ 1 := by
  refine (timeMap (P := P) c).opNorm_le_bound zero_le_one fun x ↦ ?_
  change max ‖c*x.1‖ ‖x.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
  rw [one_mul, norm_mul, Real.norm_of_nonneg hc]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hc₁) le_rfl

/-- The time map sends the fast-time slab into the physical slab. -/
theorem timeMap_mapsTo {T c : ℝ} (hc : 0 < c) (V : Set P) :
    MapsTo (timeMap c) (Icc 0 (T/c) ×ˢ V) (Icc 0 T ×ˢ V) := by
  have hcT : c*(T/c) = T := by field_simp
  exact fun q hq ↦ ⟨ModulationTime.mul_mem hc hcT hq.1,hq.2⟩

/-- Each order of the geometry keeps its own bound after rescaling time. -/
theorem time_tube {L T c m₀ : ℝ} {M : ℕ → ℝ} {n : ℕ} {V : Set P}
    {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (hV : UniqueDiffOn ℝ V)
    (h : IsTubeFamily L n M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂) :
    IsTubeFamily L n M m₀ (Icc 0 (T/c) ×ˢ V) (lam ∘ timeMap c)
      (fun s q ↦ γ s (timeMap c q)) (fun s q ↦ e₁ s (timeMap c q))
      (fun s q ↦ e₂ s (timeMap c q)) := by
  let K := Icc 0 T ×ˢ V
  let K' := Icc 0 (T/c) ×ˢ V
  have hm := timeMap_mapsTo (T := T) hc V
  have hA := timeMap_norm (P := P) hc.le hc₁
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hK' : UniqueDiffOn ℝ K' := (uniqueDiffOn_Icc (div_pos hT hc)).prod hV
  let A := (ContinuousLinearMap.id ℝ ℝ).prodMap (timeMap (P := P) c)
  have hAn : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun z ↦ ?_
    change max ‖z.1‖ ‖timeMap c z.2‖ ≤ 1 * max ‖z.1‖ ‖z.2‖
    rw [one_mul]
    exact max_le_max le_rfl ((le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA))
  have hAm : MapsTo A (univ ×ˢ K') (univ ×ˢ K) :=
    fun z hz ↦ ⟨mem_univ _, hm hz.2⟩
  have pull {f : ℝ → ℝ × P → ℝ³} (hf : IsBoundedFamily n M K f) :
      IsBoundedFamily n M K' (fun s q ↦ f s (timeMap c q)) := by
    refine ⟨hf.smooth.comp A.contDiff.contDiffOn hAm, ?_⟩
    intro i hi z hz
    have H := affine_iterated_bound (n := i) A.toContinuousAffineMap
      (uniqueDiffOn_univ.prod hK) (uniqueDiffOn_univ.prod hK') hAm hz (hf.smooth.of_le (by simp))
    exact H.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hAn)).trans (hf.bound i hi _ (hAm hz)))
  exact ⟨fun q hq ↦ h.framed _ (hm hq), fun q hq ↦ h.periodic _ (hm hq),
    fun q hq ↦ h.chord _ (hm hq), pull h.curve, pull h.fst, pull h.snd⟩

/-- The same substitution on the longitudinal coordinate and the family variables. -/
def alongTime (c : ℝ) : (ℝ × (ℝ × P)) →L[ℝ] (ℝ × (ℝ × P)) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (timeMap c)

/-- The time substitution keeps the longitudinal coordinate. -/
theorem alongTime_apply (c : ℝ) (v : ℝ × (ℝ × P)) :
    alongTime c v = (v.1,timeMap c v.2) := rfl

/-- The longitudinal coordinate does not affect the contraction bound. -/
theorem alongTime_norm {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) : ‖alongTime (P := P) c‖ ≤ 1 := by
  refine (alongTime (P := P) c).opNorm_le_bound zero_le_one fun z ↦ ?_
  change max ‖z.1‖ ‖timeMap c z.2‖ ≤ 1 * max ‖z.1‖ ‖z.2‖
  rw [one_mul]
  exact max_le_max le_rfl ((le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (timeMap_norm hc hc₁)))

/-- Pull a joint profile jet to fast time. -/
theorem time_profile_jet {T c R B : ℝ} {n : ℕ} {V : Set P}
    {f : (ℝ × (ℝ × P)) × EuclideanSpace ℝ (Fin 2) → ℂ}
    (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (hV : UniqueDiffOn ℝ V)
    (h : JetBound n ((univ ×ˢ (Icc 0 T ×ˢ V)) ×ˢ Metric.ball 0 R) f B) :
    JetBound n ((univ ×ˢ (Icc 0 (T/c) ×ˢ V)) ×ˢ Metric.ball 0 R)
      (fun z ↦ f (alongTime c z.1,z.2)) B := by
  let A := (alongTime (P := P) c).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  have hAn : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun z ↦ ?_
    change max ‖alongTime c z.1‖ ‖z.2‖ ≤ 1 * max ‖z.1‖ ‖z.2‖
    rw [one_mul]
    exact max_le_max ((le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (alongTime_norm hc.le hc₁))) le_rfl
  exact h.affine A.toContinuousAffineMap
    ((uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV)).prod Metric.isOpen_ball.uniqueDiffOn)
    ((uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (div_pos hT hc)).prod hV)).prod Metric.isOpen_ball.uniqueDiffOn)
    (fun z hz ↦ ⟨⟨mem_univ _,timeMap_mapsTo hc V hz.1.2⟩,hz.2⟩) hAn

end GPFilament.FirstStageFamily

end
