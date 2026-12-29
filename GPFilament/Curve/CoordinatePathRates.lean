/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMaps
public import GPFilament.Curve.CoordinateTimeDerivatives
import all GPFilament.Curve.CoordinateJetRates

/-! # The time derivative of the inputs to the loop coordinates -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T R a δ 𝔠 : ℝ} [Fact (0 < L)]
variable {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ}

omit [Fact (0 < L)] in
private theorem statePath_slices
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSmoothPeriodic L (f · t) :=
  ⟨contDiffOn_univ.mp (hf.fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s _ ↦ ⟨mem_univ s,ht⟩)),hp t ht⟩

omit [Fact (0 < L)] in
theorem linearJet_slice_smooth (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSmoothPeriodic L (linearJet T δ 𝔠 b f β t) := by
  have h := statePath_slices hf hp ht
  have hU := (hb.slice t ht).1
  let g (s : ℝ) := derivWithin (f s) (Icc 0 T) t
  have hg : IsSmoothPeriodic L g := timeSlice_derivative_smooth hT hf.fst hp ht
  let v (s : ℝ) := derivs 5 g s
  have hv : IsSmoothPeriodic L v := ⟨contDiff_pi.mpr fun i ↦ (hg.iteratedDeriv i.val).smooth,
    fun s ↦ funext fun i ↦ (hg.iteratedDeriv i.val).periodic s⟩
  refine ⟨(input_smooth hU h.smooth (β t) δ 𝔠).prodMk (hv.smooth.prodMk contDiff_const),fun s ↦ ?_⟩
  change ((stateJet (f · t) (β t) (s+L),backgroundJet (b t) δ 𝔠 (s+L)),v (s+L),_) =
    ((stateJet (f · t) (β t) s,backgroundJet (b t) δ 𝔠 s),v s,_)
  exact Prod.ext (input_periodic hU h.periodic (β t) δ 𝔠 s) (Prod.ext (hv.periodic s) rfl)

theorem stateBackground_linearJet (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateBackground L (toCircle L (linearJet T δ 𝔠 b f β t)) = input L (b t) (f · t) (β t) δ 𝔠 := by
  have h := statePath_slices hf hp ht
  have hU := (hb.slice t ht).1
  have hj := linearJet_slice_smooth hT hb hf hp ht
  apply ContinuousMap.ext
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  change (toCircle L (linearJet T δ 𝔠 b f β t) (s : AddCircle L)).1 = _
  rw [toCircle_apply hj.smooth.continuous hj.periodic,input_apply L hU h.smooth h.periodic]
  rfl

private def bgValue (b : Background) (j : Fin 3) : ℝ → ℝ³ :=
  ![b.c,b.e₁,b.e₂] j

private def bgRate (b : Background) (j : Fin 3) : ℝ → ℝ³ :=
  ![b.c',b.e₁',b.e₂'] j

private def bgOrder (i : ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then i+1 else i

omit [Fact (0 < L)] in
private theorem bgValue_smooth (hb : IsBackgroundPath L T R a δ 𝔠 b) (j : Fin 3) :
    ContDiffOn ℝ ∞ (uncurry fun s t ↦ bgValue (b t) j s) (univ ×ˢ Icc 0 T) := by
  fin_cases j
  · exact hb.smooth.fst
  · exact hb.smooth.snd.fst
  · exact hb.smooth.snd.snd

omit [Fact (0 < L)] in
private theorem bgValue_periodic (hb : IsBackgroundPath L T R a δ 𝔠 b) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Periodic (bgValue (b t) j) L := by
  have h := (hb.slice t ht).1.loop
  fin_cases j
  · exact h.periodic
  · exact h.periodic_fst
  · exact h.periodic_snd

omit [Fact (0 < L)] in
private theorem bgRate_derivWithin (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (j : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    derivWithin (fun τ ↦ bgValue (b τ) j s) (Icc 0 T) t = bgRate (b t) j s := by
  have hU := uniqueDiffOn_Icc hT _ ht
  let P : Fin 3 → ((ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³) := ![ContinuousLinearMap.fst ℝ _ _,
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _),
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)]
  have h := (P j).hasFDerivAt.comp_hasDerivWithinAt t (hb.rate s t ht)
  fin_cases j
  · exact h.derivWithin hU
  · exact h.derivWithin hU
  · exact h.derivWithin hU

private theorem bgJet_read (b : Background) (i : Fin 11) (j : Fin 3) (s : ℝ) :
    (backgroundJet b δ 𝔠 s).1 i ⟨j.val,by omega⟩ =
      iteratedDeriv (bgOrder i.val j) (bgValue b j) s := by
  fin_cases j
  · exact (congrFun iteratedDeriv_succ' s).symm
  · rfl
  · rfl

private theorem geometryRate_read (b : Background) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ)
    (i : Fin 11) (j : Fin 3) (h : i.val < 4) (s t : ℝ) :
    (geometryRate (linearJet T δ 𝔠 (fun _ ↦ b) f β t s)).2.1 i ⟨j.val,by omega⟩ =
      iteratedDeriv (bgOrder i.val j) (bgRate b j) s := by
  simp only [geometryRate,linearJet,dite_eq_left h]
  fin_cases j <;> rfl

omit [Fact (0 < L)] in
private theorem geometryRate_joint (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ geometryRate (linearJet T δ 𝔠 b f β p.2 p.1))
      (univ ×ˢ Icc 0 T) := by
  have hβ : ContDiffOn ℝ ∞ β (Icc 0 T) :=
    hf.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun t ht ↦ show ((0 : ℝ),t) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)
  have hβ' := hβ.derivWithin (m := ∞) (uniqueDiffOn_Icc hT) (by simp)
  have hβ'' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ derivWithin β (Icc 0 T) p.2) (univ ×ˢ Icc 0 T) :=
    hβ'.comp contDiff_snd.contDiffOn fun _ h ↦ h.2
  refine ((contDiffOn_pi.mpr fun i ↦ ?_).prodMk hβ'').prodMk
    ((contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_).prodMk contDiffOn_const)
  · by_cases hi : i.val < 4
    · simpa only [geometryRate,linearJet,rateJet,derivs,dite_eq_left hi] using
        spatialSlice_time_rate_contDiffOn hT hf.fst hp i.val
    · simpa only [geometryRate,dite_eq_right hi] using
        (contDiffOn_const (c := (0 : ℝ²)) (s := univ ×ˢ Icc 0 T))
  · by_cases hi : i.val < 4
    · by_cases hj : j.val < 3
      · let k : Fin 3 := ⟨j.val,hj⟩
        refine (spatialSlice_time_rate_contDiffOn hT (bgValue_smooth hb k)
          (fun _ ht ↦ bgValue_periodic hb k ht) (bgOrder i.val k)).congr fun p hp' ↦ ?_
        rw [show (fun s ↦ derivWithin (fun t ↦ bgValue (b t) k s) (Icc 0 T) p.2) = bgRate (b p.2) k
          from funext (bgRate_derivWithin hT hb k hp'.2)]
        exact geometryRate_read (δ := δ) (𝔠 := 𝔠) (T := T) (b p.2) f β i k hi p.1 p.2
      · have hz (p : ℝ × ℝ) : (geometryRate (linearJet T δ 𝔠 b f β p.2 p.1)).2.1 i j = 0 := by
          fin_cases j <;> simp_all [geometryRate]
        exact contDiffOn_const.congr fun p _ ↦ hz p
    · simpa only [geometryRate,dite_eq_right hi] using
        (contDiffOn_const (c := (0 : ℝ³)) (s := univ ×ˢ Icc 0 T))

/-- The spatially truncated geometry is differentiable in the sup norm on the whole time slab. -/
theorem coordinatePathInput_deriv (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let u τ := toCircle L (linearJet T δ 𝔠 b f β τ)
    HasDerivWithinAt (fun τ ↦ coordinatePathInput (u τ)) (coordinatePathRate (u t)) (Icc 0 T) t := by
  intro u
  let v τ := geometryRateCircle (u τ)
  have hv (s τ : ℝ) (hτ : τ ∈ Icc 0 T) : v τ (s : AddCircle L) = geometryRate (linearJet T δ 𝔠 b f β τ s) := by
    have h := linearJet_slice_smooth hT hb hf hp hτ
    change superposition univ geometryRate (u τ) (s : AddCircle L) = _
    rw [superposition_apply geometryRate_smooth.continuous.continuousOn (fun _ ↦ mem_univ _)]
    exact congrArg geometryRate (toCircle_apply h.smooth.continuous h.periodic s)
  have hfβ : ContDiffOn ℝ ∞ β (Icc 0 T) :=
    hf.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun τ hτ ↦ show ((0 : ℝ),τ) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hτ⟩)
  have h : HasDerivWithinAt (fun τ ↦ cutInput 4 (stateBackground L (u τ))) (v t) (Icc 0 T) t := by
    apply hasDerivWithinAt_of_evaluations ht
    · refine ((geometryRate_joint hT hb hf hp).continuousOn.comp continuous_swap.continuousOn ?_).congr ?_
      · exact fun p hp' ↦ ⟨mem_univ _,hp'.1⟩
      · exact fun p hp' ↦ hv p.2 p.1 hp'.1
    · intro s τ hτ
      rw [hv s τ hτ]
      have he (ξ : ℝ) (hξ : ξ ∈ Icc 0 T) :
          cutInput 4 (stateBackground L (u ξ)) (s : AddCircle L) =
            truncateInput 4 (stateJet (f · ξ) (β ξ) s,backgroundJet (b ξ) δ 𝔠 s) := by
        have hs := statePath_slices hf hp hξ
        rw [stateBackground_linearJet hT hb hf hp hξ,cutInput_apply,input_apply L (hb.slice ξ hξ).1 hs.smooth hs.periodic]
      refine HasDerivWithinAt.congr ?_ (fun _ hξ ↦ he _ hξ) (he τ hτ)
      refine ((hasDerivWithinAt_pi.mpr fun i ↦ ?_).prodMk
        ((hfβ τ hτ).differentiableWithinAt (by simp)).hasDerivWithinAt).prodMk
        ((hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_).prodMk
          (hasDerivWithinAt_const τ _ (δ,𝔠)))
      · by_cases hi : i.val < 4
        · simpa only [truncateInput,linearJet,geometryRate,stateJet,rateJet,derivs,dite_eq_left hi,ite_eq_left hi] using
            spatialSlice_time_derivative hT hf.fst hp hτ i.val s
        · simpa only [truncateInput,geometryRate,dite_eq_right hi,ite_eq_right hi] using
            (hasDerivWithinAt_const τ (Icc 0 T) (0 : ℝ²))
      · by_cases hi : i.val < 4
        · by_cases hj : j.val < 3
          · let k : Fin 3 := ⟨j.val,hj⟩
            have h₀ := spatialSlice_time_derivative hT (bgValue_smooth hb k)
              (fun _ hξ ↦ bgValue_periodic hb k hξ) hτ (bgOrder i.val k) s
            rw [show (fun s ↦ derivWithin (fun ξ ↦ bgValue (b ξ) k s) (Icc 0 T) τ) = bgRate (b τ) k
              from funext (bgRate_derivWithin hT hb k hτ)] at h₀
            change HasDerivWithinAt (fun x ↦ (if i.val < 4 ∧ j.val < 3 then
              (backgroundJet (b x) δ 𝔠 s).1 i j else 0))
              ((geometryRate (linearJet T δ 𝔠 b f β τ s)).2.1 i j) (Icc 0 T) τ
            have hvv : (geometryRate (linearJet T δ 𝔠 b f β τ s)).2.1 i j =
                iteratedDeriv (bgOrder i.val k) (bgRate (b τ) k) s :=
              geometryRate_read (b τ) f β i k hi s τ
            rw [hvv]
            have huv (ξ : ℝ) : (backgroundJet (b ξ) δ 𝔠 s).1 i j =
              iteratedDeriv (bgOrder i.val k) (bgValue (b ξ) k) s := bgJet_read _ i k s
            simp_rw [ite_eq_left (And.intro hi hj),huv]
            exact h₀
          · have hz : (geometryRate (linearJet T δ 𝔠 b f β τ s)).2.1 i j = 0 := by
              fin_cases j <;> simp_all [geometryRate]
            change HasDerivWithinAt (fun x ↦ (if i.val < 4 ∧ j.val < 3 then
              (backgroundJet (b x) δ 𝔠 s).1 i j else 0))
              ((geometryRate (linearJet T δ 𝔠 b f β τ s)).2.1 i j) (Icc 0 T) τ
            rw [hz]
            simpa only [ite_eq_right (not_and_of_not_right _ hj)] using
              hasDerivWithinAt_const τ (Icc 0 T) (0 : ℝ³)
        · simpa only [truncateInput,geometryRate,dite_eq_right hi,ite_eq_right (not_and_of_not_left _ hi)] using
            (hasDerivWithinAt_const τ (Icc 0 T) (0 : ℝ³))
  have h' := (coordinateInputCLM (L := L)).hasFDerivAt.comp_hasDerivWithinAt t h
  simpa only [Function.comp_def,coordinateInputCLM_apply,coordinateInput_cut,coordinatePathInput,coordinatePathRate,v] using h'

end GPFilament.Coordinate
