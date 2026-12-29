/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coordinates
public import GPFilament.Curve.CurveMapField

/-! # The linear equation's jets as a graded path -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.PathMatrices

open CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {L T : ℝ}

abbrev JetModel := EuclideanModel LinearJet

def jetModel : LinearJet ≃L[ℝ] JetModel := euclideanModel _

def jetBaseSlot : Input →L[ℝ] JetModel :=
  jetModel.toContinuousLinearMap.comp ((ContinuousLinearMap.inl ℝ RawInput RateJet).comp
    inputModel.symm.toContinuousLinearMap)

def rateSlot (i : Fin 5) : StateValue →L[ℝ] JetModel :=
  jetModel.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ RawInput RateJet).comp
    ((ContinuousLinearMap.inl ℝ (Fin 5 → ℝ²) ℝ).comp
      ((LinearMap.single ℝ (fun _ : Fin 5 ↦ ℝ²) i).toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap))))

def meanRateSlot : StateValue →L[ℝ] JetModel :=
  jetModel.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ RawInput RateJet).comp
    ((ContinuousLinearMap.inr ℝ (Fin 5 → ℝ²) ℝ).comp (EuclideanSpace.proj 2)))

private theorem rateSlot_decode (i : Fin 5) (x : StateValue) :
    jetModel.symm (rateSlot i x) = (0,Pi.single i (split x).1,0) := by
  simp only [rateSlot,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem meanRateSlot_decode (x : StateValue) :
    jetModel.symm (meanRateSlot x) = (0,0,x 2) := by
  simp only [meanRateSlot,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

def timeGraph (hT : 0 < T) (z : graphSpace L T) : graphSpace L T := by
  let y := pathSpace.derivTime hT z.1
  refine ⟨y,fun s s' t ↦ ?_⟩
  let A : StateValue →L[ℝ] ℝ := EuclideanSpace.proj 2
  have H (s : ℝ) : (y : ℝ → ℝ → StateValue) s t 2 =
      derivWithin (fun u ↦ (z.1 : ℝ → ℝ → StateValue) s u 2) (Icc 0 T) t := by
    change (mapPath A y : ℝ → ℝ → ℝ) s t = _
    rw [← mapPath_derivTime hT]
    rfl
  rw [H,H,show (fun u ↦ (z.1 : ℝ → ℝ → StateValue) s u 2) =
    (fun u ↦ (z.1 : ℝ → ℝ → StateValue) s' u 2) from funext (z.2 s s')]

private theorem timeGraph_normal (hT : 0 < T) (z : graphSpace L T) (s t : ℝ) :
    graphOf (timeGraph hT z) t s = derivWithin (fun u ↦ graphOf z u s) (Icc 0 T) t := by
  let A := (ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap
  change (mapPath A (pathSpace.derivTime hT z.1) : ℝ → ℝ → ℝ²) s t = _
  rw [← mapPath_derivTime hT]
  rfl

private theorem timeGraph_mean (hT : 0 < T) (z : graphSpace L T) (t : ℝ) :
    meanOf (timeGraph hT z) t = derivWithin (meanOf z) (Icc 0 T) t := by
  let A : StateValue →L[ℝ] ℝ := EuclideanSpace.proj 2
  change (mapPath A (pathSpace.derivTime hT z.1) : ℝ → ℝ → ℝ) 0 t = _
  rw [← mapPath_derivTime hT]
  rfl

def ratePath (hT : 0 < T) (z : graphSpace L T) : pathSpace L T JetModel :=
  (∑ i : Fin 5, mapPath (rateSlot i) (spaceJet hT i.val (timeGraph hT z).1)) +
    mapPath meanRateSlot (timeGraph hT z).1

private theorem ratePath_decode (hT : 0 < T) (z : graphSpace L T) (s t : ℝ) :
    jetModel.symm ((ratePath hT z : ℝ → ℝ → JetModel) s t) =
      (0,rateJet T (fun s t ↦ graphOf z t s) (meanOf z) t s) := by
  simp only [ratePath,Submodule.coe_add,Pi.add_apply,pathSum_apply,mapPath_apply,map_add,map_sum,
    rateSlot_decode,meanRateSlot_decode,normalJet]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · apply Prod.ext
    · funext i
      simp only [Prod.snd_add,Prod.snd_sum,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Finset.sum_apply,
        Pi.single_apply,Pi.zero_apply,add_zero,rateJet,derivs]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left (Eq.refl i)]
        exact congrArg (fun f : ℝ → ℝ² ↦ iteratedDeriv i.val f s) (funext fun x ↦ timeGraph_normal hT z x t)
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · simp only [Prod.snd_add,Prod.snd_sum,Finset.sum_const_zero,zero_add,rateJet,(timeGraph hT z).2 s 0 t]
      exact timeGraph_mean hT z t

private theorem timeGraph_bound (hL : 0 < L) (hT : 0 < T) (m : ℕ) (z : graphSpace L T) :
    pathSeminorm hL hT m (timeGraph hT z).1 ≤ (pathIndices m).card * pathSeminorm hL hT (m+2) z.1 := by
  apply pathNorm_le_of_mixed_bound hT
  intro j q hj t ht
  have H : mixedDeriv T j q ((timeGraph hT z).1 : ℝ → ℝ → StateValue) =
      mixedDeriv T (j+1) q (z.1 : ℝ → ℝ → StateValue) := by
    funext s u
    rw [mixedDeriv_commute hT j q, mixedDeriv_commute hT (j+1) q]
    apply congrArg (fun f : ℝ → StateValue ↦ iteratedDeriv q f s)
    funext x
    change iteratedDerivWithin j (derivWithin ((z.1 : ℝ → ℝ → StateValue) x) (Icc 0 T)) (Icc 0 T) u = _
    rw [iteratedDerivWithin_succ']
  rw [H]
  exact circleL2_mixedDeriv_le_pathNorm hL hT (by omega) z.1 ht

private theorem ratePath_bound (hL : 0 < L) (hT : 0 < T) (m : ℕ) :
    ∃ C ≥ 0, ∀ z : graphSpace L T,
      pathSeminorm hL hT m (ratePath hT z) ≤ C * pathSeminorm hL hT (m+8) z.1 := by
  let K (i : Fin 5) := ‖rateSlot i‖ * (pathIndices m).card * (pathIndices (m+i.val)).card
  let J := ‖meanRateSlot‖ * (pathIndices m).card
  refine ⟨(∑ i : Fin 5, K i)+J,by dsimp [K,J]; positivity,fun z ↦ ?_⟩
  let P := pathSeminorm hL hT m (E := JetModel)
  let Z := pathSeminorm hL hT (m+8) z.1
  have H (i : Fin 5) :
      P (mapPath (rateSlot i) (spaceJet hT i.val (timeGraph hT z).1)) ≤ K i * Z := by
    have H₁ := spaceJet_bound hL hT m i.val (timeGraph hT z).1
    have H₂ := timeGraph_bound hL hT (m+i.val) z
    have H₃ : pathSeminorm hL hT (m+i.val+2) z.1 ≤ Z :=
      (isGraded_path hL hT).mono (by omega) z.1
    refine (mapPath_bound hL hT (rateSlot i) m _).trans
      ((mul_le_mul_of_nonneg_left (H₁.trans (mul_le_mul_of_nonneg_left
        (H₂.trans (mul_le_mul_of_nonneg_left H₃ (Nat.cast_nonneg _))) (Nat.cast_nonneg _)))
        (norm_nonneg _)).trans_eq ?_)
    dsimp only [K]
    ring
  have H' : P (mapPath meanRateSlot (timeGraph hT z).1) ≤ J * Z := by
    have H₁ := timeGraph_bound hL hT m z
    have H₂ : pathSeminorm hL hT (m+2) z.1 ≤ Z := (isGraded_path hL hT).mono (by omega) z.1
    refine (mapPath_bound hL hT meanRateSlot m _).trans
      ((mul_le_mul_of_nonneg_left (H₁.trans (mul_le_mul_of_nonneg_left H₂ (Nat.cast_nonneg _)))
        (norm_nonneg _)).trans_eq ?_)
    dsimp only [J]
    ring
  unfold ratePath
  exact ((map_add_le_add P _ _).trans (add_le_add
    ((seminorm_sum_bound P _ _).trans (Finset.sum_le_sum fun i _ ↦ H i)) H')).trans_eq
      (by rw [add_mul,Finset.sum_mul])

theorem background_zero_params {R 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 δ 𝔠 b) : IsBackgroundPath L T R 𝔞 0 0 b := by
  refine ⟨hb.smooth,fun t ht ↦ ⟨(hb.slice t ht).1,fun s ↦ ?_,(hb.slice t ht).2.2⟩,hb.rate⟩
  have H := (hb.slice t ht).2.1 s
  change ‖((backgroundJet (b t) δ 𝔠 s).1, (0:ℝ), (0:ℝ))‖ < R
  rw [Prod.norm_def,Prod.norm_def,norm_zero,max_self,max_eq_left (norm_nonneg _)]
  exact (le_max_left _ _).trans_lt H

theorem background_parameter_bounds {R 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} (hT : 0 < T)
    (hb : IsBackgroundPath L T R 𝔞 δ 𝔠 b) : |δ| ≤ R ∧ |𝔠| ≤ R := by
  have H := (hb.slice 0 ⟨le_rfl,hT.le⟩).2.1 0
  rw [backgroundJet,Prod.norm_def,Prod.norm_def,max_lt_iff,max_lt_iff] at H
  exact ⟨H.2.1.le,H.2.2.le⟩

/-- Assemble the state, background and rate slots in one Euclidean path. -/
def linearJetPath {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z : graphSpace L T) :
    pathSpace L T JetModel :=
  mapPath jetBaseSlot (inputPath hT hb δ 𝔠 z) + ratePath hT z

theorem linearJetPath_decode {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z : graphSpace L T) (s t : ℝ)
    (ht : t ∈ Icc 0 T) :
    jetModel.symm ((linearJetPath hT hb δ 𝔠 z : ℝ → ℝ → JetModel) s t) =
      linearJet T δ 𝔠 b (fun s t ↦ graphOf z t s) (meanOf z) t s := by
  simp only [linearJetPath,Submodule.coe_add,Pi.add_apply,mapPath_apply,map_add,ratePath_decode,
    jetBaseSlot,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,inputPath_decode hT hb δ 𝔠 z s t ht]
  change ((jetOf z t s,backgroundJet (b t) δ 𝔠 s), (0 : RateJet)) +
    (0,rateJet T (fun s t ↦ graphOf z t s) (meanOf z) t s) = _
  simp [linearJet,jetOf]

set_option maxHeartbeats 600000 in
theorem linearJetPath_bound (hL : 0 < L) (hT : 0 < T) {R 𝔞 : ℝ} {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (m : ℕ) :
    ∃ C ≥ 0, ∀ δ 𝔠, |δ| ≤ R → |𝔠| ≤ R → ∀ z : graphSpace L T,
      pathSeminorm hL hT m (linearJetPath hT hb δ 𝔠 z) ≤ C * (1+pathSeminorm hL hT (m+8) z.1) := by
  obtain ⟨K,hK,hKB⟩ := inputPath_bound hL hT hb 0 m
  obtain ⟨J,hJ,hJB⟩ := ratePath_bound (L := L) hL hT m
  let P := pathSeminorm hL hT m (E := Input)
  let Q := pathSeminorm hL hT m (E := JetModel)
  let M := max R 0 * (P (parameterPath 1 0) + P (parameterPath 0 1))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨‖jetBaseSlot‖*(K+M)+J,by positivity,fun δ 𝔠 hδ h𝔠 z ↦ ?_⟩
  have hP : P (parameterPath δ 𝔠) ≤ M := by
    rw [parameterPath_eq]
    have H := map_add_le_add P (δ • parameterPath (L := L) (T := T) 1 0)
      (𝔠 • parameterPath (L := L) (T := T) 0 1)
    rw [map_smul_eq_mul,map_smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs] at H
    exact H.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (hδ.trans (le_max_left _ _)) (apply_nonneg P _))
      (mul_le_mul_of_nonneg_right (h𝔠.trans (le_max_left _ _)) (apply_nonneg P _))).trans_eq (by dsimp only [M]; rw [mul_add]))
  have hI : inputPath hT hb δ 𝔠 z = inputPath hT hb 0 0 z + parameterPath δ 𝔠 := by
    have hz : parameterPath (L := L) (T := T) 0 0 = 0 := by
      rw [parameterPath_eq,zero_smul,zero_smul,add_zero]
    simp only [inputPath,hz,add_zero]
  let Z := pathSeminorm hL hT (m+8) z.1
  have hZ : 0 ≤ Z := apply_nonneg _ _
  have hB : P (inputPath hT hb δ 𝔠 z) ≤ (K+M)*(1+Z) := by
    rw [hI]
    exact ((map_add_le_add P _ _).trans (add_le_add (hKB 0 ⟨le_rfl,zero_le_one⟩ 0 (by simp) z) hP)).trans
      (by nlinarith only [mul_nonneg hM hZ])
  unfold linearJetPath
  calc
    _ ≤ Q (mapPath jetBaseSlot (inputPath hT hb δ 𝔠 z)) + Q (ratePath hT z) := map_add_le_add Q _ _
    _ ≤ ‖jetBaseSlot‖*((K+M)*(1+Z)) + J*Z :=
      add_le_add ((mapPath_bound hL hT jetBaseSlot m _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))) (hJB z)
    _ ≤ _ := by nlinarith only [hJ]

end GPFilament.PathMatrices

end
