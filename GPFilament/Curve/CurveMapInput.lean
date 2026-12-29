/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapPaths

/-! # The finite-dimensional inputs of the reduced field as paths -/

@[expose] public noncomputable section

open Set Filter Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ}

abbrev RawInput := StateJet × BackgroundJet

abbrev Input := EuclideanModel RawInput

def inputModel : RawInput ≃L[ℝ] Input := euclideanModel _

theorem seminorm_sum_bound {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Type*} (P : Seminorm ℝ X) (s : Finset ι) (v : ι → X) :
    P (∑ i ∈ s, v i) ≤ ∑ i ∈ s, P (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add P _ _).trans (add_le_add le_rfl ih)

theorem pathSum_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (I : Finset ι) (f : ι → pathSpace L T E) (s t : ℝ) :
    ((∑ i ∈ I, f i : pathSpace L T E) : ℝ → ℝ → E) s t =
      ∑ i ∈ I, (f i : ℝ → ℝ → E) s t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi hI =>
    simp only [Finset.sum_insert hi]
    change (f i : ℝ → ℝ → E) s t + ((∑ i ∈ I, f i : pathSpace L T E) : ℝ → ℝ → E) s t = _
    rw [hI]

def stateSlot (i : Fin 9) : StateValue →L[ℝ] Input :=
  inputModel.toContinuousLinearMap.comp ((ContinuousLinearMap.inl ℝ StateJet BackgroundJet).comp
    ((ContinuousLinearMap.inl ℝ (Fin 9 → ℝ²) ℝ).comp
      ((LinearMap.single ℝ (fun _ : Fin 9 ↦ ℝ²) i).toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap))))

def meanSlot : StateValue →L[ℝ] Input :=
  inputModel.toContinuousLinearMap.comp ((ContinuousLinearMap.inl ℝ StateJet BackgroundJet).comp
    ((ContinuousLinearMap.inr ℝ (Fin 9 → ℝ²) ℝ).comp (EuclideanSpace.proj 2)))

private theorem stateSlot_decode (i : Fin 9) (x : StateValue) :
    inputModel.symm (stateSlot i x) = ((Pi.single i (split x).1,0),0) := by
  simp only [stateSlot,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem meanSlot_decode (x : StateValue) :
    inputModel.symm (meanSlot x) = ((0,x 2),0) := by
  simp only [meanSlot,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- State jets are linear functions of the graph path. -/
def directionPath (hT : 0 < T) : graphSpace L T →ₗ[ℝ] pathSpace L T Input :=
  (∑ i : Fin 9, (mapPath (stateSlot i)).comp
    ((spaceJet hT i.val).comp (graphSpace L T).subtype)) +
  (mapPath meanSlot).comp (graphSpace L T).subtype

theorem normalJet (hT : 0 < T) (z : graphSpace L T) (q : ℕ) (s t : ℝ) :
    (split ((spaceJet hT q z.1 : ℝ → ℝ → StateValue) s t)).1 =
      iteratedDeriv q (graphOf z t) s := by
  let A : StateValue →L[ℝ] ℝ² :=
    (ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap
  have e : mapPath A (spaceJet hT q z.1) = spaceJet hT q (mapPath A z.1) := by
    apply Subtype.ext
    funext s t
    exact (mixedDeriv_mapPath hT A 0 q z.1 s t).symm
  have h := congrArg (fun f : pathSpace L T ℝ² ↦ (f : ℝ → ℝ → ℝ²) s t) e
  change A ((spaceJet hT q z.1 : ℝ → ℝ → StateValue) s t) =
    iteratedDeriv q (fun s ↦ A ((z.1 : ℝ → ℝ → StateValue) s t)) s
  simpa only [mapPath_apply,spaceJet_apply] using h

theorem directionPath_decode (hT : 0 < T) (z : graphSpace L T) (s t : ℝ) :
    inputModel.symm ((directionPath hT z : ℝ → ℝ → Input) s t) = (jetOf z t s,0) := by
  simp only [directionPath,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    Submodule.coe_add,Pi.add_apply,pathSum_apply,mapPath_apply,map_add,map_sum,stateSlot_decode,meanSlot_decode,normalJet]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply,jetOf,stateJet,derivs]
    · simp [Prod.fst_sum,Prod.snd_sum,jetOf,stateJet,meanOf,z.2 s 0 t]
  · simp [Prod.snd_sum]

/-- Every state jet loses at most eight spatial derivatives. -/
theorem directionPath_bound (hL : 0 < L) (hT : 0 < T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : graphSpace L T,
      pathSeminorm hL hT m (directionPath hT z) ≤ C * pathSeminorm hL hT (m+8) z.1 := by
  let C := (∑ i : Fin 9, ‖stateSlot i‖ * (pathIndices m).card) + ‖meanSlot‖
  refine ⟨C, by dsimp [C]; positivity, fun z ↦ ?_⟩
  let N := pathSeminorm hL hT m (E := Input)
  let W := pathSeminorm hL hT (m+8) z.1
  have H (i : Fin 9) :
      N (mapPath (stateSlot i) (spaceJet hT i.val z.1)) ≤
        (‖stateSlot i‖ * (pathIndices m).card) * W := by
    have h := (spaceJet_bound hL hT m i.val z.1).trans
      (mul_le_mul_of_nonneg_left ((isGraded_path hL hT).mono (by omega : m+i.val ≤ m+8) z.1)
        (Nat.cast_nonneg _))
    exact (mapPath_bound hL hT (stateSlot i) m _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring))
  have J : N (mapPath meanSlot z.1) ≤ ‖meanSlot‖ * W :=
    (mapPath_bound hL hT meanSlot m _).trans
      (mul_le_mul_of_nonneg_left ((isGraded_path hL hT).mono (by omega : m ≤ m+8) z.1) (norm_nonneg _))
  simp only [directionPath,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply]
  change N ((∑ i : Fin 9, mapPath (stateSlot i) (spaceJet hT i.val z.1)) + mapPath meanSlot z.1) ≤ C*W
  apply (map_add_le_add N _ _).trans
  apply (add_le_add ((seminorm_sum_bound N _ _).trans (Finset.sum_le_sum fun i _ ↦ H i)) J).trans_eq
  simp only [C,add_mul,Finset.sum_mul]

/-- The six background curves whose derivatives enter the field. -/
def backgroundComponents (b : ℝ → Background) (s t : ℝ) : Fin 6 → ℝ³ :=
  ![deriv (b t).c s,(b t).e₁ s,(b t).e₂ s,(b t).c' s,(b t).e₁' s,(b t).e₂' s]

/-- The rates in the background are smooth because they agree with the time derivatives on the slab. -/
theorem backgroundComponents_smooth {R 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background}
    (hT : 0 < T) (hb : IsBackgroundPath L T R 𝔞 δ 𝔠 b) (j : Fin 6) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ backgroundComponents b p.1 p.2 j) (timeSlab T) := by
  let c (s t : ℝ) := (b t).c s
  let e (s t : ℝ) := (b t).e₁ s
  let f (s t : ℝ) := (b t).e₂ s
  have hc : ContDiffOn ℝ ∞ (uncurry c) (timeSlab T) := hb.smooth.fst
  have he : ContDiffOn ℝ ∞ (uncurry e) (timeSlab T) := hb.smooth.snd.fst
  have hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T) := hb.smooth.snd.snd
  fin_cases j
  · exact contDiffOn_deriv hT hc
  · exact he
  · exact hf
  · refine (contDiffOn_derivWithin hT hc).congr ?_
    intro ⟨s,t⟩ ht
    exact (((ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³)).hasFDerivAt.comp_hasDerivWithinAt t
      (hb.rate s t ht.2)).derivWithin (uniqueDiffOn_Icc hT t ht.2)).symm
  · refine (contDiffOn_derivWithin hT he).congr ?_
    intro ⟨s,t⟩ ht
    let A := (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))
    exact ((A.hasFDerivAt.comp_hasDerivWithinAt t (hb.rate s t ht.2)).derivWithin (uniqueDiffOn_Icc hT t ht.2)).symm
  · refine (contDiffOn_derivWithin hT hf).congr ?_
    intro ⟨s,t⟩ ht
    let A := (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))
    exact ((A.hasFDerivAt.comp_hasDerivWithinAt t (hb.rate s t ht.2)).derivWithin (uniqueDiffOn_Icc hT t ht.2)).symm

theorem backgroundComponents_periodic {R 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 δ 𝔠 b) (j : Fin 6) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Periodic (fun s ↦ backgroundComponents b s t j) L := by
  have h := (hb.slice t ht).1
  fin_cases j
  · exact (IsSmoothPeriodic.mk h.loop.framed.smooth h.loop.periodic).deriv.periodic
  · exact h.loop.periodic_fst
  · exact h.loop.periodic_snd
  · exact h.c'.periodic
  · exact h.e₁'.periodic
  · exact h.e₂'.periodic

def backgroundSlot (i : Fin 11) (j : Fin 6) : ℝ³ →L[ℝ] Input :=
  inputModel.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ StateJet BackgroundJet).comp
    ((ContinuousLinearMap.inl ℝ (Fin 11 → Fin 6 → ℝ³) (ℝ × ℝ)).comp
      (((LinearMap.single ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) i).comp
        (LinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ³) j)).toContinuousLinearMap)))

private theorem backgroundSlot_decode (i : Fin 11) (j : Fin 6) (v : ℝ³) :
    inputModel.symm (backgroundSlot i j v) = (0,(Pi.single i (Pi.single j v),0,0)) := by
  simp only [backgroundSlot,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

def backgroundPath0 {R 𝔞 δ 𝔠 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 δ 𝔠 b) : pathSpace L T Input :=
  ∑ i : Fin 11, ∑ j : Fin 6, mapPath (backgroundSlot i j) (spaceJet hT i.val
    (cutPath (fun s t ↦ backgroundComponents b s t j) (backgroundComponents_smooth hT hb j)
      (backgroundComponents_periodic hb j)))

def parameterPath (δ 𝔠 : ℝ) : pathSpace L T Input :=
  cutPath (fun _ _ ↦ inputModel (0,(0,δ,𝔠))) contDiffOn_const (fun _ _ _ ↦ rfl)

theorem backgroundPath_decode {R 𝔞 δ₀ 𝔠₀ : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 δ₀ 𝔠₀ b) (δ 𝔠 s t : ℝ) (ht : t ∈ Icc 0 T) :
    inputModel.symm (((backgroundPath0 hT hb + parameterPath δ 𝔠 : pathSpace L T Input) : ℝ → ℝ → Input) s t) =
      (0,backgroundJet (b t) δ 𝔠 s) := by
  have hp : (parameterPath (L := L) (T := T) δ 𝔠 : ℝ → ℝ → Input) s t =
      inputModel (0,(0,δ,𝔠)) := ite_eq_left ht
  have hc (j : Fin 6) : (fun a ↦
      (cutPath (L := L) (T := T) (fun s t ↦ backgroundComponents b s t j)
        (backgroundComponents_smooth hT hb j) (backgroundComponents_periodic hb j) : ℝ → ℝ → ℝ³) a t)
      = fun a ↦ backgroundComponents b a t j := funext fun _ ↦ ite_eq_left ht
  simp only [backgroundPath0,Submodule.coe_add,Pi.add_apply,pathSum_apply,
    mapPath_apply,spaceJet_apply,map_add,map_sum,backgroundSlot_decode,hc,hp,
    ContinuousLinearEquiv.symm_apply_apply]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · apply Prod.ext
    · funext i j
      simp only [Prod.snd_add,Prod.snd_sum,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Finset.sum_apply,
        Pi.single_apply,ite_apply,Pi.zero_apply,add_zero,backgroundJet]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left (Eq.refl i),ite_eq_left (Eq.refl j)]
          fin_cases j <;> rfl
        · intro k _ hki
          simp [Ne.symm hki]
        · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · simp
    · simp [Prod.snd_sum,backgroundJet]

def inputPath {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z : graphSpace L T) :
    pathSpace L T Input :=
  directionPath hT z + backgroundPath0 hT hb + parameterPath δ 𝔠

theorem inputPath_decode {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z : graphSpace L T) (s t : ℝ) (ht : t ∈ Icc 0 T) :
    inputModel.symm ((inputPath hT hb δ 𝔠 z : ℝ → ℝ → Input) s t) =
      (jetOf z t s,backgroundJet (b t) δ 𝔠 s) := by
  rw [inputPath,add_assoc]
  simp only [Submodule.coe_add,Pi.add_apply,map_add,directionPath_decode]
  have H := backgroundPath_decode hT hb δ 𝔠 s t ht
  simp only [Submodule.coe_add,Pi.add_apply] at H
  rw [← map_add,H]
  simp

theorem parameterPath_eq (δ 𝔠 : ℝ) : parameterPath (L := L) (T := T) δ 𝔠 =
    δ • parameterPath 1 0 + 𝔠 • parameterPath 0 1 := by
  apply Subtype.ext
  funext s t
  change (if t ∈ Icc 0 T then inputModel (0,(0,δ,𝔠)) else 0) =
    δ • (if t ∈ Icc 0 T then inputModel (0,(0,1,0)) else 0) +
      𝔠 • (if t ∈ Icc 0 T then inputModel (0,(0,0,1)) else 0)
  by_cases ht : t ∈ Icc 0 T
  · simp only [ite_eq_left ht,← map_smul,← map_add,smul_zero,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero]
    congr 1; simp
  · simp [ht]

set_option maxHeartbeats 800000 in
theorem inputPath_bound (hL : 0 < L) (hT : 0 < T) {R 𝔞 : ℝ} {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (c₀ : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → ∀ z : graphSpace L T,
      pathSeminorm hL hT m (inputPath hT hb δ 𝔠 z) ≤ C * (1 + pathSeminorm hL hT (m+8) z.1) := by
  obtain ⟨A,hA,hdir⟩ := directionPath_bound hL hT m
  let P := pathSeminorm hL hT m (E := Input)
  let B := P (backgroundPath0 hT hb) + P (parameterPath 1 0) + max 0 c₀ * P (parameterPath 0 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A+B,by positivity,fun δ hδ 𝔠 h𝔠 z ↦ ?_⟩
  have hpar := map_add_le_add P (δ • parameterPath (L := L) (T := T) 1 0)
    (𝔠 • parameterPath (L := L) (T := T) 0 1)
  rw [← parameterPath_eq, map_smul_eq_mul,map_smul_eq_mul,Real.norm_of_nonneg hδ.1,Real.norm_eq_abs] at hpar
  have h₁ : δ * P (parameterPath 1 0) ≤ P (parameterPath 1 0) :=
    mul_le_of_le_one_left (apply_nonneg P _) hδ.2
  have h₂ : |𝔠| * P (parameterPath 0 1) ≤ max 0 c₀ * P (parameterPath 0 1) :=
    mul_le_mul_of_nonneg_right (h𝔠.trans (le_max_right _ _)) (apply_nonneg P _)
  have hp := hpar.trans (add_le_add h₁ h₂)
  have hz : 0 ≤ pathSeminorm hL hT (m+8) z.1 := apply_nonneg _ _
  let Z := pathSeminorm hL hT (m+8) z.1
  have hb' : P (backgroundPath0 hT hb + parameterPath δ 𝔠) ≤ B := by
    change _ ≤ (P (backgroundPath0 hT hb) + P (parameterPath 1 0)) +
      max 0 c₀ * P (parameterPath 0 1)
    rw [add_assoc]
    exact (map_add_le_add P _ _).trans (add_le_add le_rfl hp)
  change P (directionPath hT z + backgroundPath0 hT hb + parameterPath δ 𝔠) ≤ (A+B)*(1+Z)
  rw [add_assoc]
  calc
    _ ≤ P (directionPath hT z) + P (backgroundPath0 hT hb + parameterPath δ 𝔠) :=
      map_add_le_add P _ _
    _ ≤ A*Z + B := add_le_add (hdir z) hb'
    _ ≤ (A+B)*(1+Z) := by
      calc
        _ ≤ A*Z + B + (A+B*Z) := le_add_of_nonneg_right
          (add_nonneg hA (mul_nonneg hB hz))
        _ = _ := by ring

/-- A ball in the lowest grade lies inside the strict chart bounds, with room for perturbations. -/
theorem graph_small (hL : 0 < L) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, r ≤ 1 ∧ ∀ z : graphSpace L T, graphSeminorm hL hT 0 z ≤ 2*r →
      ∀ t, (∀ s, ∀ q ≤ 3, ‖iteratedDeriv q (graphOf z t) s‖ < ρ) ∧ |meanOf z t| < ρ := by
  obtain ⟨C,hC,H⟩ := norm_mixedDeriv_le_pathNorm (E := StateValue) hL hT
  let A : StateValue →L[ℝ] ℝ² :=
    (ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap
  let P : StateValue →L[ℝ] ℝ := EuclideanSpace.proj 2
  let K := (1 + ‖A‖ + ‖P‖) * C
  have hK : 0 < K := by dsimp [K]; positivity
  let r := min 1 (ρ/(4*K))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hρ (by positivity))
  have hrK : K*(2*r) < ρ := by
    have H := (le_div_iff₀ (show 0 < 4*K by positivity)).mp (min_le_right 1 (ρ/(4*K)))
    change r*(4*K) ≤ ρ at H
    nlinarith
  have hh (z : graphSpace L T) (hz : graphSeminorm hL hT 0 z ≤ 2*r) (q : ℕ) (hq : q ≤ 3) (s t : ℝ) :
      ‖(spaceJet hT q z.1 : ℝ → ℝ → StateValue) s t‖ ≤ C * (2*r) := by
    have Hq := H 0 q z.1 s t
    simp only [mul_zero,zero_add] at Hq
    exact Hq.trans (mul_le_mul_of_nonneg_left
      (((isGraded_path hL hT).mono (by omega : q+1 ≤ 40) z.1).trans hz) hC.le)
  refine ⟨r,hr,min_le_left _ _,fun z hz t ↦ ⟨?_,?_⟩⟩
  · intro s q hq
    rw [← normalJet hT z q s t]
    change ‖A ((spaceJet hT q z.1 : ℝ → ℝ → StateValue) s t)‖ < ρ
    apply (A.le_opNorm _).trans_lt
    apply (mul_le_mul_of_nonneg_left (hh z hz q hq s t) (norm_nonneg A)).trans_lt
    apply LE.le.trans_lt _ hrK
    dsimp [K]
    nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg P) hC.le) hr.le,mul_nonneg hC.le hr.le]
  · change ‖P ((spaceJet hT 0 z.1 : ℝ → ℝ → StateValue) 0 t)‖ < ρ
    apply (P.le_opNorm _).trans_lt
    apply (mul_le_mul_of_nonneg_left (hh z hz 0 (by decide) 0 t) (norm_nonneg P)).trans_lt
    apply LE.le.trans_lt _ hrK
    dsimp [K]
    nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg A) hC.le) hr.le,mul_nonneg hC.le hr.le]

end GPFilament.CurveMap

end
