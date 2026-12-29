/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapSpaces
public import GPFilament.Analysis.Equivariant

/-! # Linear operations and bounds for the path coordinates of the curve map -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {L T : ℝ}

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Extend a smooth periodic family on the time slab by zero. -/
def cutPath (f : ℝ → ℝ → E)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) : pathSpace L T E :=
  ⟨fun s t ↦ if t ∈ Icc 0 T then f s t else 0,
    hf.congr (fun _ hx ↦ ite_eq_left hx.2),
    fun t s ↦ by
      change (if t ∈ Icc 0 T then f (s+L) t else 0) = _
      by_cases ht : t ∈ Icc 0 T
      · exact by simp only [ite_eq_left ht]; exact hp t ht s
      · simp only [ite_eq_right ht],
    fun t ht _ ↦ ite_eq_right ht⟩

@[simp]
theorem cutPath_apply {f : ℝ → ℝ → E} {hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T)}
    {hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L} (s t : ℝ) :
    (cutPath (L := L) (T := T) f hf hp : ℝ → ℝ → E) s t = if t ∈ Icc 0 T then f s t else 0 := rfl

/-- Apply a continuous linear map to each value of a path. -/
def mapPath (A : E →L[ℝ] F) : pathSpace L T E →ₗ[ℝ] pathSpace L T F where
  toFun f := ⟨fun s t ↦ A ((f : ℝ → ℝ → E) s t),
    A.contDiff.comp_contDiffOn (pathSpace.smooth f),
    fun t s ↦ congrArg A (pathSpace.periodic f t s),
    fun _ ht s ↦ (congrArg A (pathSpace.zero_outside f ht s)).trans (map_zero A)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ A.map_add _ _)
  map_smul' a _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ A.map_smul a _)

@[simp]
theorem mapPath_apply (A : E →L[ℝ] F) (f : pathSpace L T E) (s t : ℝ) :
    (mapPath A f : ℝ → ℝ → F) s t = A ((f : ℝ → ℝ → E) s t) := rfl

private theorem mapPath_derivSpace (hT : 0 < T) (A : E →L[ℝ] F) (f : pathSpace L T E) :
    pathSpace.derivSpace hT (mapPath A f) = mapPath A (pathSpace.derivSpace hT f) := by
  apply Subtype.ext
  funext s t
  simp only [pathSpace.derivSpace_apply,mapPath_apply]
  have h := ((pathSpace.smooth_space f t).smooth.differentiable (by simp) s).hasDerivAt
  exact (A.hasFDerivAt.comp_hasDerivAt s h).deriv

theorem mapPath_derivTime (hT : 0 < T) (A : E →L[ℝ] F) (f : pathSpace L T E) :
    pathSpace.derivTime hT (mapPath A f) = mapPath A (pathSpace.derivTime hT f) := by
  apply Subtype.ext
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · simp only [pathSpace.derivTime_apply,mapPath_apply]
    have h := ((pathSpace.smooth_time f s).differentiableOn (by simp) t ht).hasDerivWithinAt
    exact (A.hasFDerivAt.comp_hasDerivWithinAt t h).derivWithin (uniqueDiffOn_Icc hT t ht)
  · rw [pathSpace.zero_outside _ ht s,mapPath_apply,pathSpace.zero_outside _ ht s,map_zero]

theorem mixedDeriv_mapPath (hT : 0 < T) (A : E →L[ℝ] F) (j q : ℕ) (f : pathSpace L T E) (s t : ℝ) :
    mixedDeriv T j q (mapPath A f : ℝ → ℝ → F) s t =
      A (mixedDeriv T j q (f : ℝ → ℝ → E) s t) := by
  have H (q : ℕ) (f : pathSpace L T E) :
      (pathSpace.derivSpace hT)^[q] (mapPath A f) = mapPath A ((pathSpace.derivSpace hT)^[q] f) := by
    induction q with
    | zero => rfl
    | succ q ih => rw [iterate_succ_apply',iterate_succ_apply',ih,mapPath_derivSpace]
  have J (j : ℕ) (f : pathSpace L T E) :
      (pathSpace.derivTime hT)^[j] (mapPath A f) = mapPath A ((pathSpace.derivTime hT)^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih,mapPath_derivTime]
  rw [mixedDeriv_eq_iterate hT,mixedDeriv_eq_iterate hT,H,J,mapPath_apply]

theorem mapPath_bound (hL : 0 < L) (hT : 0 < T) (A : E →L[ℝ] F) (m : ℕ) (f : pathSpace L T E) :
    pathSeminorm hL hT m (mapPath A f) ≤ ‖A‖ * pathSeminorm hL hT m f := by
  simp only [pathSeminorm_apply,pathNorm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have : Nonempty (Icc 0 T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  apply ciSup_le
  intro t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_ciSup (path_mixed_bdd hL hT p.1 p.2 f) t) (norm_nonneg A))
  apply circleL2_le_of_bound hL.le
    (pathSpace.smooth_space ⟨_,mixedDeriv_path hT p.1 p.2 (mapPath A f)⟩ t).smooth.continuous
    (pathSpace.smooth_space ⟨_,mixedDeriv_path hT p.1 p.2 f⟩ t).smooth.continuous (norm_nonneg A)
  intro s
  change ‖mixedDeriv T p.1 p.2 (mapPath A f : ℝ → ℝ → F) s t‖ ≤
    ‖A‖ * ‖mixedDeriv T p.1 p.2 (f : ℝ → ℝ → E) s t‖
  rw [mixedDeriv_mapPath hT]
  exact A.le_opNorm _

def spaceJet (hT : 0 < T) (q : ℕ) : pathSpace L T E →ₗ[ℝ] pathSpace L T E where
  toFun f := ⟨_,mixedDeriv_path hT 0 q f⟩
  map_add' f g := Subtype.ext (mixedDeriv_add hT _ _ f g)
  map_smul' a f := Subtype.ext (mixedDeriv_smul hT _ _ a f)

theorem spaceJet_apply (hT : 0 < T) (q : ℕ) (f : pathSpace L T E) (s t : ℝ) :
    (spaceJet hT q f : ℝ → ℝ → E) s t = iteratedDeriv q ((f : ℝ → ℝ → E) · t) s :=
  rfl

theorem mixedDeriv_spaceJet (hT : 0 < T) (j p q : ℕ) (f : pathSpace L T E) :
    mixedDeriv T j p (spaceJet hT q f : ℝ → ℝ → E) =
      mixedDeriv T j (p+q) (f : ℝ → ℝ → E) := by
  have H : spaceJet hT q f = (pathSpace.derivSpace hT)^[q] f := by
    apply Subtype.ext
    exact mixedDeriv_eq_iterate hT 0 q f
  rw [H,mixedDeriv_eq_iterate hT,mixedDeriv_eq_iterate hT,iterate_add_apply]

theorem spaceJet_bound (hL : 0 < L) (hT : 0 < T) (m q : ℕ) (f : pathSpace L T E) :
    pathSeminorm hL hT m (spaceJet hT q f) ≤ (pathIndices m).card * pathSeminorm hL hT (m+q) f := by
  apply pathNorm_le_of_mixed_bound hT
  intro j p hp t ht
  rw [mixedDeriv_spaceJet hT]
  exact circleL2_mixedDeriv_le_pathNorm hL hT (by omega) f ht

end Linear

/-- Split the normal graph coordinates from the scalar coordinate. -/
def split : StateValue ≃L[ℝ] ℝ² × ℝ :=
  (show StateValue ≃ₗ[ℝ] ℝ² × ℝ from
    { toFun := fun z ↦ (!₂[z 0,z 1],z 2)
      invFun := fun z ↦ !₂[z.1 0,z.1 1,z.2]
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      map_add' := fun x y ↦ by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      map_smul' := fun a x ↦ by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl }).toContinuousLinearEquiv

theorem split_graph (z : graphSpace L T) (s t : ℝ) :
    split ((z.1 : ℝ → ℝ → StateValue) s t) = (graphOf z t s,meanOf z t) := by
  change (graphOf z t s, ((z.1 : ℝ → ℝ → StateValue) s t) 2) = _
  rw [z.2 s 0 t]
  rfl

/-- Finite dimensional normed data viewed in a Euclidean space. -/
abbrev EuclideanModel (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

def euclideanModel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    V ≃L[ℝ] EuclideanModel V :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

/-- Keep the time dependence of a path and evaluate its spatial variable at zero. -/
def anchorPath (v : pathSpace L T StateValue) : pathSpace L T StateValue :=
  ⟨fun _ t ↦ (v : ℝ → ℝ → StateValue) 0 t,
    (pathSpace.smooth v).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx.2⟩),
    fun _ _ ↦ rfl,fun _ ht _ ↦ pathSpace.zero_outside v ht 0⟩

theorem anchorPath_bound (hL : 0 < L) (hT : 0 < T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : pathSpace L T StateValue,
      pathSeminorm hL hT m (anchorPath v) ≤ C * pathSeminorm hL hT (m+1) v := by
  obtain ⟨D,hD,H⟩ := norm_mixedDeriv_le_pathNorm (E := StateValue) hL hT
  let C := (pathIndices m).card * (D*√L)
  refine ⟨C,by dsimp [C]; positivity,fun v ↦ ?_⟩
  let A := pathSeminorm hL hT (m+1) v
  have hA : 0 ≤ A := apply_nonneg _ _
  have hb (j q : ℕ) (hjq : 2*j+q ≤ m) (s t : ℝ) :
      ‖mixedDeriv T j q (anchorPath v : ℝ → ℝ → StateValue) s t‖ ≤ D*A := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h := H j 0 v 0 t
      have hh := (isGraded_path hL hT).mono (by omega : 2*j+0+1 ≤ m+1) v
      exact h.trans (mul_le_mul_of_nonneg_left hh hD.le)
    · have he (t : ℝ) : iteratedDeriv q ((anchorPath v : ℝ → ℝ → StateValue) · t) s = 0 :=
        by
          change iteratedDeriv q (fun _ : ℝ ↦ (v : ℝ → ℝ → StateValue) 0 t) s = 0
          rw [iteratedDeriv_const,ite_eq_right hq.ne']
      unfold mixedDeriv
      rw [funext he]
      simpa using mul_nonneg hD.le hA
  calc
    _ ≤ (pathIndices m).card * (D*A*√L) := by
      apply pathNorm_le_of_mixed_bound hT
      intro j q hjq t ht
      exact circleL2_le_const hL.le
        (pathSpace.smooth_space ⟨_,mixedDeriv_path hT j q (anchorPath v)⟩ t).smooth.continuous
        (mul_nonneg hD.le hA) (fun s _ ↦ hb j q hjq s t)
    _ = _ := by dsimp only [C,A]; ring

def normalProjection : StateValue →L[ℝ] StateValue :=
  split.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.inl ℝ ℝ² ℝ).comp
    ((ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap))

def scalarProjection : StateValue →L[ℝ] StateValue :=
  split.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ ℝ² ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ² ℝ).comp split.toContinuousLinearMap))

/-- Keep the two normal coordinates and replace the scalar coordinate by its value at zero. -/
def graphProject : pathSpace L T StateValue →ₗ[ℝ] graphSpace L T where
  toFun v := ⟨mapPath normalProjection v + mapPath scalarProjection (anchorPath v),
    fun _ _ _ ↦ rfl⟩
  map_add' v w := Subtype.ext (Subtype.ext (funext fun s ↦ funext fun t ↦ by
    change normalProjection (((v+w : pathSpace L T StateValue) : ℝ → ℝ → StateValue) s t) +
      scalarProjection (((v+w : pathSpace L T StateValue) : ℝ → ℝ → StateValue) 0 t) = _
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    change _ = (normalProjection _ + scalarProjection _) + (normalProjection _ + scalarProjection _)
    abel))
  map_smul' a v := Subtype.ext (Subtype.ext (funext fun s ↦ funext fun t ↦ by
    change normalProjection (a • (v : ℝ → ℝ → StateValue) s t) +
      scalarProjection (a • (v : ℝ → ℝ → StateValue) 0 t) =
      a • (normalProjection ((v : ℝ → ℝ → StateValue) s t) +
        scalarProjection ((v : ℝ → ℝ → StateValue) 0 t))
    simp only [map_smul,smul_add]))

theorem graphProject_apply (v : pathSpace L T StateValue) (s t : ℝ) :
    split (((graphProject v).1 : ℝ → ℝ → StateValue) s t) =
      ((split ((v : ℝ → ℝ → StateValue) s t)).1,(v : ℝ → ℝ → StateValue) 0 t 2) := by
  change split (normalProjection ((v : ℝ → ℝ → StateValue) s t) +
    scalarProjection ((v : ℝ → ℝ → StateValue) 0 t)) = _
  rw [map_add]
  simp only [normalProjection,scalarProjection,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  change ((split ((v : ℝ → ℝ → StateValue) s t)).1,0) +
    (0,(v : ℝ → ℝ → StateValue) 0 t 2) = _
  simp

theorem graphProject_eq_of_constant (v : pathSpace L T StateValue)
    (hv : ∀ s t, (v : ℝ → ℝ → StateValue) s t 2 = (v : ℝ → ℝ → StateValue) 0 t 2) :
    (graphProject v).1 = v := by
  apply Subtype.ext
  funext s t
  apply split.injective
  rw [graphProject_apply,← hv s t]
  rfl

theorem graphProject_bound (hL : 0 < L) (hT : 0 < T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : pathSpace L T StateValue,
      pathSeminorm hL hT m (graphProject v).1 ≤ C * pathSeminorm hL hT (m+1) v := by
  obtain ⟨D,hD,H⟩ := anchorPath_bound hL hT m
  refine ⟨‖normalProjection‖ + ‖scalarProjection‖*D, by positivity,fun v ↦ ?_⟩
  change pathSeminorm hL hT m (mapPath normalProjection v + mapPath scalarProjection (anchorPath v)) ≤ _
  apply (map_add_le_add _ _ _).trans
  have h₁ := (mapPath_bound hL hT normalProjection m v).trans
    (mul_le_mul_of_nonneg_left ((isGraded_path hL hT).mono (by omega : m ≤ m+1) v) (norm_nonneg _))
  have h₂ := (mapPath_bound hL hT scalarProjection m (anchorPath v)).trans
    (mul_le_mul_of_nonneg_left (H v) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end GPFilament.CurveMap

end
