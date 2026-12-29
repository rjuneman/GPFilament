/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyPath

/-! # The fixed-base linear solution and its difference equation -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open CurveMap

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

def gain (S : Setup (L := L) hT) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ S.r) :
    graphSpace L T →ₗ[ℝ] graphSpace L T :=
  graphProject.comp ((S.fieldMultilinear 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos]))).toLinearMap 0 0)

def sourceData : graphSpace L T →ₗ[ℝ] Data L T := LinearMap.id.prod 0

def differential (hT : 0 < T) (A : graphSpace L T →ₗ[ℝ] graphSpace L T) :
    graphSpace L T →ₗ[ℝ] Data L T where
  toFun w := linearData (L := L) hT w - sourceData (A w)
  map_add' w v := by rw [map_add,map_add,map_add]; abel
  map_smul' c w := by
    simp only [RingHom.id_apply,map_smul]
    exact (smul_sub c ((linearData (L := L) hT) w) (sourceData (A w))).symm

def pencil (S : Setup (L := L) hT) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ S.r) :
    graphSpace L T →ₗ[ℝ] Data L T :=
  differential hT (gain S hδ h𝔠 hz)

theorem gain_apply (S : Setup (L := L) hT) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ S.r) (w : graphSpace L T) :
    (gain S hδ h𝔠 hz w).1 = S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ![w] := by
  let v : Fin 1 → graphSpace L T := Function.update 0 0 w
  have he : v = ![w] := by funext i; fin_cases i; simp [v]
  change (graphProject (S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) v)).1 = _
  rw [he,graphProject_eq_of_constant _ (S.fieldPath_one_shape hδ h𝔠 hz ![w])]

theorem pencil_eq (S : Setup (L := L) hT) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ S.r) (w : graphSpace L T) :
    pencil S hδ h𝔠 hz w = S.firstDerivative hδ h𝔠 z w := by
  rw [Setup.firstDerivative,dite_eq_left hz]
  change linearData (L := L) hT w - sourceData (gain S hδ h𝔠 hz w) =
    linearData (L := L) hT w - fieldData (S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ![w])
  congr 1
  let v : Fin 1 → graphSpace L T := Function.update 0 0 w
  have he : v = ![w] := by funext i; fin_cases i; simp [v]
  change fieldData (S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) v) = _
  rw [he]

theorem gain_circle (S : Setup (L := L) hT) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ S.r) (w : graphSpace L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    unpackState (circleAt (gain S hδ h𝔠 hz w).1 t) =
      fderiv ℝ S.G (toCircle L fun s ↦ (jetOf z t s,backgroundJet (S.b t) δ 𝔠 s))
        (toCircle L fun s ↦ (jetOf w t s,0)) := by
  rw [gain_apply,S.fieldPath_circle hδ h𝔠 _ _ ht,iteratedFDeriv_one_apply]
  have h := S.fderiv_packState _ (S.closed_subset (S.base_closed hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ht))
    (circleAt (directionPath hT w) t)
  rw [Matrix.cons_val_zero,h,unpackState_packState,S.decode_base δ 𝔠 z ht,directionCircle_decode hT w t]

def IsSolver (D : graphSpace L T →ₗ[ℝ] Data L T) (F : graphSpace L T →ₗ[ℝ] graphSpace L T) : Prop :=
  ∀ f, D (F f) = sourceData f ∧ ∀ w, D w = sourceData f → w = F f

omit [Fact (0 < L)] in
theorem exists_solver {D : graphSpace L T →ₗ[ℝ] Data L T}
    (h : ∀ f : graphSpace L T, ∃ w, D w = sourceData f ∧ ∀ w', D w' = sourceData f → w' = w) :
    ∃ F, IsSolver D F := by
  classical
  let w (f : graphSpace L T) := Classical.choose (h f)
  have he (f : graphSpace L T) := Classical.choose_spec (h f)
  refine ⟨{ toFun := w, map_add' := ?_, map_smul' := ?_ },?_⟩
  · intro f g
    symm
    apply (he (f+g)).2
    rw [map_add,(he f).1,(he g).1,map_add]
  · intro c f
    symm
    apply (he (c • f)).2
    rw [map_smul,(he f).1,map_smul]
    rfl
  · exact he

omit [Fact (0 < L)] in
theorem solver_difference {F₀ F₁ : graphSpace L T →ₗ[ℝ] graphSpace L T}
    {A₀ A₁ : graphSpace L T →ₗ[ℝ] graphSpace L T}
    (h₀ : IsSolver (differential hT A₀) F₀)
    (h₁ : IsSolver (differential hT A₁) F₁) (f : graphSpace L T) :
    F₁ f - F₀ f = F₀ (A₁ (F₁ f)-A₀ (F₁ f)) := by
  apply (h₀ _).2
  have he₀ := (h₀ f).1
  have he₁ := (h₁ f).1
  change linearData (L := L) hT (F₀ f) - sourceData (A₀ (F₀ f)) = sourceData f at he₀
  change linearData (L := L) hT (F₁ f) - sourceData (A₁ (F₁ f)) = sourceData f at he₁
  change linearData (L := L) hT (F₁ f - F₀ f) - sourceData (A₀ (F₁ f - F₀ f)) = _
  simp only [map_sub]
  have H₀ := sub_eq_iff_eq_add.mp he₀
  have H₁ := sub_eq_iff_eq_add.mp he₁
  rw [H₀,H₁]
  abel

omit [Fact (0 < L)] in
theorem solver_run {D : graphSpace L T →ₗ[ℝ] Data L T}
    {F : graphSpace L T →ₗ[ℝ] graphSpace L T} (h : IsSolver D F) {A : graphSpace L T →ₗ[ℝ] graphSpace L T}
    (hD : D = differential hT A) (f : graphSpace L T) :
    graphRate hT (F f) = A (F f)+f ∧ initialTrace (F f) = 0 := by
  have H := (h f).1
  rw [hD] at H
  have H₁ : graphRate hT (F f) - A (F f) = f := congrArg Prod.fst H
  have H₂ : initialTrace (F f) - 0 = 0 := congrArg Prod.snd H
  exact ⟨sub_eq_iff_eq_add'.mp H₁,by simpa only [sub_zero] using H₂⟩

end GPFilament.MotionFamily

end
