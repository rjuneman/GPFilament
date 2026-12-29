/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ParamJetCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Mixed parameter and time derivatives in the residual estimates -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace GPFilament.StageResidualFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint smoothness with an arbitrary normed vector space as codomain. -/
def Smooth (V : Set P) (T : ℝ) (f : P → ℝ³ → ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (V ×ˢ slab T)

/-- A parameter jet evaluated in a tuple of fixed directions. -/
def jet (V : Set P) (f : P → ℝ³ → ℝ → E) (j : ℕ) (v : Fin j → P)
    (p : P) (x : ℝ³) (t : ℝ) : E :=
  iteratedFDerivWithin ℝ j (fun q ↦ f q x t) V p v

/-- The within-time derivative with values in a real normed vector space. -/
def rate (T : ℝ) (f : ℝ³ → ℝ → E) (x : ℝ³) (t : ℝ) : E :=
  derivWithin (f x) (Icc 0 T) t

variable {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E}

/-- Fixing the parameter in a smooth slab family gives a smooth field on the slab. -/
theorem Smooth.slice (hf : Smooth V T f) {p : P} (hp : p ∈ V) :
    ContDiffOn ℝ ∞ (uncurry (f p)) (slab T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨hp,hx⟩)

/-- Fixing a space-time point in the slab gives a smooth function of the parameter. -/
theorem Smooth.parameter (hf : Smooth V T f) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (fun p ↦ f p x t) V :=
  hf.comp (f := fun p : P ↦ (p,x,t))
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp ↦ ⟨hp,mem_univ _,ht⟩)

/-- Parameter jets are the joint derivative tensor evaluated on the parameter directions. -/
theorem jet_eq_joint (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V f j v p x t =
      iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
        (V ×ˢ slab T) (p,x,t) (fun i ↦ (v i,0,0)) := by
  have hS : UniqueDiffOn ℝ (V ×ˢ slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have h := affine_iterated (f := fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
    (n := j) (freezeRight (H := P) (x,t)) hS hV
    (fun q hq ↦ ⟨hq,mem_univ _,ht⟩) hp (hf.of_le (by simp))
  exact congrArg (fun A : P [×j]→L[ℝ] E ↦ A v) h

/-- A fixed evaluation of the parameter jet is smooth jointly on the slab. -/
theorem Smooth.jet (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (j : ℕ) (v : Fin j → P) :
    Smooth V T (jet V f j v) := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let L : ((P × ℝ³ × ℝ) [×j]→L[ℝ] E) →L[ℝ] E :=
    ContinuousMultilinearMap.apply ℝ _ E (fun i ↦ (v i,0,0))
  have hS : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have h : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ j F S) S :=
    iterated_smooth hS hf j
  exact (L.contDiff.comp_contDiffOn h).congr (fun z hz ↦ jet_eq_joint hf hV hT j v hz.1 z.2.1 hz.2.2)

/-- Differentiating a fixed parameter jet appends a direction at the front of the tuple. -/
theorem jet_succ (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (j : ℕ) (v : Fin j → P) (h : P) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V f (j+1) (Fin.cons h v) p x t =
      fderivWithin ℝ (fun q ↦ jet V f j v q x t) V p h := by
  have hd := (hf.parameter x ht).differentiableOn_iteratedFDerivWithin
    (show (j : ℕ∞ω) < ∞ by simp) hV p hp
  unfold jet
  rw [iteratedFDerivWithin_succ_apply_left,Fin.cons_zero,Fin.tail_cons,
    fderivWithin_continuousMultilinear_apply_const_apply (hV p hp) hd]

private def slabDirection (V : Set P) (T : ℝ) (f : P → ℝ³ → ℝ → E)
    (w : P × ℝ³ × ℝ) (p : P) (x : ℝ³) (t : ℝ) : E :=
  fderivWithin ℝ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (V ×ˢ slab T) (p,x,t) w

private theorem slabDirection_smooth (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (w : P × ℝ³ × ℝ) : Smooth V T (slabDirection V T f w) := by
  have hS : UniqueDiffOn ℝ (V ×ˢ slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  exact (hf.fderivWithin hS (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

private theorem parameterDirection_eq (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (h : P) :
    fderivWithin ℝ (fun q ↦ f q x t) V p h = slabDirection V T f (h,0,0) p x t := by
  have hS : UniqueDiffOn ℝ (V ×ˢ slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hJ := jet_eq_joint hf hV hT 1 ![h] hp x ht
  unfold jet at hJ
  rw [iteratedFDerivWithin_one_apply (hV p hp),
    iteratedFDerivWithin_one_apply (hS (p,x,t) ⟨hp,mem_univ _,ht⟩)] at hJ
  exact hJ

private theorem rate_eq_direction (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (f p) x t = slabDirection V T f (0,0,1) p x t := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let L := (freezeLeft (J := ℝ³ × ℝ) p).comp (freezeLeft (J := ℝ) x)
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod hI)
  have h := affine_iterated (f := F) (n := 1) L hS hI (fun s hs ↦ ⟨hp,mem_univ _,hs⟩) ht
    (hf.of_le (by simp))
  have he := congrArg (fun A : ℝ [×1]→L[ℝ] E ↦ A ![1]) h
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDerivWithin_one_apply (hI t ht)] at he
  have hdir : (fun i => L.contLinear (![1] i)) = fun _ : Fin 1 ↦ (0,0,1) := by
    funext i
    fin_cases i
    rfl
  rw [hdir] at he
  change fderivWithin ℝ (f p x) (Icc 0 T) t 1 =
    iteratedFDerivWithin ℝ 1 F S (p,x,t) (fun _ ↦ (0,0,1)) at he
  rw [iteratedFDerivWithin_one_apply (hS (p,x,t) ⟨hp,mem_univ _,ht⟩)] at he
  exact he

/-- Taking the time derivative of a smooth family preserves joint smoothness on the slab. -/
theorem Smooth.rate (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) : Smooth V T (fun p ↦ rate T (f p)) :=
  (slabDirection_smooth hf hV hT (0,0,1)).congr (fun z hz ↦ rate_eq_direction hf hV hT hz.1 z.2.1 hz.2.2)

private theorem slabDirection_comm (hf : Smooth V T f) (hV : IsOpen V) (hT : 0 < T)
    (u w : P × ℝ³ × ℝ) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabDirection V T (slabDirection V T f w) u p x t =
      slabDirection V T (slabDirection V T f u) w p x t := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let z : P × ℝ³ × ℝ := (p,x,t)
  have hz : z ∈ S := ⟨hp,mem_univ _,ht⟩
  have hS : UniqueDiffOn ℝ S := hV.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hz' : z ∈ closure (interior S) := by
    change z ∈ closure (interior (V ×ˢ (univ ×ˢ Icc 0 T : Set (ℝ³ × ℝ))))
    rw [interior_prod_eq,interior_prod_eq,hV.interior_eq,interior_univ,
      closure_prod_eq,closure_prod_eq,closure_univ,closure_interior_Icc hT.ne'.symm]
    exact ⟨subset_closure hp,mem_univ _,ht⟩
  have htaylor : ContDiffWithinAt ℝ ∞ F S z := hf z hz
  have hsymm := htaylor.isSymmSndFDerivWithinAt (by simp) hS hz' hz
  have hd := ((hf.fderivWithin hS (by simp : (∞ : ℕ∞ω)+1 ≤ ∞) z hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  change HasFDerivWithinAt (fderivWithin ℝ F S) (fderivWithin ℝ (fderivWithin ℝ F S) S z) S z at hd
  have he (v : P × ℝ³ × ℝ) :=
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasFDerivWithinAt z hd).fderivWithin (hS z hz)
  change fderivWithin ℝ ((ContinuousLinearMap.apply ℝ E w) ∘ fderivWithin ℝ F S) S z u =
    fderivWithin ℝ ((ContinuousLinearMap.apply ℝ E u) ∘ fderivWithin ℝ F S) S z w
  rw [he w,he u]
  exact hsymm u w

private theorem parameter_rate_comm (hf : Smooth V T f) (hV : IsOpen V) (hT : 0 < T)
    {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (h : P) :
    fderivWithin ℝ (fun q ↦ rate T (f q) x t) V p h =
      rate T (fun x s ↦ fderivWithin ℝ (fun q ↦ f q x s) V p h) x t := by
  let Ft := slabDirection V T f (0,0,1)
  let Fp := slabDirection V T f (h,0,0)
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hTime : EqOn (fun q ↦ rate T (f q) x t) (fun q ↦ Ft q x t) V :=
    fun q hq ↦ rate_eq_direction hf hu hT hq x ht
  have hParam : EqOn (fun s ↦ fderivWithin ℝ (fun q ↦ f q x s) V p h) (Fp p x) (Icc 0 T) :=
    fun _ hs ↦ parameterDirection_eq hf hu hT hp x hs h
  rw [fderivWithin_congr hTime (hTime hp)]
  rw [show rate T (fun x s ↦ fderivWithin ℝ (fun q ↦ f q x s) V p h) x t =
    rate T (Fp p) x t from derivWithin_congr hParam (hParam ht)]
  rw [parameterDirection_eq (slabDirection_smooth hf hu hT (0,0,1)) hu hT hp x ht h,
    rate_eq_direction (slabDirection_smooth hf hu hT (h,0,0)) hu hT hp x ht]
  exact slabDirection_comm hf hV hT (h,0,0) (0,0,1) hp x ht

/-- Parameter jets commute with the within time derivative, including at the endpoints. -/
theorem jet_rate (hf : Smooth V T f) (hV : IsOpen V) (hT : 0 < T)
    (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V (fun a ↦ rate T (f a)) j v p x t = rate T (jet V f j v p) x t := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  induction j generalizing p x t with
  | zero =>
    unfold jet
    simp only [iteratedFDerivWithin_zero_apply]
  | succ j ih =>
    have hF := hf.jet hu hT j (Fin.tail v)
    rw [← Fin.cons_self_tail v,jet_succ (hf.rate hu hT) hu j (Fin.tail v) (v 0) hp x ht]
    have he : EqOn (fun q ↦ jet V (fun a ↦ rate T (f a)) j (Fin.tail v) q x t)
        (fun q ↦ rate T (jet V f j (Fin.tail v) q) x t) V :=
      fun q hq ↦ ih (Fin.tail v) hq x ht
    rw [fderivWithin_congr he (he hp),parameter_rate_comm hF hV hT hp x ht]
    apply derivWithin_congr _ _
    · intro s hs
      exact (jet_succ hf hu j (Fin.tail v) (v 0) hp x hs).symm
    · exact (jet_succ hf hu j (Fin.tail v) (v 0) hp x ht).symm


/-- The family of the within-time derivatives of order `k`. -/
def timeJet (T : ℝ) (k : ℕ) (f : P → ℝ³ → ℝ → E) (p : P) (x : ℝ³) (t : ℝ) : E :=
  iteratedDerivWithin k (f p x) (Icc 0 T) t

theorem Smooth.congr_family {g : P → ℝ³ → ℝ → E} (hf : Smooth V T f)
    (h : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → g p x t = f p x t) : Smooth V T g :=
  ContDiffOn.congr hf (fun z hz ↦ h z.1 hz.1 z.2.1 z.2.2 hz.2.2)

theorem Smooth.timeJet (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (k : ℕ) : Smooth V T (StageResidualFamily.timeJet T k f) := by
  induction k with
  | zero =>
    exact hf.congr_family (fun p _ x t _ ↦ by
      change iteratedDerivWithin 0 (f p x) (Icc 0 T) t = f p x t
      rw [iteratedDerivWithin_zero])
  | succ k ih =>
    exact (ih.rate hV hT).congr_family (fun p _ x t _ ↦ by
      change iteratedDerivWithin (k+1) (f p x) (Icc 0 T) t =
        derivWithin (iteratedDerivWithin k (f p x) (Icc 0 T)) (Icc 0 T) t
      rw [iteratedDerivWithin_succ])

theorem jet_timeJet (hf : Smooth V T f) (hV : IsOpen V) (hT : 0 < T)
    (j k : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V (timeJet T k f) j v p x t = timeJet T k (jet V f j v) p x t := by
  induction k generalizing t with
  | zero =>
    simp only [jet,timeJet,iteratedDerivWithin_zero]
  | succ k ih =>
    unfold timeJet at *
    simp only [iteratedDerivWithin_succ]
    change jet V (fun p ↦ rate T (timeJet T k f p)) j v p x t =
      derivWithin (fun s ↦ iteratedDerivWithin k (jet V f j v p x) (Icc 0 T) s) (Icc 0 T) t
    rw [jet_rate (hf.timeJet hV.uniqueDiffOn hT k) hV hT j v hp x ht]
    exact derivWithin_congr (fun s hs ↦ ih hs) (ih ht)

/-- Taking a unit-direction parameter jet and then a slab derivative costs at most
the norm of the joint derivative of the sum of the two orders. -/
theorem norm_mixed_jet_le (hf : Smooth V T f)
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) (j k : ℕ) (v : Fin j → P) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖iteratedFDerivWithin ℝ k (uncurry (jet V f j v p)) (slab T) (x,t)‖ ≤
      ‖iteratedFDerivWithin ℝ (j+k) (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
        (V ×ˢ slab T) (p,x,t)‖ := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let D := iteratedFDerivWithin ℝ j F S
  let A := freezeLeft (J := ℝ³ × ℝ) p
  let w (i : Fin j) : P × ℝ³ × ℝ := (v i,0,0)
  let L : ((P × ℝ³ × ℝ) [×j]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ E w
  have hu : UniqueDiffOn ℝ (slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hS : UniqueDiffOn ℝ S := hV.prod hu
  have hpt : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have hA : MapsTo A (slab T) S := fun y hy ↦ ⟨hp,hy⟩
  have hAn : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P (ℝ³ × ℝ)
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    have hw : ∀ i, ‖w i‖ ≤ 1 := fun i ↦ by simpa [w,Prod.norm_def] using hv i
    exact (B.le_opNorm w).trans (by
      rw [one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hw i)))
  have he : EqOn (uncurry (jet V f j v p)) (L ∘ D ∘ A) (slab T) :=
    fun y hy ↦ jet_eq_joint hf hV hT j v hp y.1 hy.2
  have hd := iterated_smooth hS hf j
  rw [he.iteratedFDerivWithin k hpt]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ k (D ∘ A) (slab T) (x,t)‖ :=
      (L.norm_iteratedFDerivWithin_comp_left ((hd.comp A.contDiff.contDiffOn hA) _ hpt) hu hpt
        (by simp : (k : ℕ∞ω) ≤ ∞)).trans (mul_le_of_le_one_left (norm_nonneg _) hLn)
    _ ≤ ‖iteratedFDerivWithin ℝ k D S (p,x,t)‖ :=
      (affine_iterated_bound A hS hu hA hpt (hd.of_le (by simp))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hAn))
    _ = _ := norm_iterated_iterated hS ⟨hp,hpt⟩ hf k j

/-- Evaluation of the joint derivative along a spatial direction agrees with the derivative
of the spatial slice. -/
private theorem spatial_direction_eq (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) {p : P} (hp : p ∈ V) (x w : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderiv ℝ (f p · t) x w = slabDirection V T f (0,w,0) p x t := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let L := (freezeLeft (J := ℝ³ × ℝ) p).comp (freezeRight (H := ℝ³) t)
  have hS : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have h := affine_iterated (f := F) (n := 1) L hS uniqueDiffOn_univ
    (fun s _ ↦ ⟨hp,mem_univ _,ht⟩) (mem_univ x) (hf.of_le (by simp))
  have he := congrArg (fun A : ℝ³ [×1]→L[ℝ] E ↦ A ![w]) h
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_one_apply uniqueDiffWithinAt_univ] at he
  have hd : (fun i ↦ L.contLinear (![w] i)) = fun _ : Fin 1 ↦ (0,w,0) := by
    funext i
    fin_cases i
    rfl
  rw [hd] at he
  change _ = iteratedFDerivWithin ℝ 1 F S (p,x,t) (fun _ ↦ (0,w,0)) at he
  rw [iteratedFDerivWithin_one_apply (hS (p,x,t) ⟨hp,mem_univ _,ht⟩)] at he
  rw [fderivWithin_univ] at he
  change fderiv ℝ (F ∘ L) x (![w] 0) = _
  exact he

theorem Smooth.space (hf : Smooth V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (w : ℝ³) : Smooth V T (fun p x t ↦ fderiv ℝ (f p · t) x w) :=
  (slabDirection_smooth hf hV hT (0,w,0)).congr (fun z hz ↦
    spatial_direction_eq hf hV hT hz.1 z.2.1 w hz.2.2)

theorem spatial_jet (hV : UniqueDiffOn ℝ V) (hT : 0 < T) {B : ℝ} {n : ℕ}
    (hf : JetBound (n+1) (V ×ˢ slab T) (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) B)
    {w : ℝ³} (hw : ‖w‖ ≤ 1) :
    JetBound n (V ×ˢ slab T)
      (fun z : P × ℝ³ × ℝ ↦ fderiv ℝ (f z.1 · z.2.2) z.2.1 w) B := by
  let S := V ×ˢ slab T
  let D (z : P × ℝ³ × ℝ) := fderivWithin ℝ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) S z
  let L := ContinuousLinearMap.apply ℝ E ((0,w,0) : P × ℝ³ × ℝ)
  have hu : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hD : JetBound n S D B := by
    refine ⟨hf.nonneg,hf.smooth.fderivWithin hu (by simp),fun j hj z hz ↦ ?_⟩
    rw [norm_iteratedFDerivWithin_fderivWithin hu hz]
    exact hf.bound (j+1) (by omega) z hz
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    refine (A.le_opNorm _).trans ?_
    have hv : ‖((0,w,0) : P × ℝ³ × ℝ)‖ ≤ 1 := by simpa [Prod.norm_def] using hw
    simpa only [one_mul] using mul_le_of_le_one_right (norm_nonneg A) hv
  exact ((hD.clm L hu).mono (mul_le_of_le_one_left hf.nonneg hL)).congr
    (fun z hz ↦ spatial_direction_eq hf.smooth hV hT hz.1 z.2.1 w hz.2.2)

end GPFilament.StageResidualFamily

end
