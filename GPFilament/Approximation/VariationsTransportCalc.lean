/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyProduct
public import GPFilament.Linear.ResidualReserveJets

/-! # Commutation of the fixed directions used in material derivatives -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Topology

namespace GPFilament.Variations

open PhaseKernel StageResidualFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → E}

/-- A spatial directional derivative of a family, with the time and parameter fixed. -/
def spaceDir (w : ℝ³) (f : P → ℝ³ → ℝ → E) (p : P) (x : ℝ³) (t : ℝ) : E :=
  fderiv ℝ (f p · t) x w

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

theorem jet_spaceDir (hf : Smooth V T f) (hV : IsOpen V) (hT : 0 < T)
    (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x w : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V (spaceDir w f) j v p x t =
      fderiv ℝ (fun y ↦ jet V f j v p y t) x w := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  induction j generalizing p x t with
  | zero => simp only [jet,iteratedFDerivWithin_zero_apply,spaceDir]
  | succ j ih =>
    have hF := hf.jet hu hT j (Fin.tail v)
    let h := v 0
    have hCons : Fin.cons h (Fin.tail v) = v := Fin.cons_self_tail v
    have hSpace : Smooth V T (spaceDir w f) := hf.space hu hT w
    have hJ := jet_succ hSpace hu j (Fin.tail v) h hp x ht
    rw [hCons] at hJ
    rw [hJ]
    have he : EqOn (fun q ↦ jet V (spaceDir w f) j (Fin.tail v) q x t)
        (fun q ↦ fderiv ℝ (fun y ↦ jet V f j (Fin.tail v) q y t) x w) V :=
      fun q hq ↦ ih (Fin.tail v) hq x ht
    rw [fderivWithin_congr he (he hp)]
    change fderivWithin ℝ (fun q ↦ spaceDir w (jet V f j (Fin.tail v)) q x t) V p h =
      fderiv ℝ (fun y ↦ jet V f j.succ v p y t) x w
    have hs : EqOn (fun q ↦ spaceDir w (jet V f j (Fin.tail v)) q x t)
        (fun q ↦ slabDirection V T (jet V f j (Fin.tail v)) (0,w,0) q x t) V :=
      fun q hq ↦ spatial_direction_eq hF hu hT hq x w ht
    have hparam (y : ℝ³) : jet V f j.succ v p y t =
        slabDirection V T (jet V f j (Fin.tail v)) (h,0,0) p y t := by
      have hK := jet_succ hf hu j (Fin.tail v) h hp y ht
      rw [hCons] at hK
      exact hK.trans (parameterDirection_eq hF hu hT hp y ht h)
    rw [fderivWithin_congr hs (hs hp), show (fun y ↦ jet V f j.succ v p y t) = _ from funext hparam,
      parameterDirection_eq (slabDirection_smooth hF hu hT (0,w,0)) hu hT hp x ht h,
      spatial_direction_eq (slabDirection_smooth hF hu hT (h,0,0)) hu hT hp x w ht]
    exact slabDirection_comm hF hV hT (h,0,0) (0,w,0) hp x ht

theorem rate_spaceDir (hf : Smooth V T f) (hV : IsOpen V) (hT : 0 < T)
    {p : P} (hp : p ∈ V) (x w : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (spaceDir w f p) x t = spaceDir w (fun p ↦ rate T (f p)) p x t := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  let Fx := slabDirection V T f (0,w,0)
  let Ft := slabDirection V T f (0,0,1)
  have he : EqOn (spaceDir w f p x) (Fx p x) (Icc 0 T) :=
    fun s hs ↦ spatial_direction_eq hf hu hT hp x w hs
  have he' : (fun y ↦ rate T (f p) y t) = (fun y ↦ Ft p y t) :=
    funext (fun y ↦ rate_eq_direction hf hu hT hp y ht)
  change derivWithin (spaceDir w f p x) (Icc 0 T) t =
    fderiv ℝ (fun y ↦ rate T (f p) y t) x w
  rw [derivWithin_congr he (he ht),he']
  exact (rate_eq_direction (slabDirection_smooth hf hu hT _) hu hT hp x ht).trans
    ((slabDirection_comm hf hV hT (0,0,1) (0,w,0) hp x ht).trans
      (spatial_direction_eq (slabDirection_smooth hf hu hT _) hu hT hp x w ht).symm)

theorem slice_smooth (hf : Smooth V T f) {p : P} (hp : p ∈ V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (fun x ↦ f p x t) :=
  ResidualReserve.smooth_slice ht (hf.slice hp)

/-- A component of the velocity as a complex scalar. -/
def velComponent (a : Fin 3) : ℝ³ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj a)

theorem velComponent_norm (a : Fin 3) : ‖velComponent a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [velComponent,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,one_mul]
  exact PiLp.norm_apply_le (p := 2) x a

local notation "e" a => EuclideanSpace.single (a : Fin 3) (1 : ℝ)

/-- The spatial part of the transport, expanded over the Cartesian coordinates. -/
def adv (Y : P → ℝ³ → ℝ → ℝ³) (F : P → ℝ³ → ℝ → ℂ) (p : P) (x : ℝ³) (t : ℝ) : ℂ :=
  ∑ a : Fin 3, velComponent a (Y p x t) * spaceDir (e a) F p x t

theorem adv_smooth {Y : P → ℝ³ → ℝ → ℝ³} {F : P → ℝ³ → ℝ → ℂ}
    (hV : IsOpen V) (hT : 0 < T) (hY : Smooth V T Y) (hF : Smooth V T F) :
    Smooth V T (adv Y F) :=
  ContDiffOn.sum fun a _ ↦ ((velComponent a).contDiff.comp_contDiffOn hY).mul
    (hF.space hV.uniqueDiffOn hT (e a))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem defect_eq {Y : P → ℝ³ → ℝ → ℝ³} {F : P → ℝ³ → ℝ → ℂ} (p : P) (x : ℝ³) (t : ℝ) :
    backgroundDefect T (F p) (Y p) 0 x t =
      rate T (F p) x t + adv Y F p x t := by
  let E := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : (∑ a : Fin 3, (Y p x t) a • e a) = Y p x t := by
    simpa only [E,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using E.sum_repr (Y p x t)
  let D := fderiv ℝ (F p · t) x
  have he : D (Y p x t) = ∑ a : Fin 3, velComponent a (Y p x t) * D (e a) := by
    calc
      _ = D (∑ a : Fin 3, (Y p x t) a • e a) := congrArg D hb.symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_smul]
        rfl
  change rate T (F p) x t + D (Y p x t) - Complex.I * ((0 : ℝ) : ℂ) * F p x t = _
  rw [he,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero]
  rfl

theorem rate_adv {Y : P → ℝ³ → ℝ → ℝ³} {F : P → ℝ³ → ℝ → ℂ}
    (hV : IsOpen V) (hT : 0 < T) (hY : Smooth V T Y) (hF : Smooth V T F)
    {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (adv Y F p) x t =
      adv (fun q ↦ rate T (Y q)) F p x t + adv Y (fun q ↦ rate T (F q)) p x t := by
  have hdiff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {f' : P → ℝ³ → ℝ → E'} (hf' : Smooth V T f') :
      DifferentiableWithinAt ℝ (f' p x) (Icc 0 T) t := by
    have H := (hf'.slice hp).comp (show ContDiff ℝ ∞ (fun t' : ℝ ↦ (x,t')) by fun_prop).contDiffOn
      (show MapsTo (fun t' : ℝ ↦ (x,t')) (Icc 0 T) (slab T) from fun s hs ↦ ⟨mem_univ _,hs⟩)
    exact (H t ht).differentiableWithinAt (by simp)
  have hc (a : Fin 3) : Smooth V T (fun q y s ↦ velComponent a (Y q y s)) :=
    (velComponent a).contDiff.comp_contDiffOn hY
  have hd (a : Fin 3) : Smooth V T (spaceDir (e a) F) := hF.space hV.uniqueDiffOn hT _
  have hu := uniqueDiffOn_Icc hT t ht
  let aVel (a : Fin 3) (s : ℝ) := velComponent a (Y p x s)
  let bGrad (a : Fin 3) (s : ℝ) := spaceDir (e a) F p x s
  change derivWithin (fun s ↦ ∑ a : Fin 3, aVel a s * bGrad a s) (Icc 0 T) t = _
  have hs (a : Fin 3) : DifferentiableWithinAt ℝ (fun s ↦ aVel a s * bGrad a s) (Icc 0 T) t :=
    (hdiff (hc a)).mul (hdiff (hd a))
  have hsum : derivWithin (fun s ↦ ∑ a : Fin 3, aVel a s * bGrad a s) (Icc 0 T) t =
      ∑ a : Fin 3, derivWithin (fun s ↦ aVel a s * bGrad a s) (Icc 0 T) t :=
    derivWithin_fun_sum (fun a _ ↦ hs a)
  rw [hsum]
  unfold adv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hDeriv : HasDerivWithinAt (aVel a) (velComponent a (rate T (Y p) x t)) (Icc 0 T) t :=
    (velComponent a).hasFDerivAt.comp_hasDerivWithinAt t (hdiff hY).hasDerivWithinAt
  have hv := hDeriv.derivWithin hu
  have hg : derivWithin (bGrad a) (Icc 0 T) t = spaceDir (e a) (fun q ↦ rate T (F q)) p x t :=
    rate_spaceDir hF hV hT hp x (e a) ht
  have hm := derivWithin_mul (show DifferentiableWithinAt ℝ (aVel a) (Icc 0 T) t from hdiff (hc a))
    (show DifferentiableWithinAt ℝ (bGrad a) (Icc 0 T) t from hdiff (hd a))
  have hfun : aVel a * bGrad a = (fun s ↦ aVel a s * bGrad a s) := rfl
  rw [hfun,hv,hg] at hm
  exact hm

end GPFilament.Variations
