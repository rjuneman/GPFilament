/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormIntegrate
import all GPFilament.Linear.MovingTime

/-! # Bounds for the cutoff fluxes -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- The flux relating the rate density to its phase expression. -/
def rateFlux (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ)
    (h : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) : ℝ :=
  rateFluxCoeff T V Y θ t i x * ‖h x‖^2 - ‖V x t‖^2 *
    ((quotient (V · t) h x).re * (quotient (V · t) h x).im) * driftRate c T V Y θ x t (e i)

private theorem weight_coefficient {S : Set ℝ³} {V : ℝ³ → ℂ} (hV : Coefficient S V) :
    Coefficient S (densityWeight V) := by
  have hr := hV.map Complex.reCLM
  have hi := hV.map Complex.imCLM
  apply ((hr.mul hr).add (hi.mul hi)).congr
  intro x hx
  exact .of_forall fun y ↦ by change _ = ‖V y‖^2; rw [← real_inner_self_eq_norm_sq,real_inner_complex]; rfl

private theorem multiply_i_coefficient {S : Set ℝ³} {V : ℝ³ → ℂ} (hV : Coefficient S V) :
    Coefficient S (fun x ↦ Complex.I * V x) := (Coefficient.const Complex.I).mul hV

private theorem quotient_jet {S : Set ℝ³} {V h : ℝ³ → ℂ} (hV : Coefficient S V)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x‖) (hh : IsSobolevSmooth h) :
    JetEnvelope S 2 (quotient V h) := by
  have hI : Coefficient S (fun x ↦ (Complex.I * V x)⁻¹) := (multiply_i_coefficient hV).inv hm
    (fun x hx ↦ by simpa [norm_mul] using hn x hx)
  exact ((sobolev_jet hh).weighted hI (.inr rfl)).congr (fun x _ ↦ .of_forall fun y ↦ by
    unfold quotient; rw [div_eq_mul_inv,mul_comm])

private theorem log_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    (hV : IsSlabBounded T V) (ht : t ∈ Icc 0 T) {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖)
    (i : Fin 3) : Coefficient S (logJet (V · t) i) := by
  have hi := (slab_coefficient hT hV ht).inv hm hn
  exact ((space_coefficient hT hV ht i).mul hi).congr (fun _ _ ↦ .of_forall fun y ↦ (div_eq_mul_inv _ _).symm)

private theorem component_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) (i : Fin 3) :
    Coefficient S (fun x ↦ Y x t i) := (slab_coefficient hT (H.velocity i) ht).map Complex.reCLM

private theorem strain_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) (i j : Fin 3) :
    Coefficient S (fun x ↦ fderiv ℝ (Y · t) x (e i) j) := by
  have hs := space_coefficient (S := S) hT (H.velocity j) ht i
  have hR : Differentiable ℝ (fun x ↦ ((Y x t j : ℝ) : ℂ)) :=
    (smooth_at_time (H.velocity j).1 ht).differentiable (by simp)
  refine (hs.map Complex.reCLM).congr (fun x _ ↦ .of_forall fun z ↦ ?_)
  change (dx i (fun x ↦ ((Y x t j : ℝ) : ℂ)) z).re = fderiv ℝ (Y · t) z (e i) j
  rw [← dx_coord ((smooth_velocity H ht).differentiable (by simp)) i j z]
  exact (congrFun (dx_re hR i) z).symm

private theorem drift_coefficient {S : Set ℝ³} {c T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖) (i : Fin 3) :
    Coefficient S (fun x ↦ phaseDrift c (V · t) (Y · t) x (e i)) := by
  have hp := (log_coefficient hT H.field ht hm hn i).map Complex.imCLM
  exact (((Coefficient.const (2 : ℝ)).mul hp).sub ((Coefficient.const c).mul
    (component_coefficient hT H ht i))).congr (fun _ _ ↦ .of_forall fun x ↦ (drift_eq c (V · t) (Y · t) i x).symm)

theorem formFlux_jet {S : Set ℝ³} {c T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (i : Fin 3) :
    JetEnvelope S 1 (fun x ↦ massFlux (V · t) h i x + currentFlux c (V · t) (Y · t) (quotient (V · t) h) i x) := by
  have hV := slab_coefficient (S := S) hT H.field ht
  have hJ := quotient_jet hV hm hn hh
  have hA := (log_coefficient hT H.field ht hm hn i).map Complex.reCLM
  have hM := (sobolev_jet hh).normSq.weighted hA (.inl rfl)
  have hD := drift_coefficient (c := c) hT H ht hm hn i
  have hQ := ((hJ.map Complex.reCLM).mul (hJ.map Complex.imCLM)).weighted ((weight_coefficient hV).mul hD) (.inl rfl)
  refine (hM.add hQ).congr (fun _ _ ↦ .of_forall fun x ↦ ?_)
  simp only [massFlux,currentFlux,modulus_eq,Complex.reCLM_apply,Complex.imCLM_apply]
  change _ + (‖V x t‖^2 * phaseDrift c (V · t) (Y · t) x (e i)) *
    ((quotient (V · t) h x).re * (quotient (V · t) h x).im) = _
  ring

private theorem rateF_coefficient {S : Set ℝ³} {c T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖) (i : Fin 3) :
    Coefficient S (fun x ↦ driftRate c T V Y θ x t (e i)) := by
  have hθ : Coefficient S (dx i (θ · t)) := by
    have H₁ := space_coefficient (S := S) hT H.phase ht i
    refine (H₁.map Complex.reCLM).congr (fun x _ ↦ .of_forall fun z ↦ ?_)
    exact (congrFun (dx_re ((smooth_at_time H.phase.1 ht).differentiable (by simp)) i) z).symm
  have hy : Coefficient S (fun x ↦ dt T Y x t i) := by
    have H₁ := slab_coefficient (S := S) hT (dir_bounded hT (H.velocity i) (0,1)) ht
    refine (H₁.map Complex.reCLM).congr (fun x _ ↦ .of_forall fun z ↦ ?_)
    have he := (dt_real hT (H.velocity i).1 ht z).derivWithin (uniqueDiffOn_Icc hT t ht)
    exact he.symm.trans ((time_Y hT H ht z i).derivWithin (uniqueDiffOn_Icc hT t ht))
  let hP (j : Fin 3) := (log_coefficient hT H.field ht hm hn j).map Complex.imCLM
  let hS (i j : Fin 3) := strain_coefficient (S := S) hT H ht i j
  refine (((Coefficient.const c).mul hy).sub ((Coefficient.const 2).mul hθ) |>.add
    ((Coefficient.const 2).mul (Coefficient.sum Finset.univ (fun j _ ↦ ((hS i j).add (hS j i)).mul (hP j))))).congr
    (fun x _ ↦ .of_forall fun z ↦ ?_)
  simp only [driftRate,inner_basis,phase_eq,dx]
  rfl

private theorem dx_ell_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖) (i : Fin 3) :
    Coefficient S (dx i (sliceEll T V Y θ t)) := by
  let v := (V · t)
  let vₜ := (dt T V · t)
  have hv := smooth_at_time H.field.1 ht
  have hdt : (time T V · t) = vₜ := funext (time_eq hT H.field.1 ht)
  have Htime := dir_bounded hT H.field (0,1)
  have hV : Coefficient S v := slab_coefficient hT H.field ht
  have hiv := hV.inv hm hn
  have hvt : Coefficient S vₜ := hdt ▸ slab_coefficient hT Htime ht
  have hvti : Coefficient S (dx i vₜ) := hdt ▸ space_coefficient hT Htime ht i
  have hnV (j : Fin 3) := log_coefficient hT H.field ht hm hn j
  have hj (j : Fin 3) : Coefficient S (dx i (dx j v)) := by
    have hs := dir_bounded hT H.field (e j,0)
    have he := space_eq hT H.field.1 j ht
    exact he ▸ space_coefficient hT hs ht i
  have hdy (j : Fin 3) : Coefficient S (dx i (fun x ↦ Y x t j)) := by
    refine (strain_coefficient hT H ht i j).congr (fun x _ ↦ .of_forall fun z ↦ ?_)
    exact (dx_coord ((smooth_velocity H ht).differentiable (by simp)) i j z).symm
  let nₜ (x : ℝ³) := (dx i vₜ x * (v x)⁻¹ - (vₜ x * (v x)⁻¹) * logJet v i x).re
  let nₛ (j : Fin 3) (x : ℝ³) := (dx i (dx j v) x * (v x)⁻¹ - logJet v i x * logJet v j x).re
  have ht₀ : Coefficient S nₜ := ((hvti.mul hiv).sub ((hvt.mul hiv).mul (hnV i))).map Complex.reCLM
  have hs₀ (j : Fin 3) : Coefficient S (nₛ j) := (((hj j).mul hiv).sub ((hnV i).mul (hnV j))).map Complex.reCLM
  have hS (j : Fin 3) := ((hdy j).mul ((hnV j).map Complex.reCLM)).add
    ((component_coefficient hT H ht j).mul (hs₀ j))
  refine (ht₀.add (Coefficient.sum Finset.univ (fun j _ ↦ hS j))).congr (fun x hx ↦ ?_)
  have hne : v x ≠ 0 := norm_ne_zero_iff.mp (hm.trans_le (hn x hx)).ne'
  filter_upwards [hv.continuous.continuousAt.eventually_ne hne] with z hz
  have hel : sliceEll T V Y θ t =ᶠ[𝓝 z] fun z ↦ (vₜ z / v z).re + ∑ j, Y z t j * (logJet v j z).re := by
    filter_upwards [hv.continuous.continuousAt.eventually_ne hz] with y hy
    unfold sliceEll
    rw [(motion_eq hy).2,add_sub_cancel_right]
    change (2 * ((vₜ y / v y).re + ∑ j, Y y t j * (logJet v j y).re))/2 = _
    ring
  have hdiff : DifferentiableAt ℝ (fun z ↦ vₜ z / v z) z :=
    (smooth_divAt ((smooth_at_time Htime.1 ht).contDiffAt.congr_of_eventuallyEq
      (.of_forall fun x ↦ (congrFun hdt x).symm)) hv.contDiffAt hz).differentiableAt (by simp)
  have hvtd : DifferentiableAt ℝ vₜ z := hdt ▸ (smooth_at_time Htime.1 ht).differentiable (by simp) z
  have hL (j : Fin 3) := (smoothAt_logJet hv hz j).differentiableAt (by simp)
  have hR (j : Fin 3) : DifferentiableAt ℝ (fun z ↦ (logJet v j z).re) z :=
    Complex.reCLM.differentiableAt.comp z (hL j)
  have hY (j : Fin 3) : DifferentiableAt ℝ (fun z ↦ Y z t j) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp z
      ((smooth_velocity H ht).differentiable (by simp) z)
  have hP (j : Fin 3) : DifferentiableAt ℝ (fun z ↦ Y z t j * (logJet v j z).re) z := (hY j).mul (hR j)
  have he := congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) hel.fderiv_eq
  change dx i (sliceEll T V Y θ t) z = dx i (fun z ↦ (vₜ z / v z).re + ∑ j, Y z t j * (logJet v j z).re) z at he
  have hd : dx i (fun z ↦ vₜ z / v z) z = dx i vₜ z / v z - (vₜ z / v z) * logJet v i z :=
    direction_div hvtd (hv.differentiable (by simp) z) hz (e i)
  rw [he]
  have hAdd : DifferentiableAt ℝ (fun z ↦ (vₜ z / v z).re) z := Complex.reCLM.differentiableAt.comp z hdiff
  unfold dx
  rw [fderiv_fun_add hAdd (DifferentiableAt.fun_sum fun j _ ↦ hP j)]
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) (fun j _ ↦ (hP j).hasFDerivAt)
  rw [hsum.fderiv]
  change _ = dx i (fun z ↦ (vₜ z / v z).re) z + ∑ j, dx i (fun z ↦ Y z t j * (logJet v j z).re) z
  rw [dx_re_at hdiff,hd]
  have hr' (j : Fin 3) : dx i (fun z ↦ (logJet v j z).re) z = (dx i (logJet v j) z).re :=
    dx_re_at (hL j) i
  have hm' (j : Fin 3) : dx i (logJet v j) z =
      dx i (dx j v) z / v z - logJet v i z * logJet v j z := dx_logJet hv hz i j
  simp only [nₜ,nₛ,dx_mul_at (hY _) (hR _),hr',hm',div_eq_mul_inv,Complex.reCLM_apply,add_comm]
  rfl

private theorem rateC_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖) (i : Fin 3) :
    Coefficient S (rateFluxCoeff T V Y θ t i) := by
  let hA (j : Fin 3) := (log_coefficient hT H.field ht hm hn j).map Complex.reCLM
  let hS (i j : Fin 3) := strain_coefficient (S := S) hT H ht i j
  exact ((dx_ell_coefficient hT H ht hm hn i).sub
    (Coefficient.sum Finset.univ (fun j _ ↦ ((hS i j).add (hS j i)).mul (hA j)))).congr
    (fun _ _ ↦ .of_forall fun x ↦ by simp only [rateFluxCoeff,modulus_eq]; rfl)

theorem rateFlux_jet {S : Set ℝ³} {c T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {m : ℝ} (hm : 0 < m) (hn : ∀ x ∈ S, m ≤ ‖V x t‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (i : Fin 3) :
    JetEnvelope S 1 (rateFlux c T V Y θ t h i) := by
  have hV := slab_coefficient (S := S) hT H.field ht
  have hJ := quotient_jet hV hm hn hh
  have hC := rateC_coefficient hT H ht hm hn i
  have hM := (sobolev_jet hh).normSq.weighted hC (.inl rfl)
  have hF := rateF_coefficient (c := c) hT H ht hm hn i
  have hQ := ((hJ.map Complex.reCLM).mul (hJ.map Complex.imCLM)).weighted ((weight_coefficient hV).mul hF) (.inl rfl)
  refine (hM.add hQ.neg).congr (fun _ _ ↦ .of_forall fun x ↦ ?_)
  change _ - (‖V x t‖^2 * driftRate c T V Y θ x t (e i)) *
    ((quotient (V · t) h x).re * (quotient (V · t) h x).im) = _
  unfold rateFlux
  ring

end GPFilament.PhaseForm
