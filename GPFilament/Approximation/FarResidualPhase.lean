/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarResidualExterior
public import GPFilament.Approximation.FarResidualTime
public import GPFilament.Phase.ResidualProduct

/-! # Exterior spatial derivatives of the phase and its increment -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian ComplexConjugate

namespace GPFilament.FarResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

abbrev carrier (L : ℝ) (γ : ℝ → ℝ → ℝ³) (α β : ℝ³ → ℝ → ℝ) (x : ℝ³) (τ : ℝ) : ℂ :=
  loopPhase L (γ · τ) x * Complex.exp (Complex.I * (α x τ : ℂ) - (β x τ : ℂ))

theorem gradient_coord (f : ℝ³ → ℝ) (x : ℝ³) (j : Fin 3) :
    gradient f x j = fderiv ℝ f x (e j) := by
  rw [← inner_gradient_left,real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem inner_coords (u v : ℝ³) : ⟪u,v⟫_ℝ = ∑ j : Fin 3, u j * v j := by
  simp [PiLp.inner_apply,mul_comm]

theorem carrier_smooth {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {γ : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hper : ∀ τ ∈ Icc 0 T, Periodic (γ · τ) L)
    {α β : ℝ³ → ℝ → ℝ} (hα : ContDiffOn ℝ ∞ (uncurry α) (slab T))
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (slab T)) {U : Set (ℝ³ × ℝ)}
    (hU : slab T ∩ U ⊆ curveExterior (Icc 0 T) γ) :
    ContDiffOn ℝ ∞ (uncurry (carrier L γ α β)) (slab T ∩ U) := by
  have H := (solid_angle_phase hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hper).1.mono hU
  have hA := Complex.ofRealCLM.contDiff.comp_contDiffOn (hα.mono (t := slab T ∩ U) inter_subset_left)
  have hB := Complex.ofRealCLM.contDiff.comp_contDiffOn (hβ.mono (t := slab T ∩ U) inter_subset_left)
  exact H.mul ((hA.const_smul Complex.I).sub hB).cexp

theorem carrier_coord {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) {α β : ℝ³ → ℝ} {x : ℝ³} (hx : ∀ s, x ≠ c s)
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (j : Fin 3) :
    let U : ℝ³ → ℂ := fun y ↦ loopPhase L c y * Complex.exp (Complex.I * (α y : ℂ) - (β y : ℂ))
    fderiv ℝ U x (e j) = U x * (-(gradient β x j : ℂ) +
      Complex.I * ((loopBiotSavart L c x + gradient α x) j : ℂ)) := by
  dsimp only
  have hx' : x ∈ (range c)ᶜ := fun ⟨s,hs⟩ ↦ hx s hs.symm
  have hloc := SolidAngle.phase_curve_local hL hc hp
  have hphase := ((hloc.1 x hx').contDiffAt ((SolidAngle.exterior_open hL hc.continuous hp).mem_nhds hx')).differentiableAt (by simp)
  have hA := Complex.ofRealCLM.hasFDerivAt.comp x hα.hasFDerivAt
  have hB := Complex.ofRealCLM.hasFDerivAt.comp x hβ.hasFDerivAt
  have H := congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D (e j))
    (hphase.hasFDerivAt.mul ((hA.const_mul Complex.I).sub hB).cexp).fderiv
  change fderiv ℝ (fun y ↦ loopPhase L c y * Complex.exp (Complex.I * (α y : ℂ) - (β y : ℂ))) x (e j) = _ at H
  rw [H]
  let z := Complex.exp (Complex.I * (α x : ℂ) - (β x : ℂ))
  change loopPhase L c x * (z * (Complex.I * (fderiv ℝ α x (e j) : ℂ) -
    (fderiv ℝ β x (e j) : ℂ))) + z * fderiv ℝ (loopPhase L c) x (e j) = _
  rw [(hloc.2 x hx').2,EuclideanSpace.inner_single_right,← gradient_coord,← gradient_coord]
  simp only [PiLp.add_apply,Complex.ofReal_add,z,conj_trivial,one_mul]
  ring

theorem gauge_data {u : ℝ³ → ℂ} {x p v : ℝ³} (h₀ : u x ≠ 0)
    (h : ∀ j : Fin 3, fderiv ℝ u x (e j) = u x * ((p j : ℂ) + Complex.I * (v j : ℂ))) :
    amplitudeGradient u x = p ∧ phaseGradient u x = v := by
  have hn : ‖u x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h₀)
  have he (j : Fin 3) :
      conj (u x) * fderiv ℝ u x (e j) = (‖u x‖ ^ 2 : ℝ) * ((p j : ℂ) + Complex.I * (v j : ℂ)) := by
    rw [h,← mul_assoc,Complex.conj_mul']
    push_cast
    rfl
  constructor
  · ext j
    change (conj (u x) * fderiv ℝ u x (e j)).re / ‖u x‖ ^ 2 = p j
    rw [he]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    rw [mul_comm, mul_div_cancel_right₀ _ hn]
  · ext j
    change (conj (u x) * fderiv ℝ u x (e j)).im / ‖u x‖ ^ 2 = v j
    rw [he]
    simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero]
    rw [mul_comm, mul_div_cancel_right₀ _ hn]

theorem carrier_norm_sq {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) {x : ℝ³} (hx : ∀ s, x ≠ c s) (α β : ℝ) :
    ‖loopPhase L c x * Complex.exp (Complex.I * (α : ℂ) - (β : ℂ))‖ ^ 2 = Real.exp (-2*β) := by
  have hx' : x ∈ (range c)ᶜ := fun ⟨s,hs⟩ ↦ hx s hs.symm
  rw [norm_mul,((SolidAngle.phase_curve_local hL hc hp).2 x hx').1,one_mul,Complex.norm_exp]
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero,zero_sub]
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

theorem phase_inc_gradient {L : ℝ} (hL : 0 < L) {c g : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) (hcp : Periodic c L) (hgp : Periodic g L)
    {x : ℝ³} {φ : ℝ³ → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hx : ∀ᶠ y in 𝓝 x, ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, y ≠ c s + σ • g s)
    (he : φ =ᶠ[𝓝 x] phaseIncrement L c g) :
    gradient φ x = loopBiotSavart L (fun s ↦ c s+g s) x - loopBiotSavart L c x := by
  let c' : ℝ → ℝ³ := fun s ↦ c s+g s
  have hcp' : Periodic c' L := hcp.add hgp
  have hc' : ContDiff ℝ ∞ c' := hc.add hg
  have hx₀ : x ∈ (range c)ᶜ := by
    rintro ⟨s,hs⟩
    exact hx.self_of_nhds 0 (left_mem_Icc.mpr zero_le_one) s (by simpa using hs.symm)
  have hx₁ : x ∈ (range c')ᶜ := by
    rintro ⟨s,hs⟩
    exact hx.self_of_nhds 1 (right_mem_Icc.mpr zero_le_one) s (by simpa [c'] using hs.symm)
  have H₀ := SolidAngle.phase_curve_local hL hc hcp
  have H₁ := SolidAngle.phase_curve_local hL hc' hcp'
  have H := (H₀.1 x hx₀).contDiffAt ((SolidAngle.exterior_open hL hc.continuous hcp).mem_nhds hx₀)
  let Z (y : ℝ³) := Complex.exp (Complex.I * (φ y : ℂ))
  have hEq : loopPhase L c' =ᶠ[𝓝 x] (fun y ↦ loopPhase L c y * Z y) := by
    filter_upwards [hx,he] with y hy hey
    simpa only [Z,hey,c'] using loopPhase_increment hL hc hg hcp hgp hy
  have h0 : loopPhase L c' x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [(H₁.2 x hx₁).1]; norm_num)
  ext j
  rw [gradient_coord]
  have hZ := ((Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul Complex.I).cexp
  have hD := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (e j)) (hEq.fderiv_eq (𝕜 := ℝ))
  have hP := ((H.differentiableAt (by simp)).hasFDerivAt.mul hZ).fderiv
  change fderiv ℝ (fun y ↦ loopPhase L c y * Z y) x = _ at hP
  rw [hP] at hD
  change fderiv ℝ (loopPhase L c') x (e j) =
    loopPhase L c x * (Z x * (Complex.I * (fderiv ℝ φ x (e j) : ℂ))) +
      Z x * fderiv ℝ (loopPhase L c) x (e j) at hD
  rw [(H₀.2 x hx₀).2,(H₁.2 x hx₁).2,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right] at hD
  simp only [conj_trivial,one_mul] at hD
  have hval : loopPhase L c' x = loopPhase L c x * Z x := hEq.eq_of_nhds
  rw [hval] at hD
  have hlin : (loopBiotSavart L c' x j : ℂ) =
      (fderiv ℝ φ x (e j) : ℂ) + (loopBiotSavart L c x j : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero h0)
    rw [hval]
    linear_combination hD
  have hreal := congrArg Complex.re hlin
  simp only [Complex.ofReal_re,Complex.add_re] at hreal
  change _ = loopBiotSavart L c' x j - loopBiotSavart L c x j
  linarith

theorem laplacian_from_gradient {φ : ℝ³ → ℝ} {v : ℝ³ → ℝ³} {x : ℝ³}
    (hφ : ContDiffAt ℝ 2 φ x) (he : gradient φ =ᶠ[𝓝 x] v) :
    (Δ φ) x = ∑ j : Fin 3, fderiv ℝ v x (e j) j := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  let hproj := (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)
  have he' : (fun y ↦ fderiv ℝ φ y (e j)) =ᶠ[𝓝 x] hproj ∘ v := by
    filter_upwards [he] with y hy
    rw [← gradient_coord,hy]
    rfl
  have hD := ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hgrad : DifferentiableAt ℝ (gradient φ) x := by
    change DifferentiableAt ℝ (fun y ↦ (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ φ y)) x
    exact (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearEquiv.differentiableAt.comp x
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hv := hgrad.congr_of_eventuallyEq he.symm
  have H := congrArg (fun D : ℝ³ →L[ℝ] ℝ ↦ D (e j))
    (hD.symm.trans ((he'.fderiv_eq (𝕜 := ℝ)).trans (hproj.hasFDerivAt.comp x hv.hasFDerivAt).fderiv))
  simpa [hproj] using H

end GPFilament.FarResidual
