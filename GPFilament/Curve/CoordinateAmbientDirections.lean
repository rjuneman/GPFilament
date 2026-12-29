/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateAmbientNormal
public import GPFilament.Curve.CoordinateLocal

/-! # The translation direction in the ambient velocity variation -/

@[expose] public noncomputable section

open Function Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Coordinate

open _root_.GPFilament.Field NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a : ℝ} [Fact (0 < L)]
variable {Γ U X e₁ e₂ : ℝ → ℝ³}

omit [Fact (0 < L)] in
theorem fieldJet_linear (hU : IsSmoothPeriodic L U) (hX : IsSmoothPeriodic L X) (c : ℝ) :
    toCircle L (fieldJet (U + c • X)) =
      toCircle L (fieldJet U) + c • toCircle L (fieldJet X) := by
  apply toCircle_of_pointwise
  intro s
  change toCircle L (fieldJet U) (s : AddCircle L) + c • toCircle L (fieldJet X) (s : AddCircle L) = _
  have hu := fieldJet_smooth_periodic hU
  have hx := fieldJet_smooth_periodic hX
  rw [toCircle_apply hu.smooth.continuous hu.periodic,toCircle_apply hx.smooth.continuous hx.periodic]
  apply WithLp.ofLp_injective
  funext i
  have hU' : ContDiffAt ℝ (i.1.val+1 : ℕ) U s := hU.smooth.contDiffAt.of_le (by simp)
  have hX' : ContDiffAt ℝ (i.1.val+1 : ℕ) (c • X) s :=
    (hX.smooth.const_smul c).contDiffAt.of_le (by simp)
  simp only [fieldJet,WithLp.ofLp_add,WithLp.ofLp_smul,WithLp.ofLp_toLp,Pi.add_apply,Pi.smul_apply]
  rw [iteratedDeriv_add hU' hX',iteratedDeriv_const_smul_field]
  rfl


theorem loopFieldVariation_linear (hΓ : IsSmoothPeriodic L Γ) (hU : IsSmoothPeriodic L U)
    (hX : IsSmoothPeriodic L X) (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0)
    (c s : ℝ) :
    loopFieldVariation L Γ (U + c • X) s = loopFieldVariation L Γ U s + c • loopFieldVariation L Γ X s := by
  rw [← finitePart_derivative_eval hΓ (hU.add (hX.const_smul c)) hne,
    fieldJet_linear hU hX,map_add,map_smul,add_apply,smul_apply,
    finitePart_derivative_eval hΓ hU hne,finitePart_derivative_eval hΓ hX hne]

omit [Fact (0 < L)] in
theorem fieldVariation_zero_linear (hU : IsSmoothPeriodic L U) (hX : IsSmoothPeriodic L X) (c s : ℝ) :
    fieldVariation Γ (U + c • X) s 0 = fieldVariation Γ U s 0 + c • fieldVariation Γ X s 0 := by
  have h₁ : deriv (U + c • X) = deriv U + c • deriv X := by
    funext x
    exact (((hU.smooth.differentiable (by simp) x).hasDerivAt).add
      ((hX.smooth.differentiable (by simp) x).hasDerivAt.const_smul c)).deriv
  have h₂ : deriv (deriv U + c • deriv X) = deriv (deriv U) + c • deriv (deriv X) := by
    funext x
    exact (((hU.deriv.smooth.differentiable (by simp) x).hasDerivAt).add
      ((hX.deriv.smooth.differentiable (by simp) x).hasDerivAt.const_smul c)).deriv
  simp only [fieldVariation,diff_zero,diffDeriv_zero,h₁,h₂,Pi.add_apply,Pi.smul_apply,
    ← Field.cross_apply,map_add,map_smul,add_apply,smul_apply,
    inner_add_right,real_inner_smul_right]
  module

theorem normalFieldVariation_linear (hΓ : IsSmoothPeriodic L Γ) (hU : IsSmoothPeriodic L U)
    (hX : IsSmoothPeriodic L X) (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0)
    (c s : ℝ) :
    normalFieldVariation L lam Γ (U + c • X) s =
      normalFieldVariation L lam Γ U s + c • normalFieldVariation L lam Γ X s := by
  have h₁ := (((hU.smooth.differentiable (by simp) s).hasDerivAt).add
      ((hX.smooth.differentiable (by simp) s).hasDerivAt.const_smul c)).deriv
  simp only [normalFieldVariation,loopFieldVariation_linear hΓ hU hX hne,h₁,
    inner_add_left,real_inner_smul_left]
  module

/-- Differentiating a field along the loop gives the ambient variation in the translation direction. -/
theorem ambient_translation_normal (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) (δ 𝔠 s : ℝ) :
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let c := 1 + δ*(Real.log (L*lam)+𝔠)
    let p := readComponents (e₁ s) (e₂ s)
    p (deriv V s) = p ((2*c) • fieldVariation Γ (deriv Γ) s 0 +
      δ • normalFieldVariation L lam Γ (deriv Γ) s +
      (liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s / lam) • deriv (deriv Γ) s) := by
  intro V c p
  let N := loopVelocity L δ 𝔠 lam Γ
  let K := liftComponent L lam Γ N
  let G (τ : ℝ) : ℝ → ℝ³ := fun x ↦ Γ (x+τ)
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hG₀ : G 0 = Γ := by funext x; simp [G]
  have hG₁ (τ : ℝ) : deriv (G τ) = fun x ↦ deriv Γ (x+τ) := by
    funext x
    change deriv (Γ ∘ fun z ↦ z+τ) x = _
    simpa only [one_smul] using (((hΓ.smooth.differentiable (by simp) (x+τ)).hasDerivAt).scomp x
      (show HasDerivAt (fun x : ℝ ↦ x+τ) 1 x from (hasDerivAt_id x).add_const τ)).deriv
  have hG₂ (τ : ℝ) : deriv (deriv (G τ)) = fun x ↦ deriv (deriv Γ) (x+τ) := by
    rw [hG₁]
    funext x
    change deriv (deriv Γ ∘ fun z ↦ z+τ) x = _
    simpa only [one_smul] using (((hΓ.deriv.smooth.differentiable (by simp) (x+τ)).hasDerivAt).scomp x
      (show HasDerivAt (fun x : ℝ ↦ x+τ) 1 x from (hasDerivAt_id x).add_const τ)).deriv
  have hDiff (τ x h : ℝ) : dividedDiff (G τ) x h = dividedDiff Γ (x+τ) h := by
    unfold dividedDiff
    simp only [hG₁,add_right_comm x _ τ]
  have hDiff' (τ x h : ℝ) : dividedDiffDeriv (G τ) x h = dividedDiffDeriv Γ (x+τ) h := by
    unfold dividedDiffDeriv
    simp only [hG₂,add_right_comm x _ τ]
  have hFld (τ x : ℝ) : loopField L (G τ) x = loopField L Γ (x+τ) := by
    unfold loopField
    congr 1
    funext h
    simp only [fieldNumerator,hDiff,hDiff']
  have hN (τ x : ℝ) : loopVelocity L δ 𝔠 lam (G τ) x = N (x+τ) := by
    unfold loopVelocity tangentialField N
    rw [hG₂,hG₁,hFld]
    rfl
  have hNs : IsSmoothPeriodic L N := loopVelocity_smooth_periodic hΓ hne
  let k (x : ℝ) := ⟪deriv (deriv Γ) x,N x⟫_ℝ / lam
  have hk : IsSmoothPeriodic L k := ⟨(hΓ.deriv.deriv.smooth.inner ℝ hNs.smooth).div_const _,fun x ↦ by
    change ⟪deriv (deriv Γ) (x+L),N (x+L)⟫_ℝ / lam = k x
    rw [hΓ.deriv.deriv.periodic x,hNs.periodic x]⟩
  have hK (τ x : ℝ) : liftComponent L lam (G τ) (loopVelocity L δ 𝔠 lam (G τ)) x = K (x+τ) := by
    unfold liftComponent
    simp_rw [hG₂,hN]
    exact congrFun (ChartPrimitive.primitive_translate hk.smooth.continuous hk.periodic τ) x
  have hKs : ContDiff ℝ ∞ K := ChartPrimitive.primitive_smooth hk.smooth
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
      (h : DifferentiableAt ℝ f s) : HasDerivAt (fun τ ↦ f (s+τ)) (deriv f s) 0 := by
    have hj : HasDerivAt (fun τ : ℝ ↦ s+τ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
    have hh : HasDerivAt f (deriv f s) (s+(0 : ℝ)) := by simpa only [add_zero] using h.hasDerivAt
    simpa only [one_smul,Function.comp_def] using hh.scomp 0 hj
  have h₁ : HasDerivAt (fun τ ↦ deriv (G τ) s) (deriv (deriv Γ) s) 0 := by
    simp_rw [hG₁]
    exact hd (hΓ.deriv.smooth.differentiable (by simp) s)
  have h₂ : HasDerivAt (fun τ ↦ deriv (deriv (G τ)) s) (deriv (deriv (deriv Γ)) s) 0 := by
    simp_rw [hG₂]
    exact hd (hΓ.deriv.deriv.smooth.differentiable (by simp) s)
  have hN' : HasDerivAt (fun τ ↦ loopField L (G τ) s) (loopFieldVariation L (G 0) (deriv Γ) s) 0 := by
    simp_rw [hFld]
    rw [hG₀,loopFieldVariation_tangent hΓ hne]
    have H := smooth_periodic_evaluation finitePart_smooth finitePart_translate
      (fieldJet_smooth_periodic hΓ) (finitePart_eval hΓ hne).1
    apply hd
    rw [← funext (finitePart_eval hΓ hne).2]
    exact H.smooth.differentiable (by simp) s
  have hK' : HasDerivAt (fun τ ↦ liftComponent L lam (G τ) (loopVelocity L δ 𝔠 lam (G τ)) s)
      (deriv K s) 0 := by
    simp_rw [hK]
    exact hd (hKs.differentiable (by simp) s)
  have hV (τ : ℝ) : constantSpeedLift L lam (G τ) (loopVelocity L δ 𝔠 lam (G τ)) s = V (s+τ) := by
    unfold constantSpeedLift V
    rw [hN,hK,hG₁]
    rfl
  have hSpeed (τ : ℝ) : ‖deriv (G τ) s‖ = lam := by rw [hG₁,F.framed.speed]
  have hTang : ⟪deriv (G 0) s,deriv (deriv Γ) s⟫_ℝ = lam*(0 : ℝ) := by
    rw [hG₀,mul_zero]
    have h := deriv_inner_of_const (hΓ.deriv.smooth.differentiable (by simp))
      (hΓ.deriv.smooth.differentiable (by simp)) (fun x ↦ by
        rw [real_inner_self_eq_norm_sq,F.framed.speed]) s
    linarith [real_inner_comm (deriv Γ s) (deriv (deriv Γ) s)]
  have h := projectedAmbient_deriv (δ := δ) (𝔠 := 𝔠) (hG₀ ▸ F.framed)
    (hasDerivAt_const (0 : ℝ) lam) rfl h₁ h₂ hN' (.of_forall hSpeed) hTang hK'
  simp only [hG₀,mul_zero,zero_div,zero_smul,add_zero] at h
  simp_rw [hV] at h
  have hVs : DifferentiableAt ℝ V s := by
    change DifferentiableAt ℝ (fun x ↦ N x + (K x / lam) • deriv Γ x) s
    exact (hNs.smooth.add ((hKs.div_const _).smul hΓ.deriv.smooth)).differentiable (by simp) s
  exact ((p.hasFDerivAt.comp_hasDerivAt 0 (hd hVs)).unique h)


end GPFilament.Coordinate
