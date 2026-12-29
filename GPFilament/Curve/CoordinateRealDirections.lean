/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRealMaps

/-! # Smooth loop directions come from smooth chart directions -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

/-- Every smooth real periodic loop direction comes from a smooth chart direction. -/
theorem exists_chartDirection {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {p : CoordinateInput L} (hp : p = coordinateInput (input L b f β δ 𝔠)) (hD : p ∈ coordinateDomain S)
    {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (βw : ℝ) :
    ∃ (y : ℝ → ℝ²) (βy : ℝ), IsSmoothPeriodic L y ∧
      (toLoop S p).apply (directionCoeff L y βy) = directionCoeff L w βw := by
  let Γ := b.graph f g
  let e := b.loopFrame L lam f g
  let T := framedTangent lam Γ
  let W := frameField e.1 e.2 w
  let Z := constantSpeedLift L lam Γ W
  let X := Z + βw • T
  have F := h.framed
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hW : IsSmoothPeriodic L W := ⟨frameField_smooth F.framed hw.smooth,fun x ↦ by
    unfold W frameField
    rw [hw.periodic x,F.periodic_fst x,F.periodic_snd x]⟩
  have hZ : IsSmoothPeriodic L Z := liftNormal_smooth_periodic F hw
  have hX : IsSmoothPeriodic L X := hZ.add (hT.const_smul βw)
  let y := variationNormal b.e₁ b.e₂ X
  let η (s : ℝ) := ⟪X s,deriv b.c s⟫_ℝ
  let βy := circleMean L η
  have hy : IsSmoothPeriodic L y := variationNormal_smooth_periodic
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hX
  have hb₀ : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hη : IsSmoothPeriodic L η :=
    ⟨hX.smooth.inner ℝ hb₀.deriv.smooth,fun x ↦ by unfold η; rw [hX.periodic x,hb₀.deriv.periodic x]⟩
  have hX₀ : b.variation y η = X := by
    funext s
    have H := hb.loop.framed.expand s (X s)
    rw [show framedTangent 1 b.c s = deriv b.c s by simp [framedTangent]] at H
    exact H
  have hN (s : ℝ) : ⟪deriv Γ s,W s⟫_ℝ = 0 := by
    have H := (F.framed.normal_coeffs s (w s)).1
    change ⟪W s,lam⁻¹ • deriv Γ s⟫_ℝ = 0 at H
    rw [real_inner_smul_right,real_inner_comm (deriv Γ s)] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero F.framed.pos.ne')
  have hZ₀ := lifted_speed_constraint hΓ (hW.smooth.differentiable (by simp)) F.framed.pos F.framed.speed hN
  have hX₁ (s : ℝ) : ⟪deriv Γ s,deriv X s⟫_ℝ =
      -lam * circleMean L (fun x ↦ ⟪deriv (deriv Γ) x,W x⟫_ℝ / lam) := by
    have hdd := (((hZ.smooth.differentiable (by simp) s).hasDerivAt).add
      ((hT.smooth.differentiable (by simp) s).hasDerivAt.const_smul βw)).deriv
    have hT' : deriv T s = lam⁻¹ • deriv (deriv Γ) s :=
      ((hΓ.deriv.smooth.differentiable (by simp) s).hasDerivAt.const_smul lam⁻¹).deriv
    have hOrth : ⟪deriv Γ s,deriv (deriv Γ) s⟫_ℝ = 0 := by
      have hh := deriv_inner_of_const (hΓ.deriv.smooth.differentiable (by simp))
        (hΓ.deriv.smooth.differentiable (by simp)) (fun x ↦ by rw [real_inner_self_eq_norm_sq,F.framed.speed]) s
      linarith [real_inner_comm (deriv Γ s) (deriv (deriv Γ) s)]
    change ⟪deriv Γ s,deriv (Z + βw • T) s⟫_ℝ = _
    rw [hdd,hT',inner_add_right,real_inner_smul_right,real_inner_smul_right,hOrth,mul_zero,mul_zero,
      add_zero,hZ₀ s]
  have hchart : b.IsChartVariation L f g y βy η := by
    refine ⟨hη,rfl,-lam * circleMean L (fun x ↦ ⟪deriv (deriv Γ) x,W x⟫_ℝ / lam),?_⟩
    rw [hX₀]
    exact hX₁
  refine ⟨y,βy,hy,?_⟩
  rw [hp,← toLoop_chartVariation S hb hf hy h hchart (hp ▸ hD),loopCoeff_eq_directionCoeff hb hy hη F,hX₀]
  let φ := liftComponent L lam Γ W
  have hT₀ (s : ℝ) : ‖T s‖ = 1 := by
    change ‖lam⁻¹ • deriv Γ s‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr F.framed.pos),
      F.framed.speed s,inv_mul_cancel₀ F.framed.pos.ne']
  have hX₂ (s : ℝ) : X s = W s + (φ s+βw) • T s := by
    change W s + (φ s/lam) • deriv Γ s + βw • T s = _
    have H : (φ s/lam) • deriv Γ s = φ s • T s := by
      unfold T framedTangent
      rw [smul_smul,div_eq_mul_inv]
    rw [H,add_smul,add_assoc]
  have hw₀ : variationNormal e.1 e.2 X = w := by
    funext s
    change readComponents (e.1 s) (e.2 s) (X s) = w s
    rw [hX₂,map_add,map_smul,readComponents_tangent F.framed]
    change readComponents (e.1 s) (e.2 s) (NormalKernel.columns (e.1 s) (e.2 s) (w s)) + _ = _
    rw [readComponents_columns F.framed,smul_zero,add_zero]
  have ht (s : ℝ) : ⟪X s,T s⟫_ℝ = φ s+βw := by
    rw [hX₂,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hT₀,one_pow,mul_one]
    have H := (F.framed.normal_coeffs s (w s)).1
    change ⟪W s,T s⟫_ℝ = 0 at H
    rw [H,zero_add]
  have hφ := liftComponent_smooth_periodic F hw
  have hm : circleMean L (fun s ↦ ⟪X s,T s⟫_ℝ) = βw := by
    rw [funext ht,ChartPrimitive.mean_add hφ.smooth.continuous continuous_const,ChartPrimitive.mean_const]
    have H : circleMean L φ = 0 := ChartPrimitive.primitive_mean (liftSource_smooth_periodic F hw).smooth.continuous
    rw [H,zero_add]
  change directionCoeff L (variationNormal e.1 e.2 X) (circleMean L fun s ↦ ⟪X s,T s⟫_ℝ) = _
  rw [hw₀,hm]

end GPFilament.Coordinate
