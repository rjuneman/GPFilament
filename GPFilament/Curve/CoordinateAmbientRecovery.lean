/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateAmbientProjected
public import GPFilament.Curve.CoordinateReducedVariation
public import GPFilament.Curve.CoordinateEvolution
public import GPFilament.Curve.CoordinateBaseline

/-! # Background projection followed by loop-coordinate recovery -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem backgroundProject_fourier {Y : ℝ → ℝ³} (hb : b.IsSmooth L a) (hY : IsSmoothPeriodic L Y) :
    ⇑(directionFourier (backgroundProject b (toCircle L Y))) =
      directionCoeff L (variationNormal b.e₁ b.e₂ Y) (circleMean L fun s ↦ ⟪Y s,deriv b.c s⟫_ℝ) := by
  let y := variationNormal b.e₁ b.e₂ Y
  let β := circleMean L fun s ↦ ⟪Y s,deriv b.c s⟫_ℝ
  have hy : IsSmoothPeriodic L y :=
    variationNormal_smooth_periodic ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
      ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hY
  have hm : backgroundProject b (toCircle L Y) = toCircle L fun s ↦ (y s,β) := by
    symm
    apply toCircle_of_pointwise
    intro s
    rw [backgroundProject_eval hb]
    have h (x : ℝ) : toCircle L Y (x : AddCircle L) = Y x := toCircle_apply hY.smooth.continuous hY.periodic x
    simp_rw [h]
    rfl
  rw [hm]
  funext n
  exact directionFourier_coeff hy β n

noncomputable def ambientLoopFourier (lam : ℝ) (Γ e₁ e₂ Y : ℝ → ℝ³) : ℤ → ℂ³ :=
  directionCoeff L (variationNormal e₁ e₂ Y) (circleMean L fun s ↦ ⟪Y s,framedTangent lam Γ s⟫_ℝ)

theorem ambientLoopFourier_add (F : IsFramedLoop L lam a (b.graph f g)
    (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2)
    {Y Z : ℝ → ℝ³} (hY : IsSmoothPeriodic L Y) (hZ : IsSmoothPeriodic L Z) :
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    ambientLoopFourier (L := L) lam Γ e.1 e.2 (Y + Z) =
      ambientLoopFourier (L := L) lam Γ e.1 e.2 Y + ambientLoopFourier (L := L) lam Γ e.1 e.2 Z := by
  intro Γ e
  let T := framedTangent lam Γ
  have h₁ : IsSmoothPeriodic L e.1 := ⟨F.framed.smooth_fst,F.periodic_fst⟩
  have h₂ : IsSmoothPeriodic L e.2 := ⟨F.framed.smooth_snd,F.periodic_snd⟩
  have h₃ : ContDiff ℝ ∞ T := (Field.smooth_deriv F.framed.smooth).const_smul _
  have hY₀ := variationNormal_smooth_periodic h₁ h₂ hY
  have hZ₀ := variationNormal_smooth_periodic h₁ h₂ hZ
  let y (s : ℝ) := variationNormal e.1 e.2 Y s
  let z (s : ℝ) := variationNormal e.1 e.2 Z s
  let γ := circleMean L fun s ↦ ⟪Y s,T s⟫_ℝ
  let ζ := circleMean L fun s ↦ ⟪Z s,T s⟫_ℝ
  have he : variationNormal e.1 e.2 (Y+Z) = y+z := by
    funext s
    ext i
    fin_cases i <;> simp [variationNormal,y,z,inner_add_left]
  have hm : circleMean L (fun s ↦ ⟪(Y+Z) s,T s⟫_ℝ) = γ+ζ := by
    simp only [Pi.add_apply,inner_add_left]
    exact ChartPrimitive.mean_add (hY.smooth.continuous.inner h₃.continuous)
      (hZ.smooth.continuous.inner h₃.continuous)
  unfold ambientLoopFourier
  change directionCoeff L (variationNormal e.1 e.2 (Y+Z))
    (circleMean L fun s ↦ ⟪(Y+Z) s,T s⟫_ℝ) = directionCoeff L y γ + directionCoeff L z ζ
  rw [he,hm,directionCoeff_eq_coefficient (hY₀.add hZ₀),directionCoeff_eq_coefficient hY₀,
    directionCoeff_eq_coefficient hZ₀]
  let J (s : ℝ) := complexTriple (y s) γ
  let K (s : ℝ) := complexTriple (z s) ζ
  have hJ : IsSmoothPeriodic L J := complexTriple_smooth_periodic hY₀ ⟨contDiff_const,fun _ ↦ rfl⟩
  have hK : IsSmoothPeriodic L K := complexTriple_smooth_periodic hZ₀ ⟨contDiff_const,fun _ ↦ rfl⟩
  have hsum : toCircle L (fun s ↦ complexTriple ((y+z) s) (γ+ζ)) = toCircle L J + toCircle L K := by
    apply toCircle_of_pointwise
    intro s
    rw [add_apply,toCircle_apply hJ.smooth.continuous hJ.periodic,toCircle_apply hK.smooth.continuous hK.periodic]
    ext i
    fin_cases i <;> simp [complexTriple,J,K]
  rw [hsum]
  funext n
  exact (KernelFourier.coefficient n).map_add _ _

theorem toLoop_backgroundProject (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠)
    (hD : coordinateInput (input L b f β δ 𝔠) ∈ coordinateDomain S)
    {Y : ℝ → ℝ³} (hY : IsSmoothPeriodic L Y)
    {η : ℝ → ℝ} (hη : b.IsChartVariation L f g (variationNormal b.e₁ b.e₂ Y)
      (circleMean L fun s ↦ ⟪Y s,deriv b.c s⟫_ℝ) η) :
    let p := coordinateInput (input L b f β δ 𝔠)
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let ξ (s : ℝ) := η s - ⟪Y s,deriv b.c s⟫_ℝ
    (toLoop S p).apply (directionFourier (backgroundProject b (toCircle L Y))) =
      ambientLoopFourier (L := L) lam Γ e.1 e.2 Y +
        ambientLoopFourier (L := L) lam Γ e.1 e.2 (fun s ↦ ξ s • deriv b.c s) := by
  intro p e Γ ξ
  let z := variationNormal b.e₁ b.e₂ Y
  let βY := circleMean L fun s ↦ ⟪Y s,deriv b.c s⟫_ℝ
  have hY₀ : IsSmoothPeriodic L z := variationNormal_smooth_periodic
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hY
  have hC : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hξ : IsSmoothPeriodic L ξ := ⟨hη.1.smooth.sub (hY.smooth.inner ℝ hC.deriv.smooth),
    fun s ↦ by
      change η (s+L) - ⟪Y (s+L),deriv b.c (s+L)⟫_ℝ = _
      rw [hη.1.periodic s,hY.periodic s,hC.deriv.periodic s]⟩
  let Z (s : ℝ) := ξ s • deriv b.c s
  have hZ : IsSmoothPeriodic L Z := ⟨hξ.smooth.smul hC.deriv.smooth,fun x ↦ by
    change ξ (x+L) • deriv b.c (x+L) = _
    rw [hξ.periodic x,hC.deriv.periodic x]⟩
  have hrec (s : ℝ) : b.variation z η s = Y s + Z s := by
    have hT : framedTangent 1 b.c s = deriv b.c s := by simp [framedTangent]
    have hh := hb.loop.framed.expand s (Y s)
    rw [hT] at hh
    conv_rhs => lhs; rw [← hh]
    simp only [Z,ξ,Background.variation,variationNormal,z,Matrix.cons_val_zero,Matrix.cons_val_one,sub_smul]
    abel
  rw [backgroundProject_fourier hb hY,← toLoop_chartVariation S hb hf hY₀ h hη hD,
    loopCoeff_eq_directionCoeff hb hY₀ hη.1 h.framed]
  change ambientLoopFourier (L := L) lam Γ e.1 e.2 (b.variation z η) = _
  rw [show b.variation z η = Y+Z from funext hrec,ambientLoopFourier_add h.framed hY hZ]

end GPFilament.Coordinate
