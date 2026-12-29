/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Frame
public import GPFilament.Curve.PathData
public import GPFilament.Curve.Symbol
import GPFilament.Curve.FieldChart

/-! # Coordinates on the variations of constant-speed graphs -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

/-- The first and second vectors of the periodic frame, using the background first vector as reference. -/
def Background.loopFrame (L lam : ℝ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) : (ℝ → ℝ³) × (ℝ → ℝ³) :=
  let T := fun s ↦ lam⁻¹ • deriv (b.graph f g) s
  (periodicFrame₁ L T b.e₁, periodicFrame₂ L T b.e₁)

/-- The variation of the graph in the direction `(y, η)`. -/
def Background.variation (b : Background) (y : ℝ → ℝ²) (η : ℝ → ℝ) (s : ℝ) : ℝ³ :=
  η s • deriv b.c s + y s 0 • b.e₁ s + y s 1 • b.e₂ s

/-- The speed stays constant to first order, and the tangential component has mean `β`. -/
def Background.IsChartVariation (L : ℝ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (y : ℝ → ℝ²) (β : ℝ)
    (η : ℝ → ℝ) : Prop :=
  IsSmoothPeriodic L η ∧ circleMean L η = β ∧
    ∃ μ : ℝ, ∀ s, ⟪deriv (b.graph f g) s, deriv (b.variation y η) s⟫_ℝ = μ

/-- The two normal Fourier coefficients in the loop frame and the zero-mode tangential mean. -/
def Background.loopCoeff (L lam : ℝ) [Fact (0 < L)] (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ)
    (y : ℝ → ℝ²) (η : ℝ → ℝ) (n : ℤ) : ℂ³ :=
  let X := b.variation y η
  let w := AddCircle.fourierCoeff (toCircle L (frameComponents (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2 X)) n
  !₂[w 0, w 1, if n = 0 then ((circleMean L fun s ↦ ⟪X s, lam⁻¹ • deriv (b.graph f g) s⟫_ℝ : ℝ) : ℂ) else 0]

/-- The values of `z_t` and its first four derivatives in space. -/
abbrev RateJet := (Fin 5 → ℝ²) × ℝ

def rateJet (T : ℝ) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (t s : ℝ) : RateJet :=
  (derivs 5 (fun s ↦ derivWithin (f s) (Icc 0 T) t) s, derivWithin β (Icc 0 T) t)

/-- The values entering the coefficients of the linear equation. -/
abbrev LinearJet := (StateJet × BackgroundJet) × RateJet

def linearJet (T δ 𝔠 : ℝ) (b : ℝ → Background) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (t s : ℝ) : LinearJet :=
  ((stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s), rateJet T f β t s)

/-- The projection to the two normal components. -/
def normalProj : ℂ³ →L[ℂ] ℂ² := (Matrix.toEuclideanLin !![1, 0, 0; 0, 1, 0]).toContinuousLinearMap

/-- The inclusion of the two normal components. -/
def normalIncl : ℂ² →L[ℂ] ℂ³ := (Matrix.toEuclideanLin !![1, 0; 0, 1; 0, 0]).toContinuousLinearMap

/-- The normal Fourier coefficients of a chart direction and its tangential mean. -/
def directionCoeff (L : ℝ) [Fact (0 < L)] (y : ℝ → ℝ²) (β : ℝ) (n : ℤ) : ℂ³ :=
  !₂[AddCircle.fourierCoeff (toCircle L fun s ↦ (y s 0 : ℂ)) n,
    AddCircle.fourierCoeff (toCircle L fun s ↦ (y s 1 : ℂ)) n, if n = 0 then (β : ℂ) else 0]

/-- The sequences whose last component is supported at frequency zero. -/
def HasMeanMode (V : ℤ → ℂ³) : Prop := ∀ n ≠ 0, V n 2 = 0

/-- A variation of a constant-speed loop is determined by its normal part and tangential mean. -/
theorem IsFramedLoop.variation_eq_lift {L lam a : ℝ} [Fact (0 < L)] {Γ e₁ e₂ X : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hX : IsSmoothPeriodic L X)
    {μ : ℝ} (hμ : ∀ s, ⟪deriv Γ s, deriv X s⟫_ℝ = μ) :
    let T := framedTangent lam Γ
    let y := fun s ↦ (!₂[⟪X s, e₁ s⟫_ℝ, ⟪X s, e₂ s⟫_ℝ] : ℝ²)
    let β := circleMean L fun s ↦ ⟪X s, T s⟫_ℝ
    X = fun s ↦ constantSpeedLift L lam Γ (frameField e₁ e₂ y) s + β • T s := by
  intro T y β
  let φ (s : ℝ) := ⟪X s, T s⟫_ℝ
  let Y := frameField e₁ e₂ y
  let v (s : ℝ) := ⟪deriv (deriv Γ) s, Y s⟫_ℝ / lam
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth, F.periodic⟩
  have hT : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _, fun s ↦ by
    change lam⁻¹ • deriv Γ (s + L) = lam⁻¹ • deriv Γ s
    rw [hΓ.deriv.periodic s]⟩
  have hφ : IsSmoothPeriodic L φ := ⟨hX.smooth.inner ℝ hT.smooth, fun s ↦ by
    dsimp only [φ]
    rw [hX.periodic s, hT.periodic s]⟩
  have hY (s : ℝ) : φ s • T s + Y s = X s := by
    simpa [φ, Y, y, frameField, add_assoc] using F.framed.expand s (X s)
  have hv : Continuous v := by
    have h₁ := F.framed.smooth_fst.continuous
    have h₂ := F.framed.smooth_snd.continuous
    have hC := hX.smooth.continuous
    have hD := hΓ.deriv.deriv.smooth.continuous
    simp only [v, Y, frameField, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hTd (s : ℝ) : HasDerivAt T (lam⁻¹ • deriv (deriv Γ) s) s := by
    rw [show T = lam⁻¹ • deriv Γ from funext fun _ ↦ rfl]
    exact ((hΓ.deriv.smooth.differentiable (by simp) s).hasDerivAt).const_smul lam⁻¹
  have hd (s : ℝ) : HasDerivAt φ (v s + μ / lam) s := by
    refine (((hX.smooth.differentiable (by simp) s).hasDerivAt).inner ℝ (hTd s)).congr_deriv ?_
    have ho : ⟪T s, deriv (deriv Γ) s⟫_ℝ = 0 := by
      rw [NormalKernel.accel_eq F.framed s]
      simp [T, NormalKernel.columns_apply, inner_add_right, real_inner_smul_right,
        F.framed.inner_tangent_fst, F.framed.inner_tangent_snd]
    have he : ⟪X s, deriv (deriv Γ) s⟫_ℝ = ⟪deriv (deriv Γ) s, Y s⟫_ℝ := by
      rw [← hY s, inner_add_left, real_inner_smul_left, ho, mul_zero, zero_add, real_inner_comm]
    have ht : ⟪deriv X s, T s⟫_ℝ = μ / lam := by
      change ⟪deriv X s, lam⁻¹ • deriv Γ s⟫_ℝ = _
      rw [real_inner_smul_right, real_inner_comm (deriv Γ s), hμ, div_eq_mul_inv, mul_comm]
    rw [ht, real_inner_smul_right, he]
    dsimp [v]
    ring
  have hm : μ / lam = -circleMean L v := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hv.add continuous_const).intervalIntegrable 0 L)
    have hp : φ L = φ 0 := by simpa using hφ.periodic 0
    rw [hp, sub_self] at h
    have hz : circleMean L (fun s ↦ v s + μ / lam) = 0 := by simp [circleMean, h]
    rw [ChartPrimitive.mean_add hv continuous_const, ChartPrimitive.mean_const] at hz
    linarith
  have hprim : (fun s ↦ φ s - β) = meanPrimitive L v := by
    refine ChartPrimitive.primitive_unique hv (fun s ↦ ?_) ?_
    · simpa only [hm, sub_eq_add_neg] using (hd s).sub_const β
    · rw [ChartPrimitive.mean_sub hφ.smooth.continuous continuous_const, ChartPrimitive.mean_const]
      exact sub_self _
  funext s
  have hφs : φ s = liftComponent L lam Γ Y s + β := by
    apply sub_eq_iff_eq_add.mp
    exact congrFun hprim s
  rw [← hY s, hφs]
  unfold constantSpeedLift
  have he : (liftComponent L lam Γ Y s / lam) • deriv Γ s = liftComponent L lam Γ Y s • T s := by
    simp [T, framedTangent, smul_smul, div_eq_mul_inv]
  rw [he, add_smul]
  abel

/-- The frame of a periodic graph has constant connection when its reference stays transverse. -/
theorem Background.loopFrame_isFramedLoop {L lam a ρ₁ β : ℝ} [Fact (0 < L)] {b : Background}
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hb : b.IsSmooth L a) (hc : b.IsChart L ρ₁ f β g lam) (hl : 0 < lam)
    (htr : ∀ s, Field.cross (framedTangent lam (b.graph f g) s) (b.e₁ s) ≠ 0) :
    IsFramedLoop L lam (circleMean L (projectedConnection (framedTangent lam (b.graph f g)) b.e₁))
      (b.graph f g) (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2 := by
  let Γ := b.graph f g
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨FieldChart.graph_smooth hb hc.graph_smooth.1 hc.smooth.smooth,
    FieldChart.graph_periodic hb hc.graph_smooth.2 hc.smooth.periodic⟩
  have hT : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _, fun s ↦ by
    change lam⁻¹ • deriv Γ (s+L) = lam⁻¹ • deriv Γ s
    rw [hΓ.deriv.periodic s]⟩
  have hunit (s : ℝ) : ‖T s‖ = 1 := by
    change ‖lam⁻¹ • deriv (b.graph f g) s‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), hc.speed, inv_mul_cancel₀ hl.ne']
  obtain ⟨h₁,h₂,ho,hcross,hconn,_⟩ := periodicFrame_spec (Fact.out : 0 < L) hT
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ hunit htr
  refine ⟨⟨hl,hΓ.smooth,h₁.smooth,h₂.smooth,hc.speed,?_,hcross⟩,
    hΓ.periodic,h₁.periodic,h₂.periodic,hconn⟩
  intro s
  change Orthonormal ℝ ![periodicFrame₁ L T b.e₁ s, periodicFrame₂ L T b.e₁ s]
  rw [orthonormal_iff_ite]
  intro i j
  simpa only [Fin.succ_inj, Matrix.cons_val_succ] using (orthonormal_iff_ite.mp (ho s)) i.succ j.succ

/-- In the background frame, an ambient variation has the original normal components and tangential mean. -/
theorem Background.variation_components {L a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (y : ℝ → ℝ²) (η : ℝ → ℝ) (s : ℝ) :
    let X := b.variation y η
    ⟪X s, b.e₁ s⟫_ℝ = y s 0 ∧ ⟪X s, b.e₂ s⟫_ℝ = y s 1 ∧ ⟪X s, deriv b.c s⟫_ℝ = η s := by
  dsimp only
  have hv := hb.loop.framed
  have ht : framedTangent 1 b.c s = deriv b.c s := by simp [framedTangent]
  obtain ⟨hn₀,hn₁,hn₂⟩ := hv.normal_coeffs s (y s)
  have h₁ := hv.inner_tangent_fst s
  have h₂ := hv.inner_tangent_snd s
  rw [ht] at hn₀ h₁ h₂
  rw [variation, add_assoc]
  simp [inner_add_left, real_inner_smul_left, hn₀, hn₁, hn₂, h₁, h₂, hv.speed]

/-- The normal projections of a variation in a specified frame. -/
def variationNormal (e₁ e₂ X : ℝ → ℝ³) (s : ℝ) : ℝ² :=
  !₂[⟪X s, e₁ s⟫_ℝ, ⟪X s, e₂ s⟫_ℝ]

theorem variationNormal_smooth_periodic {L : ℝ} {e₁ e₂ X : ℝ → ℝ³} (h₁ : IsSmoothPeriodic L e₁)
    (h₂ : IsSmoothPeriodic L e₂) (hX : IsSmoothPeriodic L X) :
    IsSmoothPeriodic L (variationNormal e₁ e₂ X) := by
  refine ⟨?_, fun s ↦ by
    unfold variationNormal
    rw [h₁.periodic s,h₂.periodic s,hX.periodic s]⟩
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact hX.smooth.inner ℝ h₁.smooth
  · exact hX.smooth.inner ℝ h₂.smooth

theorem Background.variation_smooth_periodic {L a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {y : ℝ → ℝ²} {η : ℝ → ℝ} (hy : IsSmoothPeriodic L y) (hη : IsSmoothPeriodic L η) :
    IsSmoothPeriodic L (b.variation y η) := by
  have hc : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  refine ⟨?_, fun s ↦ by
    unfold variation
    rw [hc.deriv.periodic s, hb.loop.periodic_fst s, hb.loop.periodic_snd s, hy.periodic s,hη.periodic s]⟩
  have h₁ := hb.loop.framed.smooth_fst
  have h₂ := hb.loop.framed.smooth_snd
  have hde := hc.deriv.smooth
  have hy₀ := hy.smooth
  have hη₀ := hη.smooth
  unfold variation
  fun_prop

/-- In the background coordinates, take the two normal projections and then the tangential mean. -/
def Background.variationCoordinates (L : ℝ) (b : Background) (X : ℝ → ℝ³) : (ℝ → ℝ²) × ℝ :=
  (variationNormal b.e₁ b.e₂ X, circleMean L fun s ↦ ⟪X s, deriv b.c s⟫_ℝ)

theorem Background.variationCoordinates_eq {L a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {y : ℝ → ℝ²} {η : ℝ → ℝ} {β : ℝ} (hβ : circleMean L η = β) :
    b.variationCoordinates L (b.variation y η) = (y,β) := by
  refine Prod.ext (funext fun s ↦ ?_) ?_
  · obtain ⟨h₁,h₂,_⟩ := b.variation_components hb y η s
    apply WithLp.ofLp_injective
    funext j
    fin_cases j
    · exact h₁
    · exact h₂
  · change circleMean L (fun s ↦ ⟪b.variation y η s, deriv b.c s⟫_ℝ) = β
    simpa only [(funext fun s ↦ (b.variation_components hb y η s).2.2)] using hβ

end GPFilament
