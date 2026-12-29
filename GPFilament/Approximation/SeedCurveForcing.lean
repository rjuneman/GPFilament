/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurvePath
public import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ChartForcingOperator
import GPFilament.Approximation.ChartVariationMotion
import GPFilament.Curve.CoordinateLocal

/-! # Lifting the translation forcing to the curve chart -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.SeedCurve

open ChartForcing ChartMotion MotionTaylor PhaseKernel FieldRecovery FieldChart FieldMaps Coordinate ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem chart_normal_forcing_bound {L R ρ ρ₁ 𝔞 : ℝ} [Fact (0 < L)] (hR : 0 < R)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C ≥ 0,
      ∀ {T δ c B : ℝ} {b : ℝ → Background} {u : ℝ → ℝ → State}
        {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Y : ℝ → ℝ → ℝ³},
        0 < T → IsBackgroundFamily L R 𝔞 δ c (k+1) N (Icc 0 T) b →
        IsGraphFamily L r (Icc 0 T) u → IsBoundedFamily (k+9) (fun _ ↦ N) (Icc 0 T) u →
        IsChartFamily L ρ₁ (Icc 0 T) b u g lam →
        JetBound k (Slab T) (uncurry Y) B → PeriodicFamily L (Icc 0 T) (uncurry Y) →
        let Γ (s t : ℝ) := (b t).graph (fun x ↦ (u x t).1) (g · t) s
        (∀ t ∈ Icc 0 T, ∀ s, ⟪deriv (Γ · t) s,Y s t⟫_ℝ = 0) →
        JetBound k (Slab T) (uncurry fun s t ↦ chartForcing L (lam t) (b t) (Γ · t) (Y · t) s)
          (C*B) := by
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,hrσ,hrec⟩ := exists_recoveredGraph S h𝔾 hR hσ
  refine ⟨r,hr,hrρ,?_⟩
  intro k N
  let M := max N 0
  have hM : 0 ≤ M := le_max_right _ _
  let B₀ : NNReal := ⟨M+1,by linarith⟩
  let K := orbitCompact L r R B₀
  let F : Path L InputJet → (Path L ℝ³ →L[ℝ] State) := forcingOperatorAt S (0 : AddCircle L)
  have hKO : K ⊆ chartReady S := fun _ hz ↦ FieldClosed.bounded_ready S hrσ hz.2
  obtain ⟨A,hA,hComp⟩ := compact_composition (F := F) (Z := ℝ × ℝ) (chartReady_open S)
    (forcingOperatorAt_smooth S 0) (orbitCompact_compact r R B₀) hKO k hM
  refine ⟨(2:ℝ)^k*A,by positivity,?_⟩
  intro T δ c B b u g lam Y hT hb hu hU hChart hY hp Γ hN
  let V := Icc (0:ℝ) T
  have hV := uniqueDiffOn_Icc hT
  have hS := unique hT
  have hVc : Convex ℝ V := convex_Icc _ _
  let Z := Slab T
  let d (x : ℝ × ℝ) := backgroundJet (b x.2) δ c x.1
  let J := chartInputFamily d u
  let p := circleFamily L J
  have hVne : V.Nonempty := ⟨0,le_rfl,hT.le⟩
  have hd := (familyJet hVne hb.jet).mono (le_max_left N 0)
  have hU' := (familyJet hVne hU).mono (le_max_left N 0)
  have hJ : JetBound (k+1) Z J M := inputFamily_jet hV hU' hd
  have hpJ : PeriodicFamily L V J :=
    inputFamily_periodic (fun t ht ↦ (hu t ht).1)
      (backgroundFamily_periodic (fun t ht ↦ (hb.slice t ht).1))
  have hP := circleFamily_bound hVc hV hJ hpJ
  have hMem (x : ℝ × ℝ) (hx : x ∈ Z) : p x ∈ K :=
    orbit_mem hV hb hu hU.smooth ((hJ.of_le_order (by omega : 1 ≤ k+1)).mono
      (le_add_of_nonneg_right zero_le_one)) hx
  have hSeg (x : ℝ × ℝ) (hx : x ∈ Z) (t : ℝ) (_ : t ∈ MotionTaylor.unitInterval) : p x + t • (0 : ℝ × ℝ → Path L InputJet) x ∈ K := by
    simpa only [Pi.zero_apply,smul_zero,add_zero] using hMem x hx
  have hZero : JetBound k Z (0 : (ℝ × ℝ) → Path L InputJet) 0 :=
    (JetBound.const (N := k) (S := Z) (0 : Path L InputJet)).mono (by simp)
  obtain ⟨hF,_,_,_⟩ := hComp (v := 0) (w := 0) (η := 0) (convex_univ.prod hVc) hS zero_le_one
    (hP.of_le_order (by omega)) hZero hSeg
  have hY' := circleFamily_bound hVc hV hY hp
  have h := jet_eval hF hY' hS
  refine h.congr ?_
  intro x hx
  have hr := recovered_slice (S := S) hb hrec hu hU.smooth hChart hx.2
  have hf := (hChart x.2 hx.2).graph_smooth
  let V₀ := toCircle L (Y · x.2)
  have he (s : ℝ) : V₀ (s : AddCircle L) = Y s x.2 :=
    toCircle_apply (slice_smooth hY.smooth hx.2).continuous (hp _ hx.2) s
  change chartForcing L (lam x.2) (b x.2) (Γ · x.2) (Y · x.2) x.1 =
    forcingOperatorAt S 0 (p x) (circleFamily L (uncurry Y) x)
  rw [show p x = _ from orbit_input hu hJ.smooth hpJ hx,
    show circleFamily L (uncurry Y) x = translateCircle x.1 V₀ from circleFamily_translate hY.smooth hp hx,
    forcingOperatorAt_translate S x.1 hr.loopDomain.1,zero_add,
    forcingOperatorAt_actual S (hb.slice x.2 hx.2).1 hf.1 hf.2 hr]
  congr 1
  funext s
  have hDot : ⟪Y s x.2,deriv (Γ · x.2) s⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hN _ hx.2 s)
  rw [he,real_inner_smul_right,hDot,mul_zero,zero_smul,sub_zero]

/-- The last component of the forcing is a mean, so it is the same at every point. -/
private theorem chartForcing_snd (L lam : ℝ) (b : Background) (Γ Y : ℝ → ℝ³) (s x : ℝ) :
    (chartForcing L lam b Γ Y s).2 = (chartForcing L lam b Γ Y x).2 := by
  have h (r : ℝ) : (chartForcing L lam b Γ Y r).2 =
      circleMean L fun σ ↦ ⟪constantSpeedLift L lam Γ Y σ,deriv b.c σ⟫_ℝ := rfl
  rw [h,h]

theorem chart_forcing_lift {L 𝔞 lam : ℝ} [Fact (0 < L)] {b : Background}
    (hb : b.IsSmooth L 𝔞) {f : ℝ → ℝ²} {g : ℝ → ℝ} {Y : ℝ → ℝ³}
    (hY : IsSmoothPeriodic L Y)
    {e₁ e₂ : ℝ → ℝ³} (hΓ : IsFramedCurve lam (b.graph f g) e₁ e₂)
    (hΓp : Periodic (b.graph f g) L)
    (hn : ∀ s, ⟪deriv (b.graph f g) s,Y s⟫_ℝ = 0) :
    let Γ := b.graph f g
    let W := constantSpeedLift L lam Γ Y
    let F := chartForcing L lam b Γ Y
    let θ (s : ℝ) := ⟪W s,deriv b.c s⟫_ℝ
    IsSmoothPeriodic L F ∧ (∀ s, (F s).2 = (F 0).2) ∧
    b.IsChartVariation L f g (fun s ↦ (F s).1) (F 0).2 θ ∧
    b.variation (fun s ↦ (F s).1) θ = W := by
  intro Γ W F θ
  have hΓs : IsSmoothPeriodic L Γ := ⟨hΓ.smooth,hΓp⟩
  have hW := ChartMotion.lift_smooth_periodic (lam := lam) hΓs hY
  have hF : IsSmoothPeriodic L F := by
    have h₁ := hb.loop.framed.smooth_fst
    have h₂ := hb.loop.framed.smooth_snd
    refine ⟨?_,fun s ↦ ?_⟩
    · apply ContDiff.prodMk _ contDiff_const
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact hW.smooth.inner ℝ h₁
      · exact hW.smooth.inner ℝ h₂
    · change chartForcing L lam b Γ Y (s+L) = chartForcing L lam b Γ Y s
      simp only [chartForcing,show constantSpeedLift L lam Γ Y (s+L) =
        constantSpeedLift L lam Γ Y s from hW.periodic s,hb.loop.periodic_fst s,hb.loop.periodic_snd s]
  have hb₀ : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hθ : IsSmoothPeriodic L θ :=
    ⟨hW.smooth.inner ℝ hb₀.deriv.smooth,CurveExistence.periodic_inner hW.periodic hb₀.deriv.periodic⟩
  have hEq : b.variation (fun s ↦ (F s).1) θ = W := by
    funext s
    simpa only [Background.variation, F,chartForcing,θ,framedTangent,inv_one,one_smul,
      PiLp.toLp_apply,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      (hb.loop.framed.expand s (W s))
  refine ⟨hF,fun s ↦ chartForcing_snd _ _ _ _ _ s 0,⟨hθ,rfl,?_⟩,hEq⟩
  rw [hEq]
  exact ⟨_,Coordinate.lifted_speed_constraint hΓs (hY.smooth.differentiable (by simp))
    hΓ.pos hΓ.speed hn⟩

end GPFilament.SeedCurve
