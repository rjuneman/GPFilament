/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionForced
public import GPFilament.Curve.CoordinateFamilyVariation

/-! # Exact reconstruction with an additional chart velocity -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Interval

namespace GPFilament

open CurveExistence FieldRecovery Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ChartVariation

variable {L : ℝ} [Fact (0 < L)]

private theorem lift_add {Γ V Y : ℝ → ℝ³} {lam : ℝ} (hΓ : IsSmoothPeriodic L Γ)
    (hV : Continuous V) (hY : Continuous Y) :
    constantSpeedLift L lam Γ (fun s ↦ V s + Y s) =
      fun s ↦ constantSpeedLift L lam Γ V s + constantSpeedLift L lam Γ Y s := by
  let a (s : ℝ) := ⟪deriv (deriv Γ) s,V s⟫_ℝ / lam
  let b (s : ℝ) := ⟪deriv (deriv Γ) s,Y s⟫_ℝ / lam
  have ha : Continuous a := (hΓ.deriv.deriv.smooth.continuous.inner hV).div_const _
  have hb : Continuous b := (hΓ.deriv.deriv.smooth.continuous.inner hY).div_const _
  have hsum : meanPrimitive L (fun s ↦ a s + b s) =
      fun s ↦ meanPrimitive L a s + meanPrimitive L b s := by
    symm
    refine ChartPrimitive.primitive_unique (L := L) (ha.add hb) (fun s ↦ ?_) ?_
    · rw [ChartPrimitive.mean_add ha hb]
      convert (ChartPrimitive.primitive_hasDerivAt (L := L) ha s).add
        (ChartPrimitive.primitive_hasDerivAt (L := L) hb s) using 1
      ring
    · rw [ChartPrimitive.mean_add (ChartPrimitive.primitive_continuous ha)
        (ChartPrimitive.primitive_continuous hb), ChartPrimitive.primitive_mean ha,
        ChartPrimitive.primitive_mean hb, add_zero]
  have he : liftComponent L lam Γ (fun s ↦ V s + Y s) =
      fun s ↦ liftComponent L lam Γ V s + liftComponent L lam Γ Y s := by
    unfold liftComponent
    simpa only [inner_add_right, add_div, a, b] using hsum
  funext s
  simp only [constantSpeedLift, he, add_div, add_smul]
  abel

private def reducedProjection (L : ℝ) (b : Background) (w : ℝ → ℝ³) (s : ℝ) : ℝ² × ℝ :=
  (!₂[⟪w s,b.e₁ s⟫_ℝ,⟪w s,b.e₂ s⟫_ℝ], circleMean L fun x ↦ ⟪w x,deriv b.c x⟫_ℝ)

omit [Fact (0 < L)] in
private theorem projection_periodic {a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {w : ℝ → ℝ³} (hw : IsSmoothPeriodic L w) : IsSmoothPeriodic L (reducedProjection L b w) := by
  have h₁ := hb.loop.framed.smooth_fst
  have h₂ := hb.loop.framed.smooth_snd
  refine ⟨?_, fun s ↦ ?_⟩
  · apply ContDiff.prodMk _ contDiff_const
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hw.smooth.inner ℝ h₁
    · exact hw.smooth.inner ℝ h₂
  · simp only [reducedProjection, hw.periodic s, hb.loop.periodic_fst s, hb.loop.periodic_snd s]

omit [Fact (0 < L)] in
private theorem projection_add {a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {u v : ℝ → ℝ³} (hu : Continuous u) (hv : Continuous v) (s : ℝ) :
    reducedProjection L b (fun x ↦ u x + v x) s =
      reducedProjection L b u s + reducedProjection L b v s := by
  have ht := (hb.loop.framed.smooth.deriv' (n := ∞)).continuous
  apply Prod.ext
  · exact WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i <;> exact inner_add_left _ _ _)
  · change circleMean L (fun x ↦ ⟪u x+v x,deriv b.c x⟫_ℝ) = _
    simp_rw [inner_add_left]
    exact ChartPrimitive.mean_add (hu.inner ht) (hv.inner ht)

end ChartVariation

open ChartVariation ChartMotion in
/-- A7: the exact motion of the curve when the equation in the chart has the forcing of a normal field `Y` and a further term `F`, whose last component is constant along the
curve. The velocity is the constant-speed lift of the corrected velocity and `Y`, plus the variation of the curve with the components `F`. -/
theorem perturbed_graph_motion {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Y : ℝ → ℝ → ℝ³} {F : ℝ → ℝ → ℝ² × ℝ}, 0 < T →
      IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T r ρ₁ b f β g lam →
      let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (b t).graph (f · t) (g · t) s
      (∀ t ∈ Icc 0 T, IsSmoothPeriodic L (Y · t) ∧ ∀ s, ⟪deriv (γ · t) s, Y s t⟫_ℝ = 0) →
      (∀ t ∈ Icc 0 T, IsSmoothPeriodic L (F · t) ∧ ∀ s, (F s t).2 = (F 0 t).2) →
      (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s)) + toCircle L (chartForcing L (lam t) (b t) (γ · t) (Y · t)) + toCircle L (F · t)) →
      IsConstantSpeedFamily L T γ ∧ ∃ θ : ℝ → ℝ → ℝ, ∀ t ∈ Icc 0 T,
        (b t).IsChartVariation L (f · t) (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧ ∀ s,
        derivWithin (γ s) (Icc 0 T) t = constantSpeedLift L (lam t) (γ · t) (fun s ↦ loopVelocity L δ 𝔠 (lam t) (γ · t) s + Y s t) s +
          (b t).variation (fun s ↦ (F s t).1) (θ · t) s := by
  by_cases hR : 0 < R
  · obtain ⟨r₀,_,σ,hσ,K,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
    obtain ⟨r,hr,hrρ,_,hrec⟩ := Coordinate.exists_recoveredGraph S h𝔾 hR hσ
    refine ⟨r,hr,hrρ,?_⟩
    intro T 𝔞 δ 𝔠 b f β g lam Y Z hT hb hg γ hY hZ hEq
    have hG (t : ℝ) (ht : t ∈ Icc 0 T) :=
      hrec (hb.slice t ht).1 (hb.slice t ht).2 (hg.chart t ht) (hg.small t ht).1 (hg.small t ht).2
    have hγ := graph_constant_speed hT hR hb hg (fun t ht ↦ (hG t ht).near)
    refine ⟨hγ,fun s t ↦
      ⟪derivWithin (γ s) (Icc 0 T) t -
        constantSpeedLift L (lam t) (γ · t) (fun s ↦ loopVelocity L δ 𝔠 (lam t) (γ · t) s + Y s t) s,
        deriv (b t).c s⟫_ℝ,?_⟩
    intro t ht
    let Γ := (γ · t)
    let X := deriv (b t).c
    let F (s : ℝ) := derivWithin (γ s) (Icc 0 T) t
    let V := loopVelocity L δ 𝔠 (lam t) Γ
    let VY := fun s ↦ V s + Y s t
    let W := constantSpeedLift L (lam t) Γ VY
    let WY := constantSpeedLift L (lam t) Γ (Y · t)
    let WB := constantSpeedLift L (lam t) Γ V
    let D := (b t).drift (f · t) (g · t)
    let u (s : ℝ) := ⟪F s - W s,X s⟫_ℝ
    have hb' := hb.slice t ht
    have hg' := hg.chart t ht
    have hΓ : IsSmoothPeriodic L Γ :=
      ⟨contDiff_slice hγ.embedded.smooth ht,hγ.embedded.periodic t ht⟩
    have hFs : IsSmoothPeriodic L F :=
      CurveExistence.timeSlice_derivative_smooth hT hγ.embedded.smooth hγ.embedded.periodic ht
    have hVs : IsSmoothPeriodic L V := by
      change IsSmoothPeriodic L (loopVelocity L δ 𝔠 (lam t) (graphFamily b f g · t))
      rw [← speed_eq_chart hg']
      exact loopVelocity_smooth hT hγ ht
    have hYs := (hY t ht).1
    have hVY : IsSmoothPeriodic L VY := ⟨hVs.smooth.add hYs.smooth,hVs.periodic.add hYs.periodic⟩
    have hW := lift_smooth_periodic (lam := lam t) hΓ hVY
    have hWB := lift_smooth_periodic (lam := lam t) hΓ hVs
    have hWY := lift_smooth_periodic (lam := lam t) hΓ hYs
    have hX : IsSmoothPeriodic L X :=
      (show IsSmoothPeriodic L (b t).c from ⟨hb'.1.loop.framed.smooth,hb'.1.loop.periodic⟩).deriv
    have hD : IsSmoothPeriodic L D := by
      let h₀ : IsSmoothPeriodic L (fun s ↦ f s t 0) :=
        ⟨(EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).contDiff.comp hg'.graph_smooth.1,
          fun s ↦ congrArg (fun x : ℝ² ↦ x 0) (hg'.graph_smooth.2 s)⟩
      let h₁ : IsSmoothPeriodic L (fun s ↦ f s t 1) :=
        ⟨(EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).contDiff.comp hg'.graph_smooth.1,
          fun s ↦ congrArg (fun x : ℝ² ↦ x 1) (hg'.graph_smooth.2 s)⟩
      exact ⟨((hb'.1.c'.smooth.add (hg'.smooth.smooth.smul hb'.1.c'.deriv.smooth)).add
        (h₀.smooth.smul hb'.1.e₁'.smooth)).add (h₁.smooth.smul hb'.1.e₂'.smooth),
        ((hb'.1.c'.periodic.add (periodic_smul hg'.smooth.periodic hb'.1.c'.deriv.periodic)).add
        (periodic_smul h₀.periodic hb'.1.e₁'.periodic)).add (periodic_smul h₁.periodic hb'.1.e₂'.periodic)⟩
    have hQ : IsSmoothPeriodic L (fun s ↦ WB s - D s) :=
      ⟨hWB.smooth.sub hD.smooth,hWB.periodic.sub hD.periodic⟩
    have hrate := CurveExistence.timeSlice_derivative_smooth hT hg.smooth.fst
      (fun τ hτ ↦ (hg.chart τ hτ).graph_smooth.2) ht
    have hrp : Periodic (outputRate T f β t) L := fun s ↦ Prod.ext (hrate.periodic s) rfl
    have hrc : Continuous (outputRate T f β t) := hrate.smooth.continuous.prodMk continuous_const
    have hred (s : ℝ) : outputRate T f β t s = reducedProjection L (b t) (fun s ↦ W s - D s) s + Z s t := by
      have eq := hEq t ht
      rw [h𝔾.eq hb'.1 hb'.2 (fun s i hi ↦ ((hg.small t ht).1 s i hi).trans_le hrρ)
        ((hg.small t ht).2.trans_le hrρ) hg'] at eq
      have H := congrArg (fun w : C(AddCircle L,ℝ²×ℝ) ↦ w (s : AddCircle L)) eq
      change (toCircle L (outputRate T f β t)) (s : AddCircle L) =
        (toCircle L (reducedProjection L (b t) (fun s ↦ WB s - D s))) (s : AddCircle L) +
        (toCircle L (reducedProjection L (b t) WY)) (s : AddCircle L) +
        (toCircle L (Z · t)) (s : AddCircle L) at H
      have hproj := projection_periodic hb'.1 hQ
      have hFY := projection_periodic hb'.1 hWY
      rw [toCircle_apply hrc hrp, toCircle_apply hproj.smooth.continuous hproj.periodic,
        toCircle_apply hFY.smooth.continuous hFY.periodic,
        toCircle_apply (hZ t ht).1.smooth.continuous (hZ t ht).1.periodic] at H
      rw [H,← projection_add hb'.1 hQ.smooth.continuous hWY.smooth.continuous]
      congr 2
      funext x
      have hw : W x = WB x + WY x :=
        congrFun (lift_add (lam := lam t) hΓ hVs.smooth.continuous hYs.smooth.continuous) x
      rw [hw]
      abel
    have hdef (s : ℝ) : F s - W s = (b t).variation (fun s ↦ (Z s t).1) u s := by
      have H := (hred s).symm.trans (graph_velocity_projection hb hg hT ht s)
      have h1 := congrArg (fun z : ℝ² × ℝ ↦ z.1 0) H
      have h2 := congrArg (fun z : ℝ² × ℝ ↦ z.1 1) H
      have h1' : ⟪F s - W s,(b t).e₁ s⟫_ℝ = (Z s t).1 0 := by
        change ⟪W s - D s,(b t).e₁ s⟫_ℝ + (Z s t).1 0 = ⟪F s - D s,(b t).e₁ s⟫_ℝ at h1
        simp only [inner_sub_left] at h1 ⊢
        linarith
      have h2' : ⟪F s - W s,(b t).e₂ s⟫_ℝ = (Z s t).1 1 := by
        change ⟪W s - D s,(b t).e₂ s⟫_ℝ + (Z s t).1 1 = ⟪F s - D s,(b t).e₂ s⟫_ℝ at h2
        simp only [inner_sub_left] at h2 ⊢
        linarith
      simpa only [Background.variation,framedTangent,inv_one,one_smul,h1',h2'] using
        (hb'.1.loop.framed.expand s (F s - W s)).symm
    have hm : circleMean L u = (Z 0 t).2 := by
      have H := congrArg Prod.snd ((hred 0).symm.trans (graph_velocity_projection hb hg hT ht 0))
      change circleMean L (fun s ↦ ⟪W s - D s,X s⟫_ℝ) + (Z 0 t).2 =
        circleMean L (fun s ↦ ⟪F s - D s,X s⟫_ℝ) at H
      have e : u = fun s ↦ ⟪F s - D s,X s⟫_ℝ - ⟪W s - D s,X s⟫_ℝ := by
        funext s
        simp only [u,inner_sub_left]
        ring
      have hF' : Continuous (fun s ↦ ⟪F s-D s,X s⟫_ℝ) :=
        (hFs.smooth.continuous.sub hD.smooth.continuous).inner hX.smooth.continuous
      have hW'' : Continuous (fun s ↦ ⟪W s-D s,X s⟫_ℝ) :=
        (hW.smooth.continuous.sub hD.smooth.continuous).inner hX.smooth.continuous
      rw [e,ChartPrimitive.mean_sub hF' hW'',← H,add_sub_cancel_left]
    have hnorm := hg'.speed
    have hpos : 0 < lam t := by linarith [(hG t ht).speed_pos]
    have hnormal (s : ℝ) : ⟪deriv Γ s,VY s⟫_ℝ = 0 := by
      have hN : ⟪deriv Γ s,V s⟫_ℝ = 0 := loopVelocity_normal hpos hnorm s
      have hNy : ⟪deriv Γ s,Y s t⟫_ℝ = 0 := (hY t ht).2 s
      simp only [VY,inner_add_right,hN,hNy,add_zero]
    have hW' := lifted_speed_constraint hΓ (hVY.smooth.differentiable (by simp)) hpos hnorm hnormal
    have hu : IsSmoothPeriodic L u :=
      ⟨(hFs.smooth.sub hW.smooth).inner ℝ hX.smooth,periodic_inner
        (hFs.periodic.sub hW.periodic) hX.periodic⟩
    refine ⟨⟨hu,hm,?_⟩,fun s ↦ by have H := hdef s; change F s = W s + _; exact (sub_eq_iff_eq_add'.mp H)⟩
    refine ⟨⟪deriv Γ 0,deriv F 0⟫_ℝ +
      lam t * circleMean L (fun x ↦ ⟪deriv (deriv Γ) x,VY x⟫_ℝ / lam t),fun s ↦ ?_⟩
    have he : (b t).variation (fun s ↦ (Z s t).1) u = F-W := (funext hdef).symm
    rw [he]
    change ⟪deriv Γ s,deriv (F-W) s⟫_ℝ = _
    have H : ⟪deriv Γ s,deriv F s⟫_ℝ = ⟪deriv Γ 0,deriv F 0⟫_ℝ :=
      actual_speed_constraint hT hγ ht s
    rw [deriv_sub (hFs.smooth.differentiable (by simp) s)
      (hW.smooth.differentiable (by simp) s),inner_sub_right,H,hW' s]
    ring
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,?_⟩
    intro T 𝔞 δ 𝔠 b f β g lam Y Z hT hb
    exact (hR ((Coordinate.background_bound_one (hb.slice 0 ⟨le_rfl,hT.le⟩).1
      (hb.slice 0 ⟨le_rfl,hT.le⟩).2).trans' zero_lt_one)).elim

end GPFilament
