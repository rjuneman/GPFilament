/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceSpeed
import all GPFilament.Curve.Frame
import GPFilament.Curve.FinitePartIdentities

/-! # Equivalence of the reduced equation and the corrected motion law -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

def graphFamily (b : ℝ → Background) (f : ℝ → ℝ → ℝ²) (g : ℝ → ℝ → ℝ) (s t : ℝ) :=
  (b t).graph (f · t) (g · t) s

def outputRate (T : ℝ) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (t s : ℝ) :=
  (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)

def SolvesGraphEquation (T α c : ℝ) (b : ℝ → Background)
    (G : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ))
    (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, toCircle L (outputRate T f β t) =
    G (toCircle L fun s ↦ (stateJet (f · t) (β t) s,backgroundJet (b t) α c s))

theorem graph_velocity_projection {R 𝔞 α c ρ ρ₁ : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²}
    {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hb : IsBackgroundPath L T R 𝔞 α c b) (hg : IsGraphPath L T ρ ρ₁ b f β g lam)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Y (s : ℝ) := derivWithin (graphFamily b f g s) (Icc 0 T) t - (b t).drift (f · t) (g · t) s
    (∀ s, outputRate T f β t s =
      (!₂[⟪Y s,(b t).e₁ s⟫_ℝ,⟪Y s,(b t).e₂ s⟫_ℝ], circleMean L (fun x ↦ ⟪Y x,deriv (b t).c x⟫_ℝ))) := by
  intro Y s
  have B := (hb.slice t ht).1.loop.framed
  have hy (x : ℝ) : Y x =
      derivWithin (g x) (Icc 0 T) t • deriv (b t).c x +
        (derivWithin (f x) (Icc 0 T) t 0 • (b t).e₁ x +
         derivWithin (f x) (Icc 0 T) t 1 • (b t).e₂ x) := by
    change derivWithin (fun τ ↦ (b τ).graph (f · τ) (g · τ) x) (Icc 0 T) t - _ = _
    rw [graph_velocity hb hg hT ht]
    abel
  have htangent (x : ℝ) : framedTangent 1 (b t).c x = deriv (b t).c x := by
    simp [framedTangent]
  have htan (x : ℝ) : ⟪Y x,deriv (b t).c x⟫_ℝ = derivWithin (g x) (Icc 0 T) t := by
    have H := (B.normal_coeffs x (derivWithin (f x) (Icc 0 T) t)).1
    rw [htangent] at H
    rw [hy,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,B.speed,H]
    ring
  have hmean := mean_time_derivative (L := L) (g := g) hT hg.smooth.snd.snd.fst ht
  have hβ : HasDerivWithinAt β _ (Icc 0 T) t :=
    hmean.congr_of_mem (fun τ hτ ↦ (hg.chart τ hτ).mean.symm) ht
  have H := B.normal_coeffs s (derivWithin (f s) (Icc 0 T) t)
  have he₁ := B.inner_tangent_fst s
  have he₂ := B.inner_tangent_snd s
  rw [htangent] at he₁ he₂
  rw [outputRate,hβ.derivWithin (uniqueDiffOn_Icc hT t ht)]
  apply Prod.ext
  · have h1 : ⟪Y s,(b t).e₁ s⟫_ℝ = derivWithin (f s) (Icc 0 T) t 0 := by
      rw [hy,inner_add_left,real_inner_smul_left,he₁,mul_zero,zero_add]
      exact H.2.1
    have h2 : ⟪Y s,(b t).e₂ s⟫_ℝ = derivWithin (f s) (Icc 0 T) t 1 := by
      rw [hy,inner_add_left,real_inner_smul_left,he₂,mul_zero,zero_add]
      exact H.2.2
    exact WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> first | exact h1.symm | exact h2.symm)
  · exact congrArg (circleMean L) (funext fun x ↦ (htan x).symm)

theorem graph_lift_identity {R 𝔞 α c ρ ρ₁ : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²}
    {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {G : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    (hF : IsFieldMap L R ρ ρ₁ U G) (hb : IsBackgroundPath L T R 𝔞 α c b)
    (hg : IsGraphPath L T ρ ρ₁ b f β g lam) (hT : 0 < T)
    (he : SolvesGraphEquation T α c b G f β)
    (hγ : IsConstantSpeedFamily L T (graphFamily b f g))
    (hclose : ∀ t ∈ Icc 0 T, ∀ s,
      0 < ⟪deriv (graphFamily b f g · t) s,deriv (b t).c s⟫_ℝ)
    (hVs : ∀ t ∈ Icc 0 T, IsSmoothPeriodic L (loopVelocity L α c (lam t) (graphFamily b f g · t))) :
    ∀ t ∈ Icc 0 T, ∀ s,
      derivWithin (graphFamily b f g s) (Icc 0 T) t =
        constantSpeedLift L (lam t) (graphFamily b f g · t)
          (loopVelocity L α c (lam t) (graphFamily b f g · t)) s := by
  intro t ht
  let Γ := (graphFamily b f g · t)
  let X := deriv (b t).c
  let F (s : ℝ) := derivWithin (graphFamily b f g s) (Icc 0 T) t
  let V := loopVelocity L α c (lam t) Γ
  let W := constantSpeedLift L (lam t) Γ V
  let u (s : ℝ) := ⟪F s - W s,X s⟫_ℝ
  have hΓ : IsSmoothPeriodic L Γ :=
    ⟨contDiff_slice hγ.embedded.smooth ht,hγ.embedded.periodic t ht⟩
  have hF' : IsSmoothPeriodic L F :=
    timeSlice_derivative_smooth hT hγ.embedded.smooth hγ.embedded.periodic ht
  have hV := hVs t ht
  have hX : IsSmoothPeriodic L X :=
    (show IsSmoothPeriodic L (b t).c from ⟨(hb.slice t ht).1.loop.framed.smooth,
      (hb.slice t ht).1.loop.periodic⟩).deriv
  have hφ : IsSmoothPeriodic L (liftComponent L (lam t) Γ V) := by
    have hs := (hΓ.deriv.deriv.smooth.inner ℝ hV.smooth).div_const (lam t)
    exact ⟨ChartPrimitive.primitive_smooth hs,ChartPrimitive.primitive_periodic hs.continuous
      (fun s ↦ congrArg (· / lam t) (periodic_inner hΓ.deriv.deriv.periodic hV.periodic s))⟩
  have hW : IsSmoothPeriodic L W :=
    ⟨hV.smooth.add ((hφ.smooth.div_const _).smul hΓ.deriv.smooth),
      hV.periodic.add (periodic_smul (fun s ↦ congrArg (· / lam t) (hφ.periodic s)) hΓ.deriv.periodic)⟩
  have hu : IsSmoothPeriodic L u :=
    ⟨(hF'.smooth.sub hW.smooth).inner ℝ hX.smooth,periodic_inner (hF'.periodic.sub hW.periodic) hX.periodic⟩
  let D := (b t).drift (f · t) (g · t)
  have hD : IsSmoothPeriodic L D := by
    have B := (hb.slice t ht).1
    have H := hg.chart t ht
    let h₀ : IsSmoothPeriodic L (fun s ↦ f s t 0) := ⟨(EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).contDiff.comp H.graph_smooth.1,
      fun s ↦ congrArg (fun x : ℝ² ↦ x 0) (H.graph_smooth.2 s)⟩
    let h₁ : IsSmoothPeriodic L (fun s ↦ f s t 1) := ⟨(EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).contDiff.comp H.graph_smooth.1,
      fun s ↦ congrArg (fun x : ℝ² ↦ x 1) (H.graph_smooth.2 s)⟩
    exact ⟨((B.c'.smooth.add (H.smooth.smooth.smul B.c'.deriv.smooth)).add
      (h₀.smooth.smul B.e₁'.smooth)).add (h₁.smooth.smul B.e₂'.smooth),
      ((B.c'.periodic.add (periodic_smul H.smooth.periodic B.c'.deriv.periodic)).add
      (periodic_smul h₀.periodic B.e₁'.periodic)).add (periodic_smul h₁.periodic B.e₂'.periodic)⟩
  have hrate := timeSlice_derivative_smooth hT hg.smooth.fst
    (fun τ hτ ↦ (hg.chart τ hτ).graph_smooth.2) ht
  have hrp : Periodic (outputRate T f β t) L := fun s ↦ Prod.ext (hrate.periodic s) rfl
  have hrc : Continuous (outputRate T f β t) := hrate.smooth.continuous.prodMk continuous_const
  have hred (s : ℝ) : outputRate T f β t s =
      ((reducedField L α c (lam t) (b t) (f · t) (g · t)).1 s,
        (reducedField L α c (lam t) (b t) (f · t) (g · t)).2) := by
    have hb' := hb.slice t ht
    have eq := he t ht
    rw [hF.eq hb'.1 hb'.2 (fun x i hi ↦ ((hg.small t ht).1 x i hi)) (hg.small t ht).2
      (hg.chart t ht)] at eq
    have P := congrArg (fun w : C(AddCircle L,ℝ²×ℝ) ↦ w (s : AddCircle L)) eq
    have hEs := hb'.1.loop.framed
    let q (x : ℝ) :=
      ((reducedField L α c (lam t) (b t) (f · t) (g · t)).1 x,
        (reducedField L α c (lam t) (b t) (f · t) (g · t)).2)
    have hM : Continuous (fun x ↦ W x - D x) := hW.smooth.continuous.sub hD.smooth.continuous
    have hMp : Periodic (fun x ↦ W x - D x) L := hW.periodic.sub hD.periodic
    have hqC : Continuous q := by
      apply Continuous.prodMk _ continuous_const
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact hM.inner hEs.smooth_fst.continuous
      · exact hM.inner hEs.smooth_snd.continuous
    have hqP : Periodic q L := fun x ↦ Prod.ext
      (WithLp.ofLp_injective 2 (funext fun i ↦ by
        fin_cases i
        · exact periodic_inner hMp hb'.1.loop.periodic_fst x
        · exact periodic_inner hMp hb'.1.loop.periodic_snd x)) rfl
    change (toCircle L (outputRate T f β t)) (s : AddCircle L) = (toCircle L q) (s : AddCircle L) at P
    rw [toCircle_apply hrc hrp,toCircle_apply hqC hqP] at P
    exact P
  have hdef (s : ℝ) : F s - W s = u s • X s := by
    have H := (hred s).symm.trans (graph_velocity_projection hb hg hT ht s)
    have h1 := congrArg (fun z : ℝ² × ℝ ↦ z.1 0) H
    have h2 := congrArg (fun z : ℝ² × ℝ ↦ z.1 1) H
    have h1' : ⟪F s - W s,(b t).e₁ s⟫_ℝ = 0 := by
      change ⟪W s - D s,(b t).e₁ s⟫_ℝ = ⟪F s - D s,(b t).e₁ s⟫_ℝ at h1
      simp only [inner_sub_left] at h1 ⊢
      linarith
    have h2' : ⟪F s - W s,(b t).e₂ s⟫_ℝ = 0 := by
      change ⟪W s - D s,(b t).e₂ s⟫_ℝ = ⟪F s - D s,(b t).e₂ s⟫_ℝ at h2
      simp only [inner_sub_left] at h2 ⊢
      linarith
    simpa only [framedTangent,inv_one,one_smul,h1',h2',zero_smul,add_zero] using
      ((hb.slice t ht).1.loop.framed.expand s (F s - W s)).symm
  have hm : circleMean L u = 0 := by
    have H := congrArg Prod.snd ((hred 0).symm.trans (graph_velocity_projection hb hg hT ht 0))
    change circleMean L (fun s ↦ ⟪W s - D s,X s⟫_ℝ) =
      circleMean L (fun s ↦ ⟪F s - D s,X s⟫_ℝ) at H
    have e : u = fun s ↦ ⟪F s - D s,X s⟫_ℝ - ⟪W s - D s,X s⟫_ℝ := by
      funext s
      simp only [u,inner_sub_left]
      ring
    have HF : Continuous (fun s ↦ ⟪F s - D s,X s⟫_ℝ) :=
      (hF'.smooth.continuous.sub hD.smooth.continuous).inner hX.smooth.continuous
    have HW : Continuous (fun s ↦ ⟪W s - D s,X s⟫_ℝ) :=
      (hW.smooth.continuous.sub hD.smooth.continuous).inner hX.smooth.continuous
    rw [e,ChartPrimitive.mean_sub HF HW,H,sub_self]
  have hnorm := (hg.chart t ht).speed
  have hpos : 0 < lam t := by
    rw [← hnorm 0]
    exact norm_pos_iff.mpr (hγ.embedded.deriv_ne_zero t ht 0)
  have hW' := lifted_speed_constraint hΓ (hV.smooth.differentiable (by simp))
    hpos hnorm (loopVelocity_normal hpos hnorm)
  have hA (s : ℝ) := hclose t ht s
  have hu0 := tangential_defect_zero (hΓ.deriv.smooth.continuous.inner hX.smooth.continuous) hA
    (hΓ.deriv.smooth.continuous.inner hX.deriv.smooth.continuous)
    (hu.smooth.differentiable (by simp)) hu.periodic hm
    (k := ⟪deriv Γ 0,deriv F 0⟫_ℝ + lam t * circleMean L (fun x ↦ ⟪deriv (deriv Γ) x,V x⟫_ℝ / lam t))
    (fun s ↦ by
      have hh := ((hF'.smooth.differentiable (by simp) s).hasDerivAt.sub
        (hW.smooth.differentiable (by simp) s).hasDerivAt)
      rw [show F-W = fun x ↦ u x • X x from funext hdef] at hh
      have hh' := ((hu.smooth.differentiable (by simp) s).hasDerivAt.smul
        (hX.smooth.differentiable (by simp) s).hasDerivAt).unique hh
      have H := congrArg (fun x ↦ ⟪deriv Γ s,x⟫_ℝ) hh'
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
        actual_speed_constraint hT hγ ht s,hW' s] at H
      linarith)
  intro s
  apply sub_eq_zero.mp
  rw [hdef,hu0,Pi.zero_apply,zero_smul]

end GPFilament.CurveExistence

end
