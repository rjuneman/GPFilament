/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceLaw
public import GPFilament.Basic.CoreConstant
import GPFilament.Curve.FinitePartIdentities
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The tangential gauge in the refined motion law -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)] {γ : ℝ → ℝ → ℝ³}

theorem loopVelocity_smooth {α c : ℝ} {lam : ℝ} (hT : 0 < T)
    (hγ : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSmoothPeriodic L (loopVelocity L α c lam (γ · t)) := by
  let Γ := (γ · t)
  have H : IsSmoothPeriodic L Γ := ⟨contDiff_slice hγ.embedded.smooth ht,hγ.embedded.periodic t ht⟩
  have hN : IsSmoothPeriodic L (loopField L Γ) :=
    ⟨contDiff_slice (f := fun s t ↦ loopField L (γ · t) s) (loopField_smooth hT hγ.embedded) ht,loopField_periodic hγ.embedded ht⟩
  have hτ : IsSmoothPeriodic L (fun s ↦ lam⁻¹ • deriv Γ s) :=
    ⟨H.deriv.smooth.const_smul _,fun s ↦ congrArg (lam⁻¹ • ·) (H.deriv.periodic s)⟩
  have hn : IsSmoothPeriodic L (tangentialField L lam Γ) :=
    ⟨hN.smooth.inner ℝ hτ.smooth,periodic_inner hN.periodic hτ.periodic⟩
  have hx := (Field.cross.contDiff.comp H.deriv.smooth).clm_apply H.deriv.deriv.smooth
  refine ⟨(hx.const_smul _).add ((hN.smooth.sub ((hn.smooth.div_const _).smul H.deriv.smooth)).const_smul _),?_⟩
  intro s
  change loopVelocity L α c lam Γ (s+L) = loopVelocity L α c lam Γ s
  unfold loopVelocity
  simp only [← Field.cross_apply,hN.periodic s,hn.periodic s,H.deriv.periodic s,H.deriv.deriv.periodic s]

omit [Fact (0 < L)] in
theorem speed_eq_chart {ρ₁ : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {t : ℝ}
    (h : (b t).IsChart L ρ₁ (f · t) (β t) (g · t) (lam t)) :
    speed (graphFamily b f g) t = lam t := h.speed 0

def gaugeField (L α c : ℝ) (γ : ℝ → ℝ → ℝ³) (s t : ℝ) :=
  liftComponent L (speed γ t) (γ · t) (loopVelocity L α c (speed γ t) (γ · t)) s

theorem gaugeSlice {δ ε : ℝ} {w : ℝ → ℝ} (hT : 0 < T)
    (hγ : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let a := (gaugeField L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) γ · t)
    let V := (correctedVelocity L δ ε w γ · t)
    IsSmoothPeriodic L a ∧ circleMean L a = 0 ∧
      (∀ s, HasDerivAt a (speed γ t * (⟪curvature γ s t,V s⟫_ℝ -
        circleMean L (fun x ↦ ⟪curvature γ x t,V x⟫_ℝ))) s) ∧
      IntervalIntegrable (fun s ↦ ⟪curvature γ s t,V s⟫_ℝ) volume 0 L := by
  let lam₀ := speed γ t
  let Γ := (γ · t)
  let V := (correctedVelocity L δ ε w γ · t)
  let q (s : ℝ) := ⟪curvature γ s t,V s⟫_ℝ
  have hlam : 0 < lam₀ := norm_pos_iff.mpr (hγ.embedded.deriv_ne_zero t ht 0)
  have he : V = loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) lam₀ Γ :=
    funext (corrected_eq_loopVelocity hγ ht)
  have hV : IsSmoothPeriodic L V := he.symm ▸ loopVelocity_smooth (α := |Real.log ε|⁻¹)
    (c := coreConstant w (δ/ε)) (lam := lam₀) hT hγ ht
  have hΓ : IsSmoothPeriodic L Γ := ⟨contDiff_slice hγ.embedded.smooth ht,hγ.embedded.periodic t ht⟩
  have hK : IsSmoothPeriodic L (curvature γ · t) :=
    ⟨hΓ.deriv.deriv.smooth.const_smul _,fun s ↦ congrArg ((speed γ t ^ 2)⁻¹ • ·) (hΓ.deriv.deriv.periodic s)⟩
  have hq : IsSmoothPeriodic L q := ⟨hK.smooth.inner ℝ hV.smooth,periodic_inner hK.periodic hV.periodic⟩
  have ha : (gaugeField L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) γ · t) =
      meanPrimitive L (fun s ↦ lam₀ * q s) := by
    change meanPrimitive L (fun s ↦ ⟪deriv (deriv Γ) s,
      loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) lam₀ Γ s⟫_ℝ / lam₀) = _
    rw [← he]
    apply congrArg (meanPrimitive L)
    funext s
    change ⟪deriv (deriv Γ) s,V s⟫_ℝ / lam₀ =
      lam₀ * ⟪(lam₀ ^ 2)⁻¹ • deriv (deriv Γ) s,V s⟫_ℝ
    rw [real_inner_smul_left]
    field_simp [hlam.ne']
  have hs : ContDiff ℝ ∞ (fun s ↦ lam₀ * q s) := contDiff_const.mul hq.smooth
  have hp : Periodic (fun s ↦ lam₀ * q s) L := fun s ↦ congrArg (lam₀ * ·) (hq.periodic s)
  dsimp only
  rw [ha]
  refine ⟨⟨ChartPrimitive.primitive_smooth hs,ChartPrimitive.primitive_periodic hs.continuous hp⟩,
    ChartPrimitive.primitive_mean hs.continuous,fun s ↦ ?_,hq.smooth.continuous.intervalIntegrable _ _⟩
  rw [mul_sub,← ChartPrimitive.mean_mul]
  exact ChartPrimitive.primitive_hasDerivAt hs.continuous s

omit [Fact (0 < L)] in
theorem smooth_speed (hT : 0 < T) (hγ : IsEmbeddedFamily L T γ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ speed γ p.2) (timeSlab T) := by
  have H : MapsTo (fun p : ℝ × ℝ ↦ ((0:ℝ),p.2)) (timeSlab T) (timeSlab T) :=
    fun p hp ↦ ⟨mem_univ _,hp.2⟩
  have H' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (γ · p.2) 0) (timeSlab T) :=
    (contDiffOn_deriv hT hγ.smooth).comp (contDiff_const.prodMk contDiff_snd).contDiffOn H
  exact H'.norm ℝ (fun p hp ↦ hγ.deriv_ne_zero p.2 hp.2 0)

theorem law_of_lift {δ ε : ℝ} {w : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ³}
    (hT : 0 < T) (hγ : IsConstantSpeedFamily L T γ) (hinit : ∀ s, γ s 0 = γ₀ s 0)
    (hw : 0 < w (δ / ε)) (hcore : IntervalIntegrable (coreIntegrand w) volume 0 (δ / ε))
    (hvel : ∀ t ∈ Icc 0 T, ∀ s, derivWithin (γ s) (Icc 0 T) t =
      constantSpeedLift L (speed γ t) (γ · t)
        (loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) (speed γ t) (γ · t)) s) :
    SolvesRefinedLaw L T δ ε w γ₀ γ
      (gaugeField L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) γ) := by
  let a := gaugeField L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) γ
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      derivWithin (γ s) (Icc 0 T) t = a s t • unitTangent γ s t + correctedVelocity L δ ε w γ s t := by
    rw [hvel t ht s,corrected_eq_loopVelocity hγ ht,constantSpeedLift,add_comm]
    simp only [unitTangent,gaugeField,a,smul_smul,div_eq_mul_inv]
  refine ⟨hγ,hinit,?_,fun t ht ↦ (gaugeSlice (δ := δ) (ε := ε) (w := w) hT hγ ht).1.periodic,
    hv,fun t ht s ↦ ?_,fun t ht ↦ ?_,hw,hcore,fun t ht ↦ ?_⟩
  · have hs : ContDiffOn ℝ ∞ (uncurry fun s t ↦ deriv (γ · t) s) (timeSlab T) :=
      contDiffOn_deriv hT hγ.embedded.smooth
    have H := (contDiffOn_derivWithin hT hγ.embedded.smooth).inner ℝ hs
    have hn := smooth_speed hT hγ.embedded
    refine (H.div hn (fun p hp ↦ norm_ne_zero_iff.mpr (hγ.embedded.deriv_ne_zero p.2 hp.2 0))).congr ?_
    intro ⟨s,t⟩ hp
    change a s t = ⟪derivWithin (γ s) (Icc 0 T) t,deriv (γ · t) s⟫_ℝ / speed γ t
    have hl := norm_pos_iff.mpr (hγ.embedded.deriv_ne_zero t hp.2 0)
    let V := loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) (speed γ t) (γ · t)
    have hNv : ⟪V s,deriv (γ · t) s⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (loopVelocity_normal hl (hγ.norm_deriv t hp.2) s)
    rw [hv t hp.2 s,corrected_eq_loopVelocity hγ hp.2 s,inner_add_left,real_inner_smul_left,
      unitTangent,real_inner_smul_left,real_inner_self_eq_norm_sq,hγ.norm_deriv t hp.2 s,hNv,add_zero]
    have hne : speed γ t ≠ 0 := hl.ne'
    field_simp [hne]
  · simpa only [mean_eq_average] using (gaugeSlice (δ := δ) (ε := ε) (w := w) hT hγ ht).2.2.1 s |>.deriv
  · simpa only [mean_eq_average] using (gaugeSlice (δ := δ) (ε := ε) (w := w) hT hγ ht).2.1
  · exact ⟨fun s ↦ (finitePartIntegrand_eq Fact.out hγ ht s).2,
      (gaugeSlice (δ := δ) (ε := ε) (w := w) hT hγ ht).2.2.2⟩

theorem lift_of_law {δ ε : ℝ} {w : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ}
    (hT : 0 < T) (h : SolvesRefinedLaw L T δ ε w γ₀ γ a) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    derivWithin (γ s) (Icc 0 T) t = constantSpeedLift L (speed γ t) (γ · t)
      (loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) (speed γ t) (γ · t)) s := by
  let a₀ := (gaugeField L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) γ · t)
  have H := gaugeSlice (δ := δ) (ε := ε) (w := w) hT h.constant_speed ht
  have hd : ∀ x, deriv (a · t) x = deriv a₀ x := fun x ↦ by
    rw [(H.2.2.1 x).deriv,h.gauge t ht x,mean_eq_average]
  have hc : ∃ k : ℝ, (fun x ↦ a x t - a₀ x) = fun _ ↦ k := by
    refine ⟨a 0 t - a₀ 0,funext fun x ↦ is_const_of_deriv_eq_zero (f := fun s ↦ a s t - a₀ s) ?_ ?_ x 0⟩
    · exact (contDiff_slice h.smooth ht).differentiable (by simp) |>.sub (H.1.smooth.differentiable (by simp))
    · intro x
      change deriv ((a · t) - a₀) x = 0
      rw [deriv_sub ((contDiff_slice h.smooth ht).differentiable (by simp) x)
        (H.1.smooth.differentiable (by simp) x),hd,sub_self]
  obtain ⟨k,hk⟩ := hc
  have hkm := congrArg (circleMean L) hk
  rw [ChartPrimitive.mean_sub (contDiff_slice h.smooth ht).continuous H.1.smooth.continuous,
    mean_eq_average (a · t),h.mean_zero t ht,H.2.1,sub_zero,ChartPrimitive.mean_const] at hkm
  have ha : a s t = a₀ s := sub_eq_zero.mp ((congrFun hk s).trans hkm.symm)
  rw [h.velocity t ht s,ha,corrected_eq_loopVelocity h.constant_speed ht,constantSpeedLift,add_comm]
  simp only [a₀,gaugeField,unitTangent,smul_smul,div_eq_mul_inv]

end GPFilament.CurveExistence

end
