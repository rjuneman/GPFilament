/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceVelocity
import all GPFilament.Geometry.NormalConnection
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! # The speed constraint and the tangential defect -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem periodic_inner {x y : ℝ → ℝ³} (hx : Periodic x L) (hy : Periodic y L) :
    Periodic (fun s ↦ ⟪x s,y s⟫_ℝ) L := fun s ↦ by dsimp only; rw [hx s,hy s]

omit [Fact (0 < L)] in
theorem periodic_smul {x : ℝ → ℝ} {y : ℝ → ℝ³} (hx : Periodic x L) (hy : Periodic y L) :
    Periodic (fun s ↦ x s • y s) L := fun s ↦ by dsimp only; rw [hx s,hy s]

omit [Fact (0 < L)] in
/-- The lift of a normal velocity has constant tangential derivative along the curve. -/
theorem lifted_speed_constraint {lam : ℝ} {Γ Y : ℝ → ℝ³}
    (hΓ : IsSmoothPeriodic L Γ) (hY : Differentiable ℝ Y) (hl : 0 < lam)
    (hlam : ∀ s, ‖deriv Γ s‖ = lam) (hN : ∀ s, ⟪deriv Γ s,Y s⟫_ℝ = 0) :
    ∀ s, ⟪deriv Γ s,deriv (constantSpeedLift L lam Γ Y) s⟫_ℝ =
      -lam * circleMean L (fun x ↦ ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam) := by
  intro s
  let g (x : ℝ) := ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam
  let φ := meanPrimitive L g
  have hg : Continuous g := (hΓ.deriv.deriv.smooth.continuous.inner hY.continuous).div_const _
  have hφ := ChartPrimitive.primitive_hasDerivAt (L := L) hg s
  have hΓ' := ((hΓ.deriv.smooth.differentiable (by simp) s).hasDerivAt)
  have hV : HasDerivAt (constantSpeedLift L lam Γ Y)
      (deriv Y s + ((g s - circleMean L g) / lam) • deriv Γ s + (φ s / lam) • deriv (deriv Γ) s) s := by
    have h := (hY s).hasDerivAt.add ((hφ.div_const lam).smul hΓ')
    exact h.congr_deriv (by abel)
  have ho : ⟪deriv Γ s,deriv (deriv Γ) s⟫_ℝ = 0 := by
    have h := deriv_inner_of_const (hΓ.deriv.smooth.differentiable (by simp))
      (hΓ.deriv.smooth.differentiable (by simp)) (fun u ↦ by
        rw [real_inner_self_eq_norm_sq,hlam]) s
    linarith [real_inner_comm (deriv Γ s) (deriv (deriv Γ) s)]
  have hn : ⟪deriv Γ s,deriv Y s⟫_ℝ = -⟪deriv (deriv Γ) s,Y s⟫_ℝ := by
    have h := deriv_inner_of_const (hΓ.deriv.smooth.differentiable (by simp)) hY hN s
    linarith
  rw [hV.deriv,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    hn,ho,mul_zero,add_zero,real_inner_self_eq_norm_sq,hlam]
  dsimp only [g]
  field_simp [hl.ne']
  ring

theorem tangential_defect_zero {A B u : ℝ → ℝ} (hA : Continuous A) (hAp : ∀ s, 0 < A s)
    (hB : Continuous B) (hu : Differentiable ℝ u) (hp : Periodic u L)
    (hm : circleMean L u = 0) {k : ℝ}
    (hode : ∀ s, A s * deriv u s + B s * u s = k) : u = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨a,_,ha⟩ := exists_eq_interval_average (a := 0) (b := L)
    (ne_of_lt hL) (by simpa only [uIcc_of_le hL.le] using hu.continuous.continuousOn)
  rw [← mean_eq_average,hm] at ha
  have hb : u (a+L) = 0 := (hp a).trans ha
  let v (s : ℝ) := Real.exp (∫ x in a..s, B x / A x)
  have hc : Continuous (fun x ↦ B x / A x) := hB.div hA fun x ↦ (hAp x).ne'
  have hv (s : ℝ) : HasDerivAt v (v s * (B s/A s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp
  have hw (s : ℝ) : HasDerivAt (fun x ↦ v x * u x) (k * (v s / A s)) s := by
    refine ((hv s).mul (hu s).hasDerivAt).congr_deriv ?_
    field_simp [(hAp s).ne']
    linear_combination v s * hode s
  have hvA : Continuous (fun s ↦ v s / A s) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt).div hA fun s ↦ (hAp s).ne'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hw s) ((continuous_const.mul hvA).intervalIntegrable a (a+L))
  rw [ha,hb,mul_zero,mul_zero,sub_zero,intervalIntegral.integral_const_mul] at hi
  have hpos : 0 < ∫ s in a..a+L, v s / A s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hvA.intervalIntegrable _ _)
      (fun s _ ↦ div_pos (Real.exp_pos _) (hAp s)) (by linarith)
  have hk : k = 0 := (mul_eq_zero.mp hi).resolve_right hpos.ne'
  have he (s : ℝ) : v s * u s = 0 := by
    have H := is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt)
      (fun s ↦ by rw [(hw s).deriv,hk,zero_mul]) s a
    exact H.trans (by rw [ha,mul_zero])
  funext s
  exact (mul_eq_zero.mp (he s)).resolve_left (Real.exp_pos _).ne'

omit [Fact (0 < L)] in
theorem timeSlice_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    HasDerivWithinAt (f s) (derivWithin (f s) (Icc 0 T) t) (Icc 0 T) t :=
  (((hf.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx ↦ ⟨mem_univ _,hx⟩)) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

theorem mean_time_derivative (hT : 0 < T) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (timeSlab T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ circleMean L (g · τ))
      (circleMean L (fun s ↦ derivWithin (g s) (Icc 0 T) t)) (Icc 0 T) t := by
  have h := Prelim.integral_time_deriv (Fact.out : 0 < L) ht
    (contDiffOn_time_first hg).continuousOn
    (contDiffOn_time_first (contDiffOn_derivWithin hT hg)).continuousOn
    (fun τ hτ s ↦ timeSlice_differentiable hg hτ s)
  exact h.const_mul L⁻¹

omit [Fact (0 < L)] in
theorem smooth_graph {R 𝔞 α c ρ ρ₁ : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²}
    {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hb : IsBackgroundPath L T R 𝔞 α c b) (hg : IsGraphPath L T ρ ρ₁ b f β g lam)
    (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (b p.2).graph (f · p.2) (g · p.2) p.1) (timeSlab T) := by
  have hf (i : Fin 2) := (EuclideanSpace.proj i).contDiff.comp_contDiffOn hg.smooth.fst
  exact ((hb.smooth.fst.add (hg.smooth.snd.snd.fst.smul (contDiffOn_deriv hT (f := fun s t ↦ (b t).c s) hb.smooth.fst))).add
    ((hf 0).smul hb.smooth.snd.fst)).add ((hf 1).smul hb.smooth.snd.snd)

omit [Fact (0 < L)] in
theorem graph_velocity {R 𝔞 α c ρ ρ₁ : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²}
    {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hb : IsBackgroundPath L T R 𝔞 α c b) (hg : IsGraphPath L T ρ ρ₁ b f β g lam)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    derivWithin (fun τ ↦ (b τ).graph (f · τ) (g · τ) s) (Icc 0 T) t =
      (b t).drift (f · t) (g · t) s + derivWithin (g s) (Icc 0 T) t • deriv (b t).c s +
        derivWithin (f s) (Icc 0 T) t 0 • (b t).e₁ s +
        derivWithin (f s) (Icc 0 T) t 1 • (b t).e₂ s := by
  have hcb := hb.rate s t ht
  have hc := (ContinuousLinearMap.fst ℝ ℝ³ (ℝ³×ℝ³)).hasFDerivAt.comp_hasDerivWithinAt t hcb
  have he₁ := ((ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp
    (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³×ℝ³))).hasFDerivAt.comp_hasDerivWithinAt t hcb
  have he₂ := ((ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp
    (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³×ℝ³))).hasFDerivAt.comp_hasDerivWithinAt t hcb
  have fun_eq : (fun x ↦ derivWithin (fun τ ↦ (b τ).c x) (Icc 0 T) t) = (b t).c' := by
    funext x
    exact ((ContinuousLinearMap.fst ℝ ℝ³ (ℝ³×ℝ³)).hasFDerivAt.comp_hasDerivWithinAt t
      (hb.rate x t ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hcs := spatialSlice_time_derivative hT (f := fun s t ↦ (b t).c s) hb.smooth.fst
    (fun τ hτ ↦ (hb.slice τ hτ).1.loop.periodic) ht 1 s
  simp only [iteratedDeriv_one,fun_eq] at hcs
  have hgt := timeSlice_differentiable (f := g) hg.smooth.snd.snd.fst ht s
  have hft := timeSlice_differentiable (f := f) hg.smooth.fst ht s
  have heft (i : Fin 2) := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hft
  have h := ((hc.add (hgt.smul hcs)).add ((heft 0).smul he₁)).add ((heft 1).smul he₂)
  have hh : HasDerivWithinAt (fun τ ↦ (b τ).graph (f · τ) (g · τ) s) _ (Icc 0 T) t := h
  rw [hh.derivWithin (uniqueDiffOn_Icc hT t ht)]
  change (b t).c' s + (g s t • deriv (b t).c' s + derivWithin (g s) (Icc 0 T) t • deriv (b t).c s) +
        (f s t 0 • (b t).e₁' s + derivWithin (f s) (Icc 0 T) t 0 • (b t).e₁ s) +
        (f s t 1 • (b t).e₂' s + derivWithin (f s) (Icc 0 T) t 1 • (b t).e₂ s) = _
  unfold Background.drift
  abel

omit [Fact (0 < L)] in
theorem actual_speed_constraint (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (hγ : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    let V (x : ℝ) := derivWithin (γ x) (Icc 0 T) t
    ⟪deriv (γ · t) s,deriv V s⟫_ℝ = ⟪deriv (γ · t) 0,deriv V 0⟫_ℝ := by
  let V (x : ℝ) := derivWithin (γ x) (Icc 0 T) t
  have hd (x : ℝ) : HasDerivWithinAt (fun τ ↦ deriv (γ · τ) x)
      (deriv V x) (Icc 0 T) t := by
    simpa only [iteratedDeriv_one] using
      spatialSlice_time_derivative hT hγ.embedded.smooth hγ.embedded.periodic ht 1 x
  have h (x : ℝ) := (hd x).inner ℝ (hd x)
  have he : EqOn (fun τ ↦ ⟪deriv (γ · τ) s,deriv (γ · τ) s⟫_ℝ)
      (fun τ ↦ ⟪deriv (γ · τ) 0,deriv (γ · τ) 0⟫_ℝ) (Icc 0 T) := fun τ hτ ↦ by
    simp only [real_inner_self_eq_norm_sq,hγ.norm_deriv τ hτ]
  have H := (((h s).congr_of_mem (fun τ hτ ↦ (he hτ).symm) ht).derivWithin
    (uniqueDiffOn_Icc hT t ht)).symm.trans ((h 0).derivWithin (uniqueDiffOn_Icc hT t ht))
  rw [real_inner_comm (deriv V s) (deriv (γ · t) s),
    real_inner_comm (deriv V 0) (deriv (γ · t) 0)] at H
  change ⟪deriv (γ · t) s,deriv V s⟫_ℝ = ⟪deriv (γ · t) 0,deriv V 0⟫_ℝ
  rw [← real_inner_comm (deriv (γ · t) s) (deriv V s),
    ← real_inner_comm (deriv (γ · t) 0) (deriv V 0)]
  linarith only [H]

end GPFilament.CurveExistence

end
