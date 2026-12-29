/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Modulation
public import GPFilament.Phase.ProjectionBase
import GPFilament.Approximation.ChartVariationMotion
import GPFilament.Approximation.ChartVelocityData
import GPFilament.Approximation.ChartVelocityNormal
import GPFilament.Approximation.MotionTaylorState

/-! # The rescaled chart velocity and the normal curve defect -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open ModulationTime ChartVelocityData MotionTaylor FieldRecovery Coordinate FieldChart

/-- The last component of the forcing is a mean, so it is the same at every point. -/
private theorem chartForcing_snd (L lam : ℝ) (b : Background) (Γ Y : ℝ → ℝ³) (s x : ℝ) :
    (chartForcing L lam b Γ Y s).2 = (chartForcing L lam b Γ Y x).2 := by
  have h (r : ℝ) : (chartForcing L lam b Γ Y r).2 =
      circleMean L fun σ ↦ ⟪constantSpeedLift L lam Γ Y σ,deriv b.c σ⟫_ℝ := rfl
  rw [h,h]

set_option maxHeartbeats 1600000 in
/-- A7: a path of states gives a family of curves of constant speed, and its defect in the chart equation gives the defect of the curve equation: minus twice the gradient of the phase, and
`|log ε|` times the variation of the curve with the components of the chart defect. -/
theorem chart_velocity {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)} {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) : ∃ r > 0, r ≤ ρ ∧ ∀ {T T' 𝔞 ε c R₁ : ℝ} {w : ℝ → ℝ} {b : ℝ → Background} {z : ℝ → ℝ → ℝ² × ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {α : ℝ³ → ℝ → ℝ},
      0 < T → 0 < ε → ε < 1 → 0 < c → c * T' = T → IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) b → ContDiffOn ℝ ∞ (uncurry z) (univ ×ˢ Icc 0 T') →
      IsGraphFamily L r (Icc 0 T') z → IsChartFamily L ρ₁ (Icc 0 T') (fun τ ↦ b (c * τ)) z g lam → ContDiffOn ℝ ∞ (uncurry α) (univ ×ˢ Icc 0 T') →
      let γ : ℝ → ℝ → ℝ³ := fun s τ ↦ (chartGeometry L (fun τ ↦ b (c * τ)) z g lam s τ).1
      let e₁ : ℝ → ℝ → ℝ³ := fun s τ ↦ (chartGeometry L (fun τ ↦ b (c * τ)) z g lam s τ).2.1.1
      let e₂ : ℝ → ℝ → ℝ³ := fun s τ ↦ (chartGeometry L (fun τ ↦ b (c * τ)) z g lam s τ).2.1.2
      let F : ℝ → ℝ → ℝ² × ℝ := chartDefect L c |Real.log ε|⁻¹ (coreConstant w R₁) T' 𝔾 b z g lam α
      IsConstantSpeedFamily L T' γ ∧ ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T') ∧ (∀ τ ∈ Icc 0 T', Periodic (F · τ) L ∧ ∀ s, (F s τ).2 = (F 0 τ).2) ∧
        ∃ θ : ℝ → ℝ → ℝ, ∀ τ ∈ Icc 0 T', (b (c * τ)).IsChartVariation L (fun s ↦ (z s τ).1) (g · τ) (fun s ↦ (F s τ).1) (F 0 τ).2 (θ · τ) ∧ ∀ s,
          curveDefect w L (lam τ) ε R₁ (γ · τ) (e₁ · τ) (e₂ · τ) (fun s ↦ c⁻¹ • derivWithin (γ s) (Icc 0 T') τ) s =
            -(2 : ℝ) • normalComponents (e₁ · τ) (e₂ · τ) s (gradient (α · τ) (γ s τ))
              - |Real.log ε| • normalComponents (e₁ · τ) (e₂ · τ) s ((b (c * τ)).variation (fun s ↦ (F s τ).1) (θ · τ) s) := by
  classical
  by_cases hR : 0 < R
  swap
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,?_⟩
    intro T T' 𝔞 ε c R₁ w b z g lam α hT _ _ _ _ hb
    exact (hR (zero_lt_one.trans (background_bound_one
      (hb.slice 0 ⟨le_rfl,hT.le⟩).1 (hb.slice 0 ⟨le_rfl,hT.le⟩).2))).elim
  obtain ⟨rP,hrP,hrPρ,hMotion⟩ := perturbed_graph_motion h𝔾
  obtain ⟨r₀,_,σ,hσ,K,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨rC,hrC,hrCρ,_,hRec⟩ := Coordinate.exists_recoveredGraph S h𝔾 hR hσ
  let r := min rP rC
  refine ⟨r,lt_min hrP hrC,(min_le_left _ _).trans hrPρ,?_⟩
  intro T T' 𝔞 ε c R₁ w b z g lam α hT hε hε₁ hc he hb hz hGraph hChart hα γ e₁ e₂ F
  have hL : 0 < L := Fact.out
  have hT' := positive hc hT he
  let δ := |Real.log ε|⁻¹
  let d := coreConstant w R₁
  let bs (τ : ℝ) := b (c*τ)
  let A (x : ℝ³) (τ : ℝ) := 2*δ*α x τ
  let Y (s τ : ℝ) := normalGradient (lam τ) (γ · τ) (A · τ) s
  let J (τ : ℝ) := toCircle L fun s ↦
    (stateJet (fun s ↦ (z s τ).1) (z 0 τ).2 s,backgroundJet (bs τ) δ d s)
  let F₀ (s τ : ℝ) := 𝔾 (J τ) (s : AddCircle L)
  let V (s τ : ℝ) := chartForcing L (lam τ) (bs τ) (γ · τ) (Y · τ) s
  have hb' (τ : ℝ) (ht : τ ∈ Icc 0 T') : (bs τ).IsSmooth L 𝔞 ∧ (bs τ).IsBounded L R δ d :=
    hb.slice _ (mul_mem hc he ht)
  have hrec (τ : ℝ) (ht : τ ∈ Icc 0 T') :=
    hRec (hb' τ ht).1 (hb' τ ht).2 (hChart τ ht)
      (fun s i hi ↦ ((graph_path_small hz hGraph ht).1 s i hi).trans_le (min_le_right _ _))
      ((graph_path_small hz hGraph ht).2.trans_le (min_le_right _ _))
  have hA : ContDiffOn ℝ ∞ (uncurry A) (univ ×ˢ Icc 0 T') := contDiffOn_const.mul hα
  have hbJ : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ backgroundJet (bs x.2) δ d x.1) (Slab T') :=
    smooth_mul hc he (f := fun s t ↦ backgroundJet (b t) δ d s) (background_jet_smooth hT hb δ d)
  have hbc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ (bs x.2).c x.1) (Slab T') :=
    smooth_mul hc he (f := fun s t ↦ (b t).c s) hb.smooth.fst
  obtain ⟨hgl,hγ,hF₀,hV⟩ := smooth_fields h𝔾 hT' ((min_le_right _ _).trans hrCρ)
    hb' hbJ hbc hz hGraph hChart hrec hA
  have hF : ContDiffOn ℝ ∞ (uncurry F) (Slab T') :=
    (((smooth_rate hT' hz).const_smul c⁻¹).sub hF₀).sub hV
  have hΓ (τ : ℝ) (ht : τ ∈ Icc 0 T') : IsSmoothPeriodic L (γ · τ) :=
    ⟨(hrec τ ht).framed.framed.smooth,(hrec τ ht).framed.periodic⟩
  have hY (τ : ℝ) (ht : τ ∈ Icc 0 T') : IsSmoothPeriodic L (Y · τ) :=
    normalGradient_smooth (hΓ τ ht) (space_slice hA ht)
  have hFper (τ : ℝ) (ht : τ ∈ Icc 0 T') :
      Periodic (F · τ) L ∧ ∀ s, (F s τ).2 = (F 0 τ).2 := by
    have hrP : Periodic (fun s ↦ derivWithin (z s) (Icc 0 T') τ) L := by
      intro s
      exact derivWithin_congr (fun t ht ↦ (hGraph t ht).1 s) ((hGraph τ ht).1 s)
    have hF₀P : Periodic (F₀ · τ) L := fun s ↦ by
      change 𝔾 (J τ) ((s+L : ℝ) : AddCircle L) = _
      rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    have hVP : Periodic (V · τ) L := forcing_periodic (hb' τ ht).1 (hΓ τ ht) (hY τ ht)
    have hrPc : Periodic (fun s ↦ c⁻¹ • derivWithin (z s) (Icc 0 T') τ) L :=
      fun s ↦ congrArg (c⁻¹ • ·) (hrP s)
    refine ⟨(hrPc.sub hF₀P).sub hVP,?_⟩
    intro s
    have hD (x : ℝ) : (derivWithin (z x) (Icc 0 T') τ).2 =
        derivWithin (fun t ↦ (z x t).2) (Icc 0 T') τ := by
      have Hd := ((time_slice hz x).differentiableOn (by simp) _ ht).hasDerivWithinAt
      have H := (ContinuousLinearMap.snd ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt τ Hd
      exact (H.derivWithin (uniqueDiffOn_Icc hT' _ ht)).symm
    have hDsg : (derivWithin (z s) (Icc 0 T') τ).2 = (derivWithin (z 0) (Icc 0 T') τ).2 := by
      rw [hD,hD]
      exact derivWithin_congr (fun t ht ↦ (hGraph t ht).2.1 s) ((hGraph τ ht).2.1 s)
    have hS (s : ℝ) : (F₀ s τ).2 = (F₀ 0 τ).2 := by
      have H := graph_path_small hz hGraph ht
      have heq := h𝔾.eq (hb' τ ht).1 (hb' τ ht).2
        (fun s i hi ↦ (H.1 s i hi).trans_le ((min_le_right _ _).trans hrCρ))
        (H.2.trans_le ((min_le_right _ _).trans hrCρ)) (hChart τ ht)
      change ((𝔾 (J τ)) (s : AddCircle L)).2 = ((𝔾 (J τ)) ((0:ℝ) : AddCircle L)).2
      rw [show 𝔾 (J τ) = _ from heq]
      unfold toCircle
      split
      · rename_i h
        change ((h.2.lift) (s : AddCircle L)).2 = ((h.2.lift) ((0:ℝ) : AddCircle L)).2
        rw [h.2.lift_coe,h.2.lift_coe]
      · rfl
    change c⁻¹ * (derivWithin (z s) (Icc 0 T') τ).2 - (F₀ s τ).2 - (V s τ).2 =
      c⁻¹ * (derivWithin (z 0) (Icc 0 T') τ).2 - (F₀ 0 τ).2 - (V 0 τ).2
    rw [hDsg,hS,show (V s τ).2 = (V 0 τ).2 from chartForcing_snd _ _ _ _ _ s 0]
  let f (s t : ℝ) := (z s (t/c)).1
  let β (t : ℝ) := (z 0 (t/c)).2
  let gP (s t : ℝ) := g s (t/c)
  let lP (t : ℝ) := lam (t/c)
  let YP (s t : ℝ) := Y s (t/c)
  let FP (s t : ℝ) := F s (t/c)
  let γP (s t : ℝ) := (b t).graph (f · t) (gP · t) s
  have hDiv (t : ℝ) : c*(t/c) = t := by field_simp
  have hMul (τ : ℝ) : c*τ/c = τ := by field_simp
  have hγP (s t : ℝ) : γP s t = γ s (t/c) := by
    change (b t).graph (f · t) (gP · t) s =
      (b (c*(t/c))).graph (f · t) (gP · t) s
    rw [hDiv]
  have hChartP : IsGraphPath L T rP ρ₁ b f β gP lP := by
    have hf : ContDiffOn ℝ ∞ (uncurry fun s t ↦ (z s t).1) (Slab T') := hz.fst
    have hβ : ContDiffOn ℝ ∞ (uncurry fun (_ : ℝ) t ↦ (z 0 t).2) (Slab T') :=
      hz.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        (fun _ hx ↦ ⟨mem_univ _,hx.2⟩)
    refine ⟨(smooth_div hc he hf).prodMk ((smooth_div hc he hβ).prodMk
      (smooth_div hc he (f := fun s t ↦ (g s t,lam t)) hgl)),?_,?_⟩
    · intro t ht
      have H := hChart (t/c) (div_mem hc he ht)
      simpa only [bs,hDiv,f,β,gP,lP] using H
    · intro t ht
      have H := graph_path_small hz hGraph (div_mem hc he ht)
      exact ⟨fun s i hi ↦ (H.1 s i hi).trans_le (min_le_left _ _),H.2.trans_le (min_le_left _ _)⟩
  have hYP (t : ℝ) (ht : t ∈ Icc 0 T) :
      IsSmoothPeriodic L (YP · t) ∧ ∀ s, ⟪deriv (γP · t) s,YP s t⟫_ℝ = 0 := by
    have ht' := div_mem hc he ht
    refine ⟨hY _ ht',fun s ↦ ?_⟩
    rw [show (γP · t) = (γ · (t/c)) from funext (fun s ↦ hγP s t)]
    exact normalGradient_orthogonal (hrec _ ht').framed.framed (A · (t/c)) s
  have hFP (t : ℝ) (ht : t ∈ Icc 0 T) :
      IsSmoothPeriodic L (FP · t) ∧ ∀ s, (FP s t).2 = (FP 0 t).2 := by
    have ht' := div_mem hc he ht
    exact ⟨⟨slice_smooth hF ht',(hFper _ ht').1⟩,(hFper _ ht').2⟩
  have hFastRate (s t : ℝ) (ht : t ∈ Icc 0 T) :
      derivWithin (fun u ↦ z s (u/c)) (Icc 0 T) t =
        c⁻¹ • derivWithin (z s) (Icc 0 T') (t/c) := by
    have H := rate_div hc hT he (div_mem hc he ht)
      ((time_slice hz s).differentiableOn (by simp) _ (div_mem hc he ht))
    rwa [hDiv] at H
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) :
      toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ d s)) +
          toCircle L (chartForcing L (lP t) (b t) (γP · t) (YP · t)) + toCircle L (FP · t) := by
    have ht' := div_mem hc he ht
    have hVs : IsSmoothPeriodic L (V · (t/c)) :=
      forcing_smooth_periodic (hb' _ ht').1 (hΓ _ ht') (hY _ ht')
    have hGs : Continuous (F₀ · (t/c)) :=
      ((𝔾 (J (t/c))).continuous).comp (AddCircle.continuous_mk' L)
    have hGp : Periodic (F₀ · (t/c)) L := fun s ↦ by
      change 𝔾 (J (t/c)) ((s+L : ℝ) : AddCircle L) = _
      rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    have hv (s : ℝ) :
        (derivWithin (f s) (Icc 0 T) t,derivWithin β (Icc 0 T) t) =
          F₀ s (t/c) + V s (t/c) + FP s t := by
      have hs := ((time_slice (smooth_div hc he hz) s).differentiableOn (by simp) _ ht).hasDerivWithinAt
      have hβeq : EqOn β (fun t ↦ (z s (t/c)).2) (Icc 0 T) :=
        fun u hu ↦ ((hGraph (u/c) (div_mem hc he hu)).2.1 s).symm
      rw [derivWithin_congr hβeq (hβeq ht)]
      change (derivWithin (f s) (Icc 0 T) t,derivWithin (fun u ↦ (z s (u/c)).2) (Icc 0 T) t) = _
      have hfst := (ContinuousLinearMap.fst ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t hs
      have hsnd := (ContinuousLinearMap.snd ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t hs
      rw [show derivWithin (f s) (Icc 0 T) t = _ from hfst.derivWithin (uniqueDiffOn_Icc hT _ ht),
        show derivWithin (fun u ↦ (z s (u/c)).2) (Icc 0 T) t = _ from
          hsnd.derivWithin (uniqueDiffOn_Icc hT _ ht)]
      change derivWithin (fun u ↦ z s (u/c)) (Icc 0 T) t = _
      rw [hFastRate s t ht]
      change _ = F₀ s (t/c) + V s (t/c) +
        (c⁻¹ • derivWithin (z s) (Icc 0 T') (t/c) - F₀ s (t/c) - V s (t/c))
      abel
    apply ContinuousMap.ext
    intro x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    have hJ : toCircle L (fun s ↦ (stateJet (f · t) (β t) s,backgroundJet (b t) δ d s)) = J (t/c) := by
      simp only [J,bs,hDiv,f,β]
    have hVc : chartForcing L (lP t) (b t) (γP · t) (YP · t) = (V · (t/c)) := by
      rw [show (γP · t) = (γ · (t/c)) from funext (fun s ↦ hγP s t)]
      simp only [V,bs,hDiv,lP,YP]
    simp only [hJ,hVc,add_apply]
    have hvc : Continuous (fun s ↦ (derivWithin (f s) (Icc 0 T) t,derivWithin β (Icc 0 T) t)) :=
      (continuous_congr hv).mpr ((hGs.add hVs.smooth.continuous).add (hFP t ht).1.smooth.continuous)
    have hvp : Periodic (fun s ↦ (derivWithin (f s) (Icc 0 T) t,derivWithin β (Icc 0 T) t)) L :=
      fun s ↦ by
        change (derivWithin (f (s+L)) (Icc 0 T) t,derivWithin β (Icc 0 T) t) =
          (derivWithin (f s) (Icc 0 T) t,derivWithin β (Icc 0 T) t)
        rw [hv,hv]
        exact ((hGp.add hVs.periodic).add (hFP t ht).1.periodic) s
    rw [toCircle_apply hvc hvp,toCircle_apply hVs.smooth.continuous hVs.periodic,
      toCircle_apply (hFP t ht).1.smooth.continuous (hFP t ht).1.periodic,hv]
  obtain ⟨hΓP,θ,hθ⟩ := hMotion hT hb hChartP hYP hFP hEq
  refine ⟨⟨⟨hγ,?_,?_,?_⟩,?_⟩,hF,hFper,fun s τ ↦ θ s (c*τ),?_⟩
  · exact fun τ ht ↦ (hΓ τ ht).periodic
  · intro τ ht
    have H : InjOn (γP · (c*τ)) (Ico 0 L) := hΓP.embedded.injOn _ (mul_mem hc he ht)
    rw [show (γP · (c*τ)) = (γ · τ) by simp only [hγP,hMul]] at H
    exact H
  · intro τ ht s h
    have H : ‖deriv (γ · τ) s‖ = lam τ := (hrec τ ht).framed.framed.speed s
    rw [h,norm_zero] at H
    exact (hrec τ ht).framed.framed.pos.ne' H.symm
  · intro τ ht s
    exact ((hrec τ ht).framed.framed.speed s).trans ((hrec τ ht).framed.framed.speed 0).symm
  · intro τ ht
    let t := c*τ
    have ht' := mul_mem hc he ht
    obtain ⟨hθ',hEq'⟩ := hθ t ht'
    refine ⟨?_,fun s ↦ ?_⟩
    · simpa only [t,f,gP,FP,hMul] using hθ'
    · have hCurveRate (s : ℝ) : derivWithin (γP s) (Icc 0 T) t =
          c⁻¹ • derivWithin (γ s) (Icc 0 T') τ := by
        rw [show γP s = fun t ↦ γ s (t/c) from funext (hγP s)]
        exact rate_div hc hT he ht ((time_slice hγ s).differentiableOn (by simp) _ ht)
      have H := hEq' s
      rw [hCurveRate,show (γP · t) = (γ · τ) by simp only [hγP,t,hMul]] at H
      have hfr : IsFramedCurve (lam τ) (γ · τ) (e₁ · τ) (e₂ · τ) := (hrec τ ht).framed.framed
      exact defect_of_motion hL hε hε₁ hfr w (α · τ) (space_slice hα ht) s _
        ((b (c*τ)).variation (fun s ↦ (F s τ).1) (θ · (c*τ)) s)
        (by simpa only [t,Y,YP,FP,lP,hMul,A,δ,d] using H)

end GPFilament
