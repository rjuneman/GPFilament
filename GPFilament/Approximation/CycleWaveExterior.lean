/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.OuterWave
public import GPFilament.Approximation.CycleWaveCutoff
public import GPFilament.Approximation.FarResidual
public import GPFilament.Approximation.CutSource

/-! # The cut source and the exterior field in fast time -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.CycleWave

open FarResidual (scale mul_mem rescale carrier germs residual_congr space_slice)
open FarSource (slab Field Smooth)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

abbrev realResidual (ε T c : ℝ) (χ : Field) (U : ℝ³ → ℝ → ℂ) (x : ℝ³) (τ : ℝ) : ℝ :=
  (cutResidual ε (c*T) χ U x (c*τ)).re

abbrev imagResidual (ε T c : ℝ) (χ : Field) (U : ℝ³ → ℝ → ℂ) (x : ℝ³) (τ : ℝ) : ℝ :=
  (cutResidual ε (c*T) χ U x (c*τ)).im

abbrev source (ε T c : ℝ) (χ : Field) (U : ℝ³ → ℝ → ℂ) : Field := pullTime c (cutSource ε (c*T) χ U)

theorem cut_fields_smooth {ε T c : ℝ} (hε : 0 < ε) (hT : 0 < T) (hc : 0 < c)
    {χ : Field} {U : ℝ³ → ℝ → ℂ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (slab (c*T))) (hχ : Smooth (c*T) χ)
    (hz : ∀ x, ∀ t ∈ Icc 0 (c*T), U x t = 0 →
      ∀ᶠ q in 𝓝[slab (c*T)] (x,t), uncurry χ q = 1) :
    Smooth T (realResidual ε T c χ U) ∧ Smooth T (imagResidual ε T c χ U) ∧
      Smooth T (source ε T c χ U) := by
  obtain ⟨hr,hf,_⟩ := cut_source_smooth hε (mul_pos hc hT) hU hχ hz
  have H := pull_smooth hc hr
  exact ⟨Complex.reCLM.contDiff.comp_contDiffOn H, Complex.imCLM.contDiff.comp_contDiffOn H,
    pull_smooth hc hf⟩

theorem source_eq {ε T : ℝ} (hc : 0 < scale ε) (hT : 0 < T)
    {χ : Field} {U : ℝ³ → ℝ → ℂ}
    (hR : ContDiffOn ℝ ∞ (uncurry (cutResidual ε (scale ε*T) χ U)) (slab (scale ε*T)))
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    source ε T (scale ε) χ U x τ =
      slabRate T (imagResidual ε T (scale ε) χ U) x τ / (√2 * ε) +
        ⟪phaseGradient (U · (scale ε*τ)) x, gradient (imagResidual ε T (scale ε) χ U · τ) x⟫_ℝ -
        realResidual ε T (scale ε) χ U x τ / ε^2 := by
  let H (y : ℝ³) (t : ℝ) := (cutResidual ε (scale ε*T) χ U y t).im
  have hH : Smooth (scale ε*T) H := Complex.imCLM.contDiff.comp_contDiffOn hR
  change fastDeriv ε (scale ε*T) H x (scale ε*τ) / (√2 * ε) + _ - _ = _
  rw [fast_pull_eq hc hT hτ hH x]

theorem exterior_field_germ {L c T r : ℝ} (hL : 0 < L) (hc : 0 < c)
    {Γ γ : ℝ → ℝ → ℝ³} {α β χ : Field} {U : ℝ³ → ℝ → ℂ}
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)))
    (hpΓ : ∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L)
    (hU : IsExteriorField L T c r Γ γ α β χ U)
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hExt : StrictExterior Γ c r x τ) :
    uncurry (pullTime c U) =ᶠ[𝓝[slab T] (x,τ)] uncurry (carrier L γ α β) := by
  filter_upwards [self_mem_nhdsWithin,strict_exterior_germ hL hc hΓ hpΓ hτ hExt] with q hq hqE
  exact (hU q.1 q.2 hq.2 (fun s ↦ (hqE s).le)).2

theorem physical_field_germ {L c T r : ℝ} (hL : 0 < L) (hc : 0 < c)
    {Γ γ : ℝ → ℝ → ℝ³} {α β χ : Field} {U : ℝ³ → ℝ → ℂ}
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)))
    (hpΓ : ∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L)
    (hU : IsExteriorField L T c r Γ γ α β χ U)
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hExt : StrictExterior Γ c r x τ) :
    uncurry U =ᶠ[𝓝[slab (c*T)] (x,c*τ)] uncurry (rescale c (carrier L γ α β)) := by
  have he := FarResidual.rescale_germ hc (exterior_field_germ hL hc hΓ hpΓ hU hτ hExt)
  have heq : rescale c (pullTime c U) = U := by
    funext y s
    have H : c*(s/c) = s := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    simp only [rescale,pullTime,H]
  rw [heq] at he
  exact he

theorem exterior_gradient {L c T : ℝ} (hL : 0 < L) (hc : 0 < c)
    {γ : ℝ → ℝ → ℝ³} {α β : Field} {U : ℝ³ → ℝ → ℂ}
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hγ : ContDiff ℝ ∞ (γ · τ)) (hpγ : Periodic (γ · τ) L)
    (hα : Smooth T α) (hβ : Smooth T β) (havoid : ∀ s, x ≠ γ s τ)
    (he : uncurry U =ᶠ[𝓝[slab (c*T)] (x,c*τ)] uncurry (rescale c (carrier L γ α β))) :
    U x (c*τ) ≠ 0 ∧ phaseGradient (U · (c*τ)) x = loopBiotSavart L (γ · τ) x + gradient (α · τ) x := by
  have h := (germs (mul_mem hc hτ) he).1
  have hval := mul_div_cancel_time hc τ
  have he' : (U · (c*τ)) =ᶠ[𝓝 x] (carrier L γ α β · τ) := by simpa only [rescale,hval] using h
  have hn : U x (c*τ) ≠ 0 := by
    intro hz
    have H := FarResidual.carrier_norm_sq hL hγ hpγ havoid (α x τ) (β x τ)
    change ‖carrier L γ α β x τ‖^2 = _ at H
    rw [← he'.eq_of_nhds,hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at H
    exact (Real.exp_ne_zero _) H.symm
  have hD (j : Fin 3) : fderiv ℝ (U · (c*τ)) x (e j) = U x (c*τ) *
      (((-gradient (β · τ) x) j : ℝ) + Complex.I * ((loopBiotSavart L (γ · τ) x + gradient (α · τ) x) j : ℂ)) := by
    rw [he'.fderiv_eq,he'.eq_of_nhds]
    simpa only [PiLp.neg_apply,Complex.ofReal_neg] using
      FarResidual.carrier_coord hL hγ hpγ havoid
        ((space_slice hα hτ).differentiable (by simp) x) ((space_slice hβ hτ).differentiable (by simp) x) j
  exact ⟨hn,(FarResidual.gauge_data (u := (U · (c*τ))) (p := -gradient (β · τ) x)
    (v := loopBiotSavart L (γ · τ) x + gradient (α · τ) x) hn hD).2⟩

theorem exterior_wave_of_cut {L ε T r r' : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε < 1)
    (hT : 0 < T) (hr : r < r') :
    let c := scale ε
    ∀ {Γ γ : ℝ → ℝ → ℝ³} {α β χ a : Field} {U : ℝ³ → ℝ → ℂ},
    ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)) →
    (∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) →
    ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T) →
    (∀ τ ∈ Icc 0 T, Periodic (γ · τ) L) →
    (∀ x, ∀ τ ∈ Icc 0 T, Exterior Γ c r' x τ → ∀ s, x ≠ γ s τ) →
    Smooth T α → Smooth T β →
    ContDiffOn ℝ ∞ (uncurry U) (slab (c*T)) → Smooth (c*T) χ →
    (∀ x, ∀ t ∈ Icc 0 (c*T), U x t = 0 →
      ∀ᶠ q in 𝓝[slab (c*T)] (x,t), uncurry χ q = 1) →
    IsExteriorField L T c r Γ γ α β χ U →
    (∀ x, ∀ τ ∈ Icc 0 T, -slabRate T (slabRate T a) x τ + (Δ (a · τ)) x = source ε T c χ U x τ) →
    IsExteriorWave L T ε r' Γ γ α β (realResidual ε T c χ U) (imagResidual ε T c χ U) a := by
  intro c Γ γ α β χ a U hΓ hpΓ hγ hper havoid hα hβ hU hχ hz hE hwave x τ hτ hExt
  let U' := rescale c (carrier L γ α β)
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have ht := mul_mem hc hτ
  have hx : StrictExterior Γ c r x τ := fun s ↦ hr.trans_le (hExt s)
  have he := physical_field_germ hL hc hΓ hpΓ hE hτ hx
  have hval := (germs ht he).1.eq_of_nhds
  obtain ⟨hR,_,hId⟩ := cut_source_smooth hε (mul_pos hc hT) hU hχ hz
  obtain ⟨_,hgrad⟩ := exterior_gradient hL hc hτ (SolidAngle.smooth_slice hγ hτ)
    (hper τ hτ) hα hβ (havoid x τ hτ hExt) he
  have hχ0 := (hE x τ hτ (fun s ↦ (hx s).le)).1
  constructor
  · have H := hId x (c*τ) ht
    rw [hχ0,Complex.ofReal_zero,zero_mul,sub_eq_zero] at H
    change gpResidual ε (c*T) U' x (c*τ) = Complex.I * U' x (c*τ) *
      ((realResidual ε T c χ U x τ : ℂ) + Complex.I * (imagResidual ε T c χ U x τ : ℂ))
    change U x (c*τ) = U' x (c*τ) at hval
    rw [← residual_congr ht he,← hval]
    exact H
  · rw [hwave x τ hτ,source_eq hc hT hR hτ,hgrad]

end GPFilament.CycleWave
