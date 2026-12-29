/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coefficients

/-! # The value and two offset derivatives of kernel expressions -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Values of a function and its first two derivatives at zero, with differentiability
in a neighborhood for the product rule. -/
structure OffsetJet (f : ℝ → E) (x dx ddx : E) : Prop where
  value : f 0 = x
  first : HasDerivAt f dx 0
  second : HasDerivAt (deriv f) ddx 0
  differentiable : ∀ᶠ h in 𝓝 0, DifferentiableAt ℝ f h

namespace OffsetJet

theorem const (x : E) : OffsetJet (fun _ => x) x 0 0 := by
  refine ⟨rfl, hasDerivAt_const _ _, ?_, .of_forall fun _ => differentiableAt_const _⟩
  simpa only [deriv_const'] using hasDerivAt_const (0 : ℝ) (0 : E)

theorem offset : OffsetJet (fun x : ℝ => x) 0 1 0 := by
  refine ⟨rfl, hasDerivAt_id 0, ?_, .of_forall fun _ => differentiableAt_id⟩
  simpa only [deriv_id''] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

theorem of_derivatives {f df : ℝ → E} {x dx ddx : E}
    (hx : f 0 = x) (h₁ : ∀ h, HasDerivAt f (df h) h) (hdx : df 0 = dx)
    (h₂ : HasDerivAt df ddx 0) : OffsetJet f x dx ddx := by
  refine ⟨hx, hdx ▸ h₁ 0, ?_, .of_forall fun h => (h₁ h).differentiableAt⟩
  rw [show deriv f = df from funext fun h => (h₁ h).deriv]
  exact h₂

theorem of_first {f : ℝ → E} {x dx : E} (hx : f 0 = x) (h₁ : HasDerivAt f dx 0)
    (hf : ContDiff ℝ ∞ f) : OffsetJet f x dx (deriv (deriv f) 0) :=
  ⟨hx, h₁, ((hf.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt,
    .of_forall (hf.differentiable (by simp))⟩

theorem bilinear {f : ℝ → E} {g : ℝ → F} {x dx ddx : E} {y dy ddy : F}
    (hf : OffsetJet f x dx ddx) (hg : OffsetJet g y dy ddy) (B : E →L[ℝ] F →L[ℝ] G) :
    OffsetJet (fun h => B (f h) (g h)) (B x y) (B dx y + B x dy)
      (B ddx y + (2 : ℝ) • B dx dy + B x ddy) := by
  have hD (r : ℝ) {dr : E} {ds : F} (h₁ : HasDerivAt f dr r) (h₂ : HasDerivAt g ds r) :
      HasDerivAt (fun h => B (f h) (g h)) (B dr (g r) + B (f r) ds) r :=
    (B.hasFDerivAt.comp_hasDerivAt r h₁).clm_apply h₂
  have he : deriv (fun h => B (f h) (g h)) =ᶠ[𝓝 0]
      fun h => B (deriv f h) (g h) + B (f h) (deriv g h) := by
    filter_upwards [hf.differentiable, hg.differentiable] with r hr hs
    exact (hD r hr.hasDerivAt hs.hasDerivAt).deriv
  refine ⟨by rw [hf.value, hg.value], ?_, he.hasDerivAt_iff.mpr ?_, ?_⟩
  · simpa only [hf.value, hg.value] using hD 0 hf.first hg.first
  · have hd₁ := (B.hasFDerivAt.comp_hasDerivAt 0 hf.second).clm_apply hg.first
    have hd₂ := (B.hasFDerivAt.comp_hasDerivAt 0 hf.first).clm_apply hg.second
    have hd := hd₁.add hd₂
    change HasDerivAt (fun h => B (deriv f h) (g h) + B (f h) (deriv g h))
      (B ddx (g 0) + B (deriv f 0) dy + (B dx (deriv g 0) + B (f 0) ddy)) 0 at hd
    rw [hf.first.deriv, hg.first.deriv, hf.value, hg.value] at hd
    convert hd using 1
    rw [two_smul]
    abel
  · filter_upwards [hf.differentiable, hg.differentiable] with r hr hs
    exact (hD r hr.hasDerivAt hs.hasDerivAt).differentiableAt

theorem map {f : ℝ → E} {x dx ddx : E} (hf : OffsetJet f x dx ddx) (A : E →L[ℝ] F) :
    OffsetJet (fun h => A (f h)) (A x) (A dx) (A ddx) := by
  have he : deriv (fun h => A (f h)) =ᶠ[𝓝 0] fun h => A (deriv f h) := by
    filter_upwards [hf.differentiable] with r hr
    exact (A.hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt).deriv
  refine ⟨by rw [hf.value], A.hasFDerivAt.comp_hasDerivAt 0 hf.first, he.hasDerivAt_iff.mpr ?_, ?_⟩
  · exact A.hasFDerivAt.comp_hasDerivAt 0 hf.second
  · filter_upwards [hf.differentiable] with r hr
    exact (A.hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt).differentiableAt

theorem add {f g : ℝ → E} {x dx ddx y dy ddy : E}
    (hf : OffsetJet f x dx ddx) (hg : OffsetJet g y dy ddy) :
    OffsetJet (fun h => f h + g h) (x + y) (dx + dy) (ddx + ddy) := by
  have he : deriv (fun h => f h + g h) =ᶠ[𝓝 0] fun h => deriv f h + deriv g h := by
    filter_upwards [hf.differentiable, hg.differentiable] with r hr hs
    exact (hr.hasDerivAt.add hs.hasDerivAt).deriv
  refine ⟨by rw [hf.value, hg.value], hf.first.add hg.first, he.hasDerivAt_iff.mpr (hf.second.add hg.second), ?_⟩
  filter_upwards [hf.differentiable, hg.differentiable] with r hr hs
  exact hr.add hs

theorem smul {f : ℝ → ℝ} {g : ℝ → E} {x dx ddx : ℝ} {y dy ddy : E}
    (hf : OffsetJet f x dx ddx) (hg : OffsetJet g y dy ddy) :
    OffsetJet (fun h => f h • g h) (x • y) (dx • y + x • dy)
      (ddx • y + (2 * dx) • dy + x • ddy) := by
  simpa only [ContinuousLinearMap.lsmul_apply, smul_smul] using
    hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)

theorem mul {f g : ℝ → ℝ} {x dx ddx y dy ddy : ℝ}
    (hf : OffsetJet f x dx ddx) (hg : OffsetJet g y dy ddy) :
    OffsetJet (fun h => f h * g h) (x * y) (dx * y + x * dy)
      (ddx * y + 2 * dx * dy + x * ddy) := hf.smul hg

theorem comp_stationary {f : ℝ → ℝ} {x ddx : ℝ} (hf : OffsetJet f x 0 ddx)
    {g : ℝ → F} (hg : ContDiffAt ℝ 2 g x) :
    OffsetJet (fun t => g (f t)) (g x) 0 (ddx • deriv g x) := by
  have hg₁ := hg.differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg₂ : ContDiffAt ℝ 1 (deriv g) x := hg.derivWithin (by decide)
  have hg' : DifferentiableAt ℝ (deriv g) (f 0) := hf.value ▸ hg₂.differentiableAt (by decide)
  have hg₁' : DifferentiableAt ℝ g (f 0) := hf.value ▸ hg₁
  have hgd : ∀ᶠ h in 𝓝 0, DifferentiableAt ℝ g (f h) := by
    have h := hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
    have h' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := h.mono (fun _ hy => hy.differentiableAt (by decide))
    exact hf.first.continuousAt.eventually (hf.value ▸ h')
  have he : deriv (fun h => g (f h)) =ᶠ[𝓝 0] fun h => deriv f h • deriv g (f h) := by
    filter_upwards [hgd, hf.differentiable] with h hh hfh
    exact (hh.hasDerivAt.scomp h hfh.hasDerivAt).deriv
  refine ⟨by rw [hf.value], ?_, he.hasDerivAt_iff.mpr ?_, ?_⟩
  · change HasDerivAt (g ∘ f) 0 0
    simpa only [zero_smul] using hg₁'.hasDerivAt.scomp 0 hf.first
  · change HasDerivAt (deriv f • fun h => deriv g (f h)) _ 0
    simpa only [Function.comp_def, hf.first.deriv, hf.value, zero_smul, zero_add, add_zero] using
      hf.second.smul (hg'.hasDerivAt.scomp 0 hf.first)
  · filter_upwards [hgd, hf.differentiable] with h hh hfh
    exact hh.comp h hfh

theorem taylor [CompleteSpace E] {f : ℝ → E} {x dx ddx : E}
    (j : OffsetJet f x dx ddx) {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (h : ℝ) (hh : uIcc 0 h ⊆ U) :
    f h = x + h • dx + (h^2 / 2) • ddx + h^3 • thirdRemainder f h := by
  have he := eq_taylor_add_thirdRemainder hU hf h hh
  rw [j.value, j.first.deriv, iteratedDeriv_succ (n := 1), iteratedDeriv_one, j.second.deriv] at he
  exact he

end OffsetJet

end GPFilament.NormalKernel
