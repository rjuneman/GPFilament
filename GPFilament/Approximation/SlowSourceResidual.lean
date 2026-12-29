/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSourceCutoff
public import GPFilament.Approximation.SlowSourceTime
public import GPFilament.Phase.SolidAngleCurve
public import GPFilament.Approximation.FarSourceData
public import GPFilament.Wave.Cancellation

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The imaginary part of the residual of the pure phase of a moving curve: `H₂ = ε² (|log ε| φ_t + |∇φ|²)`. -/
def slowImag (L T ε : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ :=
  ε ^ 2 * (|Real.log ε| * loopPhaseRate L (γ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) x + ‖loopBiotSavart L (γ · t) x‖ ^ 2)

/-- The source of the first wave outside the tube, where the real part `H₁` of the residual vanishes. -/
def slowSource (L T ε : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ :=
  fastDeriv ε T (slowImag L T ε γ) x t / (√2 * ε) + ⟪loopBiotSavart L (γ · t) x, gradient (slowImag L T ε γ · t) x⟫_ℝ

/-- A5 (Lemma 6.3): the residual of the phase of a moving curve, away from the curve. -/
theorem slow_exterior_residual {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (γ · t) L) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : ∀ s, x ≠ γ s t) :
    gpResidual ε T (fun x t ↦ loopPhase L (γ · t) x) x t = Complex.I * loopPhase L (γ · t) x * (Complex.I * (slowImag L T ε γ x t : ℂ)) := by
  have hc : ContDiff ℝ ∞ (γ · t) := contDiffOn_univ.mp
    (hγ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs ↦ ⟨hs,ht⟩))
  have hm : x ∈ (range (γ · t))ᶜ := fun ⟨s,hs⟩ ↦ hx s hs.symm
  have hn := (SolidAngle.phase_curve_local hL hc (hp t ht)).2 x hm |>.1
  unfold gpResidual slowImag
  rw [loopPhase_time hL hT hγ hp ht hx,(loopPhase_curve hL hc (hp t ht) hx).2.1,hn]
  simp only [one_pow,sub_self,zero_smul,add_zero,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_pow]
  linear_combination -(ε : ℂ)^2 * (‖loopBiotSavart L (γ · t) x‖ : ℂ)^2 *
    loopPhase L (γ · t) x * Complex.I_sq

namespace SlowExterior

open FarSource FarPhase

theorem regularImag_eq {ρ L ε T : ℝ} (hρ : 0 < ρ) (γ : ℝ → ℝ → ℝ³)
    {x : ℝ³} {t : ℝ} (hsep : ∀ s, ρ ≤ ‖x-γ s t‖) :
    slowImag L T ε γ x t =
      ε^2 * regularH |Real.log ε| (regularV ρ L γ) (regularP ρ L γ (FarPhase.timeRate T γ)) x t := by
  unfold slowImag regularH normField regularV regularP
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [rateRegular_eq hρ L _ _ _ hsep,bsRegular_eq hρ L _ _ hsep]
  rfl

theorem cutoff_source_eq {ρ L ε T : ℝ} (hρ : 0 < ρ) (_hT : 0 < T) (hε : 0 < ε)
    {γ : ℝ → ℝ → ℝ³} {ζ : Field}
    (hζ : Smooth T ζ)
    (hsep : ∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ρ ≤ ‖x-γ s t‖) :
    ∀ x t, t ∈ Icc 0 T →
      ζ x t * slowSource L T ε γ x t = ε^2 * (ζ *
        regularF T |Real.log ε| (regularV ρ L γ) (regularP ρ L γ (FarPhase.timeRate T γ))) x t := by
  intro x t ht
  by_cases hz : ζ x t = 0
  · simp [hz]
  let V := regularV ρ L γ
  let P := regularP ρ L γ (FarPhase.timeRate T γ)
  let H := regularH |Real.log ε| V P
  have hc : ContinuousOn (ζ x) (Icc 0 T) :=
    hζ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs ↦ ⟨mem_univ _,hs⟩)
  have he : slowImag L T ε γ x =ᶠ[𝓝[Icc 0 T] t] fun u ↦ ε^2*H x u := by
    filter_upwards [self_mem_nhdsWithin, (hc t ht).eventually_ne hz] with u hu hu'
    exact regularImag_eq hρ γ (hsep x u hu hu')
  have hs : Continuous (ζ · t) := continuousOn_univ.mp
    (hζ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨hx,ht⟩))
  have hg : (slowImag L T ε γ · t) =ᶠ[𝓝 x] fun y ↦ ε^2*H y t := by
    filter_upwards [hs.continuousAt.eventually_ne hz] with y hy
    exact regularImag_eq hρ γ (hsep y t ht hy)
  have hdt := he.derivWithin_eq_of_mem ht
  have hdx := hg.gradient_eq
  have hV : loopBiotSavart L (γ · t) x = V x t := (bsRegular_eq hρ L _ _ (hsep x t ht hz)).symm
  have hgrad : gradient (fun y ↦ ε^2 * H y t) x = ε^2 • gradient (H · t) x := by
    change gradient ((ε^2:ℝ) • (H · t)) x = _
    unfold gradient
    rw [fderiv_const_smul_field]
    simp [Pi.smul_apply]
  unfold slowSource fastDeriv
  rw [hdt,hV,hdx,derivWithin_const_mul_field,hgrad,real_inner_smul_right]
  change ζ x t * ((ε * |Real.log ε| / √2 * (ε^2 * rate T H x t)) / (√2 * ε) +
    ε^2 * ⟪V x t,gradient (H · t) x⟫_ℝ) =
    ε^2 * (ζ x t * (|Real.log ε| / 2 * rate T H x t + ⟪V x t,gradient (H · t) x⟫_ℝ))
  have h₂ : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hε.ne',show (√(2:ℝ)) ≠ 0 by positivity]
  rw [h₂]
  ring

end SlowExterior

end GPFilament
