/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCarrier
public import GPFilament.Inner.FirstApproximationCutoff
public import GPFilament.Inner.FirstApproximationWave
public import GPFilament.Approximation.FarResidual
import GPFilament.Approximation.SlowSourceTime
import GPFilament.Approximation.SlowSourceGeometry
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.FarPhaseIncrement
import GPFilament.Approximation.FarPhaseCurveJets
import GPFilament.Phase.Expansion

/-! # Exact cancellation in the first approximation's pure-phase exterior -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology InnerProductSpace

namespace GPFilament.FirstApproximation

open FarResidual SlowExterior PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
theorem corrected_far_identity {L ε T ϱ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε < 1)
    (hT : 0 < T) (hϱ : 0 < ϱ) {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) ((univ : Set ℝ) ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, Periodic (γ · t) L)
    {ζ : FarSource.Field} {e₁ e₂ : ℝ → ℝ → ℝ³}
    (hζ : IsWaveCutoff L T ϱ γ e₁ e₂ ζ) {u : ℝ³ → ℝ → ℂ}
    (hu : ∀ x t, t ∈ Icc 0 T → (∀ s, 2/3*ϱ ≤ ‖x-γ s t‖) → u x t = loopPhase L (γ · t) x) :
    let c := scale ε
    let T' := T/c
    let H := fastTime c (cutAmplitude (2/3*ϱ) L T ε γ ζ)
    let F := fastTime c (cutWaveSource (2/3*ϱ) L T ε γ ζ)
    let a := kirchhoff F
    let b := waveAmplitude ε T' H F
    let U := outerCorrection u (rescale c a) (rescale c b)
    let v := fun x τ ↦ loopBiotSavart L (γ · (c*τ)) x
    FarSource.Smooth (T/c) H → FarSource.Smooth (T/c) F →
    ∀ x τ, τ ∈ Icc 0 T' → (∀ s, 5/4*ϱ ≤ ‖x-γ s (c*τ)‖) →
      gpResidual ε T U x (c*τ) =
        Complex.I * U x (c*τ) *
          (farReal ε T' v 0 0 a b 0 x τ + Complex.I * farImag ε T' v 0 0 a b 0 x τ) := by
  intro c T' H F a b U v hHs hFs x τ hτ hx
  have hc : 0 < c := scale_pos hε hε₁
  have hT' : 0 < T' := div_pos hT hc
  have hct : c*T' = T := by dsimp [T']; field_simp [hc.ne']
  have ht : c*τ ∈ Icc 0 T := hct ▸ mul_mem hc hτ
  let Γ (s τ : ℝ) := γ s (c*τ)
  have hΓ : ContDiffOn ℝ ∞ (uncurry Γ) ((univ : Set ℝ) ×ˢ Icc 0 T') :=
    hγ.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,physical_mem hc hp.2⟩)
  have hpΓ (q : ℝ) (hq : q ∈ Icc 0 T') : Periodic (Γ · q) L ∧ Periodic ((0 : ℝ → ℝ → ℝ³) · q) L :=
    ⟨hper _ (physical_mem hc hq),fun _ ↦ rfl⟩
  let h := cutAmplitude (2/3*ϱ) L T ε γ ζ
  have hρ : 0 < 2/3*ϱ := by positivity
  have hv : ContDiffOn ℝ ∞ (uncurry (FarPhase.timeRate T γ)) ((univ : Set ℝ) ×ˢ Icc 0 T) :=
    ModulationTime.smooth_rate hT hγ
  obtain ⟨hV,hP⟩ := regular_smooth hρ hL hT hγ hv
  have hh : FarSource.Smooth T h :=
    hζ.smooth.mul (((hP.const_smul |Real.log ε|).add
      ((contDiff_norm_sq ℝ).comp_contDiffOn hV)).const_smul (ε^2))
  have hWave := (kirchhoff_solves hT' hFs x).2.2 τ hτ
  have hD : slabRate T' H x τ / (√2*ε) = (|Real.log ε|/2) * slabRate T h x (c*τ) := by
    change FarSource.rate T' (fastTime c h) x τ / (√2*ε) = _
    rw [rate_fastTime hT hc hh x hτ]
    dsimp [c]
    field_simp [hε.ne',Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have heV : regularV (2/3*ϱ) L γ x (c*τ) = v x τ :=
    FarPhase.bsRegular_eq hρ L _ _ (fun s ↦ by linarith [hx s])
  have heC : H x τ = slowImag L T ε γ x (c*τ) := by
    change h x (c*τ) = _
    rw [regularImag_eq hρ γ (fun s ↦ by linarith [hx s])]
    change ζ x (c*τ) * _ = _
    rw [hζ.one_far x _ ht (fun s ↦ by linarith [hx s]),one_mul]
    rfl
  have hwave : -slabRate T' (slabRate T' a) x τ + (Δ (a · τ)) x =
      slabRate T' H x τ / (√2*ε) + ⟪v x τ,gradient (H · τ) x⟫_ℝ := by
    rw [hD]
    change _ = _ + ⟪v x τ,gradient (h · (c*τ)) x⟫_ℝ
    rw [← heV]
    exact hWave
  have haway (s : ℝ) : x ≠ γ s (c*τ) :=
    sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < 5/4*ϱ).trans_le (hx s)))
  have hcarrier : (fun y t ↦ loopPhase L (Γ · (t/c)) y) =
      fun y t ↦ loopPhase L (γ · t) y := by
    funext y t
    simp only [Γ, mul_comm c, div_mul_cancel₀ _ hc.ne']
  have Hres := slow_exterior_residual (ε := ε) hL hT hγ hper ht haway
  have ha : FarSource.Smooth T' a := kirchhoff_contDiffOn hT' hFs
  have hg : ContDiffOn ℝ ∞ (uncurry (0 : ℝ → ℝ → ℝ³)) (univ ×ˢ Icc 0 T') :=
    contDiffOn_const
  have hs : ∀ f ∈ ({0, 0, a, H} : Set FarSource.Field), FarSource.Smooth T' f := by
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf :
      f = 0 ∨ f = 0 ∨ f = a ∨ f = H) with rfl|rfl|rfl|rfl
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact ha
    · exact hHs
  have hscale : ε * |Real.log ε| / √2 = c := rfl
  have hf := far_residual hL hT' hε hε₁ hΓ hg hpΓ (α := 0) (β := 0) (H₁ := 0) (H₂ := H)
    (a := a) hs
  dsimp only at hf
  rw [hscale] at hf
  have hz : gradient (fun _ : ℝ³ ↦ (0:ℝ)) x = 0 := gradient_const x 0
  have HF := hf x τ hτ
    (fun _ _ s ↦ by simpa only [Pi.zero_apply,smul_zero,add_zero,Γ] using haway s)
    (by simpa only [hct,Pi.zero_apply,Complex.ofReal_zero,mul_zero,sub_zero,Complex.exp_zero,
      mul_one,zero_add,hcarrier,heC,mul_div_cancel_left₀ _ hc.ne',Γ] using Hres)
    (by simpa only [Pi.zero_apply,hz,add_zero,zero_div,sub_zero,v,Γ] using hwave)
  have hΦzero : (fun y q ↦ phaseIncrement L (Γ · q) ((0 : ℝ → ℝ → ℝ³) · q) y) = 0 := by
    funext y q
    simp [phaseIncrement, loopPhaseRate]
  have hΦzero' : (fun y q ↦ phaseIncrement L (γ · (c*q)) (fun _ ↦ 0) y) = 0 := hΦzero
  have he (t : ℝ) : c*(t/c) = t := by field_simp [hc.ne']
  obtain ⟨O,hO,hxO,hsep⟩ := TubeCutoff.separated_neighborhood (a := 2/3*ϱ) hL hγ hper (p := (x,c*τ)) ht
    (fun s ↦ by linarith [hx s])
  have hgerm : uncurry U =ᶠ[𝓝[slab T] (x,c*τ)]
      uncurry (outerCorrection (fun y t ↦ loopPhase L (γ · t) y) (rescale c a) (rescale c b)) := by
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hxO),self_mem_nhdsWithin] with q hq hqT
    change u q.1 q.2 * _ = loopPhase L (γ · q.2) q.1 * _
    rw [hu _ _ hqT.2 (fun s ↦ (hsep q ⟨hqT,hq⟩ s).le)]
  have hU := hgerm.self_of_nhdsWithin (show (x,c*τ) ∈ slab T from ⟨mem_univ _,ht⟩)
  change U x (c*τ) = _ at hU
  rw [FarResidual.residual_congr ht hgerm,hU]
  change gpResidual ε T (fun y t ↦ loopPhase L (γ · t) y *
    Complex.exp (Complex.I * (a y (t/c) : ℂ) - (b y (t/c) : ℂ))) x (c*τ) = _
  have hb : b = fun y q ↦ (H y q + √2*ε*slabRate T' a y q)/2 := rfl
  rw [hb]
  simpa only [hct,Pi.zero_apply,smul_zero,add_zero,Complex.ofReal_zero,mul_zero,sub_zero,Complex.exp_zero,
    mul_one,zero_add,Γ,v,outerCorrection,rescale,uncurry_def,he,
    hΦzero',mul_div_cancel_left₀ _ hc.ne'] using HF

end GPFilament.FirstApproximation
