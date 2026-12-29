/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCancellation
public import GPFilament.Inner.FirstApproximationFarBounds
public import GPFilament.Inner.FirstApproximationWaveData
import GPFilament.Approximation.FarSourceDerivatives
import GPFilament.Approximation.FarPhaseRegular
import GPFilament.Phase.SolidAnglePhase

/-! # The value estimates after cancellation in the exterior -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian InnerProductSpace Topology

namespace GPFilament.FirstApproximation

open FarSource InnerProductSpace PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
theorem far_value {L ϱ D : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (hD : 2 ≤ D) :
    ∃ C ≥ 1, ∀ {ε T G : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {ζ : FarSource.Field} {A : ℝ³}
      {u : ℝ³ → ℝ → ℂ},
      0 < ε → ε < 1 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G → 2*ε^2*(C*G) ≤ 1 →
      JetBound 3 (univ ×ˢ Icc 0 T) (uncurry γ) D →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
      IsWaveCutoff L T ϱ γ e₁ e₂ ζ →
      (∀ x t, t ∈ Icc 0 T → (∀ s, 2/3*ϱ ≤ ‖x - γ s t‖) → u x t = loopPhase L (γ · t) x) →
      let c := FarResidual.scale ε
      let T' := T/c
      let H := fastAmplitude L T ε ϱ γ ζ
      let F := fastSource L T ε ϱ γ ζ
      let a := kirchhoff F
      let b := waveAmplitude ε T' H F
      let U := outerCorrection u (FarResidual.rescale c a) (FarResidual.rescale c b)
      let w := fun x ↦ (Wave.bracket x)⁻¹
      Cubic T' 0 (ε^2*G) H → FarSource.Smooth T' F →
      Weighted T' 3 (ε^2*G) w a → Weighted T' 2 (ε^2*G) w b →
      ∀ x t, t ∈ Icc 0 T → (∀ s, 5/4*ϱ ≤ ‖x-γ s t‖) →
        ‖gpResidual ε T U x t‖ ≤ C*G^2*(ε^4/(1+‖x‖)^4+ε^5/(1+‖x‖)) := by
  let ρ := 2/3*ϱ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨K,hK,hLap⟩ := far_amplitude_laplacian hL hρ hD
  obtain ⟨B,hB,hPhase⟩ := cubic_phase_data hL hρ hD 0
  let E := 1+K+B
  have hE : 1 ≤ E := by dsimp [E]; linarith
  let C := E + Real.exp 1 * 6000 * E^2
  have hC : E ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hE.trans hC,?_⟩
  intro ε T G γ e₁ e₂ ζ A u hε hε₁ hT hG hl hsmall hγ hper harea hζ hu c T' H F a b U w hH hF ha hb x t ht hx
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hT' : 0 < T' := div_pos hT hc
  let τ := t/c
  have hct : c*τ = t := by dsimp [τ]; field_simp [hc.ne']
  have hτ : τ ∈ Icc 0 T' := ⟨div_nonneg ht.1 hc.le,div_le_div_of_nonneg_right ht.2 hc.le⟩
  have hx' (s : ℝ) : 5/4*ϱ ≤ ‖x-γ s (c*τ)‖ := hct.symm ▸ hx s
  have hR := corrected_far_identity hL hε hε₁ hT hϱ hγ.smooth hper hζ hu hH.1 hF x τ hτ hx'
  let v (y : ℝ³) (s : ℝ) := loopBiotSavart L (γ · (c*s)) y
  change gpResidual ε T U x (c*τ) = Complex.I * U x (c*τ) *
    (farReal ε T' v 0 0 a b 0 x τ + Complex.I * farImag ε T' v 0 0 a b 0 x τ) at hR
  rw [hct] at hR
  have hV := (hPhase hT (hγ.of_le_order (by decide)) hper harea).1
  have hVG : ‖v x τ‖ ≤ (E*G)*Wave.weight x := by
    have h := hV.bound 0 le_rfl (x,t) ⟨mem_univ _,ht⟩
    rw [norm_iteratedFDerivWithin_zero] at h
    change ‖loopBiotSavart L (γ · (c*τ)) x‖ ≤ _
    change ‖SlowExterior.regularV ρ L γ x t‖ ≤ _ at h
    have he := FarPhase.bsRegular_eq hρ L (γ · t) x (fun s ↦ by
      have := hx s
      dsimp [ρ]
      linarith)
    rw [hct, ← he]
    exact h.trans (by
      have hBE : B ≤ E := by dsimp [E]; linarith
      exact mul_le_mul_of_nonneg_right (hBE.trans (le_mul_of_one_le_right (by linarith) hG))
        (Wave.weight_nonneg x))
  have hΔ : ‖(Δ (H · τ)) x‖ ≤ ε^2*(E*G)*(w x)^4 := by
    obtain ⟨O,hO,hxO,hOsep⟩ := TubeCutoff.separated_neighborhood hL hγ.smooth hper
      (a := ϱ) (p := (x,t)) ht (fun s ↦ by linarith [hx s])
    let W := (fun y : ℝ³ ↦ (y,t)) ⁻¹' O
    have hW : IsOpen W := hO.preimage (continuous_id.prodMk continuous_const)
    have hxW : x ∈ W := hxO
    let h := ε^2 • SlowExterior.regularH |Real.log ε| (SlowExterior.regularV ρ L γ)
      (SlowExterior.regularP ρ L γ (FarPhase.timeRate T γ))
    have hg : (H · τ) =ᶠ[𝓝 x] (h · t) := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      have hz := hζ.one_far y t ht (fun s ↦ (hOsep (y,t) ⟨⟨mem_univ _,ht⟩,hy⟩ s).le)
      change cutAmplitude ρ L T ε γ ζ y (c*τ) = h y t
      rw [hct]
      change ζ y t * h y t = h y t
      rw [hz,one_mul]
    have he : (Δ (H · τ)) x = (Δ (h · t)) x := by
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        (hg.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [he]
    exact (hLap (ε := ε) hT hG hl hγ hper harea x t ht).trans (by
      have hKE : K ≤ E := by dsimp [E]; linarith
      gcongr)
  have hEG : G ≤ E*G := le_mul_of_one_le_left (by linarith) hE
  have hεEG : ε^2*G ≤ ε^2*(E*G) := mul_le_mul_of_nonneg_left hEG (sq_nonneg _)
  have hw (y : ℝ³) : 0 ≤ w y := inv_nonneg.mpr (Wave.bracket_pos y).le
  have hCoeff := far_value_of_bounds (v := v) (F := F) (H := H) hε hε₁.le hT'
    (one_le_mul_of_one_le_of_one_le hE hG)
    (show 2*ε^2*(E*G) ≤ 1 from (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hC (by linarith)) (by positivity)).trans hsmall) hτ
    (hH.mono le_rfl hεEG Wave.weight_nonneg) hΔ hVG
    (ha.mono le_rfl hεEG hw) (hb.mono le_rfl hεEG hw)
  have hβ : |b x τ| ≤ ε^2*G := by
    have H := hb.2.2 0 (by decide) x τ hτ
    rw [jet,norm_iteratedFDerivWithin_zero,uncurry_def,Real.norm_eq_abs] at H
    exact H.trans (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (Wave.one_le_bracket x)))
  have hb₁ : |b x τ| ≤ 1 := by
    have H : ε^2*G ≤ ε^2*(C*G) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) (hE.trans hC)) (sq_nonneg _)
    nlinarith only [H,hsmall,hβ,sq_nonneg ε,show 0 ≤ G by linarith]
  have hav (s : ℝ) : x ≠ γ s t := sub_ne_zero.mp
    (norm_pos_iff.mp ((by positivity : 0 < 5/4*ϱ).trans_le (hx s)))
  have hn := ((solid_angle_phase hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
    hγ.smooth hper).2 (x,t) ⟨ht,hav⟩).1
  have hUt : ‖U x t‖ ≤ Real.exp 1 := by
    change ‖u x t * Complex.exp (Complex.I * (a x τ : ℂ) - b x τ)‖ ≤ _
    rw [hu x t ht (fun s ↦ by linarith [hx s]),norm_mul,hn,one_mul,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,mul_zero,sub_zero,zero_sub]
    exact (neg_le_abs _).trans hb₁
  rw [hR,norm_mul,norm_mul,Complex.norm_I,one_mul]
  have hcR : ‖(farReal ε T' v 0 0 a b 0 x τ : ℂ) + Complex.I * farImag ε T' v 0 0 a b 0 x τ‖ ≤
      |farReal ε T' v 0 0 a b 0 x τ| + |farImag ε T' v 0 0 a b 0 x τ| := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul] using
      norm_add_le (farReal ε T' v 0 0 a b 0 x τ : ℂ) (Complex.I * (farImag ε T' v 0 0 a b 0 x τ : ℂ))
  refine (mul_le_mul hUt (hcR.trans hCoeff) (norm_nonneg _) (by positivity)).trans ?_
  have hCoef : Real.exp 1*(6000*(E*G)^2) ≤ C*G^2 := by
    dsimp [C]
    nlinarith only [show 0 ≤ E*G^2 by positivity]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCoef (by positivity)

end GPFilament.FirstApproximation
