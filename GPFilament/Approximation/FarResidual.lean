/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarResidualWave
public import GPFilament.Approximation.FarResidualTurn

/-! # The exact Gross–Pitaevskii residual outside the moving tube -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Laplacian

namespace GPFilament

open FarResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

set_option maxHeartbeats 1200000 in
/-- A7, the far field (Lemma 6.4): the exact residual outside the tube after a new wave `a`, `b` and a displacement `g` of the curve. Before the step the field is the phase of the curve `γ`
times `exp (iα - β)`, with the residual `H₁ + i H₂`; the wave removes this residual, and `farReal`, `farImag` remain. The functions depend on the fast time `τ = t / c`. -/
theorem far_residual {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hε₁ : ε < 1) {γ g : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T)) (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T))
    (hp : ∀ τ ∈ Icc 0 T, Periodic (γ · τ) L ∧ Periodic (g · τ) L) {α β a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (hs : ∀ f ∈ ({α, β, a, H₂} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
    let c : ℝ := ε * |Real.log ε| / √2
    let b : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂ x τ + √2 * ε * slabRate T a x τ) / 2
    let V : ℝ³ → ℝ → ℝ³ := fun x τ ↦ loopBiotSavart L (γ · τ) x
    let Φ : ℝ³ → ℝ → ℝ := fun x τ ↦ phaseIncrement L (γ · τ) (g · τ) x
    let U : ℝ³ → ℝ → ℂ := fun x t ↦ loopPhase L (γ · (t / c)) x * Complex.exp (Complex.I * α x (t / c) - β x (t / c))
    let U' : ℝ³ → ℝ → ℂ := fun x t ↦ loopPhase L (fun s ↦ γ s (t / c) + g s (t / c)) x *
      Complex.exp (Complex.I * (α x (t / c) + a x (t / c) : ℝ) - (β x (t / c) + b x (t / c) : ℝ))
    ∀ x, ∀ τ ∈ Icc 0 T, (∀ σ ∈ Icc (0 : ℝ) 1, ∀ s, x ≠ γ s τ + σ • g s τ) →
      gpResidual ε (c * T) U x (c * τ) = Complex.I * U x (c * τ) * (H₁ x τ + Complex.I * H₂ x τ) →
      -slabRate T (slabRate T a) x τ + (Δ (a · τ)) x =
        slabRate T H₂ x τ / (√2 * ε) + ⟪V x τ + gradient (α · τ) x, gradient (H₂ · τ) x⟫_ℝ - H₁ x τ / ε ^ 2 →
      gpResidual ε (c * T) U' x (c * τ) = Complex.I * U' x (c * τ) * (farReal ε T V α β a b Φ x τ + Complex.I * farImag ε T V α β a b Φ x τ) := by
  intro c b V Φ U U' x τ hτ hx hR hwave
  have hc : 0 < c := scale_pos hε hε₁
  have ht := mul_mem hc hτ
  have hval : c*τ/c = τ := mul_div_cancel_left₀ τ hc.ne'
  have hα := hs α (by simp)
  have hβ := hs β (by simp)
  have ha := hs a (by simp)
  have hH := hs H₂ (by simp)
  have hb : ContDiffOn ℝ ∞ (uncurry b) (slab T) := amplitude_smooth hT hH ha
  obtain ⟨d,hd,O,hO,hxO,hsep⟩ := separation_neighborhood hL hγ hg hp (p := (x,τ)) hτ hx
  let S := slab T ∩ O
  have haway : ∀ q ∈ S, ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, q.1 ≠ γ s q.2 + σ • g s q.2 :=
    fun q hq σ hσ s h ↦ (ne_of_gt (hd.trans (hsep q hq σ hσ s))) (norm_eq_zero.mpr (sub_eq_zero.mpr h))
  have hex : S ⊆ curveExterior (Icc 0 T) γ := fun q hq ↦ ⟨hq.1.2,fun s ↦ by
    simpa using haway q hq 0 (left_mem_Icc.mpr zero_le_one) s⟩
  let C := carrier L γ α β
  have hC : ContDiffOn ℝ ∞ (uncurry C) S := carrier_smooth hL hT hγ (fun t ht ↦ (hp t ht).1) hα hβ hex
  obtain ⟨F₀,hF₀,he₀⟩ := localize hO hxO hC
  let F : ℝ³ → ℝ → ℂ := curry F₀
  have hF : Smooth T F := by simpa only [Smooth,F,uncurry_curry] using hF₀
  have heF : uncurry F =ᶠ[𝓝[slab T] (x,τ)] uncurry C := by simpa only [F,uncurry_curry] using he₀
  have heFx := (germs hτ heF).1
  have hcτ := SolidAngle.smooth_slice hγ hτ
  have hgτ := SolidAngle.smooth_slice hg hτ
  obtain ⟨hcp,hgp⟩ := hp τ hτ
  have hxγ : ∀ s, x ≠ γ s τ := fun s ↦ by simpa using hx 0 (left_mem_Icc.mpr zero_le_one) s
  have hnorm : ‖F x τ‖ ^ 2 = Real.exp (-2*β x τ) := by
    rw [heFx.eq_of_nhds]
    exact carrier_norm_sq hL hcτ hcp hxγ _ _
  have hnF : F x τ ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hnorm
    exact (Real.exp_ne_zero _) hnorm.symm
  have hcoord (j : Fin 3) : fderiv ℝ (F · τ) x (e j) = F x τ *
      (((-gradient (β · τ) x) j : ℝ) + Complex.I * ((V x τ + gradient (α · τ) x) j : ℂ)) := by
    rw [heFx.fderiv_eq,heFx.eq_of_nhds]
    simpa only [PiLp.neg_apply,Complex.ofReal_neg] using
      carrier_coord hL hcτ hcp hxγ ((space_slice hα hτ).differentiable (by simp) x)
        ((space_slice hβ hτ).differentiable (by simp) x) j
  obtain ⟨hamp,hphase⟩ := gauge_data (u := (F · τ)) (x := x) (p := -gradient (β · τ) x)
    (v := V x τ + gradient (α · τ) x) hnF hcoord
  have hR₀ : gpResidual ε (c*T) (rescale c F) x (c*τ) =
      Complex.I * F x τ * (H₁ x τ + Complex.I * H₂ x τ) := by
    rw [residual_congr ht (rescale_germ hc heF)]
    change gpResidual ε (c*T) U x (c*τ) = _
    rw [hR,heFx.eq_of_nhds]
    change Complex.I * C x (c*τ/c) * _ = _
    rw [hval]
  let W := outerCorrection F a b
  have hW : Smooth T W := correction_smooth hF ha hb
  have hRW : gpResidual ε (c*T) (rescale c W) x (c*τ) =
      Complex.I * W x τ * ((farReal ε T V α β a b 0 x τ : ℂ) +
        Complex.I * (farImag ε T V α β a b 0 x τ : ℂ)) :=
    wave_residual hε hc hT hτ hF ha hH hamp hphase hnorm hR₀ hwave
  let φ (y : ℝ³) (v : ℝ) := FarPhase.incrementRegular d L (γ · v) (g · v) y
  have hφ : ContDiffOn ℝ ∞ (uncurry φ) (slab T) :=
    FarPhase.incrementRegular_smooth hd hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hg
  have hφS : EqOn (uncurry φ) (uncurry Φ) S := fun q hq ↦
    FarPhase.incrementRegular_eq hd L _ _ _ (fun σ hσ s ↦ (hsep q hq σ hσ s).le)
  have hOloc : ∀ᶠ q in 𝓝[slab T] (x,τ), q ∈ O :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hO.mem_nhds hxO)
  have hSlab : ∀ᶠ q in 𝓝[slab T] (x,τ), q ∈ slab T := self_mem_nhdsWithin
  have heφ : uncurry φ =ᶠ[𝓝[slab T] (x,τ)] uncurry Φ := by
    filter_upwards [hSlab,hOloc] with q hq hqO
    exact @hφS q ⟨hq,hqO⟩
  obtain ⟨heφx,heφt⟩ := germs hτ heφ
  let D : Set ℝ³ := (fun y : ℝ³ ↦ (y,τ)) ⁻¹' O
  have hD : IsOpen D := hO.preimage (continuous_id.prodMk continuous_const)
  have hxD : x ∈ D := hxO
  let γ' (s v : ℝ) := γ s v + g s v
  let V' := loopBiotSavart L (γ' · τ)
  have hgrad : gradient (φ · τ) =ᶠ[𝓝 x] (V' - (V · τ)) := by
    filter_upwards [hD.mem_nhds hxD] with y hy
    have H : ∀ᶠ z in 𝓝 y, z ∈ D := hD.mem_nhds hy
    have hsx : ∀ᶠ z in 𝓝 y, ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, z ≠ γ s τ + σ • g s τ :=
      H.mono fun z hz ↦ haway (z,τ) ⟨⟨mem_univ _,hτ⟩,hz⟩
    have hse : (φ · τ) =ᶠ[𝓝 y] (Φ · τ) := by
      filter_upwards [H] with z hz
      exact @hφS (z,τ) ⟨⟨mem_univ _,hτ⟩,hz⟩
    exact phase_inc_gradient hL hcτ hgτ hcp hgp (x := y) (φ := (φ · τ))
      ((space_slice hφ hτ).differentiable (by simp) y) hsx hse
  have hxγ' : ∀ s, x ≠ γ' s τ := fun s ↦ by simpa [γ'] using hx 1 (right_mem_Icc.mpr zero_le_one) s
  have hdiff {k : ℝ → ℝ³} (hk : ContDiff ℝ ∞ k) (hkp : Periodic k L) (hxk : ∀ s, x ≠ k s) :
      DifferentiableAt ℝ (loopBiotSavart L k) x :=
    let hx' : x ∈ (range k)ᶜ := fun ⟨s,hs⟩ ↦ hxk s hs.symm
    ((((SolidAngle.biotSavart_local hL hk hkp).1 x hx').contDiffAt
      ((SolidAngle.exterior_open hL hk.continuous hkp).mem_nhds hx')).differentiableAt (by simp))
  have hlapφ : (Δ (φ · τ)) x = 0 := by
    rw [laplacian_from_gradient ((space_slice hφ hτ).contDiffAt.of_le (by simp)) hgrad]
    change (∑ j : Fin 3, fderiv ℝ (V' - (V · τ)) x (e j) j) = 0
    rw [fderiv_sub (hdiff (hcτ.add hgτ) (hcp.add hgp) hxγ') (hdiff hcτ hcp hxγ)]
    simp only [sub_apply,PiLp.sub_apply,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (((loopPhase_curve hL (hcτ.add hgτ) (hcp.add hgp) hxγ').2.2).trans
      ((loopPhase_curve hL hcτ hcp hxγ).2.2).symm)
  let α' : ℝ³ → ℝ → ℝ := α + a
  let β' : ℝ³ → ℝ → ℝ := β + b
  have heW : uncurry W =ᶠ[𝓝[slab T] (x,τ)] uncurry (carrier L γ α' β') := by
    filter_upwards [heF] with q hq
    change F q.1 q.2 = C q.1 q.2 at hq
    change W q.1 q.2 = loopPhase L (γ · q.2) q.1 *
      Complex.exp (Complex.I * ((α q.1 q.2 + a q.1 q.2 : ℝ) : ℂ) -
        ((β q.1 q.2 + b q.1 q.2 : ℝ) : ℂ))
    simp only [W,outerCorrection,hq,C,carrier,Complex.ofReal_add]
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have heWₓ := (germs hτ heW).1
  let p := -(gradient (β · τ) x + gradient (b · τ) x)
  let v := V x τ + gradient (α · τ) x + gradient (a · τ) x
  have hβ' : gradient (β' · τ) x = -p := by
    have H := ((space_slice hβ hτ).differentiable (by simp) x).hasFDerivAt.add
      ((space_slice hb hτ).differentiable (by simp) x).hasFDerivAt
    change gradient ((β · τ) + (b · τ)) x = _
    simp only [gradient, H.fderiv, map_add, p, neg_neg]
  have hα' : V x τ + gradient (α' · τ) x = v := by
    have H := ((space_slice hα hτ).differentiable (by simp) x).hasFDerivAt.add
      ((space_slice ha hτ).differentiable (by simp) x).hasFDerivAt
    change V x τ + gradient ((α · τ) + (a · τ)) x = _
    simp only [gradient,H.fderiv,map_add,v,add_assoc]
  have hWD (j : Fin 3) : fderiv ℝ (W · τ) x (e j) =
      W x τ * ((p j : ℂ) + Complex.I * (v j : ℂ)) := by
    rw [heWₓ.fderiv_eq,heWₓ.eq_of_nhds]
    have H := carrier_coord hL hcτ hcp hxγ ((space_slice (f := α') (hα.add ha) hτ).differentiable (by simp) x)
      ((space_slice (f := β') (hβ.add hb) hτ).differentiable (by simp) x) j
    change _ = _ * (-(gradient (β' · τ) x j : ℂ) + Complex.I * ((V x τ + gradient (α' · τ) x) j : ℂ)) at H
    simpa only [hβ', hα', PiLp.neg_apply, Complex.ofReal_neg, neg_neg] using H
  let W' (y : ℝ³) (s : ℝ) := W y s * turn φ y s
  have hW' : uncurry W' =ᶠ[𝓝[slab T] (x,τ)] uncurry (carrier L γ' α' β') := by
    filter_upwards [heW,heφ,hSlab,hOloc] with q he he' hq hqO
    have hn := haway q ⟨hq,hqO⟩
    have H := loopPhase_increment hL (SolidAngle.smooth_slice hγ hq.2) (SolidAngle.smooth_slice hg hq.2)
      (hp _ hq.2).1 (hp _ hq.2).2 hn
    change W q.1 q.2 = carrier L γ α' β' q.1 q.2 at he
    change φ q.1 q.2 = Φ q.1 q.2 at he'
    change W' q.1 q.2 = carrier L γ' α' β' q.1 q.2
    change loopPhase L (γ' · q.2) q.1 =
      loopPhase L (γ · q.2) q.1 * Complex.exp (Complex.I * (Φ q.1 q.2 : ℂ)) at H
    simp only [W',he,turn,he',carrier,H]
    ring
  have hWp := rescale_germ hc hW'
  change uncurry (rescale c W') =ᶠ[𝓝[slab (c*T)] (x,c*τ)] uncurry U' at hWp
  have hWval : U' x (c*τ) = W x τ * turn φ x τ := by
    have H := (germs ht hWp).1.eq_of_nhds
    simpa only [rescale,W',hval] using H.symm
  have hlapφp : (Δ (rescale c φ · (c*τ))) x = 0 := by
    simpa only [rescale,hval] using hlapφ
  have hWDp (j : Fin 3) : fderiv ℝ (rescale c W · (c*τ)) x (e j) =
      rescale c W x (c*τ) * ((p j : ℂ) + Complex.I * (v j : ℂ)) := by
    simpa only [rescale,hval] using hWD j
  have hTurn := turn_residual (ε := ε) (mul_pos hc hT) ht (rescale_smooth hc hW) (rescale_smooth hc hφ) hlapφp hWDp
  dsimp only at hTurn
  change gpResidual ε (c*T) (rescale c W') x (c*τ) = _ at hTurn
  rw [residual_congr ht hWp,hRW] at hTurn
  have htime : ε ^ 2 * |Real.log ε| * slabRate (c*T) (rescale c φ) x (c*τ) =
      √2 * ε * slabRate T Φ x τ := by
    rw [← scale_coeff, mul_assoc]
    change (√2 * ε) * fastDeriv ε (c*T) (rescale c φ) x (c*τ) = _
    have H := fast_eq hc hT ht hφ x
    change fastDeriv ε (c*T) (rescale c φ) x (c*τ) = slabRate T φ x (c*τ/c) at H
    rw [H,hval,slabRate,heφt.derivWithin_eq_of_mem hτ]
    rfl
  have hgradφ : gradient (φ · τ) x = gradient (Φ · τ) x := by rw [gradient,gradient,heφx.fderiv_eq]
  have hZ : turn (rescale c φ) x (c*τ) = turn φ x τ := by simp only [turn,rescale,hval]
  rw [htime,hZ] at hTurn
  simp only [rescale,hval,hgradφ] at hTurn
  have hReal : farReal ε T V α β a b Φ x τ =
      farReal ε T V α β a b 0 x τ + 2 * ε ^ 2 * ⟪p,gradient (Φ · τ) x⟫_ℝ := by
    simp [farReal,p]
    ring
  have hImag : farImag ε T V α β a b Φ x τ =
      farImag ε T V α β a b 0 x τ + (√2 * ε * slabRate T Φ x τ +
        2 * ε ^ 2 * ⟪v,gradient (Φ · τ) x⟫_ℝ + ε ^ 2 * ‖gradient (Φ · τ) x‖ ^ 2) := by
    simp [farImag,v,slabRate]
    ring
  rw [hTurn,hWval,hReal,hImag]
  push_cast
  ring

end GPFilament

end
