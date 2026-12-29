/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleWaveExterior
public import GPFilament.Approximation.SlowSource

/-! # The cut source of the first wave outside the moving tube -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace Laplacian ComplexConjugate

namespace GPFilament.SeedWave

open CycleWave
open FarSource (Field Smooth slab)
open FarResidual (mul_mem div_mem germs residual_congr)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slow_phase_germ {L c T r : ℝ} (hL : 0 < L) (hc : 0 < c)
    {Γ : ℝ → ℝ → ℝ³} {χ : Field} {U : ℝ³ → ℝ → ℂ}
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)))
    (hpΓ : ∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L)
    (hE : IsExteriorField L T c r Γ (fun s τ ↦ Γ s (c*τ)) 0 0 χ U)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 (c*T)) (hx : ∀ s, r < ‖x-Γ s t‖) :
    ∀ᶠ q in 𝓝[slab (c*T)] (x,t), χ q.1 q.2 = 0 ∧
      U q.1 q.2 = loopPhase L (Γ · q.2) q.1 ∧ ∀ s, r < ‖q.1-Γ s q.2‖ := by
  obtain ⟨O,hO,hxO,hsep⟩ := TubeCutoff.separated_neighborhood hL hΓ hpΓ (p := (x,t)) ht hx
  have hSlab : ∀ᶠ q in 𝓝[slab (c*T)] (x,t), q ∈ slab (c*T) := self_mem_nhdsWithin
  have hO' : ∀ᶠ q in 𝓝[slab (c*T)] (x,t), q ∈ O :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hO.mem_nhds hxO)
  filter_upwards [hSlab,hO'] with q hq hqO
  have hh (s : ℝ) : r < ‖q.1-Γ s q.2‖ := hsep q ⟨hq,hqO⟩ s
  have he : c*(q.2/c) = q.2 := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
  have hE' := hE q.1 (q.2/c) (div_mem hc hq.2)
  change (∀ s, r ≤ ‖q.1 - Γ s (c*(q.2/c))‖) → _ at hE'
  have H := hE' (fun s ↦ he.symm ▸ (hh s).le)
  exact ⟨by simpa only [he] using H.1,
    by simpa only [he,Pi.zero_apply,Complex.ofReal_zero,mul_zero,sub_zero,Complex.exp_zero,mul_one] using H.2,hh⟩

/-- On the strict exterior the cut residual is purely imaginary and the cut source is the slow source. -/
theorem slow_cut_agrees {L ε T r : ℝ} (hL : 0 < L) (hc : 0 < FarResidual.scale ε) (hT : 0 < T)
    (hr : 0 < r) :
    let c := FarResidual.scale ε
    ∀ {Γ : ℝ → ℝ → ℝ³} {χ : Field} {U : ℝ³ → ℝ → ℂ},
    ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)) → (∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L) →
    IsExteriorField L T c r Γ (fun s τ ↦ Γ s (c*τ)) 0 0 χ U →
    ∀ x, ∀ t ∈ Icc 0 (c*T), (∀ s, r < ‖x-Γ s t‖) →
      (cutResidual ε (c*T) χ U x t).im = slowImag L (c*T) ε Γ x t ∧
      cutSource ε (c*T) χ U x t = slowSource L (c*T) ε Γ x t := by
  intro c Γ χ U hΓ hpΓ hE x t ht hx
  let W (y : ℝ³) (s : ℝ) := loopPhase L (Γ · s) y
  let J := slowImag L (c*T) ε Γ
  let H (y : ℝ³) (s : ℝ) := (cutResidual ε (c*T) χ U y s).im
  have hbase := slow_phase_germ hL hc hΓ hpΓ hE ht hx
  have heR : uncurry (cutResidual ε (c*T) χ U) =ᶠ[𝓝[slab (c*T)] (x,t)]
      (fun q : ℝ³ × ℝ ↦ Complex.I * (J q.1 q.2 : ℂ)) := by
    have H' := eventually_eventually_nhdsWithin.mpr hbase
    filter_upwards [H',hbase,self_mem_nhdsWithin] with q hq hq₀ hqS
    have hqEq : uncurry U =ᶠ[𝓝[slab (c*T)] q] uncurry W := hq.mono (fun _ hz ↦ hz.2.1)
    have hqV : U q.1 q.2 = W q.1 q.2 := hq₀.2.1
    have hqA (s : ℝ) : q.1 ≠ Γ s q.2 :=
      sub_ne_zero.mp (norm_pos_iff.mp (hr.trans (hq₀.2.2 s)))
    have hR := slow_exterior_residual (ε := ε) hL (mul_pos hc hT) hΓ hpΓ hqS.2 hqA
    change gpResidual ε (c*T) W q.1 q.2 =
      Complex.I * W q.1 q.2 * (Complex.I * (J q.1 q.2 : ℂ)) at hR
    have hphaseNorm := ((solid_angle_phase hL (convex_Icc 0 (c*T)) (uniqueDiffOn_Icc (mul_pos hc hT))
        hΓ hpΓ).2 q ⟨hqS.2,hqA⟩).1
    change ‖W q.1 q.2‖ = 1 at hphaseNorm
    have hn : U q.1 q.2 ≠ 0 := by
      rw [hqV]
      exact norm_ne_zero_iff.mp (by rw [hphaseNorm]; norm_num)
    change cutResidual ε (c*T) χ U q.1 q.2 = _
    rw [cutResidual,hq₀.1,sub_zero,Complex.ofReal_one,one_mul,residual_congr hqS.2 hqEq,hR,← hqV,
      mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero hn)]
  have heH : uncurry H =ᶠ[𝓝[slab (c*T)] (x,t)] uncurry J := by
    filter_upwards [heR] with q hq
    change cutResidual ε (c*T) χ U q.1 q.2 = _ at hq
    change H q.1 q.2 = J q.1 q.2
    simpa only [H,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
      using congrArg Complex.im hq
  have hpt : (x,t) ∈ slab (c*T) := ⟨mem_univ _,ht⟩
  have hre : (cutResidual ε (c*T) χ U x t).re = 0 := by
    have h := heR.self_of_nhdsWithin hpt
    change cutResidual ε (c*T) χ U x t = _ at h
    rw [h]
    simp [Complex.mul_re]
  obtain ⟨hs,hd⟩ := germs ht heH
  have hspace : gradient (H · t) x = gradient (J · t) x := by rw [gradient,gradient,hs.fderiv_eq]
  have htime : fastDeriv ε (c*T) H x t = fastDeriv ε (c*T) J x t := by
    unfold fastDeriv
    rw [hd.derivWithin_eq_of_mem ht]
  have heU : (U · t) =ᶠ[𝓝 x] (W · t) := (germs (f := U) (g := W) ht (hbase.mono (fun _ h ↦ h.2.1))).1
  have hP : phaseGradient (U · t) x = loopBiotSavart L (Γ · t) x := by
    have hPG := (loopPhase_curve hL (SolidAngle.smooth_slice hΓ ht) (hpΓ t ht)
      (fun s ↦ sub_ne_zero.mp (norm_pos_iff.mp (hr.trans (hx s))))).1
    rw [← hPG]
    change phaseGradient (U · t) x = phaseGradient (W · t) x
    ext j
    change (conj (U x t) * fderiv ℝ (U · t) x (EuclideanSpace.single j 1)).im / ‖U x t‖^2 =
      (conj (W x t) * fderiv ℝ (W · t) x (EuclideanSpace.single j 1)).im / ‖W x t‖^2
    rw [heU.fderiv_eq,heU.eq_of_nhds]
  refine ⟨heH.self_of_nhdsWithin hpt,?_⟩
  change fastDeriv ε (c*T) H x t / (√2*ε) +
    ⟪phaseGradient (U · t) x, gradient (H · t) x⟫_ℝ -
      (cutResidual ε (c*T) χ U x t).re / ε^2 = _
  rw [hP,hspace,htime,hre,zero_div,sub_zero]
  rfl

end GPFilament.SeedWave
