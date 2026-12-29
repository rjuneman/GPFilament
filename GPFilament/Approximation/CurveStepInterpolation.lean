/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Approximation.Motion
import GPFilament.Approximation.ChartMotionRates

/-! # Joint bounds in position, fast time and the interpolation parameter -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartMotion

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

def interpolate (A : ℝ) (z g : ℝ → ℝ → State) (s : ℝ) (v : Parameter) : State :=
  z s v.1 + (v.2.2/A) • g s v.1

def timeRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T A c : ℝ) (f : ℝ → Parameter → E) (s : ℝ) (v : Parameter) : E :=
  c⁻¹ • fderivWithin ℝ (f s) (params T A) v tangentTime

theorem timeDirection_eq {T A : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 < T) (_hA : 0 < A) {f : Parameter → E} (hf : ContDiffOn ℝ ∞ f (params T A))
    {v : Parameter} (hv : v ∈ params T A) :
    fderivWithin ℝ f (params T A) v tangentTime =
      derivWithin (fun τ ↦ f (τ,v.2)) (Icc 0 T) v.1 := by
  have H := ((hf v hv).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD : HasDerivWithinAt (fun τ : ℝ ↦ (τ,v.2)) tangentTime (Icc 0 T) v.1 :=
    ((hasDerivAt_id' v.1).hasDerivWithinAt.prodMk (hasDerivAt_const _ _).hasDerivWithinAt)
  have hmap : MapsTo (fun τ : ℝ ↦ (τ,v.2)) (Icc 0 T) (params T A) :=
    fun _ ht ↦ ⟨ht,hv.2⟩
  exact (H.comp_hasDerivWithinAt v.1 hD hmap).derivWithin
    (uniqueDiffOn_Icc hT _ hv.1) |>.symm

theorem smooth_param_slice {T A : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Parameter → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (Domain (params T A)))
    (s : ℝ) : ContDiffOn ℝ ∞ (f s) (params T A) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)

theorem lift_time_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A B : ℝ} (hT : 0 < T) (hA : 0 < A) {n : ℕ} {u : ℝ → ℝ → E}
    (hu : JetBound n (Slab T) (uncurry u) B) :
    JetBound n (Domain (params T A)) (uncurry fun s v ↦ u s v.1) B :=
  jet_of_family hu.nonneg (family_comp (fst ℝ ℝ (Unit × ℝ)) (ContinuousLinearMap.norm_fst_le ..)
    (fun _ hv ↦ hv.1) (uniqueDiffOn_Icc hT) (params_unique hT hA) hu.nonneg (family_of_jet hu))

def interpolationBound (k : ℕ) (B C : ℝ) : ℝ :=
  B + ‖lsmul ℝ ℝ (E := State)‖ * (2:ℝ)^k * C

theorem interpolate_bound {T A B C : ℝ} (hT : 0 < T) (hA : 0 < A) (hA₁ : A ≤ 1) {k : ℕ}
    {z g : ℝ → ℝ → State} (hZ : JetBound k (Slab T) (uncurry z) B)
    (hG : JetBound k (Slab T) (uncurry g) (C*A)) :
    JetBound k (Domain (params T A)) (uncurry (interpolate A z g)) (interpolationBound k B C) := by
  let S := Domain (params T A)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (params_unique hT hA)
  let σ : (ℝ × Parameter) →L[ℝ] ℝ := (snd ℝ Unit ℝ).comp
    ((snd ℝ ℝ (Unit × ℝ)).comp (snd ℝ ℝ Parameter))
  have hσ : ‖σ‖ ≤ 1 := by
    refine σ.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖x.2.2.2‖ ≤ 1 * max ‖x.1‖ (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖))
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans_eq (one_mul _).symm))
  have hσJ : JetBound k S σ 1 :=
    JetBound.linear σ hS hσ (fun x hx ↦ by
      change |x.2.2.2| ≤ 1
      rw [abs_of_nonneg hx.2.2.2.1]
      exact hx.2.2.2.2.trans hA₁)
  have hGn : JetBound k S (fun x : ℝ × Parameter ↦ A⁻¹ • g x.1 x.2.1) C := by
    have H := DefectIncrement.scale_jet hS (lift_time_bound hT hA hG) A⁻¹
    rw [abs_of_pos (inv_pos.mpr hA),← mul_left_comm,inv_mul_cancel₀ hA.ne',mul_one] at H
    exact H
  have H := (lift_time_bound hT hA hZ).add (hσJ.bilinear (lsmul ℝ ℝ (E := State)) hGn hS) hS
  refine (H.mono (by simp only [interpolationBound,mul_one]; exact le_rfl)).congr ?_
  intro x _
  change z x.1 x.2.1 + (x.2.2.2/A) • g x.1 x.2.1 =
    z x.1 x.2.1 + x.2.2.2 • (A⁻¹ • g x.1 x.2.1)
  rw [div_eq_mul_inv,smul_smul]

theorem interpolate_rate {T A c : ℝ} (hT : 0 < T) (hA : 0 < A)
    {z g : ℝ → ℝ → State} (hz : ContDiffOn ℝ ∞ (uncurry z) (Slab T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (Slab T)) (s : ℝ) {v : Parameter} (hv : v ∈ params T A) :
    timeRate T A c (interpolate A z g) s v =
      interpolate A (fun s t ↦ c⁻¹ • derivWithin (z s) (Icc 0 T) t)
        (fun s t ↦ c⁻¹ • derivWithin (g s) (Icc 0 T) t) s v := by
  have ht := hv.1
  have hP : ContDiffOn ℝ ∞ (interpolate A z g s) (params T A) := by
    have H : MapsTo (Prod.fst : Parameter → ℝ) (params T A) (Icc 0 T) := fun _ hx ↦ hx.1
    exact ((time_slice hz s).comp contDiff_fst.contDiffOn H).add
      ((contDiff_snd.snd.div_const A).contDiffOn.smul
        ((time_slice hg s).comp contDiff_fst.contDiffOn H))
  rw [timeRate,timeDirection_eq hT hA hP hv]
  change c⁻¹ • derivWithin (z s + (v.2.2/A) • g s) (Icc 0 T) v.1 = _
  have hz' := (time_slice hz s).differentiableOn (by simp) _ ht
  have hg' := (time_slice hg s).differentiableOn (by simp) _ ht
  rw [derivWithin_add hz' (hg'.const_smul _)]
  rw [derivWithin_const_smul (v.2.2/A) hg',smul_add]
  simp only [interpolate,smul_smul]
  rw [mul_comm c⁻¹]

theorem interpolate_graph {L T r A : ℝ} (hA : 0 < A)
    {z g : ℝ → ℝ → State} (hz : IsGraphFamily L r (Icc 0 T) z)
    (hz' : IsGraphFamily L r (Icc 0 T) (z+g))
    (hs : ContDiffOn ℝ ∞ (uncurry z) (Slab T)) (hg : ContDiffOn ℝ ∞ (uncurry g) (Slab T)) :
    IsGraphFamily L r (params T A) (interpolate A z g) := by
  intro v hv
  let x := v.2.2/A
  have hx : x ∈ MotionTaylor.unitInterval := ⟨div_nonneg hv.2.2.1 hA.le,
    (div_le_one hA).mpr hv.2.2.2⟩
  let zD (s : ℝ) (p : Parameter) := z s p.1
  let gD (s : ℝ) (p : Parameter) := g s p.1
  have hsm (f : ℝ → ℝ → State) (H : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) :
      ContDiffOn ℝ ∞ (uncurry fun s (v : Parameter) ↦ f s v.1) (Domain (params T A)) :=
    H.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn (fun _ hx ↦ ⟨hx.1,hx.2.1⟩)
  have h := graph_segment (K := params T A) (u := zD) (h := gD)
    (fun p hp ↦ hz p.1 hp.1) (fun p hp ↦ hz' p.1 hp.1) (hsm z hs) (hsm g hg) hx
  exact h v hv

theorem stage_time_background {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    (hc₀ : 0 ≤ c₀) (n : ℕ) : ∃ B ≥ 0, ∀ {T' A c δ d : ℝ}, 0 < A → 0 < c → c ≤ 1 → c*T' = T →
      δ ∈ Icc (0:ℝ) 1 → |d| ≤ c₀ →
      let b' := fun v : Parameter ↦ b (c*v.1)
      IsBackgroundFamily L R 𝔞 δ d n B (params T' A) b' ∧
        IsBoundedFamily n (fun _ ↦ B) (params T' A)
          (timeRate T' A c (fun s v ↦ (backgroundJet (b' v) δ d s,(b' v).c s))) := by
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀ hb (n+1)
  refine ⟨B,hB,?_⟩
  intro T' A c δ d hA hc hc₁ he hδ hd b'
  have hT' := positive hc hT he
  let f (s t : ℝ) := (backgroundJet (b t) δ d s,(b t).c s)
  have hP := hBg hδ hd zero_lt_one le_rfl (one_mul T)
  have hf : JetBound (n+1) (Slab T) (uncurry f) B :=
    (((jet_of_family hB hP.jet).pair (jet_of_family hB hP.curve) (unique hT)).mono
      (max_le le_rfl le_rfl)).congr (by intro x _; simp [f,uncurry])
  have hg := hBg hδ hd hc hc₁ he
  let r (s t : ℝ) := derivWithin (f s) (Icc 0 T) t
  have hR := family_rate hT hf
  have hr := family_rescale hT hT' hc hc₁ he hB (family_of_jet hR)
  refine ⟨⟨fun v hv ↦ hg.slice _ hv.1,
    family_of_jet (lift_time_bound hT' hA ((jet_of_family hB hg.jet).of_le_order (by omega))),
    family_of_jet (lift_time_bound hT' hA ((jet_of_family hB hg.curve).of_le_order (by omega)))⟩,
    family_of_jet ((lift_time_bound hT' hA (jet_of_family hB hr)).congr ?_)⟩
  intro x hx
  have hs : ContDiffOn ℝ ∞ (fun v : Parameter ↦ f x.1 (c*v.1)) (params T' A) :=
    (time_slice hf.smooth x.1).comp (contDiff_const.mul contDiff_fst).contDiffOn
      (fun _ hv ↦ mul_mem hc he hv.1)
  change c⁻¹ • fderivWithin ℝ (fun v : Parameter ↦ f x.1 (c*v.1)) (params T' A) x.2 tangentTime =
    r x.1 (c*x.2.1)
  rw [timeDirection_eq hT' hA hs hx.2,rate_mul hc hT' he hx.2.1
    ((time_slice hf.smooth x.1).differentiableOn (by simp) _ (mul_mem hc he hx.2.1)),
    smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

end GPFilament.CurveStep
