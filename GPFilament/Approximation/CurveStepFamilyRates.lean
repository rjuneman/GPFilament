/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageFamily
public import GPFilament.Approximation.CurveStepBounds
public import GPFilament.Approximation.MotionFamilyJets
import GPFilament.Approximation.DefectIncrementBounds

/-! # Time rescaling and physical time derivatives of a stage family -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescale the time coordinate of a family while preserving all parameter directions. -/
theorem rescale_family_time {T T' c B : ℝ} {n : ℕ} {V : Set P}
    {f : ℝ → ℝ × P → E} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c) (hc₁ : c ≤ 1)
    (he : c*T' = T) (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B)
    (hf : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) f) :
    IsBoundedFamily n (fun _ ↦ B) (Icc 0 T' ×ˢ V) (fun s q ↦ f s (c*q.1,q.2)) := by
  let Q : (ℝ × P) →L[ℝ] (ℝ × P) := (c • fst ℝ ℝ P).prod (snd ℝ ℝ P)
  have hQ : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun x ↦ ?_
    change max ‖c*x.1‖ ‖x.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
    rw [one_mul,norm_mul,Real.norm_eq_abs c,abs_of_pos hc]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hc₁) le_rfl
  have hm : MapsTo Q (Icc 0 T' ×ˢ V) (Icc 0 T ×ˢ V) := fun _ hx ↦ ⟨mul_mem hc he hx.1,hx.2⟩
  exact family_comp Q hQ hm
    ((uniqueDiffOn_Icc hT).prod hV) ((uniqueDiffOn_Icc hT').prod hV) hB hf

/-- The derivative in the fast-time coordinate is the joint derivative in direction `(1, 0)`. -/
theorem family_time_deriv_eq {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (s : ℝ) {t : ℝ} {p : P} (ht : t ∈ Icc 0 T) (hp : p ∈ V) :
    derivWithin (fun τ ↦ f s (τ,p)) (Icc 0 T) t =
      fderivWithin ℝ (f s) (Icc 0 T ×ˢ V) (t,p) (1,0) := by
  let K := Icc 0 T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hs : ContDiffOn ℝ ∞ (f s) K :=
    hf.comp (freezeLeft (J := ℝ × P) s).contDiff.contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx⟩)
  let A : ℝ →ᴬ[ℝ] ℝ × P := freezeRight p
  have hA : MapsTo A (Icc 0 T) K := fun _ hx ↦ ⟨hx,hp⟩
  have hd := ((hs (t,p) ⟨ht,hp⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hh := hd.comp t A.hasFDerivAt.hasFDerivWithinAt hA
  exact fderivWithin_derivWithin.symm.trans
    (congrArg (fun D : ℝ →L[ℝ] E ↦ D 1) (hh.fderivWithin (uniqueDiffOn_Icc hT t ht)))

/-- One additional joint derivative controls the time derivative in every remaining slot. -/
theorem family_time_jet {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E} {n : ℕ} {B : ℝ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V)
    (hf : JetBound (n+1) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry f) B) :
    JetBound n (univ ×ˢ (Icc 0 T ×ˢ V))
      (uncurry fun s q ↦ derivWithin (fun t ↦ f s (t,q.2)) (Icc 0 T) q.1) B := by
  have hK := (uniqueDiffOn_Icc hT).prod hV
  have hD := MotionFamily.JetBound.directional hf (uniqueDiffOn_univ.prod hK)
    (e := (0,(1,0))) (by simp [Prod.norm_def])
  refine hD.congr fun x hx ↦ ?_
  change derivWithin (fun t ↦ f x.1 (t,x.2.2)) (Icc 0 T) x.2.1 = _
  rw [family_time_deriv_eq hT hV hf.smooth x.1 hx.2.1 hx.2.2]
  exact (ChartMotion.parameterRate_slice hK hf.smooth (1,0) hx).symm

/-- The state bound on a family, obtained from the slow state and the near correction. -/
theorem stage_family_state_bound {w : ℝ → ℝ} {L T₀ r₀ ρ₁ G A : ℝ} [Fact (0 < L)]
    {N : ℕ → ℝ} {S : SettingFamily P} {b : ℝ → Background} {V : Set P}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) →
      C(AddCircle L, EuclideanSpace ℝ (Fin 2) × ℝ)}
    {X : StageFamily P} {m k : ℕ} (hT₀ : 0 < T₀) (hV : UniqueDiffOn ℝ V)
    (hne : V.Nonempty) (hS : IsSettingFamily V L T₀ r₀ ρ₁ N b m G S)
    (hX : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X) (hk : k ≤ m) :
    JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry X.z)
      (orderBound N k + S.ε^(5/4:ℝ)*G) := by
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,hε,_,_,_,_,_,_,_⟩ := curve_scales hs
  have hT : 0 < S.T := hs.scale.2.2.1
  have he : S.c*S.T = T₀ := hs.scale.2.2.2.1
  have hη : 0 ≤ S.ε^(5/4:ℝ)*G := mul_nonneg (Real.rpow_nonneg hε.le _) (zero_le_one.trans hs.logs.1)
  have hu : JetBound k (univ ×ˢ (Icc 0 T₀ ×ˢ V)) (uncurry S.u) (orderBound N k) := by
    refine ⟨orderBound_nonneg _ _,hS.slow.smooth,fun i hi x hx ↦ ?_⟩
    exact (hS.slow.bound i (hi.trans hk) x hx).trans (le_orderBound N hi)
  have hslow := jet_of_family hu.nonneg (rescale_family_time hT₀ hT hc hc₁ he hV
    hu.nonneg (family_of_jet hu))
  have hnear := (jet_of_family hη hX.near.1).of_le_order hk
  refine (hslow.add hnear (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV))).congr ?_
  intro x _
  change X.z x.1 x.2 = S.u x.1 (S.c*x.2.1,x.2.2) + (X.z x.1 x.2 - S.u x.1 (S.c*x.2.1,x.2.2))
  abel

/-- The factor from rescaling the fast-time derivative cancels the conversion to physical time. -/
theorem stage_family_physical_rate {w : ℝ → ℝ} {L T₀ r₀ ρ₁ G A : ℝ} [Fact (0 < L)]
    {N : ℕ → ℝ} {S : SettingFamily P} {b : ℝ → Background} {V : Set P}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) →
      C(AddCircle L, EuclideanSpace ℝ (Fin 2) × ℝ)}
    {X : StageFamily P} {m k : ℕ} (hT₀ : 0 < T₀) (hV : UniqueDiffOn ℝ V)
    (hne : V.Nonempty) (hS : IsSettingFamily V L T₀ r₀ ρ₁ N b m G S)
    (hX : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X) (hk : k+1 ≤ m) :
    JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V))
      (uncurry fun s q ↦ S.c⁻¹ • derivWithin (fun t ↦ X.z s (t,q.2)) (Icc 0 S.T) q.1)
      (orderBound N (k+1) + S.ε^(5/4:ℝ)*G) := by
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,hε,_,_,_,_,_,_,_⟩ := curve_scales hs
  have hT : 0 < S.T := hs.scale.2.2.1
  have he : S.c*S.T = T₀ := hs.scale.2.2.2.1
  let η := S.ε^(5/4:ℝ)*G
  let K := Icc 0 S.T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg hε.le _) (zero_le_one.trans hs.logs.1)
  have hu : JetBound (k+1) (univ ×ˢ (Icc 0 T₀ ×ˢ V)) (uncurry S.u) (orderBound N (k+1)) :=
    ⟨orderBound_nonneg _ _,hS.slow.smooth,fun i hi x hx ↦
      (hS.slow.bound i (hi.trans hk) x hx).trans (le_orderBound N hi)⟩
  have hrate := family_time_jet hT₀ hV hu
  have hslow := jet_of_family hu.nonneg (rescale_family_time hT₀ hT hc hc₁ he hV
    hu.nonneg (family_of_jet hrate))
  let d (s : ℝ) (q : ℝ × P) := X.z s q - S.u s (S.c*q.1,q.2)
  have hnearB : IsBoundedFamily m (fun _ ↦ S.c*η) K
      (fun s q ↦ derivWithin (fun t ↦ d s (t,q.2)) (Icc 0 S.T) q.1) := by
    simpa only [η,mul_assoc] using hX.near.2
  have hc' : 0 < S.c := hc
  have hnear := (jet_of_family (mul_nonneg hc'.le hη) hnearB).of_le_order (by omega : k ≤ m)
  have hnear' := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK) hnear S.c⁻¹
  rw [abs_of_pos (inv_pos.mpr hc'),← mul_assoc,inv_mul_cancel₀ hc'.ne',one_mul] at hnear'
  refine (hslow.add hnear' (uniqueDiffOn_univ.prod hK)).congr ?_
  intro x hx
  let U (t : ℝ) := S.u x.1 (t,x.2.2)
  let D (t : ℝ) := d x.1 (t,x.2.2)
  have hU : ContDiffOn ℝ ∞ U (Icc 0 T₀) := by
    exact hu.smooth.comp (show ContDiffOn ℝ ∞ (fun t : ℝ ↦ (x.1,t,x.2.2)) (Icc 0 T₀) by
      exact (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn)
      (fun _ ht ↦ ⟨mem_univ _,ht,hx.2.2⟩)
  have hD : ContDiffOn ℝ ∞ D (Icc 0 S.T) := by
    exact hX.near.1.smooth.comp (show ContDiffOn ℝ ∞ (fun t : ℝ ↦ (x.1,t,x.2.2)) (Icc 0 S.T) by
      exact (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn)
      (fun _ ht ↦ ⟨mem_univ _,ht,hx.2.2⟩)
  have hEq : (fun t ↦ X.z x.1 (t,x.2.2)) = (fun t ↦ U (S.c*t)) + D := by
    funext t
    change X.z x.1 (t,x.2.2) = U (S.c*t) + (X.z x.1 (t,x.2.2) - U (S.c*t))
    abel
  have hUs : ContDiffOn ℝ ∞ (fun t ↦ U (S.c*t)) (Icc 0 S.T) :=
    hU.comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ ht ↦ mul_mem hc he ht)
  change S.c⁻¹ • derivWithin (fun t ↦ X.z x.1 (t,x.2.2)) (Icc 0 S.T) x.2.1 =
    derivWithin U (Icc 0 T₀) (S.c*x.2.1) + S.c⁻¹ • derivWithin D (Icc 0 S.T) x.2.1
  rw [hEq,derivWithin_add (hUs.differentiableOn (by simp) _ hx.2.1)
    (hD.differentiableOn (by simp) _ hx.2.1),rate_mul hc' hT he hx.2.1
    (hU.differentiableOn (by simp) _ (mul_mem hc he hx.2.1)),
    smul_add,smul_smul,inv_mul_cancel₀ hc'.ne',one_smul]

end GPFilament.CurveStep
