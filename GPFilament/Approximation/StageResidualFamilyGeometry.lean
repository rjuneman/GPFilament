/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowVariation
public import GPFilament.Approximation.CurveStepFamilyRates

/-! # The parameter rate of a stage state -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel CurveStep ModulationTime

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The fiber derivative in the family parameter is the joint derivative in direction `(0,v)`. -/
theorem parameter_rate_eq {V : Set P} {T : ℝ} (hV : UniqueDiffOn ℝ V) (_hT : 0 < T)
    {f : ℝ → ℝ × P → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) {p : P} (hp : p ∈ V) (v : P) :
    fderivWithin ℝ (fun q ↦ f s (t,q)) V p v =
      fderivWithin ℝ (f s) (Icc 0 T ×ˢ V) (t,p) (0,v) := by
  let K := Icc 0 T ×ˢ V
  have hs : ContDiffOn ℝ ∞ (f s) K :=
    hf.comp (freezeLeft (J := ℝ × P) s).contDiff.contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx⟩)
  let A : P →ᴬ[ℝ] ℝ × P := freezeLeft t
  have hA : MapsTo A V K := fun _ hq ↦ ⟨ht,hq⟩
  have hd := ((hs (t,p) ⟨ht,hp⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hh := hd.comp p A.hasFDerivAt.hasFDerivWithinAt hA
  exact congrArg (fun D : P →L[ℝ] E ↦ D v) (hh.fderivWithin (hV p hp))

/-- The state used by the stage keeps the small parameter rate of its slow reference. -/
theorem stage_parameter_rate {w : ℝ → ℝ} {L T₀ r₀ ρ₁ G A : ℝ} [Fact (0 < L)]
    {N : ℕ → ℝ} {S : SettingFamily P} {b : ℝ → Background} {V : Set P}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {X : StageFamily P} {m k : ℕ} (hT₀ : 0 < T₀) (hV : UniqueDiffOn ℝ V)
    (hne : V.Nonempty) (hS : IsSettingFamily V L T₀ r₀ ρ₁ N b m G S)
    (hSlow : HasSlowVariation V T₀ m (S.ε*G) S.u)
    (hX : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X) (hk : k+1 ≤ m)
    {v : P} (hv : ‖v‖ ≤ 1) :
    IsBoundedFamily k (fun _ ↦ 2*S.ε*G) (Icc 0 S.T ×ˢ V)
      (fun s z ↦ fderivWithin ℝ (X.z s) (Icc 0 S.T ×ˢ V) z (0,v)) := by
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,hε,hε₁,_,_,_,_,_,_⟩ := curve_scales hs
  have hT : 0 < S.T := hs.scale.2.2.1
  have he : S.c*S.T = T₀ := hs.scale.2.2.2.1
  have hG : 0 ≤ G := zero_le_one.trans hs.logs.1
  let K := Icc 0 S.T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  let U (s : ℝ) (q : ℝ × P) := S.u s (S.c*q.1,q.2)
  let D (s : ℝ) (q : ℝ × P) := X.z s q - U s q
  let η := S.ε^(5/4:ℝ)*G
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg hε.le _) hG
  have huR := rescale_family_time hT₀ hT hc hc₁ he hV (mul_nonneg hε.le hG)
    (finite_family_mono (hSlow v hv) (show k ≤ m by omega) (fun _ _ ↦ le_rfl))
  have hsU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ K) :=
    (rescale_family_time hT₀ hT hc hc₁ he hV (orderBound_nonneg N m)
      (finite_family_mono hS.slow le_rfl (fun _ hi ↦ le_orderBound N hi))).smooth
  have hUb : IsBoundedFamily k (fun _ ↦ S.ε*G) K
      (fun s q ↦ fderivWithin ℝ (U s) K q (0,v)) := by
    refine family_congr huR ?_
    intro z hz
    exact (parameter_rate_eq hV hT hsU z.1 hz.2.1 hz.2.2 v).symm
  have hDj : JetBound (k+1) (univ ×ˢ K) (uncurry D) η :=
    (jet_of_family hη hX.near.1).of_le_order hk
  have hD₁ := MotionFamily.JetBound.directional hDj (uniqueDiffOn_univ.prod hK)
    (e := (0,(0,v))) (by simpa [Prod.norm_def] using hv)
  have hD₂ : JetBound k (univ ×ˢ K)
      (uncurry fun s q ↦ fderivWithin ℝ (D s) K q (0,v)) η :=
    hD₁.congr (fun z hz ↦ (ChartMotion.parameterRate_slice hK hDj.smooth (0,v) hz).symm)
  have hη' : η ≤ S.ε*G := by
    apply mul_le_mul_of_nonneg_right _ hG
    nth_rw 2 [← Real.rpow_one S.ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
  have hsum := (jet_of_family (mul_nonneg hε.le hG) hUb).add hD₂ (uniqueDiffOn_univ.prod hK)
  refine family_of_jet ((hsum.mono (show S.ε*G+η ≤ 2*S.ε*G by linarith)).congr ?_)
  intro z hz
  have hU₀ := hsU.comp (freezeLeft (J := ℝ × P) z.1).contDiff.contDiffOn
    (fun q hq ↦ ⟨mem_univ _,hq⟩)
  have hD₀ := hDj.smooth.comp (freezeLeft (J := ℝ × P) z.1).contDiff.contDiffOn
    (fun q hq ↦ ⟨mem_univ _,hq⟩)
  have heq : X.z z.1 = U z.1 + D z.1 := by
    funext q
    change X.z z.1 q = U z.1 q + (X.z z.1 q-U z.1 q)
    abel
  change fderivWithin ℝ (X.z z.1) K z.2 (0,v) = _
  have hdu : DifferentiableWithinAt ℝ (U z.1) K z.2 :=
    (hU₀ z.2 hz.2).differentiableWithinAt (by simp)
  have hdd : DifferentiableWithinAt ℝ (D z.1) K z.2 :=
    (hD₀ z.2 hz.2).differentiableWithinAt (by simp)
  rw [heq, fderivWithin_add (hK z.2 hz.2) hdu hdd]
  rfl

end GPFilament.StageResidualFamily

end
