/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftBasisEnvelope
public import GPFilament.Linear.LiftStaticRepresentation
public import GPFilament.Linear.LiftStaticMixed
public import GPFilament.Linear.LiftStaticPaired
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.RegionalComparison

/-! # The lift form estimates from the constant-lift and derivative source bounds -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.StaticLift

open LiftStatic

open Projections LiftSize
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem lift_static_from_envelopes {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    {δ : ℝ} (hδ : 0 < δ)
    (hstatic : ∀ d ∈ Ioc 0 δ, ∃ M ≥ 0, ∃ e > 0,
      ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
        IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ e →
          ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a →
            HasSourceEnvelope B t (staticSource B t a) a (M * B.c)
              (fun r ↦ M * staticPhase B.ε r) (fun r ↦ M * staticAmplitude B.ε r)) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0,
      ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ →
        ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
          let A : ℝ := √(B.coeffSq a)
          let A' : ℝ := √(B.coeffSq fun s ↦ B.ε • deriv a s)
          let 𝔟 : (ℝ³ → ℂ) → (ℝ³ → ℂ) → ℝ := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
          |𝔟 (B.lift t a) (B.lift t a) - B.longForm t (B.lift t a)| ≤ C * (B.c * A ^ 2 + B.ε * A * A') ∧
            ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
              |𝔟 (B.lift t a) u - B.longPairing t (B.lift t a) u| ≤
                C * B.ε * (A + |Real.log B.ε| * A') * √(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨D,hD,hDb⟩ := driftWeight_sizes hw K
  obtain ⟨J,hJ,hJb⟩ := drift_source_envelope hw K P hD
  obtain ⟨δ',hδ',hMix⟩ := static_mixed_from_envelopes hw K P
  obtain ⟨η,hη,hlog⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1 / 2) (q := 0) zero_lt_one (by norm_num)
  refine ⟨min δ (min 1 δ'),lt_min hδ (lt_min zero_lt_one hδ'),?_⟩
  intro d hd
  have hd' := hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd₁ : d ≤ 1 := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨M,hM,e,he,hstatic'⟩ := hstatic d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  let N := max M J
  have hN := hM.trans (le_max_left M J)
  obtain ⟨C₀,hC₀,hDiag⟩ := static_diagonal_from_envelopes hw K P hN
  obtain ⟨C₁,hC₁,e₁,he₁,hMix'⟩ := hMix d ⟨hd.1,hd'⟩ hN
  let C := max C₀ C₁
  refine ⟨C,min e (min e₁ (min η (min (1 / 4) (Real.exp (-1))))),
    lt_min he (lt_min he₁ (lt_min hη (lt_min (by norm_num) (Real.exp_pos _)))),?_⟩
  intro B μ t H hBd hε a ha haP A A' 𝔟
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hL := H.scales.1.le
  have hε₀ := H.scales.2.2.2.1
  have hε' := hε.trans (min_le_right _ _)
  have he₁' := hε'.trans (min_le_left _ _)
  have hε'' := hε'.trans (min_le_right _ _)
  have hη' := hε''.trans (min_le_left _ _)
  have hε''' := hε''.trans (min_le_right _ _)
  have hε₄ : B.ε ≤ 1 / 4 := hε'''.trans (min_le_left _ _)
  have hεL : B.ε ≤ Real.exp (-1) := hε'''.trans (min_le_right _ _)
  have hε₁ : B.ε ≤ 1 := hε₄.trans (by norm_num)
  have hlog₁ : 1 ≤ |Real.log B.ε| := by
    have hh := (Real.log_le_log hε₀ hεL).trans_eq (Real.log_exp _)
    linarith only [hh,neg_le_abs (Real.log B.ε)]
  have hePow : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ B.ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ (by norm_num)
      _ = Real.sqrt B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ 1 / 2 := (Real.sqrt_le_sqrt hε₄).trans_eq (by norm_num)
  have hlog₂ : B.c * |Real.log B.ε| ≤ B.ε := by
    have hs := hlog hε₀ hη'
    rw [one_mul,Real.rpow_zero,mul_one] at hs
    have hp := pow_le_one₀ (show 0 ≤ B.ε ^ (1 / 2 : ℝ) * (1 + |Real.log B.ε|) by positivity) hs (n := 2)
    rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul hε₀.le] at hp
    norm_num at hp
    have hn : 0 ≤ B.ε * (1 + 2 * |Real.log B.ε|) := by positivity
    unfold FilamentData.c
    nlinarith only [mul_le_mul_of_nonneg_left hp hε₀.le,
      mul_nonneg hε₀.le hn]
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hcε : B.c ≤ B.ε := (le_mul_of_one_le_right hc hlog₁).trans hlog₂
  let a' : ℝ → ℝ² := fun s ↦ B.ε • deriv a s
  let G₀ := staticSource B t a
  let G₁ (s : ℝ) (y : ℝ²) := (driftWeight B t s y : ℂ) * projectionSource B t a' s y
  have ha' : Continuous a' := by
    change Continuous (B.ε • deriv a)
    exact (ha.deriv' (n := ∞)).continuous.const_smul B.ε
  obtain ⟨hDc,hDe⟩ := hDb H hε₁ hcε hePow
  have hG₀ := hstatic' H hBd (hε.trans (min_le_left _ _)) ha
  have hG₁ := hJb H (hBd ▸ hd₁) hε₁ hePow ha' (driftWeight_continuous hw H hePow) hDc hDe
  have hr₁ : 1 ≤ 2 * B.r₁ := by linarith only [H.scales.2.2.2.2.2.1]
  have hn : ∀ r ∈ Icc 1 B.R, 0 ≤ staticPhase B.ε r ∧ 0 ≤ staticAmplitude B.ε r :=
    fun r hr ↦ by
      have hr' := zero_lt_one.trans_le hr.1
      unfold staticPhase staticAmplitude
      constructor <;> positivity
  have hG₀' : HasSourceEnvelope B t G₀ a (N * B.c)
      (fun r ↦ N * staticPhase B.ε r) (fun r ↦ N * staticAmplitude B.ε r) := by
    have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
      continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
    have hP : ContinuousOn (staticPhase B.ε) (Icc 1 B.R) :=
      (hi.const_mul (B.ε ^ 2)).add ((hi.pow 2).const_mul B.c)
    have hQ : ContinuousOn (staticAmplitude B.ε) (Icc 1 B.R) :=
      hi.const_mul (B.ε ^ 2 + B.c)
    exact hG₀.weaken (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
      (fun r hr ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hn r hr).1)
      (fun r hr ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hn r hr).2)
      (hP.const_mul N) (hQ.const_mul N) hr₁
  have hG₁' : HasSourceEnvelope B t G₁ a' (N * B.ε)
      (fun r ↦ N * derivativePhase B.ε P r) (fun r ↦ N * derivativeAmplitude B.ε r) := by
    have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
      continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
    have hP : ContinuousOn (derivativePhase B.ε P) (Icc 1 B.R) :=
      ((projectionPhase_continuousOn B.ε P).const_mul B.ε).add (hi.const_mul B.c)
    have hQ : ContinuousOn (derivativeAmplitude B.ε) (Icc 1 B.R) :=
      (hi.const_mul B.ε).add continuousOn_const
    refine hG₁.weaken (mul_le_mul_of_nonneg_right (le_max_right _ _) hε₀.le)
      (fun r hr ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      (fun r hr ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      (hP.const_mul N) (hQ.const_mul N) hr₁
    · have h := projectionPhase_nonneg hε₀.le P hr.1
      unfold derivativePhase
      exact add_nonneg (mul_nonneg hε₀.le h)
        (mul_nonneg hc (inv_nonneg.mpr (zero_le_one.trans hr.1)))
    · have hr' := zero_lt_one.trans_le hr.1
      unfold derivativeAmplitude
      positivity
  have hG₀'' : HasSourceEnvelope B t G₀ a (N * (B.ε ^ 2 * (1 + |Real.log B.ε|) ^ 2))
      (fun r ↦ N * staticPhase B.ε r) (fun r ↦ N * staticAmplitude B.ε r) := by
    apply hG₀'.weaken _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      hG₀'.phase_continuous hG₀'.amplitude_continuous hr₁
    apply mul_le_mul_of_nonneg_left _ hN
    unfold FilamentData.c
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (Real.log B.ε)]) (sq_nonneg _)
  have heq {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
      𝔟 (B.lift t a) u - B.longPairing t (B.lift t a) u =
        sourcePairing B t G₀ u + sourcePairing B t G₁ u := by
    change movingForm _ _ _ _ _ _ - _ = _
    rw [transverse_form_identity hw H hePow ha haP hu]
    exact sourcePairing_congr_add hG₀'.continuous hG₁'.continuous hu.1.continuous
      (Regional.point_smooth Hs).continuous hL
      (fun s y hy ↦ transverseSource_split hw H hePow ha haP s hy)
  have hLift := lift_sobolev_slice H.toIsMovingTube ht ha haP
  obtain ⟨m,hm,hlower⟩ := Regional.lower_V_off_core hw
  have hself : B.longPairing t (B.lift t a) (B.lift t a) = B.longForm t (B.lift t a) := by
    unfold FilamentData.longPairing
    rw [show (fun x ↦ B.lift t a x + B.lift t a x) = (2 : ℝ) • B.lift t a from
      funext fun x ↦ (two_smul ℝ (B.lift t a x)).symm,
      Regional.longForm_smul Hs hm (hlower Hs hePow) hLift.1 2]
    ring
  constructor
  · rw [← hself,heq hLift]
    refine (hDiag H (hBd ▸ hd₁) hε₄ hePow hlog₁ hlog₂ ha haP hG₀' hG₁').trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro u hu
    rw [heq hu]
    refine (hMix' Hs hBd he₁' ha hG₀'' hG₁' hu).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε₀.le)
        (by positivity)) (Real.sqrt_nonneg _)

end GPFilament.StaticLift

end
