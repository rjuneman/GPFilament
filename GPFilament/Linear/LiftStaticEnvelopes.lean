/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticPairing
public import GPFilament.Linear.ProjectionsSource
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.RegionalComparison

/-! # Radial envelopes for the coefficient and its longitudinal derivative -/

@[expose] public noncomputable section

open Set Real

namespace GPFilament.LiftStatic

open TubePairing Projections

/-- The phase bound for the coefficient with no longitudinal derivative. -/
def staticPhase (ε : ℝ) (r : ℝ) : ℝ :=
  ε ^ 2 * r⁻¹ + (ε ^ 2 * |Real.log ε|) * r⁻¹ ^ 2

/-- The amplitude bound for the coefficient with no longitudinal derivative. -/
def staticAmplitude (ε : ℝ) (r : ℝ) : ℝ :=
  (ε ^ 2 + ε ^ 2 * |Real.log ε|) * r⁻¹

/-- The phase bound for the longitudinal drift acting on a lift. -/
def derivativePhase (ε : ℝ) (P : ℕ) (r : ℝ) : ℝ :=
  ε * projectionPhase ε P r + (ε ^ 2 * |Real.log ε|) * r⁻¹

/-- The amplitude bound for the longitudinal drift acting on a lift. -/
def derivativeAmplitude (ε : ℝ) (r : ℝ) : ℝ :=
  ε * r⁻¹ + ε ^ 2 * |Real.log ε|

theorem block_envelopes (P : ℕ) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {ε d : ℝ}, 0 < ε → ε ≤ ε₀ → ε ≤ 1 / 4 →
      ε ≤ Real.exp (-1) → 0 < d → d ≤ 1 → 1 ≤ 4 * d / ε →
      let R := 4 * d / ε
      let L := |Real.log ε|
      (ε ^ 2 * (1 + L) ^ 2) * √L + phaseSize R (staticPhase ε) +
        amplitudeSize R (staticAmplitude ε) ≤ C * ε ∧
      ε * √L + phaseSize R (derivativePhase ε P) +
        amplitudeSize R (derivativeAmplitude ε) ≤ C * ε * L := by
  obtain ⟨A,hA⟩ := pairing_envelopes
  obtain ⟨B,hB,e₁,he₁,hBsize⟩ := projection_pairing_sizes P
  obtain ⟨e₂,he₂,hsmall⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1 / 3) (q := 0) zero_lt_one (by norm_num)
  let M := max A 0
  let C := 20 * (1 + M + B)
  refine ⟨C,by dsimp only [C,M]; positivity,min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro ε d he he' he₄ heL hd hd₁ hR R L
  let c := ε ^ 2 * L
  have hL : 1 ≤ L := by
    have hh := (Real.log_le_log he heL).trans_eq (Real.log_exp _)
    linarith only [hh,neg_le_abs (Real.log ε)]
  have hsqrt : √L ≤ L := by
    have h := Real.sqrt_le_sqrt (le_self_pow₀ hL (by norm_num : 2 ≠ 0))
    rwa [Real.sqrt_sq (zero_le_one.trans hL)] at h
  have hlog := projection_log_radius he he₄ hd hd₁
  have hpow : ε * (1 + L) ^ 3 ≤ 1 := by
    have hs := hsmall he (he'.trans (min_le_right _ _))
    rw [one_mul,Real.rpow_zero,mul_one] at hs
    have hu := pow_le_one₀ (show 0 ≤ ε ^ (1 / 3 : ℝ) * (1 + L) by positivity) hs (n := 3)
    rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul he.le] at hu
    norm_num at hu
    exact hu
  have hεR : ε * R ≤ 4 := by
    dsimp only [R]
    rw [mul_div_cancel₀ _ he.ne']
    linarith only [hd₁]
  have hrc : c * R ≤ 4 * ε * L := by
    have h := mul_le_mul_of_nonneg_right hεR (show 0 ≤ ε * L by positivity)
    dsimp only [c]
    nlinarith only [h]
  let i (r : ℝ) := r⁻¹
  let j (r : ℝ) := r⁻¹ ^ 2
  let l (r : ℝ) := 1 + Real.log (R / r)
  let p := projectionPhase ε P
  have hi : ContinuousOn i (Icc 1 R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hj : ContinuousOn j (Icc 1 R) := hi.pow 2
  have hl : ContinuousOn l (Icc 1 R) := by
    apply continuousOn_const.add
    exact Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      (fun r hr ↦ (zero_lt_one.trans_le hr.1).ne'))
      (fun r hr ↦ div_ne_zero (zero_lt_one.trans_le hR).ne' (zero_lt_one.trans_le hr.1).ne')
  have hp := projectionPhase_continuousOn ε P (R := R)
  have hi₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ i r :=
    inv_nonneg.mpr (zero_le_one.trans hr.1)
  have hj₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ j r := sq_nonneg _
  have hl₁ (r : ℝ) (hr : r ∈ Icc 1 R) : 1 ≤ l r :=
    le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le hr.1)).2 (by simpa using hr.2)))
  have hp₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p r := projectionPhase_nonneg he.le P hr.1
  have hc : 0 ≤ c := by unfold c; positivity
  have h₀ : 0 ≤ M := le_max_right _ _
  have hiP : phaseSize R i ≤ M * R :=
    (hA hR).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hR))
  have hiA : amplitudeSize R i ≤ B * √L :=
    (hBsize he (he'.trans (min_le_left _ _)) he₄ heL hd hd₁ hR).2
  have hpP : phaseSize R p ≤ B * √L :=
    (hBsize he (he'.trans (min_le_left _ _)) he₄ heL hd hd₁ hR).1
  have hjP : phaseSize R j ≤ M * (1 + Real.log R) ^ 2 := by
    have h := ((hA hR).2.2.2.2.2.2 0).1
    exact (by simpa only [pow_zero,mul_one,Nat.zero_add] using h : phaseSize R j ≤
      A * (1 + Real.log R) ^ 2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hlA : amplitudeSize R l ≤ M * R :=
    (hA hR).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hR))
  have hj' : c * phaseSize R j ≤ 4 * M * ε := by
    refine (mul_le_mul_of_nonneg_left hjP hc).trans ?_
    have hlog' : 0 ≤ 1 + Real.log R := by positivity [Real.log_nonneg hR]
    have hsq := pow_le_pow_left₀ hlog' (show 1 + Real.log R ≤ 2 * (1 + L) by linarith) 2
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c * M by positivity)
    have hpoly : L * (1 + L) ^ 2 ≤ (1 + L) ^ 3 := by
      nlinarith only [sq_nonneg (1 + L)]
    have hx := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 4 * M * ε ^ 2 by positivity)
    have hy := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4 * M * ε by positivity)
    dsimp only [c] at hmul ⊢
    nlinarith only [hmul,hx,hy]
  have hcore : (ε ^ 2 * (1 + L) ^ 2) * √L ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ ε ^ 2 * (1 + L) ^ 2 by positivity)
    have hh := mul_le_mul_of_nonneg_left hpow he.le
    nlinarith only [h,hh,mul_nonneg (sq_nonneg ε) (sq_nonneg (1 + L))]
  have hA' : (ε ^ 2 + c) * amplitudeSize R i ≤ B * ε := by
    have h := mul_le_mul_of_nonneg_left hiA (add_nonneg (sq_nonneg ε) hc)
    have hh := mul_le_mul_of_nonneg_right hcore hB
    have hq : (ε ^ 2 + c) * √L ≤ (ε ^ 2 * (1 + L) ^ 2) * √L := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      dsimp only [c]
      nlinarith only [mul_nonneg (sq_nonneg ε) (add_nonneg (zero_le_one.trans hL) (sq_nonneg L))]
    have hq' := mul_le_mul_of_nonneg_left hq hB
    nlinarith only [h,hq',hh]
  have hstaticP : phaseSize R (staticPhase ε) ≤ 8 * M * ε := by
    have hs := (pairing_size_calculus hR (hi.const_mul (ε ^ 2)) (hj.const_mul c)
      (fun r hr ↦ mul_nonneg (sq_nonneg _) (hi₀ r hr))
      (fun r hr ↦ mul_nonneg hc (hj₀ r hr))).2.2.1
    change phaseSize R (staticPhase ε) ≤ _
    have hs' : phaseSize R (staticPhase ε) ≤
        ε ^ 2 * phaseSize R i + c * phaseSize R j := by
      rw [← (pairing_size_calculus hR hi hi hi₀ hi₀).2.1 _ (sq_nonneg _)|>.1,
        ← (pairing_size_calculus hR hj hj hj₀ hj₀).2.1 c hc |>.1]
      exact hs
    have ha := mul_le_mul_of_nonneg_left hiP (sq_nonneg ε)
    have hb := mul_le_mul_of_nonneg_right hεR (show 0 ≤ M * ε by positivity)
    exact hs'.trans (by nlinarith only [ha,hb,hj'])
  have hstaticA : amplitudeSize R (staticAmplitude ε) ≤ B * ε := by
    unfold staticAmplitude
    rw [(pairing_size_calculus hR hi hi hi₀ hi₀).2.1 (ε ^ 2 + c)
      (add_nonneg (sq_nonneg _) hc) |>.2]
    exact hA'
  have hderP : phaseSize R (derivativePhase ε P) ≤ (B + 4 * M) * ε * L := by
    have hs := (pairing_size_calculus hR (hp.const_mul ε) (hi.const_mul c)
      (fun r hr ↦ mul_nonneg he.le (hp₀ r hr))
      (fun r hr ↦ mul_nonneg hc (hi₀ r hr))).2.2.1
    have hs' : phaseSize R (derivativePhase ε P) ≤ ε * phaseSize R p + c * phaseSize R i := by
      rw [← (pairing_size_calculus hR hp hp hp₀ hp₀).2.1 ε he.le |>.1,
        ← (pairing_size_calculus hR hi hi hi₀ hi₀).2.1 c hc |>.1]
      exact hs
    refine hs'.trans ?_
    have ha := mul_le_mul_of_nonneg_left hpP he.le
    have hb := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ B * ε by positivity)
    have hcc := mul_le_mul_of_nonneg_left hiP hc
    have hd' := mul_le_mul_of_nonneg_left hrc h₀
    nlinarith only [ha,hb,hcc,hd']
  have hderA : amplitudeSize R (derivativeAmplitude ε) ≤ (B + 4 * M) * ε * L := by
    let q (r : ℝ) := ε * i r + c * l r
    have hq : ContinuousOn q (Icc 1 R) := (hi.const_mul ε).add (hl.const_mul c)
    have hq₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ q r :=
      add_nonneg (mul_nonneg he.le (hi₀ r hr)) (mul_nonneg hc (zero_le_one.trans (hl₁ r hr)))
    have hh : ContinuousOn (derivativeAmplitude ε) (Icc 1 R) := (hi.const_mul ε).add continuousOn_const
    have hh₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ derivativeAmplitude ε r :=
      add_nonneg (mul_nonneg he.le (hi₀ r hr)) hc
    have hm := ((pairing_size_calculus hR hh hq hh₀ hq₀).1 (fun r hr ↦
      add_le_add le_rfl (le_mul_of_one_le_right hc (hl₁ r hr)))).2
    have hs := (pairing_size_calculus hR (hi.const_mul ε) (hl.const_mul c)
      (fun r hr ↦ mul_nonneg he.le (hi₀ r hr))
      (fun r hr ↦ mul_nonneg hc (zero_le_one.trans (hl₁ r hr)))).2.2.2
    have hs' : amplitudeSize R q ≤ ε * amplitudeSize R i + c * amplitudeSize R l := by
      rw [← (pairing_size_calculus hR hi hi hi₀ hi₀).2.1 ε he.le |>.2,
        ← (pairing_size_calculus hR hl hl (fun r hr ↦ zero_le_one.trans (hl₁ r hr))
          (fun r hr ↦ zero_le_one.trans (hl₁ r hr))).2.1 c hc |>.2]
      exact hs
    refine hm.trans (hs'.trans ?_)
    have ha := mul_le_mul_of_nonneg_left hiA he.le
    have hb := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ B * ε by positivity)
    have hcc := mul_le_mul_of_nonneg_left hlA hc
    have hd' := mul_le_mul_of_nonneg_left hrc h₀
    nlinarith only [ha,hb,hcc,hd']
  constructor
  · dsimp only [C]
    nlinarith only [hcore,hstaticP,hstaticA,mul_nonneg h₀ he.le,mul_nonneg hB he.le,he.le]
  · have hh := mul_le_mul_of_nonneg_left hsqrt he.le
    dsimp only [C]
    nlinarith only [hh,hderP,hderA,
      mul_nonneg (show 0 ≤ M * ε by positivity) (zero_le_one.trans hL),
      mul_nonneg (show 0 ≤ B * ε by positivity) (zero_le_one.trans hL),
      mul_nonneg he.le (zero_le_one.trans hL)]

end GPFilament.LiftStatic

end
