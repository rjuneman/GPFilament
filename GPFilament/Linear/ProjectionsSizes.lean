/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsSource
public import GPFilament.Linear.TubePairingDisc
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.RegionalComparison

/-! # The single-logarithm size of the symplectic measurement source -/

@[expose] public noncomputable section

open Set Real

namespace GPFilament.Projections

open TubePairing

theorem projectionPhase_continuousOn (ε : ℝ) (P : ℕ) {R : ℝ} :
    ContinuousOn (projectionPhase ε P) (Icc 1 R) := by
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hl : ContinuousOn (fun r : ℝ ↦ 1 + Real.log r) (Icc 1 R) := continuousOn_const.add (Real.continuousOn_log.mono
    (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne') : ContinuousOn Real.log (Icc 1 R))
  exact ((hi.pow 3).add (((hi.pow 2).mul (hl.pow P)).const_mul ε)).add (hi.const_mul _)

theorem projectionPhase_nonneg {ε : ℝ} (he : 0 ≤ ε) (P : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ projectionPhase ε P r := by
  unfold projectionPhase
  positivity [Real.log_nonneg hr,zero_le_one.trans hr]

theorem projection_log_radius {ε d : ℝ} (he : 0 < ε) (he₄ : ε ≤ 1 / 4) (hd : 0 < d) (hd₁ : d ≤ 1) :
    Real.log (4 * d / ε) ≤ 2 * |Real.log ε| := by
  have h₄ : (0 : ℝ) < 4 * d := by positivity
  have hh := Real.log_le_log h₄ (show 4 * d ≤ 4 by linarith)
  have he' := Real.log_le_log he he₄
  rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num,Real.log_inv] at he'
  rw [Real.log_div h₄.ne' he.ne']
  linarith [neg_le_abs (Real.log ε)]

theorem projection_pairing_sizes (P : ℕ) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {ε d : ℝ}, 0 < ε → ε ≤ ε₀ → ε ≤ 1 / 4 →
      ε ≤ Real.exp (-1) → 0 < d → d ≤ 1 → 1 ≤ 4 * d / ε →
      phaseSize (4 * d / ε) (projectionPhase ε P) ≤ C * √|Real.log ε| ∧
        amplitudeSize (4 * d / ε) (fun r ↦ r⁻¹) ≤ C * √|Real.log ε| := by
  obtain ⟨A,hA⟩ := pairing_envelopes
  let C := 2 * max A 0 + 5 * max A 0 + 2
  let n := P + 2
  have hn : (0 : ℝ) < n := by positivity [show 0 < n by omega]
  obtain ⟨ε₀,hε₀,hsmall⟩ := Regional.eventually_log_small (M := 3) (η := 1)
    (p := (n : ℝ)⁻¹) (q := 0) zero_lt_one (inv_pos.mpr hn)
  refine ⟨C,by dsimp only [C]; positivity,ε₀,hε₀,?_⟩
  intro ε d he he' he₄ heL hd hd₁ hR
  let R := 4 * d / ε
  let L := |Real.log ε|
  have hL : 1 ≤ L := by
    have hh := (Real.log_le_log he heL).trans_eq (Real.log_exp _)
    linarith [neg_le_abs (Real.log ε)]
  have hlog := projection_log_radius he he₄ hd hd₁
  have hlog₀ := Real.log_nonneg hR
  have hlog' : 1 + Real.log R ≤ 3 * (1 + L) := by dsimp only [R,L] at *; linarith
  have hpow : ε * (1 + Real.log R) ^ n ≤ 1 := by
    have hb : ε ^ ((n : ℝ)⁻¹) * (1 + Real.log R) ≤ 1 := by
      have hh := hsmall he he'
      rw [Real.rpow_zero,mul_one] at hh
      refine (mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg he.le _)).trans ?_
      convert hh using 1
      ring
    have hpos : 0 ≤ ε ^ ((n : ℝ)⁻¹) * (1 + Real.log R) := by positivity
    have hh := pow_le_one₀ hpos hb (n := n)
    rw [mul_pow,← Real.rpow_natCast (ε ^ ((n : ℝ)⁻¹)) n,
      ← Real.rpow_mul he.le,inv_mul_cancel₀ hn.ne',Real.rpow_one] at hh
    exact hh
  have heR : ε ^ (15 / 8 : ℝ) * R ≤ 4 := by
    have hp := Real.rpow_le_self_of_le_one he.le (he₄.trans (by norm_num)) (by norm_num : (1:ℝ) ≤ 15/8)
    exact (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hR)).trans
      ((by dsimp [R]; field_simp [he.ne'] : ε * R = 4 * d).le.trans (by linarith))
  have hsqrt : √(1 + Real.log R) ≤ 2 * √L := by
    have hh : 1 + Real.log R ≤ 4 * L := by change Real.log R ≤ 2 * L at hlog; linarith
    exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
  let p₁ (r : ℝ) := r⁻¹ ^ 3
  let p₂ (r : ℝ) := r⁻¹ ^ 2 * (1 + Real.log r) ^ P
  let p₃ (r : ℝ) := r⁻¹
  have hi : ContinuousOn p₃ (Icc 1 R) := continuousOn_id.inv₀
    (fun _ h ↦ (zero_lt_one.trans_le h.1).ne')
  have h₁ : ContinuousOn p₁ (Icc 1 R) := hi.pow 3
  have hlogC : ContinuousOn Real.log (Icc 1 R) := Real.continuousOn_log.mono
    (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hlogC' : ContinuousOn (fun r : ℝ ↦ 1 + Real.log r) (Icc 1 R) := continuousOn_const.add hlogC
  have h₂ : ContinuousOn p₂ (Icc 1 R) := (hi.pow 2).mul (hlogC'.pow P)
  have hp₁ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p₁ r := by dsimp only [p₁]; positivity [zero_le_one.trans hr.1]
  have hp₂ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p₂ r := by dsimp only [p₂]; positivity [Real.log_nonneg hr.1]
  have hp₃ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p₃ r := inv_nonneg.mpr (zero_le_one.trans hr.1)
  have hS₁ := (pairing_size_calculus hR h₂ h₂ hp₂ hp₂).2.1 ε he.le
  have hS₂ := (pairing_size_calculus hR hi hi hp₃ hp₃).2.1 (ε ^ (15 / 8 : ℝ)) (by positivity)
  have hS₃ := (pairing_size_calculus hR h₁ (h₂.const_mul ε) hp₁
    (fun r hr ↦ mul_nonneg he.le (hp₂ r hr))).2.2.1
  have hS₄ := (pairing_size_calculus hR (h₁.add (h₂.const_mul ε)) (hi.const_mul (ε ^ (15 / 8 : ℝ)))
    (fun r hr ↦ add_nonneg (hp₁ r hr) (mul_nonneg he.le (hp₂ r hr)))
    (fun r hr ↦ mul_nonneg (Real.rpow_nonneg he.le _) (hp₃ r hr))).2.2.1
  have hb₁ := (hA hR).2.2.1
  have hb₂ := ((hA hR).2.2.2.2.2.2 P).1
  have hb₃ := (hA hR).1
  have hv : 1 ≤ √L := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  constructor
  · change phaseSize R (fun r ↦ p₁ r + ε * p₂ r + ε ^ (15 / 8 : ℝ) * p₃ r) ≤ C * √L
    refine (hS₄.trans (add_le_add hS₃ le_rfl)).trans ?_
    rw [hS₁.1,hS₂.1]
    have hB := le_max_left A 0
    have hB₀ := le_max_right A 0
    calc
      _ ≤ max A 0 * √(1 + Real.log R) + ε * (max A 0 * (1 + Real.log R) ^ n) +
          ε ^ (15 / 8 : ℝ) * (max A 0 * R) := by
        have h₁' := hb₁.trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))
        have h₂' := hb₂.trans (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (1 + Real.log R) ^ n))
        have h₃' := hb₃.trans (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hR))
        exact add_le_add (add_le_add h₁' (mul_le_mul_of_nonneg_left h₂' he.le))
          (mul_le_mul_of_nonneg_left h₃' (Real.rpow_nonneg he.le _))
      _ ≤ (2 * max A 0) * √L + max A 0 + 4 * max A 0 := by
        have h₁' := mul_le_mul_of_nonneg_left hsqrt hB₀
        have h₂' := mul_le_mul_of_nonneg_left hpow hB₀
        have h₃' := mul_le_mul_of_nonneg_left heR hB₀
        nlinarith only [h₁',h₂',h₃']
      _ ≤ _ := by
        dsimp only [C]
        nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 5 * max A 0 by positivity),Real.sqrt_nonneg L]
  · have hh := (hA hR).2.2.2.1
    have hh' : √(Real.log R) ≤ 2 * √L :=
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)).trans hsqrt
    exact (hh.trans hh').trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [le_max_right A 0]) (Real.sqrt_nonneg L))

end GPFilament.Projections

end
