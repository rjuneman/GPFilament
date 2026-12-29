/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.TubePairingDisc

/-! # The mixed pairing for the two radial scales of the first axial coefficient -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Projections TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The first axial coefficient phase envelope. -/
def rateFirstPhase (ε r : ℝ) : ℝ := ε*r⁻¹ + ε*|Real.log ε| * r⁻¹^2

/-- The first axial coefficient amplitude envelope. -/
def rateFirstAmplitude (ε r : ℝ) : ℝ := ε*|Real.log ε| * r⁻¹

set_option maxHeartbeats 650000 in
theorem first_source_mixed {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B t},
      IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ → B.d ≤ 1 → B.ε ≤ 1/4 →
      1 ≤ |Real.log B.ε| → B.ε*|Real.log B.ε|^3 ≤ 1 →
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → ∀ {G : ℝ → ℝ² → ℂ} {b : ℝ → ℝ²} {M : ℝ},
        Continuous b → 0 ≤ M →
        HasSourceEnvelope B t G b (M*(B.ε*|Real.log B.ε|))
          (fun r ↦ M*rateFirstPhase B.ε r) (fun r ↦ M*rateFirstAmplitude B.ε r) →
        |sourcePairing B t G u| ≤ C*M*√(B.coeffSq b)*√(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨d₀,hd₀,hS⟩ := sourcePairing_bound hw K
  obtain ⟨J,hJ⟩ := pairing_envelopes
  have hJ₀ : 0 ≤ J := by
    have h := (hJ (R := 1) le_rfl).1
    have hz := phaseSize_nonneg (R := 1) le_rfl (p := fun r ↦ r⁻¹)
      (fun r hr ↦ inv_nonneg.mpr (zero_le_one.trans hr.1))
    simpa only [mul_one] using hz.trans h
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨A,hA,e,he,hAB⟩ := hS d hd
  refine ⟨A*(3+13*J),by positivity,e,he,?_⟩
  intro B t H hBd hε hd₁ he₄ hl hsmall u hu G b M hb hM hEnv
  let ℓ := |Real.log B.ε|
  let ε := B.ε
  let R := B.R
  have he₀ := H.scales.2.2.2.1
  have hR : 1 ≤ R := by unfold R; linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hlog : Real.log R ≤ 2*ℓ := projection_log_radius he₀ he₄ H.scales.2.2.2.2.1 hd₁
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  have hεR : ε*R ≤ 4 := by unfold ε R FilamentData.R; rw [mul_div_cancel₀ _ he₀.ne']; linarith
  have hεL : ε*ℓ*(1+Real.log R)^2 ≤ 9 := by
    have h := pow_le_pow_left₀ (by linarith [Real.log_nonneg hR] : 0 ≤ 1+Real.log R)
      (show 1+Real.log R ≤ 3*ℓ by linarith) 2
    exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring : ε*ℓ*(3*ℓ)^2 = 9*(ε*ℓ^3))).trans (by linarith)
  have hεℓ : ε*ℓ^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)) he₀.le).trans hsmall
  have hAL : √(Real.log R) ≤ 2*ℓ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith only [hlog,hl,sq_nonneg (ℓ-1)]⟩
  have hL : √ℓ ≤ ℓ := (Real.sqrt_le_iff).mpr ⟨hℓ,by nlinarith only [hl,sq_nonneg (ℓ-1)]⟩
  let p (r : ℝ) := r⁻¹
  let q (r : ℝ) := r⁻¹^2
  have hp : ContinuousOn p (Icc 1 R) := continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hq : ContinuousOn q (Icc 1 R) := hp.pow 2
  have hp₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p r := inv_nonneg.mpr (zero_le_one.trans hr.1)
  have hq₀ (r : ℝ) (_hr : r ∈ Icc 1 R) : 0 ≤ q r := sq_nonneg _
  have hεℓ₀ : 0 ≤ ε*ℓ := by positivity
  have hphase : phaseSize R (rateFirstPhase ε) ≤ 13*J := by
    have hsub := (pairing_size_calculus hR (hp.const_mul ε) (hq.const_mul (ε*ℓ))
      (fun r hr ↦ mul_nonneg he₀.le (hp₀ r hr)) (fun r hr ↦ mul_nonneg hεℓ₀ (hq₀ r hr))).2.2.1
    rw [(pairing_size_calculus hR hp hp hp₀ hp₀).2.1 ε he₀.le |>.1,
      (pairing_size_calculus hR hq hq hq₀ hq₀).2.1 (ε*ℓ) hεℓ₀ |>.1] at hsub
    have hq' := (hJ hR).2.2.2.2.2.2 0 |>.1
    simp only [pow_zero,mul_one,Nat.zero_add] at hq'
    calc
      _ ≤ _ := hsub
      _ ≤ ε*(J*R)+(ε*ℓ)*(J*(1+Real.log R)^2) := add_le_add
        (mul_le_mul_of_nonneg_left (hJ hR).1 he₀.le) (mul_le_mul_of_nonneg_left hq' hεℓ₀)
      _ = J*(ε*R)+J*(ε*ℓ*(1+Real.log R)^2) := by ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hεR hJ₀) (mul_le_mul_of_nonneg_left hεL hJ₀)).trans_eq (by ring)
  have hamp : amplitudeSize R (rateFirstAmplitude ε) ≤ 2 := by
    change amplitudeSize R (fun r ↦ (ε*ℓ)*p r) ≤ _
    rw [(pairing_size_calculus hR hp hp hp₀ hp₀).2.1 (ε*ℓ) hεℓ₀ |>.2]
    calc
      _ ≤ (ε*ℓ)*(2*ℓ) := mul_le_mul_of_nonneg_left ((hJ hR).2.2.2.1.trans hAL) hεℓ₀
      _ = 2*(ε*ℓ^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by norm_num) hεℓ
  have hCore : (ε*ℓ)*√ℓ ≤ 1 := ((mul_le_mul_of_nonneg_left hL hεℓ₀).trans_eq (by ring)).trans hεℓ
  have hcontP : ContinuousOn (rateFirstPhase ε) (Icc 1 R) := (hp.const_mul ε).add (hq.const_mul (ε*ℓ))
  have hcontA : ContinuousOn (rateFirstAmplitude ε) (Icc 1 R) := hp.const_mul (ε*ℓ)
  have hnonP (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ rateFirstPhase ε r :=
    add_nonneg (mul_nonneg he₀.le (hp₀ r hr)) (mul_nonneg hεℓ₀ (hq₀ r hr))
  have hnonA (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ rateFirstAmplitude ε r := mul_nonneg hεℓ₀ (hp₀ r hr)
  have hPscale := ((pairing_size_calculus hR hcontP hcontP hnonP hnonP).2.1 M hM).1
  have hAscale := ((pairing_size_calculus hR hcontA hcontA hnonA hnonA).2.1 M hM).2
  have hsize : M*(ε*ℓ)*√ℓ+amplitudeSize R (fun r ↦ M*rateFirstAmplitude ε r)+phaseSize R (fun r ↦ M*rateFirstPhase ε r) ≤ M*(3+13*J) := by
    rw [hAscale,hPscale,mul_assoc]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCore hM) (mul_le_mul_of_nonneg_left hamp hM))
      (mul_le_mul_of_nonneg_left hphase hM)).trans_eq (by ring)
  refine (hAB H hBd hε hu hb hEnv).trans ?_
  calc
    _ ≤ A*√(B.coeffSq b)*(M*(3+13*J))*√(B.transverseEnergy t w u+B.farForm t u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity)) (by positivity)
    _ = _ := by ring

end GPFilament.LiftRate

end
