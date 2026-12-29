/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationInner
public import GPFilament.Inner.FirstApproximationGlobal
public import GPFilament.Inner.FirstApproximationProfile
public import GPFilament.Inner.FirstApproximationFarEstimate
public import GPFilament.Inner.FirstApproximationWaveData
import GPFilament.Approximation.TubeStepSize
import GPFilament.Approximation.SlowSourceTime

import GPFilament.Approximation.TubeComparisonBackground
import GPFilament.Approximation.InnerResidualUpdate

/-! # Uniform estimates at a specified order and inner radius -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open TubeComparison PhaseKernel ProfileUpdate CurveStep FarSource TubeStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def ApproximationBounds (w : ℝ → ℝ) (ε T ϱ : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³)
    (β : ℝ → ℝ → ℝ) (ψ₁ ψ₂ : FarSource.Field) (V : ℝ³ → ℝ → ℂ) (m : ℕ) (R₀ H : ℝ) : Prop :=
  let c := FarResidual.scale ε
  let Y (v : ℝ × ℝ) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  HasSlabBound (T/c) m (ε^2*H) (fun x τ ↦ ψ₁ x (c*τ)) ∧
    HasSlabBound (T/c) m (ε^2*H) (fun x τ ↦ ψ₂ x (c*τ)) ∧
    (∀ i j : ℕ, i+j ≤ m → ∀ x τ, τ ∈ Icc 0 (T/c) →
      ‖iteratedFDeriv ℝ j (fun x' ↦ iteratedDerivWithin i (fun τ' ↦ gpResidual ε T V x' (c*τ'))
        (Icc 0 (T/c)) τ) x‖ ≤ ε^2*H/ε^j) ∧
    (∀ x t, t ∈ Icc 0 T → (∀ s, 5/4*ϱ ≤ ‖x - γ s t‖) →
      ‖gpResidual ε T V x t‖ ≤ H*(ε^4/(1+‖x‖)^4+ε^5/(1+‖x‖))) ∧
    ∃ F : Family ℝ, ContDiffOn ℝ ∞ (uncurry F) ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R₀) ∧
      ∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T, ∀ y ∈ ball (0:ℝ²) R₀,
        (∀ k ≤ m, ‖iteratedFDerivWithin ℝ k (uncurry F) ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R₀) (v,y)‖ ≤ H) ∧
        ‖V (Y v y) v.2 - Complex.exp (Complex.I * β v.1 v.2) *
          (GLSolvability.vortex w y + ε*F v y)‖ ≤ ε^2*H

def IsZeroDefect (w : ℝ → ℝ) (L ε R₁ T : ℝ) (lam : ℝ → ℝ)
    (γ e₁ e₂ : ℝ → ℝ → ℝ³) : Prop :=
  ∀ s t, t ∈ Icc 0 T →
    curveDefect w L (lam t) ε R₁ (γ · t) (e₁ · t) (e₂ · t)
      (fun s ↦ derivWithin (γ s) (Icc 0 T) t) s = 0

set_option maxHeartbeats 850000 in
theorem curve_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ ρ₀ : ℝ} [Fact (0 < L)]
    (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) (M C₀ : ℕ → ℝ) :
    ∃ d > 0, d ≤ 1 ∧
      (∀ {ϱ δ ε T R R₁ G : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {lam : ℝ → ℝ}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ},
        0 < T → ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ → ε*R₁ = δ → δ ≤ d →
        0 < ϱ → ϱ ≤ 4/5*δ → ε*R = 5*ϱ/4 →
        IsStageScale G ε R (Icc 0 T) → (∀ j, IsTubeFamily L j M m₀ (Icc 0 T) lam γ e₁ e₂) →
        IsRelativePhase L ρ₀ (Icc 0 T) γ e₁ e₂ Φ β →
        (∀ j, IsPhaseBounded L ρ₀ j (C₀ j) (Icc 0 T) lam γ e₁ e₂ Φ β) →
        IsZeroDefect w L ε R₁ T lam γ e₁ e₂ →
        ∃ (u : ℝ³ → ℝ → ℂ) (ζ : FarSource.Field),
          IsCarrier w L ε T R ϱ γ e₁ e₂ (innerExponent w ε R Φ β)
            (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) u ∧
          IsWaveCutoff L T ϱ γ e₁ e₂ ζ) ∧
      ∀ {ϱ : ℝ}, 0 < ϱ → ϱ ≤ d → ∀ m (R₀ : ℝ), ∃ (p : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ {δ ε T R R₁ G : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {lam : ℝ → ℝ}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {A : ℝ³}
        {u : ℝ³ → ℝ → ℂ} {ζ : FarSource.Field},
        0 < T → ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ → ε*R₁ = δ → δ ≤ d →
        ε*R = 5*ϱ/4 → IsStageScale G ε R (Icc 0 T) →
        ε ≤ FarResidual.scale ε → Real.log (2+T/FarResidual.scale ε) ≤ G →
        ε*(C*G^p) ≤ 1 →
        (∀ j, IsTubeFamily L j M m₀ (Icc 0 T) lam γ e₁ e₂) →
        IsRelativePhase L ρ₀ (Icc 0 T) γ e₁ e₂ Φ β →
        (∀ j, IsPhaseBounded L ρ₀ j (C₀ j) (Icc 0 T) lam γ e₁ e₂ Φ β) →
        IsZeroDefect w L ε R₁ T lam γ e₁ e₂ →
        (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
        IsCarrier w L ε T R ϱ γ e₁ e₂ (innerExponent w ε R Φ β)
          (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) u →
        IsWaveCutoff L T ϱ γ e₁ e₂ ζ →
        let c := FarResidual.scale ε
        let H := fastAmplitude L T ε ϱ γ ζ
        let F := fastSource L T ε ϱ γ ζ
        let a := FarResidual.rescale c (kirchhoff F)
        let b := FarResidual.rescale c (waveAmplitude ε (T/c) H F)
        FarSource.Smooth T a ∧ FarSource.Smooth T b ∧
        ApproximationBounds w ε T ϱ γ e₁ e₂ β a b (outerCorrection u a b) m R₀ (C*G^p) := by
  have hL : 0 < L := Fact.out
  obtain ⟨dI,hdI,hI⟩ := inner_estimates (L := L) hw hm₀ hρ₀ M C₀
  obtain ⟨dU,hdU,hU⟩ := carrier_exists hw hL hm₀ M
  obtain ⟨dC,hdC,hC⟩ := carrier_jets hw hL hm₀ M
  obtain ⟨dW,hdW,hW₀,hW⟩ := wave_estimates hL hm₀ M
  let d := min (min 1 ρ₀) (min dI (min dU (min dC dW)))
  have h₁ : d ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : d ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : d ≤ dI := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : d ≤ dU := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ : d ≤ dC := (((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have h₆ : d ≤ dW := (((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨d,lt_min (lt_min zero_lt_one hρ₀) (lt_min hdI (lt_min hdU (lt_min hdC hdW))),h₁,?_ ,?_⟩
  · intro ϱ δ ε T R R₁ G γ e₁ e₂ lam Φ β hT hε' hl hRR₁ hδ hd' hϱ hϱδ heR hs hGeo hΦ hΦb hDef
    have hε := hs.scales.2.1
    have hR := hs.scales.2.2.2.1
    have hR' : ε*R ≤ d := by rw [heR]; linarith
    have hϱ' : ϱ ≤ d := by linarith
    obtain ⟨_,_,_,h⟩ := hI 0
    obtain ⟨hBg,_,_⟩ := h hT hε' hl hRR₁ (hδ ▸ hd'.trans h₃) hs hGeo hΦ hΦb hDef
    obtain ⟨u,hu⟩ := hU hT hε hϱ hR heR (hR'.trans h₄) (hR'.trans h₂) (hGeo 3) hΦ hBg
    obtain ⟨ζ,hζ⟩ := hW₀ hϱ (hϱ'.trans h₆) hT (hGeo 3)
    exact ⟨u,ζ,hu,hζ⟩
  · intro ϱ hϱ hϱd m R₀
    let n := m+2
    let Rpos := max 0 R₀
    have hRpos : 0 ≤ Rpos := le_max_left _ _
    let D := max 2 (orderBound M 3)
    have hD : 2 ≤ D := le_max_left _ _
    obtain ⟨p,I,hI₀,hIn⟩ := hI n
    obtain ⟨K,hK,hCarr⟩ := hC hϱ n
    obtain ⟨W,hW₁,hWv⟩ := hW hϱ (hϱd.trans h₆) n
    obtain ⟨F,hF₁,hFar⟩ := far_value hL hϱ hD
    obtain ⟨E,hE₁,hExp⟩ := expansion_bound hw m hRpos
    obtain ⟨J,hJ,hMix⟩ := dressed_mixed m
    let B (g : ℝ) := (I+W+1)*g^(max p 3)
    let Q (g : ℝ) := 2*K*(B g)^(n+2) + 2*B g
    let Z (g : ℝ) := (1+K+2*F+E+J)*(Q g)^2 + (4*(Rpos+1)/ϱ)
    let P (g : ℝ) := 1 + Z g + (1+F+E+J)*(Q g)^(m+5)
    have hIB : 0 ≤ I+W+1 := by linarith
    have hQm : 0 ≤ 2*K := by linarith
    have hZc : 0 ≤ 1+K+2*F+E+J := by linarith
    have hPc : 0 ≤ 1+F+E+J := by linarith
    have pp := PolynomialBound.id
    have hB := (PolynomialBound.const hIB).mul (pp.pow (max p 3))
    have hQ := ((PolynomialBound.const hQm).mul (hB.pow (n+2))).add
      ((PolynomialBound.const (by norm_num : (0:ℝ) ≤ 2)).mul hB)
    have hZ := ((PolynomialBound.const hZc).mul (hQ.pow 2)).add
      (PolynomialBound.const (by positivity : 0 ≤ 4*(Rpos+1)/ϱ))
    have hP := ((PolynomialBound.const zero_le_one).add hZ).add
      ((PolynomialBound.const hPc).mul (hQ.pow (m+5)))
    obtain ⟨C,p',hC,hPoly⟩ := hP
    refine ⟨p',max 1 C,le_max_left _ _,?_⟩
    intro δ ε T R R₁ G γ e₁ e₂ lam Φ β A u ζ hT hε' hl hRR₁ hδ hd' heR hs hcε hLog hGate
      hGeo hΦ hΦb hDef harea hu hζ c H f a b
    have hε := hs.scales.2.1
    have hR := hs.scales.2.2.2.1
    have hG := hs.scales.1
    have hG₀ : 0 ≤ G := by linarith
    have hε₁ : ε ≤ 1 := by linarith
    have hεlt : ε < 1 := by linarith
    have hc : 0 < c := FarResidual.scale_pos hε hεlt
    let B₀ := B G
    let Q₀ := Q G
    let P₀ := max 1 C * G^p'
    have hPQ : P G ≤ P₀ := (hPoly G hG).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hB₀ : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le (show 1 ≤ I+W+1 by linarith) (one_le_pow₀ hG)
    have hBn : 0 ≤ B₀ := zero_le_one.trans hB₀
    have hQterm : 0 ≤ 2*K*B₀^(n+2) := mul_nonneg hQm (pow_nonneg hBn _)
    have hBQ : B₀ ≤ Q₀ := by
      change B₀ ≤ 2*K*B₀^(n+2) + 2*B₀
      linarith only [hQterm,hBn]
    have hQ₀ : 1 ≤ Q₀ := hB₀.trans hBQ
    have hQn : 0 ≤ Q₀ := zero_le_one.trans hQ₀
    have hGB : G ≤ B₀ := calc
      _ ≤ G^(max p 3) := by
        simpa only [pow_one] using pow_le_pow_right₀ hG
          ((by decide : 1 ≤ 3).trans (le_max_right _ _))
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
    have hGQ : G ≤ Q₀ := hGB.trans hBQ
    have hIB' : I*G^p ≤ B₀ := mul_le_mul (by linarith)
      (pow_le_pow_right₀ hG (le_max_left _ _)) (by positivity) hIB
    have hWB : W*G^3 ≤ B₀ := mul_le_mul (by linarith)
      (pow_le_pow_right₀ hG (le_max_right _ _)) (by positivity) hIB
    have hZP : Z G ≤ P₀ := (show Z G ≤ P G from
      calc
        Z G ≤ 1 + Z G := le_add_of_nonneg_left zero_le_one
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hPc (pow_nonneg hQn _))).trans hPQ
    have gate (a : ℝ) (ha : a ≤ Z G) : ε*a ≤ 1 :=
      (mul_le_mul_of_nonneg_left (ha.trans hZP) hε.le).trans hGate
    have hZlarge (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1+K+2*F+E+J) : a*Q₀^2 ≤ Z G :=
      (mul_le_mul_of_nonneg_right ha' (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    have hRpos' : Rpos ≤ 7/16*R := by
      have hh := gate (4*(Rpos+1)/ϱ) (le_add_of_nonneg_left (by positivity))
      rw [← mul_div_assoc] at hh
      have hh' : ε*(4*(Rpos+1)) ≤ ϱ := by
        simpa only [one_mul] using (div_le_iff₀ hϱ).mp hh
      apply le_of_mul_le_mul_left _ hε
      rw [mul_left_comm ε, heR]
      nlinarith only [hh',hε.le,hϱ.le]
    have hR' : ε*R ≤ d := (mul_le_mul_of_nonneg_left hRR₁ hε.le).trans (hδ ▸ hd')
    obtain ⟨hBg,hφ,hErr⟩ := hIn hT hε' hl hRR₁ (hδ ▸ hd'.trans h₃) hs hGeo hΦ hΦb hDef
    have hBpow : B₀ ≤ Q₀^2 := hBQ.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hQ₀ (by decide : 1 ≤ 2))
    have hKB : K*B₀ ≤ Z G := (mul_le_mul_of_nonneg_left hBpow (by linarith)).trans
      (hZlarge K (by linarith) (by linarith))
    obtain ⟨hUj,hRj⟩ := hCarr hT hε hε₁ (by linarith) heR (hR'.trans h₅) hB₀
      (hl.trans hGB)
      (gate _ hKB) (show 0 ≤ B₀*ε^2 by positivity)
      (hGeo (n+2)) harea hu
      (InnerField.small_background_mono le_rfl hIB' hε.le hBg)
      (field_mono (hErr hu) le_rfl (mul_le_mul_of_nonneg_right hIB' (sq_nonneg _)))
    obtain ⟨hH,hf,ha,hb⟩ := hWv hT hε hε' hG hl hLog hGeo harea hζ
    have hWeight (x : ℝ³) : 0 ≤ (Wave.bracket x)⁻¹ := inv_nonneg.mpr (Wave.bracket_pos x).le
    have hWaveQ : ε^2*(W*G^3) ≤ ε^2*Q₀ := mul_le_mul_of_nonneg_left (hWB.trans hBQ) (sq_nonneg _)
    have haQ := ha.mono (by omega : n ≤ n+1) hWaveQ hWeight
    have hbQ := hb.mono le_rfl hWaveQ hWeight
    have haB : Bounded (T/c) n (ε^2*Q₀) (kirchhoff f) :=
      haQ.weight_mono (fun x ↦ inv_le_one_of_one_le₀ (Wave.one_le_bracket x))
    have hbB : Bounded (T/c) n (ε^2*Q₀) (waveAmplitude ε (T/c) H f) :=
      hbQ.weight_mono (fun x ↦ inv_le_one_of_one_le₀ (Wave.one_le_bracket x))
    have hcT : c*(T/c) = T := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    have haS : Smooth T a := hcT ▸ FarResidual.rescale_smooth hc ha.1
    have hbS : Smooth T b := hcT ▸ FarResidual.rescale_smooth hc hb.1
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    have hUQ : ScaledJet ε T n (uncurry u) Q₀ := hUj.mono (by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB₀ (show n+1 ≤ n+2 by omega)) hK₀
      change K*B₀^(n+1) ≤ 2*K*B₀^(n+2) + 2*B₀
      nlinarith only [hh,hBn,show 0 ≤ K*B₀^(n+2) by positivity])
    have hRQ : ScaledJet ε T m (uncurry (gpResidual ε T u)) (ε^2*Q₀) :=
      (hRj.of_le_order (by omega)).mono (by
        have h : B₀+1 ≤ 2*B₀ := by linarith only [hB₀]
        calc
          _ = ε^2*(K * B₀^(n+1)*(B₀+1)) := by ring
          _ ≤ ε^2*(K * B₀^(n+1)*(2*B₀)) := by gcongr
          _ = ε^2*(2*K*B₀^(n+2)) := by rw [show n+2 = (n+1)+1 by omega,pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
    have hεsq : ε^2 ≤ ε := by
      rw [pow_two]
      exact mul_le_of_le_one_right hε.le hε₁
    have hJGate : ε^2*(J*Q₀^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hεsq (by positivity)).trans
        (gate _ (hZlarge J (by linarith) (by linarith)))
    have hV := hMix hε hε₁ hT hQ₀ (hl.trans hGQ) hcε hJGate haB hbB hUQ hRQ
    have hFarGate : 2*ε^2*(F*Q₀) ≤ 1 := by
      have hh : (2*F)*Q₀ ≤ (2*F)*Q₀^2 :=
        mul_le_mul_of_nonneg_left (by
          simpa only [pow_one] using pow_le_pow_right₀ hQ₀ (by decide : 1 ≤ 2)) (by linarith)
      calc
        _ = ε^2*((2*F)*Q₀) := by ring
        _ ≤ ε*((2*F)*Q₀) := mul_le_mul_of_nonneg_right hεsq (by positivity)
        _ ≤ 1 := gate _ (hh.trans (hZlarge _ (by linarith) (by linarith)))
    have hFarJ := hFar hε hεlt hT hQ₀ (hl.trans hGQ) hFarGate
      ((family_orderBound (hGeo 3).curve).mono (le_max_right _ _))
      (fun t ht ↦ ((hGeo 0).periodic t ht).1) harea hζ hu.outer
      (hH.mono (Nat.zero_le _) hWaveQ Wave.weight_nonneg) hf.1
      (ha.mono (by dsimp [n]; omega) hWaveQ hWeight) (hb.mono (by dsimp [n]; omega) hWaveQ hWeight)
    have hTop (k : ℕ) (hk : k ≤ m+5) {D : ℝ} (hD : 0 ≤ D) (hDC : D ≤ 1+F+E+J) :
        D*Q₀^k ≤ P₀ := by
      refine le_trans ?_ hPQ
      have hh := mul_le_mul hDC (pow_le_pow_right₀ hQ₀ hk) (by positivity) hPc
      exact hh.trans (le_add_of_nonneg_left (add_nonneg zero_le_one (hZ.nonneg hG)))
    have hφ' := hφ.mono (by dsimp [n]; omega : m ≤ n)
      (mul_le_mul_of_nonneg_left (hIB'.trans hBQ) hε.le)
    have hErr' := field_mono hBg.correction (by dsimp [n]; omega : m ≤ n)
      (mul_le_mul_of_nonneg_left (hIB'.trans hBQ) hε.le)
    have hEgate : ε*(E*Q₀) ≤ 1 := gate _
      ((mul_le_mul_of_nonneg_left (by
        simpa only [pow_one] using pow_le_pow_right₀ hQ₀ (by decide : 1 ≤ 2)) (by linarith)).trans
        (hZlarge E (by linarith) (by linarith)))
    have hZval (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ‖Complex.I * (a x t : ℂ) - b x t‖ ≤ ε^2*Q₀ := by
      have ht' := FarResidual.div_mem hc (hcT.symm ▸ ht)
      have aa := ha.2.2 0 (Nat.zero_le _) x (t/c) ht'
      have bb := hb.2.2 0 (Nat.zero_le _) x (t/c) ht'
      simp only [FarSource.jet,norm_iteratedFDerivWithin_zero,uncurry_def] at aa bb
      have hwa := inv_le_one_of_one_le₀ (Wave.one_le_bracket x)
      have haa := aa.trans (mul_le_of_le_one_right ha.2.1 hwa)
      have hbb := bb.trans (mul_le_of_le_one_right hb.2.1 hwa)
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,a,b,FarResidual.rescale]
      calc
        _ ≤ ε^2*(W*G^3)+ε^2*(W*G^3) := add_le_add haa hbb
        _ = ε^2*(2*(W*G^3)) := by ring
        _ ≤ ε^2*(2*B₀) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hWB (by norm_num)) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQterm) (sq_nonneg _)
    have hInner := hExp hT hε hε₁ (by linarith) hRpos' hQ₀ hEgate hu hφ' hErr' hZval
    have hmN : m ≤ n := Nat.le_add_right _ _
    have hQbudget : ε^2*Q₀ ≤ ε^2*P₀ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one,one_mul] using hTop 1 (by omega) zero_le_one (by linarith)) (sq_nonneg _)
    have hAw : HasSlabBound (T/c) m (ε^2*P₀) (kirchhoff f) :=
      (haB.mono hmN hQbudget (fun _ ↦ zero_le_one)).slabBound
    have hBw : HasSlabBound (T/c) m (ε^2*P₀) (waveAmplitude ε (T/c) H f) :=
      (hbB.mono hmN hQbudget (fun _ ↦ zero_le_one)).slabBound
    refine ⟨haS,hbS,?_⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · change HasSlabBound (T/c) m (ε^2*P₀) (fun x τ ↦ a x (c*τ))
      simpa only [a,FarResidual.rescale,mul_div_cancel_left₀ _ hc.ne'] using hAw
    · change HasSlabBound (T/c) m (ε^2*P₀) (fun x τ ↦ b x (c*τ))
      simpa only [b,FarResidual.rescale,mul_div_cancel_left₀ _ hc.ne'] using hBw
    · intro i j hij x τ hτ
      exact (hV.2 i j hij x τ hτ).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hTop (m+5) le_rfl (by linarith) (by linarith)) (sq_nonneg _))
        (by positivity))
    · intro x t ht hx
      exact (hFarJ x t ht hx).trans (mul_le_mul_of_nonneg_right
        (hTop 2 (by omega) (by linarith) (by linarith)) (by positivity))
    · by_cases hr : 0 ≤ R₀
      · have he : Rpos = R₀ := max_eq_right hr
        rw [he] at hInner
        let Φ₁ := firstCoefficient w ε Φ β (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂))
        have hCost : E*Q₀^2 ≤ P₀ := hTop 2 (by omega) (by linarith) (by linarith)
        refine ⟨Φ₁,hInner.1.smooth,?_⟩
        intro v hv y hy
        refine ⟨?_,(hInner.2 v hv y hy).trans (mul_le_mul_of_nonneg_left hCost (sq_nonneg _))⟩
        intro k hk
        exact (hInner.1.bound k hk (v,y) ⟨hv,hy⟩).trans hCost
      · exact ⟨0,contDiffOn_const,fun v hv y hy ↦
          (not_lt_of_ge ((le_of_not_ge hr).trans (norm_nonneg y)) (mem_ball_zero_iff.mp hy)).elim⟩

end GPFilament.FirstApproximation
