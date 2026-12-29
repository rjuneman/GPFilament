/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualModels
public import GPFilament.Approximation.WaveResidualLaplacian

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

theorem Data.scale_at {y : ℝ²} (hy : y ∈ d.V) : d.ε*SymbolCalculus.scale y ≤ d.G := by
  calc
    _ ≤ d.ε*(1+d.R) := mul_le_mul_of_nonneg_left (by change 1 + ‖y‖ ≤ 1 + d.R; linarith [mem_ball_zero_iff.mp hy])
      d.scale.scales.2.1.le
    _ ≤ _ := d.scale.scales.2.2.2.2.1

abbrev Data.B₀ (y : ℝ²) := d.C*(d.ε*d.A+d.ε^4*d.A'*d.G*SymbolCalculus.scale y^2)
abbrev Data.B₁ (y : ℝ²) := d.C*(d.ε^2*d.A+d.ε^4*d.A'*d.G*SymbolCalculus.scale y)
abbrev Data.B₂ (y : ℝ²) := d.C*(d.ε^2*d.A*(SymbolCalculus.scale y)⁻¹+d.ε^4*d.A'*d.G)

theorem Data.bjet_bounds :
    Envelope k (uSet d.S) d.V (d.f d.b) d.B₀ ∧
    (∀ i : Fin 2, Envelope (k+1) (uSet d.S) d.V (d.jet (d.f d.b) (if i=0 then .along else .time)) d.B₀) ∧
    (∀ j, Envelope (k+1) (uSet d.S) d.V (d.jet (d.f d.b) (.normal j)) d.B₁) ∧
    Envelope k (uSet d.S) d.V (d.jet (d.jet (d.f d.b) .along) .along) d.B₀ ∧
    (∀ j, Envelope k (uSet d.S) d.V (d.jet (d.jet (d.f d.b) (.normal j)) .along) d.B₁) ∧
    (∀ j l, Envelope k (uSet d.S) d.V (d.jet (d.jet (d.f d.b) (.normal l)) (.normal j)) d.B₂) := by
  simp only [Data.jet,d.b_eq]
  exact amplitude_symbols d.scale.scales.2.1 d.scale.scales.1 d.hA d.hA' d.hC d.scale.unique
    isOpen_ball d.op.time.2 d.Jjets d.Hjets

theorem Data.lap_envelope :
    Envelope k (uSet d.S) d.V d.lap (fun _ ↦ 26*2^k*d.C*d.G^4*d.ε^2*d.A) := by
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄⟩ := d.bjet_bounds
  obtain ⟨ta,tb,tc,tp,tn⟩ := metric_envelopes (m := k) (by omega) d.op isOpen_ball subset_rfl
  exact laplacian_envelope d.scale.unique isOpen_ball d.scale.scales.2.1 d.hε d.scale.scales.1
    d.hA d.hA₁ d.hA' d.hA'₁ (zero_le_one.trans d.hC) d.hprev (fun _ ↦ d.scale_at)
    (fun v hv y hy ↦ D_im_zero d.scale.unique isOpen_ball d.bsmooth (fun _ _ _ _ ↦ Complex.ofReal_im _)
      hv hy d.co.τ .time)
    (fun i ↦ (h₀ i).order (by omega)) (fun j ↦ (h₁ j).order (by omega)) h₂ h₃ h₄ ta tb tc tp tn

theorem Data.mixed_envelopes :
    Envelope k (uSet d.S) d.V d.cross
      (fun y ↦ 36*(2:ℝ)^(2*k)*d.C^2*d.G^7*d.ε^2*d.A*(SymbolCalculus.scale y)⁻¹) ∧
    Envelope k (uSet d.S) d.V d.squares
      (fun _ ↦ 90*(2:ℝ)^(2*k)*d.C^2*d.G^9*d.ε^2*d.A) := by
  have ha := phase_scaled_jets d.scale.scales.2.1 (zero_le_one.trans d.hC) d.hA d.op.time.2 d.scale.unique
    isOpen_ball (d.ajets.mono (show k+1 ≤ k+2 by omega) d.scale.scales.2.1.le d.hA le_rfl)
  obtain ⟨_,hb,hb',_⟩ := d.bjet_bounds
  have hb₀ : Envelope k (uSet d.S) d.V (d.jet (d.f d.b) .along) d.B₀ := by
    simpa only [ite_true] using (hb 0).order (show k ≤ k+1 by omega)
  have hB := scaled_amplitude_jets d.scale.scales.2.1 d.scale.scales.1 d.hA d.hA'
    (zero_le_one.trans d.hC) (fun _ ↦ d.scale_at) hb₀ (fun j ↦ (hb' j).order (by omega))
  obtain ⟨ta,tb,tc,_,_⟩ := metric_envelopes (m := k) (by omega) d.op isOpen_ball subset_rfl
  obtain ⟨hm,hAA,hBB⟩ := mixed_wave_gradient d.scale.unique isOpen_ball d.scale.scales.2.1 d.hε
    d.scale.scales.1 d.hA d.hA₁ d.hA' d.hA'₁ (zero_le_one.trans d.hC) d.hprev
    (fun _ ↦ d.scale_at) ha hB ta tb tc
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  let L : ℝ →L[ℝ] ℝ := (-1:ℝ) • ContinuousLinearMap.id ℝ ℝ
  let H : ℝ →L[ℝ] ℝ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ = 1 := by simp [L,norm_smul,ContinuousLinearMap.norm_id]
  have hH : ‖H‖ = 1/2 := by norm_num [H,norm_smul,ContinuousLinearMap.norm_id]
  constructor
  · have E := ((hm.re hu isOpen_ball).linear hu isOpen_ball L).mono (fun y hy ↦ by rw [hL,one_mul])
    exact E.congr (fun z hz ↦ by simp [Data.cross,L,uncurry,pairMetric_eq_symGamma])
  · have E := ((hAA.re hu isOpen_ball).add hu isOpen_ball
      ((hBB.re hu isOpen_ball).linear hu isOpen_ball L)).linear hu isOpen_ball H
    refine (E.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · simp [Data.squares,H,L,uncurry,pairMetric_eq_symGamma]
      ring
    · rw [hH,hL,one_mul]
      have hG := pow_le_pow_right₀ d.scale.scales.1 (by decide : 3 ≤ 9)
      have hM := mul_le_mul_of_nonneg_left hG
        (show 0 ≤ 18*(2:ℝ)^(2*k)*d.C^2*d.ε^2*d.A by
          have := d.hA
          positivity)
      have hN : 0 ≤ (2:ℝ)^(2*k)*d.C^2*d.G^9*d.ε^2*d.A := by
        have := d.hA
        have := zero_le_one.trans d.scale.scales.1
        positivity
      nlinarith only [hM,hN]

theorem Data.source_envelopes {V : Set ℝ²} (hV : IsOpen V) (hsub : V ⊆ d.V)
    {B E : ℝ} (hB : d.C ≤ B)
    (hW : Envelope k (uSet d.S) V (fun _ y ↦ 1-w ‖y‖^2) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹^2))
    (hQ : Envelope k (uSet d.S) V (fun v y ↦ d.q v y-w ‖y‖^2) (fun y ↦ B*d.ε*d.G*(SymbolCalculus.scale y)⁻¹))
    (hq : Envelope k (uSet d.S) V d.q (fun _ ↦ B))
    (hE : ∀ {K : Set (ℝ × (ℝ × P))} {V : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen V →
      ∀ {q b : (ℝ × (ℝ × P)) → ℝ² → ℝ} {F B : ℝ² → ℝ},
        Envelope k K V q F → Envelope k K V b B →
        (∀ y ∈ V, 0 ≤ B y ∧ B y ≤ 1/2) →
        Envelope k K V (fun v y ↦ ((-q v y*(1-Real.exp (-2*b v y)-2*b v y) : ℝ) : ℂ))
          (fun y ↦ E*F y*(B y)^2))
    (hE₀ : 0 ≤ E) (hsmall : 4*d.C*d.G^3*d.ε ≤ 1) :
    Envelope k (uSet d.S) V d.amp (fun _ ↦ 8*2^k*B^2*d.G^3*d.ε^2*d.A) ∧
    Envelope k (uSet d.S) V d.expTerm (fun _ ↦ 4*E*B*d.C^2*d.G^6*d.ε^2*d.A) := by
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  have hε := d.scale.scales.2.1
  have hG := d.scale.scales.1
  have hA := d.hA
  have hA' := d.hA'
  have hc := zero_le_one.trans d.hC
  have hBg := hc.trans hB
  have hb : Envelope k (uSet d.S) V (d.F d.b) d.B₀ :=
    ((d.bjet_bounds.1.re hu isOpen_ball).restrict hV hsub).congr (fun _ _ ↦ rfl)
  have hH := ((Envelope.ofSymbol (d.Hjets.mono (show k ≤ k+2 by omega) le_rfl)).re
    hu isOpen_ball).restrict hV hsub
  have H : Envelope k (uSet d.S) V (d.F d.H₂) (fun y ↦ B*d.ε^4*d.A'*d.G*SymbolCalculus.scale y^2) := by
    refine (hH.congr (fun _ _ ↦ rfl)).mono (fun y hy ↦ ?_)
    rw [Real.rpow_two]
    have H₀ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ B from d.hC.trans hB)
      (show 0 ≤ d.ε^4*d.A'*d.G*SymbolCalculus.scale y^2 by positivity)
    linarith only [H₀]
  have hτ := ((Envelope.ofSymbol (d.Jjets.gap.mono (show k ≤ k+2 by omega) le_rfl)).re
    hu isOpen_ball).restrict hV hsub
  have Hτ : Envelope k (uSet d.S) V (fun v y ↦ d.F d.J v y-d.F d.J v 0)
      (fun y ↦ B*d.ε*d.A*SymbolCalculus.scale y) := by
    refine (hτ.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · simp [uncurry,complexCast]
    · rw [Real.rpow_one]
      gcongr
      exact (scale_pos y).le
  have hB' : Envelope k (uSet d.S) V (d.F d.b) (fun y ↦ B*(d.ε*d.A+d.ε^4*d.A'*d.G*SymbolCalculus.scale y^2)) :=
    hb.mono (fun y hy ↦ mul_le_mul_of_nonneg_right hB (by positivity))
  have hs (y : ℝ²) (hy : y ∈ V) := amplitude_size hε.le d.hε hG hA d.hA₁ hA' d.hA'₁ hc
    (scale_pos y).le (d.scale_at (hsub hy)) d.hprev hsmall
  have H₁ := amplitude_envelope hu hV hε hG hA d.hprev (fun y hy ↦ d.scale_at (hsub hy))
    hW hQ H hB' Hτ
  have H₂ := hE hu hV hq hb (fun y hy ↦ ⟨(hs y hy).1,(hs y hy).2.1⟩)
  refine ⟨(H₁.re hu hV).congr (fun _ _ ↦ rfl),
    ((H₂.re hu hV).congr (fun _ _ ↦ rfl)).mono (fun y hy ↦ ?_)⟩
  nlinarith only [mul_le_mul_of_nonneg_left (hs y hy).2.2 (mul_nonneg hE₀ hBg)]

end GPFilament.WaveResidual
