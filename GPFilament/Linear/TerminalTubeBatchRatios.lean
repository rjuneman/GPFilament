/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeBatches
public import GPFilament.Linear.TerminalTubeSeparate
public import GPFilament.Linear.TerminalTubeProfileTail
import GPFilament.Approximation.InnerFieldGlobalSymbols
import GPFilament.Approximation.WaveResidualBackground
import GPFilament.Approximation.ModulationTime

/-! # Ratio estimates for the seed correction and the radiative batches -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus InnerField WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem ratio_symbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : Set Q} (hS : UniqueDiffOn ℝ S)
    {m : ℕ} {B a b R : ℝ} (hB : 0 ≤ B) (hba : b ≤ a) {f : Q → ℝ² → ℂ}
    (hf : IsFieldSymbol w m B a b S R f) :
    IsSymbol m ((‖Complex.ofRealCLM‖ + ‖Complex.I • Complex.ofRealCLM‖) * B) a S
      (profileAnnulus R) (fun v y ↦ f v y / GLSolvability.vortex w y) := by
  let D := profileAnnulus R
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let J := -Complex.ofRealCLM
  have hD := profileAnnulus_open R
  have hb : Envelope m S D (fun v y ↦ (GLSolvability.psi w (f v) y).im)
      (fun y ↦ B * scale y ^ a) := (Envelope.ofSymbol hf.amplitude).mono (fun y _ ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hba) hB)
  have he := ((Envelope.ofSymbol hf.phase).linear hS hD L).add hS hD (hb.linear hS hD J)
  refine Envelope.toSymbol ((he.congr ?_).mono ?_)
  · intro z hz
    let ψ := GLSolvability.psi w (f z.1) z.2
    have hW := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hz.2.1))
    have hQ : Complex.I * ψ = f z.1 z.2 / GLSolvability.vortex w z.2 := by
      unfold ψ GLSolvability.psi
      field_simp [hW,Complex.I_ne_zero]
    change Complex.I * (ψ.re : ℂ) + -(ψ.im : ℂ) = f z.1 z.2 / GLSolvability.vortex w z.2
    rw [← hQ, ← congrArg (Complex.I * ·) ψ.re_add_im, mul_add, mul_comm (ψ.im : ℂ),
      ← mul_assoc,Complex.I_mul_I]
    ring
  · intro y _
    change ‖L‖*(B*scale y^a) + ‖-Complex.ofRealCLM‖*(B*scale y^a) ≤ _
    rw [norm_neg]
    dsimp only [L]
    ring_nf
    exact le_rfl

theorem slow_symbol_bound {T T' c ε A p : ℝ} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c)
    (hcT : c*T' = T) (hε : 0 < ε) (hInv : c⁻¹ ≤ 2*ε⁻¹)
    {D : Set ℝ²} (hD : IsOpen D) {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → ℝ² → E} (hf : IsSymbol n A p (uSet (Icc 0 T')) D f)
    {i k q : ℕ} (hj : i+k+q ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ)
    {y : ℝ²} (hy : y ∈ D) :
    ‖tubeJet T (fun s y t ↦ f (s,t/c) y) i k q s y t‖ ≤
      (2*ε⁻¹)^q * A * scale y ^ (p-i:ℝ) := by
  have ht' := ModulationTime.div_mem hc hcT ht
  have H := symbol_mixed_bound hT' hD hf ht' hy hj (s := s)
  refine (slow_time_mixed_bound hT hT' hc hcT hD hf.smooth ht hy i k q).trans ?_
  calc
    _ ≤ (2*ε⁻¹)^q * (A * scale y ^ (p-i:ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hInv q) H (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- On a fixed core disc, the phase and amplitude orders of a field symbol can be
replaced by the orders of the global complex symbol. -/
theorem core_complex_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {T A a b R : ℝ} {f : (ℝ × ℝ) → ℝ² → ℂ},
      0 < T → 0 ≤ A → a ≤ 1 → b ≤ 0 → 9 ≤ R →
      IsFieldSymbol w n A a b (uSet (Icc 0 T)) R f →
      IsSymbol n (B*A) 0 (uSet (Icc 0 T)) (ball 0 9) f := by
  obtain ⟨B,hB,h⟩ := complex_field_symbol (P := ℝ) hw n
  refine ⟨10*B,by positivity,?_⟩
  intro T A a b R f hT hA ha hb hR hf
  let D := profileAnnulus 9
  have hD := profileAnnulus_open 9
  have hle : D ⊆ profileAnnulus R := fun _ hz ↦ ⟨hz.1,hz.2.trans_le hR⟩
  have hp := restrict_normal hf.phase hD hle
  have hq := restrict_normal hf.amplitude hD hle
  have hs (y : ℝ²) (hy : y ∈ D) : scale y ≤ 10 := by unfold scale; linarith [hy.2]
  have hp' : IsSymbol n (10*A) 0 (uSet (Icc 0 T)) D _ :=
    Envelope.toSymbol ((Envelope.ofSymbol hp).mono (by
      intro y hy
      rw [Real.rpow_zero,mul_one]
      calc
        _ ≤ A*scale y^1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) ha) hA
        _ ≤ 10*A := by rw [Real.rpow_one,mul_comm]; exact mul_le_mul_of_nonneg_right (hs y hy) hA))
  have hq' : IsSymbol n (10*A) (-1) (uSet (Icc 0 T)) D _ :=
    Envelope.toSymbol ((Envelope.ofSymbol hq).mono (by
      intro y hy
      calc
        _ ≤ A := mul_le_of_le_one_right hA (Real.rpow_le_one_of_one_le_of_nonpos (one_le_scale y) hb)
        _ ≤ _ := by
          rw [Real.rpow_neg_one]
          rw [← div_eq_mul_inv, le_div_iff₀ (scale_pos y)]
          exact mul_le_mul_of_nonneg_left (hs y hy) hA |>.trans_eq (by ring)))
  have H := h (uniqueDiffOn_Icc hT) (R := 9) (by norm_num) (by positivity : 0 ≤ 10*A)
    ⟨hf.core.mono le_rfl (by linarith), hp', hq'⟩
  exact H.mono le_rfl (by ring_nf; exact le_rfl)

end GPFilament.TerminalTube
