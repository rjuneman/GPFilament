/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualEnvelope
public import GPFilament.Approximation.Calculus

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.WaveResidual

open SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The exponential is accounted for in the imaginary source, while the
three real terms carry the decaying exterior bound. -/
theorem exterior_component_sum {k : ℕ} {K : Set P} {V : Set ℝ²}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {B : ℝ}
    {g t m a d p s e : P → ℝ² → ℝ}
    (hg : Envelope k K V g (fun y ↦ B*(scale y)⁻¹))
    (ht : Envelope k K V t (fun y ↦ B*(scale y)⁻¹))
    (hm : Envelope k K V m (fun y ↦ B*(scale y)⁻¹))
    (ha : Envelope k K V a (fun _ ↦ B))
    (hd : Envelope k K V d (fun _ ↦ B))
    (hp : Envelope k K V p (fun _ ↦ B))
    (hs : Envelope k K V s (fun _ ↦ B))
    (he : Envelope k K V e (fun _ ↦ B)) :
    Envelope k K V (fun v y ↦ g v y+t v y+m v y) (fun y ↦ 3*B*(scale y)⁻¹) ∧
      Envelope k K V (fun v y ↦ a v y+d v y+p v y+s v y+e v y) (fun _ ↦ 5*B) := by
  refine ⟨((hg.add hK hV ht).add hK hV hm).mono (fun y hy ↦ ?_),
    ((((ha.add hK hV hd).add hK hV hp).add hK hV hs).add hK hV he).mono (fun y hy ↦ ?_)⟩
  · ring_nf
    exact le_rfl
  · linarith

theorem core_component_sum {k : ℕ} {K : Set P} {V : Set ℝ²}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {B H : ℝ}
    {g h : P → ℝ² → ℂ} {a b : P → ℝ² → ℝ}
    (hg : Envelope k K V g (fun _ ↦ B))
    (hh : Envelope k K V h (fun _ ↦ H))
    (ha : Envelope k K V a (fun _ ↦ B))
    (hb : Envelope k K V b (fun _ ↦ B)) :
    Envelope k K V (fun v y ↦ g v y+Complex.I*h v y*(a v y+Complex.I*(b v y : ℂ)))
      (fun _ ↦ (1+2*(2:ℝ)^k*H)*B) := by
  have H := ((ha.ofReal hK hV).add hK hV ((hb.ofReal hK hV).scalar hK hV Complex.I))
  have J := hg.add hK hV ((hh.mul hK hV H).scalar hK hV Complex.I)
  refine (J.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · simp only [uncurry]
    ring
  · rw [Complex.norm_I]
    ring_nf
    exact le_rfl

/-- The core estimate is for the residual itself. On the annulus the two
envelopes are for its real and imaginary components after division by (iW). -/
theorem assemble_envelopes {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) :
    ∃ C : ℝ, ∀ {K : Set P} {R B : ℝ}, UniqueDiffOn ℝ K → 5 ≤ R → 0 ≤ B →
      let V : Set ℝ² := {y | 3 < ‖y‖ ∧ ‖y‖ < R}
      ∀ {f F : P → ℝ² → ℂ} {a b : P → ℝ² → ℝ},
      Envelope k K (ball 0 5) F (fun _ ↦ B) →
      Envelope k K V a (fun y ↦ B*(scale y)⁻¹) →
      Envelope k K V b (fun _ ↦ B) →
      EqOn (uncurry f) (uncurry F) (K ×ˢ ball 0 5) →
      EqOn (uncurry f)
        (uncurry fun v y ↦ Complex.I*GLSolvability.vortex w y*(a v y+Complex.I*(b v y : ℂ)))
        (K ×ˢ V) →
      IsFieldSymbol w k (C*B) (-1) 0 K R f := by
  obtain ⟨C,hC⟩ := IsFieldSymbol.of_core (Q := P) hw k (-1) 0
  refine ⟨C,?_⟩
  intro K R B hK hR hB V f F a b hf ha hb hEq hOuter
  apply hC hK hB hR
  · have H := hf.congr hEq.symm
    exact Envelope.toSymbol (p := 0) (by simpa only [Real.rpow_zero,mul_one] using H)
  · have H := ha.congr (g := fun v y ↦ (GLSolvability.psi w (f v) y).re) (fun z hz ↦ ?_)
    · exact Envelope.toSymbol (p := -1) (by simpa only [Real.rpow_neg_one] using H)
    · have h0 : z.2 ≠ 0 := by intro e; have H := hz.2.1; norm_num [e] at H
      change a z.1 z.2 = (f z.1 z.2 / (Complex.I*GLSolvability.vortex w z.2)).re
      have H := hOuter (x := z) hz
      change f z.1 z.2 = Complex.I*GLSolvability.vortex w z.2*(a z.1 z.2+Complex.I*(b z.1 z.2 : ℂ)) at H
      rw [H,mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero h0))]
      simp [Complex.mul_re]
  · have H := hb.congr (g := fun v y ↦ (GLSolvability.psi w (f v) y).im) (fun z hz ↦ ?_)
    · exact Envelope.toSymbol (p := 0) (by simpa only [Real.rpow_zero,mul_one] using H)
    · have h0 : z.2 ≠ 0 := by intro e; have H := hz.2.1; norm_num [e] at H
      change b z.1 z.2 = (f z.1 z.2 / (Complex.I*GLSolvability.vortex w z.2)).im
      have H := hOuter (x := z) hz
      change f z.1 z.2 = Complex.I*GLSolvability.vortex w z.2*(a z.1 z.2+Complex.I*(b z.1 z.2 : ℂ)) at H
      rw [H,mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero h0))]
      simp [Complex.mul_im]

end GPFilament.WaveResidual
