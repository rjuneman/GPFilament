/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldExteriorSymbol
public import GPFilament.Approximation.InnerResidualDerivative
public import GPFilament.Approximation.InnerFieldFrameBounds
public import GPFilament.Approximation.TubeOperatorSmall

/-! # The exterior residual from the Biot–Savart remainder -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem normal_remainder_symbol (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {ε C ρ R G A : ℝ} {e₁ e₂ : ℝ → P → ℝ³}
      {f : ℝ → P → ℝ² → ℝ³}, UniqueDiffOn ℝ K → 0 < ε → ε*R ≤ ρ → ρ ≤ 1 → 1 ≤ G →
      |Real.log ε| ≤ G → 0 ≤ A →
      JetBound n (univ ×ˢ K) (uncurry e₁) A → JetBound n (univ ×ˢ K) (uncurry e₂) A →
      IsTubeSymbol n C ρ 1 1 K f →
      IsSymbol n (B*A*max 0 C*ε*G) 1 (univ ×ˢ K) (exteriorDisc R)
        (fun v y ↦ (2:ℝ) • normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (f v.1 v.2 (ε • y))) := by
  let L : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let S (i : Fin 2) : ℝ →L[ℝ] ℝ² :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((2:ℝ) • EuclideanSpace.single i 1)
  let J := (6:ℝ)^n*2*3
  let B := (‖S 0‖+‖S 1‖)*‖L‖*(2:ℝ)^n*J
  refine ⟨B,by unfold B J; positivity,?_⟩
  intro K ε C ρ R G A e₁ e₂ f hK hε hρ hρ₁ hG hlog hA h₁ h₂ hf
  let K' : Set (ℝ × P) := univ ×ˢ K
  let V := exteriorDisc R
  let f' (v : ℝ × P) (y : ℝ²) := f v.1 v.2 (ε • y)
  let e (i : Fin 2) (v : ℝ × P) := ![e₁ v.1 v.2,e₂ v.1 v.2] i
  have he (i : Fin 2) : JetBound n K' (e i) A := by
    fin_cases i
    · exact h₁
    · exact h₂
  have hK' : UniqueDiffOn ℝ K' := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have hf' : IsSymbol n (J*max 0 C*ε*G) 1 K' V f' := by
    simpa [f',J,mul_comm,mul_left_comm,mul_assoc] using exterior_tube_symbol hK hε hρ hρ₁ hG hlog hf
  have H := Envelope.sum (Finset.univ : Finset (Fin 2)) hK' hV (fun i _ ↦
    (Envelope.bilinear hK' hV L (Envelope.ofSymbol hf') (parameter_envelope hK' hV (he i))).linear hK' hV (S i))
  refine Envelope.toSymbol ((H.congr (by
    intro z hz
    change ∑ i : Fin 2, ⟪f' z.1 z.2,e i z.1⟫_ℝ • ((2:ℝ) • EuclideanSpace.single i 1) =
      (2:ℝ) • normalComponents (e₁ · z.1.2) (e₂ · z.1.2) z.1.1 (f' z.1 z.2)
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two,normalComponents,e,EuclideanSpace.single,smul_eq_mul] <;> ring)).mono (by
    intro y hy
    simp only [Fin.sum_univ_two,Real.rpow_one,B]
    ring_nf
    rfl))

theorem biotSavart_remainder_residual_symbols {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ B ≥ 0, ∀ {ε R G : ℝ} {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε →
      ε*R ≤ d → 1 ≤ G → |Real.log ε| ≤ G → IsTubeFamily L (n+5) M m K lam γ e₁ e₂ →
      let X (v : ℝ × P) (y : ℝ²) :=
        (2:ℝ) • normalComponents (e₁ · v.2) (e₂ · v.2) v.1
          (loopBiotSavart L (γ · v.2) (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) -
            biotSavartMain L (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y))
      let F (v : ℝ × P) (y : ℝ²) := GLSolvability.psi w
        (fun z ↦ Complex.I * (ε : ℂ) * fderiv ℝ (vortex w) z (X v z)) y
      IsSymbol n (B*ε^2*G) (-2) (univ ×ˢ K) (exteriorDisc R) (fun v y ↦ (F v y).re) ∧
        IsSymbol n (B*ε^2*G) 0 (univ ×ˢ K) (exteriorDisc R) (fun v y ↦ (F v y).im) := by
  obtain ⟨ρ,hρ,hBS⟩ := biot_savart_expansion (P := P) hL hm M
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,?_⟩
  intro n
  obtain ⟨C,hC⟩ := hBS n
  obtain ⟨A,hA,hJet⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (n+5) M
  obtain ⟨D,hD,hNormal⟩ := normal_remainder_symbol (P := P) n
  obtain ⟨J,hJ,hProj⟩ := vortex_derivative_symbols (Q := ℝ × P) hw n
  let B := J*D*A*max 0 C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro ε R G K lam γ e₁ e₂ hK hKu hε hR hG hlog hTube
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := exteriorDisc R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hV := exteriorDisc_open R
  have h := (hC hK hKu hTube).2.shrink (min_le_left ρ 1)
  have he (f : ℝ → P → ℝ³) (hf : IsBoundedFamily (n+5) M K f) :=
    (hJet hf).of_le_order (show n ≤ n+5 by omega)
  have hX := hNormal hKu hε hR (min_le_right ρ 1) hG hlog hA (he e₁ hTube.fst) (he e₂ hTube.snd) h
  have hh : 0 ≤ D*A*max 0 C*ε*G := by positivity
  obtain ⟨hRe,hIm⟩ := hProj hS hV (fun _ hy ↦ hy.1) hh hX
  have hRe' := TubeOperator.symbol_scale hS hV hRe hε.le
  have hIm' := TubeOperator.symbol_scale hS hV hIm hε.le
  have hCoeff : ε*(J*(D*A*max 0 C*ε*G)) = B*ε^2*G := by unfold B; ring
  rw [hCoeff,show (1:ℝ)-3 = -2 by norm_num] at hRe'
  rw [hCoeff,sub_self] at hIm'
  refine ⟨symbol_congr hRe' ?_,symbol_congr hIm' ?_⟩
  all_goals
    intro z hz
    simp [GLSolvability.psi,smul_eq_mul,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
    ring_nf

end GPFilament.InnerField
