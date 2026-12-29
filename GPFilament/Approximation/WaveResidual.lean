/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualFinish

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament

open ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A7: the residual in the tube after a new outer wave `a` of size `A`, with the amplitude `b = ½ (H₂ + √2 ε a_τ)`. The source `H₁ + iH₂` is removed. The new
residual has two leading terms, given by the gradient and the time derivative of `a` on the curve; the rest has the size `ε² A`. The time is `t = c τ`. -/
theorem wave_residual {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ d > 0, ∀ k : ℕ, ∃ (k' p : ℕ) (C : ℝ), ∀ {ε c R T G A A' : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ}
      {U : P → ℝ³ → ℝ → ℂ} {a H₁ H₂ : P → ℝ³ → ℝ → ℝ}, c = ε * |Real.log ε| / √2 → 0 < T → ε ≤ 1 / 2 → ε * R ≤ d → |Real.log ε| ≤ G →
      IsStageScale G ε R (Icc 0 T ×ˢ K) → C * G ^ p * ε ≤ 1 → 0 ≤ A → A ≤ 1 → 0 ≤ A' → A' ≤ 1 → ε ^ 2 * A' ≤ A →
      IsTubeFamily L (k' + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k' M (Icc 0 T ×ˢ K) fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      let S : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)
      let b : P → ℝ³ → ℝ → ℝ := fun q ↦ outerAmplitude ε (c * T) (H₂ q) (a q)
      (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (U q)) (univ ×ˢ Icc 0 (c * T)) ∧ ContDiffOn ℝ ∞ (uncurry (H₂ q)) (univ ×ˢ Icc 0 (c * T))) →
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, U v.2.2 (X v y) (c * v.2.1) = Complex.exp (κ v y) * innerFactor w (Ξ v) y) →
      ContDiffOn ℝ ∞ (uncurry fun x (u : ℝ × P) ↦ a u.2 x (c * u.1)) (univ ×ˢ (Icc 0 T ×ˢ K)) →
      (∀ n ≤ k' + 3, ∀ v ∈ S, ∀ y ∈ Metric.ball 0 R,
        ‖iteratedFDerivWithin ℝ n (uncurry fun x (u : ℝ × P) ↦ a u.2 x (c * u.1)) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)‖ ≤ A) →
      IsSymbol k' (ε ^ 4 * A' * G) 2 S (Metric.ball 0 R) (fun v y ↦ H₂ v.2.2 (X v y) (c * v.2.1)) →
      (∀ v ∈ S, ∀ y, ‖y‖ < 6 → H₂ v.2.2 (X v y) (c * v.2.1) = 0) →
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, let x := X v y; let t := c * v.2.1; let q := v.2.2;
        -fastDeriv ε (c * T) (fastDeriv ε (c * T) (a q)) x t + (Δ (a q · t)) x =
          fastDeriv ε (c * T) (H₂ q) x t / (√2 * ε) + ⟪phaseGradient (U q · t) x, gradient (H₂ q · t) x⟫_ℝ - H₁ q x t / ε ^ 2) →
      IsFieldSymbol w k (C * G ^ p * ε ^ 2 * A) (-1) 0 S R fun v y ↦ let x := X v y; let t := c * v.2.1; let q := v.2.2; let W := GLSolvability.vortex w
        gpResidual ε (c * T) (outerCorrection (U q) (a q) (b q)) x t / Complex.exp (κ v y + logPart w (Ξ v) y + Complex.I * a q x t - b q x t)
          - (gpResidual ε (c * T) (U q) x t - Complex.I * U q x t * (H₁ q x t + Complex.I * H₂ q x t)) / Complex.exp (κ v y + logPart w (Ξ v) y)
          - (2 * Complex.I * ε * ∑ j : Fin 2, (⟪gradient (a q · t) (γ v.1 v.2), ![e₁ v.1 v.2, e₂ v.1 v.2] j⟫_ℝ : ℝ) * fderiv ℝ W y (EuclideanSpace.single j 1)
            + Complex.I * W y * (Complex.I * (√2 * ε * fastDeriv ε (c * T) (a q) (γ v.1 v.2) t * (1 - w ‖y‖ ^ 2) : ℝ))) := by
  obtain ⟨r,hr,hr₁,hop⟩ := wave_tube_operator P hL hm M
  refine ⟨r,hr,fun k ↦ ?_⟩
  obtain ⟨J,hJ,hTube⟩ := hop (k+2)
  obtain ⟨C₀,hC₀,hPhase⟩ := material_phase_pair (P := P) hL hm M (k+2)
  let C₁ := max C₀ 1
  obtain ⟨B,hB,hFinal⟩ := Data.finish_size (P := P) (k := k) hw C₁
  let C := max (4*C₁*J^3) (B*J^9)
  refine ⟨k+2,9,C,?_⟩
  intro ε c R T G A A' K lam γ e₁ e₂ κ Ξ U a H₁ H₂ hc hT hε₂ hd hlog hscale hsmall
    hA hA₁ hA' hA'₁ hprev hframe hvel hbg X S b hU hfactor hSmooth hjet hH hzero hwave
  have hε := hscale.scales.2.1
  have hε₁ : ε ≤ 1 := hε₂.trans (by norm_num)
  have hc' := TubeOperator.time_scale_pos hε hε₂ (Or.inr hc)
  have hK := parameter_unique hT.le hscale.unique
  have hG := hscale.scales.1
  have hJG : G ≤ J*G := le_mul_of_one_le_left (zero_le_one.trans hG) hJ
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have h₄ : 4*C₁*J^3 ≤ C := le_max_left _ _
  have hCsmall : 4*C₁*(J*G)^3*ε ≤ 1 := by
    calc
      _ = (4*C₁*J^3)*G^3*ε := by ring
      _ ≤ C*G^9*ε := by
        have hpow : G^3 ≤ G^9 := pow_le_pow_right₀ hG (by decide)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h₄ hpow (pow_nonneg (zero_le_one.trans hG) _) (by
            have := zero_le_one.trans hC₁
            have := zero_le_one.trans hJ
            exact (by positivity : 0 ≤ 4*C₁*J^3).trans h₄)) hε.le
      _ ≤ _ := hsmall
  have hεJG : ε*(J*G) ≤ 1 := by
    have H := le_self_pow₀ (hG.trans hJG) (by decide : (3:ℕ) ≠ 0)
    calc
      _ ≤ (J*G)^3*ε := by linarith only [mul_le_mul_of_nonneg_right H hε.le]
      _ ≤ 4*C₁*(J*G)^3*ε := by
        have hJ' : 0 ≤ J*G := zero_le_one.trans (hG.trans hJG)
        have H' := le_mul_of_one_le_left (show 0 ≤ (J*G)^3*ε by positivity)
          (show 1 ≤ 4*C₁ by linarith)
        linarith only [H']
      _ ≤ _ := hCsmall
  obtain ⟨op,hop',htransport⟩ := hTube hc hT hε₂ hd hlog hscale hframe hvel
  obtain ⟨ha,hJτ⟩ := hPhase hc hc' hT hscale.convex hscale.unique hr₁ hε hε₁ hd hA hframe hSmooth hjet
  have hScale := stageScale_of_le hscale hJG hεJG
  have hBg := smallBackground_of_le hbg hε.le hJG
  have hH' : IsSymbol (k+2) (ε^4*A'*(J*G)) 2 (uSet (Icc 0 T ×ˢ K)) (ball 0 R)
      (complexCast (realMaterial ε c γ e₁ e₂ H₂)) := by
    have H := SymbolCalculus.linear Complex.ofRealCLM (uniqueDiffOn_univ.prod hscale.unique) isOpen_ball hH
    rw [Complex.ofRealCLM_norm,one_mul] at H
    exact (symbol_congr H (fun _ _ ↦ rfl)).mono le_rfl
      (mul_le_mul_of_nonneg_left hJG (mul_nonneg (pow_nonneg hε.le _) hA'))
  let d : Data P w k := {
    K := K, ε := ε, c := c, T := T, R := R, G := J*G, A := A, A' := A', C := C₁
    γ := γ, e₁ := e₁, e₂ := e₂, κ := κ, Ξ := Ξ, U := U, a := a, H₁ := H₁, H₂ := H₂, co := op
    hc := hc', hT := hT, hK := hK, hε := hε₁, hA := hA, hA₁ := hA₁, hA' := hA', hA'₁ := hA'₁
    hprev := hprev, hC := hC₁, scale := hScale, op := hop', bg := hBg
    Usmooth := fun q hq ↦ (hU q hq).1, Hsmooth := fun q hq ↦ (hU q hq).2
    asmooth := hSmooth, aphysical := fun q hq ↦ physical_smooth hc' hSmooth hq
    Jphysical := fun q hq ↦ fast_smooth_physical hc hc' hT hK hSmooth hq
    factor := hfactor, ajets := ha.mono le_rfl hε.le hA (le_max_left _ _)
    Jjets := hJτ.mono le_rfl hε.le hA (le_max_left _ _)
    Hjets := hH', Hzero := hzero, wave := hwave
    transport := fun v hv y hy ↦ transportAt hT hc' hK htransport hv hy }
  have H := hFinal d le_rfl hCsmall
  have hrate : B*(J*G)^9*ε^2*A ≤ C*G^9*ε^2*A := by
    calc
      _ = (B*J^9)*G^9*ε^2*A := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hG) _)) (sq_nonneg _)) hA
  have equal (v : ℝ × (ℝ × P)) (hv : v ∈ S) (y : ℝ²) :
      d.residual v y =
      let x := X v y; let t := c * v.2.1; let q := v.2.2; let W := GLSolvability.vortex w
      gpResidual ε (c * T) (outerCorrection (U q) (a q) (b q)) x t / Complex.exp (κ v y + logPart w (Ξ v) y + Complex.I * a q x t - b q x t)
          - (gpResidual ε (c * T) (U q) x t - Complex.I * U q x t * (H₁ q x t + Complex.I * H₂ q x t)) / Complex.exp (κ v y + logPart w (Ξ v) y)
          - (2 * Complex.I * ε * ∑ j : Fin 2, (⟪gradient (a q · t) (γ v.1 v.2), ![e₁ v.1 v.2, e₂ v.1 v.2] j⟫_ℝ : ℝ) * fderiv ℝ W y (EuclideanSpace.single j 1)
            + Complex.I * W y * (Complex.I * (√2 * ε * fastDeriv ε (c * T) (a q) (γ v.1 v.2) t * (1 - w ‖y‖ ^ 2) : ℝ))) := by
    have E := leading_gradient_eq (w := w) (ε := ε) (γ := γ) (e₁ := e₁) (e₂ := e₂) hSmooth op.τ hv y
    change Complex.I*d.gradLead v y = _ at E
    rw [Data.residual,E]
    have e : X v 0 = γ v.1 v.2 := by simp [X,tubePoint]
    simp only [Data.radial,Data.F,realMaterial,materialPoint,Data.W,vortexFamily]
    rw [show tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • (0:ℝ²)) = γ v.1 v.2 from e]
    rfl
  refine ⟨symbol_congr (H.core.mono le_rfl hrate) (fun z hz ↦ equal z.1 hz.1 z.2),
    symbol_congr (H.phase.mono le_rfl hrate) (fun z hz ↦ ?_),
    symbol_congr (H.amplitude.mono le_rfl hrate) (fun z hz ↦ ?_)⟩
  · exact congrArg Complex.re (congrArg (fun x : ℂ ↦ x/(Complex.I*GLSolvability.vortex w z.2)) (equal z.1 hz.1 z.2))
  · exact congrArg Complex.im (congrArg (fun x : ℂ ↦ x/(Complex.I*GLSolvability.vortex w z.2)) (equal z.1 hz.1 z.2))

end GPFilament
