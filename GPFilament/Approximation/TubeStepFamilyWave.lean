/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepSlab
public import GPFilament.Approximation.WaveResidual
public import GPFilament.Approximation.EllipticSplit

/-! # Inserting an outer wave in a family of tubes -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Laplacian Topology Real

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Q" => ℝ × (ℝ × P)

def familyWaveNormal (ε : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³)
    (a : P → ℝ³ → ℝ → ℝ) (w : ℝ → ℝ) (v : Q) (y : ℝ²) : ℂ :=
  2 * Complex.I * ε * fderiv ℝ (GLSolvability.vortex w) y
    (normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (gradient (a v.2.2 · v.2.1) (γ v.1 v.2)))

def familyWaveRadial (ε : ℝ) (w : ℝ → ℝ) (speed : Q → ℝ) (v : Q) (y : ℝ²) : ℂ :=
  Complex.I * GLSolvability.vortex w y * (Complex.I * (√2*ε*speed v*(1-w ‖y‖^2) : ℝ))

set_option maxHeartbeats 1500000 in
theorem wave_in_family_tube {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ}
    (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ k : ℕ, ∃ (k' p : ℕ) (C : ℝ),
      ∀ {ε c R T G A A' B B' : ℝ} {K : Set P} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : Family (ℝ × P)}
      {U : P → ℝ³ → ℝ → ℂ} {χ a b : P → ℝ³ → ℝ → ℝ},
      c = ε*|Real.log ε|/√2 → 0 < T → ε ≤ 1/2 → ε*R ≤ d → |Real.log ε| ≤ G →
      IsStageScale G ε R (Icc 0 T ×ˢ K) → C*G^p*ε ≤ 1 →
      0 ≤ A → A ≤ 1 → 0 ≤ A' → A' ≤ 1 → ε^2*A' ≤ A →
      IsTubeFamily L (k'+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k' M (Icc 0 T ×ˢ K)
        fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1,0)) →
      IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X := WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x)
      let H₂ := fun p x τ ↦ (cutResidual ε (c*T) (χ p) (U p) x (c*τ)).im
      let source := fun p x τ ↦ cutSource ε (c*T) (χ p) (U p) x (c*τ)
      (∀ p ∈ K, ContDiffOn ℝ ∞ (uncurry (U p)) (univ ×ˢ Icc 0 (c*T))) →
      (∀ p ∈ K, ContDiffOn ℝ ∞ (uncurry (χ p)) (univ ×ˢ Icc 0 (c*T))) →
      (∀ p ∈ K, ∀ x, ∀ t ∈ Icc 0 (c*T), U p x t = 0 →
        ∀ᶠ z in 𝓝[univ ×ˢ Icc 0 (c*T)] (x,t), uncurry (χ p) z = 1) →
      (∀ p ∈ K, IsOuterWave ε T (k'+3) A B B' (source p) (H₂ p) (a p) (b p)) →
      ContDiffOn ℝ ∞ (uncurry fun x (q : ℝ × P) ↦ a q.2 x q.1) (univ ×ˢ (Icc 0 T ×ˢ K)) →
      (∀ j ≤ k'+3, ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
        ‖iteratedFDerivWithin ℝ j (uncurry fun x (q : ℝ × P) ↦ a q.2 x q.1)
          (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y,v.2)‖ ≤ A) →
      (∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
        U v.2.2 (X v y) (c*v.2.1) = Complex.exp (κ v y)*innerFactor w (Ξ v) y) →
      (∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R, χ v.2.2 (X v y) (c*v.2.1) = matchingCutoff 8 y) →
      IsSymbol k' (ε^4*A'*G) 2 (uSet (Icc 0 T ×ˢ K)) (ball 0 R) (fun v y ↦ H₂ v.2.2 (X v y) v.2.1) →
      IsFieldSymbol w k (ε^2*A*G) (-1) 0 (uSet (Icc 0 T ×ˢ K)) R
        (fun v y ↦ matchingCutoff 8 y * gpResidual ε (c*T) (U v.2.2) (X v y) (c*v.2.1) /
          Complex.exp (κ v y + logPart w (Ξ v) y)) →
      IsFieldSymbol w k ((C*G^p+G)*ε^2*A) (-1) 0 (uSet (Icc 0 T ×ˢ K)) R
        (fun v y ↦ gpResidual ε (c*T)
          (outerCorrection (U v.2.2) (fun x t ↦ a v.2.2 x (t/c)) (fun x t ↦ b v.2.2 x (t/c))) (X v y) (c*v.2.1) /
          Complex.exp (κ v y+logPart w (Ξ v) y+Complex.I*a v.2.2 (X v y) v.2.1-b v.2.2 (X v y) v.2.1) -
          (familyWaveNormal ε γ e₁ e₂ a w v y + familyWaveRadial ε w (fun v ↦ slabRate T (a v.2.2) (γ v.1 v.2) v.2.1) v y)) := by
  obtain ⟨d,hd,H⟩ := wave_residual (P := P) hL hm M hw
  refine ⟨d,hd,fun k ↦ ?_⟩
  obtain ⟨k',p,C,H⟩ := H k
  refine ⟨k',p,C,?_⟩
  intro ε c R T G A A' B B' K lam γ e₁ e₂ κ Ξ U χ a b hc hT hε' hdR hLog hs hsmall
    hA hA₁ hA' hA'₁ hAA hTube hVel hBg X H₂ source hU hχ hz ha hAfast hAjet hField hCut hH₂ hCore
  have hε := hs.scales.2.1
  have hc' := TubeOperator.time_scale_pos hε hε' (Or.inr hc)
  let aP (p : P) (x : ℝ³) (t : ℝ) := a p x (t/c)
  let H₁P (p : P) (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) (χ p) (U p) x t).re
  let H₂P (p : P) (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) (χ p) (U p) x t).im
  have hdiv (τ : ℝ) : c*τ/c = τ := by field_simp [hc'.ne']
  have hSlab (p : P) (hp : p ∈ K) :=
    cut_source_smooth hε (mul_pos hc' hT) (hU p hp) (hχ p hp) (hz p hp)
  have hH₂P (p : P) (hp : p ∈ K) :
      ContDiffOn ℝ ∞ (uncurry (H₂P p)) (univ ×ˢ Icc 0 (c*T)) :=
    Complex.imCLM.contDiff.comp_contDiffOn (hSlab p hp).1
  have heA : EqOn (uncurry fun x (q : ℝ × P) ↦ aP q.2 x (c*q.1))
      (uncurry fun x (q : ℝ × P) ↦ a q.2 x q.1) (univ ×ˢ (Icc 0 T ×ˢ K)) :=
    fun z _ ↦ congrArg (a z.2.2 z.1) (hdiv z.2.1)
  have hAfast' := hAfast.congr heA
  have hAjet' (j : ℕ) (hj : j ≤ k'+3) (v : Q) (hv : v ∈ uSet (Icc 0 T ×ˢ K))
      (y : ℝ²) (hy : y ∈ ball 0 R) :
      ‖iteratedFDerivWithin ℝ j (uncurry fun x (q : ℝ × P) ↦ aP q.2 x (c*q.1))
        (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y,v.2)‖ ≤ A := by
    rw [heA.iteratedFDerivWithin _ (show (X v y,v.2) ∈ univ ×ˢ (Icc 0 T ×ˢ K) from ⟨mem_univ _,hv.2⟩)]
    exact hAjet j hj v hv y hy
  have hZero (v : Q) (hv : v ∈ uSet (Icc 0 T ×ˢ K)) (y : ℝ²) (hy : ‖y‖ < 6) :
      H₂P v.2.2 (X v y) (c*v.2.1) = 0 := by
    have hyR : y ∈ ball 0 R := mem_ball_zero_iff.mpr (hy.trans_le (by linarith [hs.scales.2.2.2.1]))
    have hOne : χ v.2.2 (X v y) (c*v.2.1) = 1 :=
      (hCut v hv y hyR).trans (Matching.cutoff_one (by norm_num) (by linarith))
    simp [H₂P,cutResidual,hOne]
  have hRate {p : P} (hp : p ∈ K) (x : ℝ³) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
      fastDeriv ε (c*T) (aP p) x (c*τ) = slabRate T (a p) x τ :=
    rescale_rate hc' hT hc (ha p hp).smooth.1 x hτ
  have hRateSmooth {p : P} (hp : p ∈ K) :
      ContDiffOn ℝ ∞ (uncurry (slabRate T (a p))) (univ ×ˢ Icc 0 T) :=
    CutSource.rate_smooth hT (ha p hp).smooth.1
  have hWave (v : Q) (hv : v ∈ uSet (Icc 0 T ×ˢ K)) (y : ℝ²) (_hy : y ∈ ball 0 R) :
      -fastDeriv ε (c*T) (fastDeriv ε (c*T) (aP v.2.2)) (X v y) (c*v.2.1) +
        (Δ (aP v.2.2 · (c*v.2.1))) (X v y) =
      cutSource ε (c*T) (χ v.2.2) (U v.2.2) (X v y) (c*v.2.1) := by
    let x := X v y
    let t := c*v.2.1
    have ht : t ∈ Icc 0 (c*T) := ⟨mul_nonneg hc'.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc'.le⟩
    have hRateEq (s : ℝ) (hs : s ∈ Icc 0 (c*T)) :
        fastDeriv ε (c*T) (aP v.2.2) x s = slabRate T (a v.2.2) x (s/c) := by
      have hτ : s/c ∈ Icc 0 T := ⟨div_nonneg hs.1 hc'.le,(div_le_iff₀ hc').mpr (by simpa [mul_comm] using hs.2)⟩
      have hh := hRate hv.2.2 x hτ
      rwa [show c*(s/c)=s by field_simp [hc'.ne']] at hh
    have hD₁ : fastDeriv ε (c*T) (fastDeriv ε (c*T) (aP v.2.2)) x t =
        fastDeriv ε (c*T) (fun x s ↦ slabRate T (a v.2.2) x (s/c)) x t := by
      unfold fastDeriv
      congr 1
      -- The differentiated functions agree on the whole physical interval.
      exact derivWithin_congr hRateEq (hRateEq t ht)
    rw [hD₁,rescale_rate hc' hT hc (hRateSmooth hv.2.2) x hv.2.1]
    simpa only [aP,hdiv] using (ha v.2.2 hv.2.2).wave x v.2.1 hv.2.1
  have H' := H hc hT hε' hdR hLog hs hsmall hA hA₁ hA' hA'₁ hAA hTube hVel hBg
    (U := U) (a := aP) (H₁ := H₁P) (H₂ := H₂P)
    (fun p hp ↦ ⟨hU p hp,hH₂P p hp⟩) hField hAfast' hAjet' hH₂ hZero hWave
  have hSum := TubeComparison.field_add (uniqueDiffOn_univ.prod hs.unique) H' hCore
  have hR : 5 ≤ R := by linarith [hs.scales.2.2.2.1]
  refine TubeComparison.field_congr (TubeComparison.field_mono hSum le_rfl (show _ ≤ (C*G^p+G)*ε^2*A by
    apply le_of_eq
    ring)) hR (fun v hv y hy ↦ ?_)
  let x := X v y
  let t := c*v.2.1
  have ht : t ∈ Icc 0 (c*T) := ⟨mul_nonneg hc'.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc'.le⟩
  have hb (x : ℝ³) (s : ℝ) (hs' : s ∈ Icc 0 (c*T)) :
      outerAmplitude ε (c*T) (H₂P v.2.2) (aP v.2.2) x s = b v.2.2 x (s/c) := by
    have hτ : s/c ∈ Icc 0 T := ⟨div_nonneg hs'.1 hc'.le,(div_le_iff₀ hc').mpr (by simpa [mul_comm] using hs'.2)⟩
    have h₀ : c*(s/c) = s := by field_simp [hc'.ne']
    have h₁ := hRate hv.2.2 x hτ
    rw [h₀] at h₁
    simpa [outerAmplitude,H₂P,H₂,source,h₀,h₁] using ((ha v.2.2 hv.2.2).amplitude x (s/c) hτ).symm
  -- The two physical amplitudes agree throughout the time slab.
  have hGerm : gpResidual ε (c*T) (outerCorrection (U v.2.2) (aP v.2.2)
      (outerAmplitude ε (c*T) (H₂P v.2.2) (aP v.2.2))) x t =
      gpResidual ε (c*T) (outerCorrection (U v.2.2) (fun x t ↦ a v.2.2 x (t/c)) (fun x t ↦ b v.2.2 x (t/c))) x t := by
    apply FarResidual.residual_congr ht
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [uncurry,outerCorrection,aP]
    rw [hb z.1 z.2 hz.2]
  have hCutRes := (hSlab v.2.2 hv.2.2).2.2 x t ht
  have hNormal : (∑ j : Fin 2, (⟪gradient (a v.2.2 · v.2.1) (γ v.1 v.2),
      ![e₁ v.1 v.2,e₂ v.1 v.2] j⟫_ℝ : ℂ) * fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)) =
      fderiv ℝ (GLSolvability.vortex w) y
        (normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (gradient (a v.2.2 · v.2.1) (γ v.1 v.2))) := by
    rw [fderiv_coordinates]
    simp [Fin.sum_univ_two,normalComponents,Complex.real_smul]
  let bP := outerAmplitude ε (c*T) (H₂P v.2.2) (aP v.2.2)
  let W := GLSolvability.vortex w
  change gpResidual ε (c*T) (outerCorrection (U v.2.2) (aP v.2.2) bP) x t /
      Complex.exp (κ v y+logPart w (Ξ v) y+Complex.I*aP v.2.2 x t-bP x t) -
    (gpResidual ε (c*T) (U v.2.2) x t - Complex.I*U v.2.2 x t *
      ((H₁P v.2.2 x t : ℂ)+Complex.I*H₂P v.2.2 x t)) / Complex.exp (κ v y+logPart w (Ξ v) y) -
    (2*Complex.I*ε*(∑ j : Fin 2, (⟪gradient (aP v.2.2 · t) (γ v.1 v.2), ![e₁ v.1 v.2,e₂ v.1 v.2] j⟫_ℝ : ℂ) *
        fderiv ℝ W y (EuclideanSpace.single j 1)) +
      Complex.I*W y*(Complex.I*(√2*ε*fastDeriv ε (c*T) (aP v.2.2) (γ v.1 v.2) t*(1-w ‖y‖^2):ℝ))) +
    matchingCutoff 8 y*gpResidual ε (c*T) (U v.2.2) x t / Complex.exp (κ v y+logPart w (Ξ v) y) = _
  have hb' : bP x t = b v.2.2 x v.2.1 := (hb x t ht).trans (congrArg (b v.2.2 x) (hdiv v.2.1))
  have ha' (z : ℝ³) : aP v.2.2 z t = a v.2.2 z v.2.1 := congrArg (a v.2.2 z) (hdiv v.2.1)
  have hCut' : χ v.2.2 x t = matchingCutoff 8 y := hCut v hv y hy
  rw [hGerm,hb',ha',show (aP v.2.2 · t) = (a v.2.2 · v.2.1) from funext ha',hNormal]
  change _ - (gpResidual ε (c*T) (U v.2.2) x t -
    Complex.I*U v.2.2 x t*((cutResidual ε (c*T) (χ v.2.2) (U v.2.2) x t).re+Complex.I*(cutResidual ε (c*T) (χ v.2.2) (U v.2.2) x t).im)) /
      Complex.exp (κ v y+logPart w (Ξ v) y) - _ + _ = _
  rw [hCutRes,hCut',hRate hv.2.2 _ hv.2.1]
  unfold familyWaveNormal familyWaveRadial
  ring

end GPFilament.TubeStep
