/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldGlobalSymbols
public import GPFilament.Approximation.StageResidualSymbols
import GPFilament.Approximation.InnerFieldBackground
public import GPFilament.Inner.FirstApproximationFamilyCarrier
public import GPFilament.Inner.FirstApproximationInner
import GPFilament.Approximation.TubeStepFamilyResidual
public import GPFilament.Approximation.SeedCurveInner
import GPFilament.Approximation.SeedFamilyTime

/-! # The first coefficient in the inner expansion -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel ProfileUpdate InnerField LeadingProfile SymbolCalculus StageResidual

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def cutPhase (ε : ℝ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (β : ℝ → ℝ × P → ℝ) (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ :=
  phaseCutoff y * (Φ v.1 v.2 (ε • y) - β v.1 v.2)

def firstCoefficient (w : ℝ → ℝ) (ε : ℝ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (β : ℝ → ℝ × P → ℝ)
    (Ξ : Family (ℝ × P)) : Family (ℝ × P) :=
  fun v y ↦ ε⁻¹ • (Ξ v y + Complex.I * GLSolvability.vortex w y * cutPhase ε Φ β v y)

theorem first_coefficient_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {ε T R R₀ D E : ℝ} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {Ξ : Family (ℝ × P)},
      IsOpen V → 0 < T → 0 < ε → 5 ≤ R → 0 ≤ R₀ → R₀ ≤ R → 0 ≤ D → 0 ≤ E →
      IsSymbol n (ε*D) 1 (univ ×ˢ (Icc 0 T ×ˢ V)) (ball 0 R) (cutPhase ε Φ β) →
      IsFieldSymbol w n (ε*E) 0 (-1) (univ ×ˢ (Icc 0 T ×ˢ V)) R Ξ →
      JetBound n ((univ ×ˢ (Icc 0 T ×ˢ V)) ×ˢ ball 0 R₀) (uncurry (firstCoefficient w ε Φ β Ξ))
        (C*(E+(1+R₀)*D)) := by
  obtain ⟨A,hA,hΞ⟩ := complex_field_symbol (P := ℝ × P) hw n
  obtain ⟨W,hW,hV⟩ := vortex_family_symbol (P := ℝ × P) hw n
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let mulC := ContinuousLinearMap.mul ℝ ℂ
  let C := A + ‖mulC‖*(2:ℝ)^n*W*‖L‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V ε T R R₀ D E Φ β Ξ ho hT hε hR hR₀ hRR hD hE hPhase hErr
  let K := Icc 0 T ×ˢ V
  let S := ((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R₀
  have hK := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hK
  have hS : UniqueDiffOn ℝ S := hU.prod isOpen_ball.uniqueDiffOn
  have hsub := ball_subset_ball (x := (0:ℝ²)) hRR
  have hΞ' := symbol_jet le_rfl (show 0 ≤ A*(ε*E) by positivity) hU isOpen_ball
    (restrict_normal (hΞ hK hR (by positivity) hErr) isOpen_ball hsub)
  have hW' := symbol_jet le_rfl hW hU isOpen_ball (hV (R := R₀) hK)
  have hPhase' := (restrict_normal hPhase isOpen_ball hsub).weaken (p' := 0)
    (show 0 ≤ ε*D by positivity) hR₀ (Subset.rfl : ball (0:ℝ²) R₀ ⊆ ball 0 R₀)
  have hPhase₀ : IsSymbol n ((ε*D)*(1+R₀)) 0 (univ ×ˢ K) (ball 0 R₀) (cutPhase ε Φ β) := by
    simpa only [sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one] using hPhase'
  have hφ := (symbol_jet le_rfl (by positivity) hU isOpen_ball hPhase₀).clm L hS
  have hF := hΞ'.add (hW'.bilinear mulC hφ hS) hS
  have he : uncurry (firstCoefficient w ε Φ β Ξ) =
      ε⁻¹ • (fun p ↦ uncurry Ξ p + mulC (uncurry (vortexFamily w) p) ((L ∘ uncurry (cutPhase ε Φ β)) p)) := by
    funext p
    change ε⁻¹ • (Ξ p.1 p.2 + Complex.I * GLSolvability.vortex w p.2 * (cutPhase ε Φ β p.1 p.2 : ℂ)) =
      ε⁻¹ • (Ξ p.1 p.2 + GLSolvability.vortex w p.2 * (Complex.I * (cutPhase ε Φ β p.1 p.2 : ℂ)))
    congr 2
    ring
  rw [he]
  refine ⟨by positivity, hF.smooth.const_smul ε⁻¹,?_⟩
  intro k hk p hp
  rw [iteratedFDerivWithin_const_smul_apply ((hF.smooth p hp).of_le (by simp)) hS hp,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  calc
    _ ≤ ε⁻¹ * (A*(ε*E) + ‖mulC‖*(2:ℝ)^n*W*(‖L‖*((ε*D)*(1+R₀)))) :=
      mul_le_mul_of_nonneg_left (hF.bound k hk p hp) (inv_nonneg.mpr hε.le)
    _ = A*E + (‖mulC‖*(2:ℝ)^n*W*‖L‖)*((1+R₀)*D) := by field_simp
    _ ≤ _ := by
      dsimp [C]
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))

open SeedCurve TubeStep InnerField WaveResidual ModulationTime CurveStep
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
theorem inner_estimates {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ ρ₀ : ℝ}
    [Fact (0 < L)] (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) (M C₀ : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ (p : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ {V : Set P} {ε R R₁ T G : ℝ} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
        {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ},
      IsOpen V → Convex ℝ V → 0 < T → ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ → ε*R₁ ≤ d →
      let K := Icc 0 T ×ˢ V
      IsStageScale G ε R K → (∀ j, IsTubeFamily L j M m₀ K lam γ e₁ e₂) →
      IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β →
      (∀ j, IsPhaseBounded L ρ₀ j (C₀ j) K lam γ e₁ e₂ Φ β) →
      (∀ v ∈ uSet K, tubeDefect w L ε R₁ T V lam γ e₁ e₂ v = 0) →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      let B := C*G^p
      IsSmallBackground w n B ε K R κ Ξ ∧
      IsSymbol n (ε*B) 1 (uSet K) (ball 0 R) (cutPhase ε Φ β) ∧
      ∀ {U : P → ℝ³ → ℝ → ℂ} {ϱ : ℝ}, IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ Ξ U →
        IsFieldSymbol w n (B*ε^2) (-2) 0 (uSet K) R (fun v y ↦
          gpResidual ε T (U v.2.2) (tubeLocation ε γ e₁ e₂ v y) v.2.1 / Complex.exp (κ v y+logPart w (Ξ v) y)) := by
  have hL : 0 < L := Fact.out
  let M' (j : ℕ) := max (M j) (orderBound M (j+1))
  obtain ⟨d,hd,hdG,hInner⟩ := slow_inner_data (P := P) hw hL hm₀ hρ₀ M' C₀
  refine ⟨min d (min 1 ρ₀),lt_min hd (lt_min zero_lt_one hρ₀),?_⟩
  intro n
  obtain ⟨k,p,A,hk,hA,hInner⟩ := hInner n
  obtain ⟨E,hE,q,hPhase⟩ := inner_background (P := ℝ × P) (L := L) hw hm₀ M (C₀ (n+5)) ρ₀ n
  let C := 1 + A + E
  let p' := max p q
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨p',C,hC,?_⟩
  intro V ε R R₁ T G lam γ e₁ e₂ Φ β ho hv hT hε' hl hRR₁ hδ K hs hg hΦ hΦb hDef κ Ξ B
  have hG := hs.scales.1
  have hε := hs.scales.2.1
  have hR : 20 ≤ R := hs.scales.2.2.2.1
  have hεR := (mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hδ
  have hKu : UniqueDiffOn ℝ V := ho.uniqueDiffOn
  have hVel : ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
      IsBoundedFamily k M' K (timeVelocity T V f) := by
    have H {f : ℝ → ℝ × P → ℝ³} (hf : IsBoundedFamily (k+1) M K f) (j : ℕ) (hj : j ≤ k) :
        IsBoundedFamily j (fun _ ↦ M' j) K (timeVelocity T V f) := by
      have hb : 0 ≤ orderBound M (j+1) := orderBound_nonneg _ _
      have h := finite_family_mono hf (show j+1 ≤ k+1 by omega) (fun _ hi ↦ le_orderBound M hi)
      exact family_of_jet ((SeedFamily.time_family_rate hT hKu (jet_of_family hb h)).mono (le_max_right _ _))
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact orderwise_family (H (hg (k+1)).curve)
    · exact orderwise_family (H (hg (k+1)).fst)
    · exact orderwise_family (H (hg (k+1)).snd)
  have hGeo (j : ℕ) : IsTubeFamily L j M' m₀ K lam γ e₁ e₂ :=
    let H := hg j
    ⟨H.framed,H.periodic,H.chord,finite_family_mono H.curve le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono H.fst le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono H.snd le_rfl (fun _ _ ↦ le_max_left _ _)⟩
  obtain ⟨op,_,hOp,_,_,hBg,_,hErr⟩ := hInner hT hv hKu hε' hl hRR₁
    (hδ.trans (min_le_left _ _)) hs (hGeo k) hVel hΦ (fun j _ ↦ hΦb j)
  have hNorm := residual_of_zero_defect (by linarith : 5 ≤ R) hDef hErr
  have hA' : A*G^p ≤ B := by
    exact mul_le_mul (by dsimp [C]; linarith) (pow_le_pow_right₀ hG (le_max_left _ _))
      (by positivity) (by linarith)
  have hE' : E*G^q ≤ B := by
    exact mul_le_mul (by dsimp [C]; linarith) (pow_le_pow_right₀ hG (le_max_right _ _))
      (by positivity) (by linarith)
  have hCut := (hPhase hε' hl hRR₁ (hδ.trans (min_le_right _ _)) hs (hg (n+5)) hΦ (hΦb (n+5))).2
  refine ⟨small_background_mono le_rfl hA' hε.le hBg,
    hCut.mono (by omega) (mul_le_mul_of_nonneg_left hE' hε.le),?_⟩
  intro U ϱ hU
  refine TubeComparison.field_congr (TubeComparison.field_mono hNorm le_rfl (mul_le_mul_of_nonneg_right hA' (sq_nonneg _)))
    (by linarith : 5 ≤ R) ?_
  intro v hv y hy
  have hUs (p : P) (hp : p ∈ V) : ContDiffOn ℝ ∞ (uncurry (U p)) (univ ×ˢ Icc 0 ((1:ℝ)*T)) := by
    simpa only [one_mul] using CycleFamily.slice_smooth_family hU.smooth hp
  have hIn (v : ℝ × (ℝ × P)) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      U v.2.2 (pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (1*v.2.1) =
        Complex.exp (κ v y)*innerFactor w (Ξ v) y := by
    simpa only [one_mul,WaveResidual.pulled,tubeLocation] using hU.inner v hv y hy
  have H := family_normalized_residual hw hL hm₀ one_pos hT hε hKu (hGeo (n+3))
    (hεR.trans ((min_le_left _ _).trans hdG)) hUs hBg.smooth (background_smooth hw hBg) hOp hIn hv hy
  exact (by simpa only [one_mul,WaveResidual.pulled,tubeLocation] using H.symm)

end GPFilament.FirstApproximationFamily

end
