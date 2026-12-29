/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidual
public import GPFilament.Approximation.SeedCurveDrift
import GPFilament.Approximation.TubeComparisonBackground

/-! # The initial inner residual and slow operator on a family of curves -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open InnerField WaveResidual PhaseKernel ProfileUpdate TubeOperator TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def slowDefect (w : ℝ → ℝ) (L ε R₁ : ℝ) (_K : Set P) (lam : P → ℝ)
    (γ e₁ e₂ : ℝ → P → ℝ³) (X : ℝ → P → ℝ³) (v : ℝ × P) : ℝ² :=
  curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1

abbrev timeVelocity (T : ℝ) (K : Set P) (γ : ℝ → ℝ × P → ℝ³) (s : ℝ) (v : ℝ × P) : ℝ³ :=
  fderivWithin ℝ (γ s) (Icc 0 T ×ˢ K) v (1,0)

abbrev tubeDefect (w : ℝ → ℝ) (L ε R₁ T : ℝ) (K : Set P) (lam : ℝ × P → ℝ)
    (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) : ℝ × (ℝ × P) → ℝ² :=
  slowDefect w L ε R₁ (Icc 0 T ×ˢ K) lam γ e₁ e₂ (timeVelocity T K γ)

def slowRemainder (w : ℝ → ℝ) (ε R₁ L T : ℝ) (K : Set P)
    (op : TubeCoefficients (ℝ × P)) (lam : ℝ × P → ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³)
    (κ Ξ : Family (ℝ × P)) (v : ℝ × (ℝ × P)) (y : ℝ²) : ℂ :=
  stageResidual w op (Icc 0 T ×ˢ K) κ Ξ v y - drift w ε (tubeDefect w L ε R₁ T K lam γ e₁ e₂ v) y

theorem residual_of_zero_defect {w : ℝ → ℝ} {ε R₁ L T R B : ℝ} {k : ℕ} {K : Set P}
    {op : TubeCoefficients (ℝ × P)} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {κ Ξ : Family (ℝ × P)} (hR : 5 ≤ R)
    (hz : ∀ v ∈ uSet (Icc 0 T ×ˢ K), tubeDefect w L ε R₁ T K lam γ e₁ e₂ v = 0)
    (h : IsFieldSymbol w k B (-2) 0 (uSet (Icc 0 T ×ˢ K)) R
      (slowRemainder w ε R₁ L T K op lam γ e₁ e₂ κ Ξ)) :
    IsFieldSymbol w k B (-2) 0 (uSet (Icc 0 T ×ˢ K)) R
      (stageResidual w op (Icc 0 T ×ˢ K) κ Ξ) := by
  refine field_congr h hR (fun v hv y _ ↦ ?_)
  simp only [slowRemainder,hz v hv,drift,map_zero,mul_zero,sub_zero]

set_option maxHeartbeats 1500000 in
theorem slow_inner_data {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ ρ₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) (M C₀ : ℕ → ℝ) :
    ∃ d > 0, d ≤ m₀^2/(4*(m₀^2+|M 2|)) ∧ ∀ n : ℕ, ∃ (k p : ℕ) (C : ℝ),
      n+3 ≤ k ∧ 0 < C ∧
      ∀ {ε R R₁ T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ}
        {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ},
        0 < T → Convex ℝ K → UniqueDiffOn ℝ K → ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ →
        ε*R₁ ≤ d → IsStageScale G ε R (Icc 0 T ×ˢ K) →
        IsTubeFamily L k M m₀ (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
        (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
          IsBoundedFamily k M (Icc 0 T ×ˢ K) (timeVelocity T K f)) →
        IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β →
        (∀ j ≤ k, IsPhaseBounded L ρ₀ j (C₀ j) (Icc 0 T ×ˢ K) lam γ e₁ e₂ Φ β) →
        let κ := innerExponent w ε R Φ β
        let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
        ∃ op : TubeCoefficients (ℝ × P), op = coefficients ε 1 (sample 1 (Icc 0 T ×ˢ K) γ e₁ e₂) ∧
          IsCurveOperator ε 1 R T K γ e₁ e₂ op ∧ op.σ = 0 ∧
          IsSmallOperator n (C*G^p) ε (Icc 0 T ×ˢ K) R op ∧
          IsSmallBackground w n (C*G^p) ε (Icc 0 T ×ˢ K) R κ Ξ ∧
          IsStagePeriodic op (Icc 0 T ×ˢ K) R L κ Ξ ∧
          IsFieldSymbol w n (C*G^p*ε^2) (-2) 0 (uSet (Icc 0 T ×ˢ K)) R
            (slowRemainder w ε R₁ L T K op lam γ e₁ e₂ κ Ξ) := by
  obtain ⟨dI,hdI,hIn⟩ := inner_residual_order (P := P) hw hL hm₀ M C₀ hρ₀
  obtain ⟨dO,hdO,_,hOp⟩ := inner_operator_model (P := P) hL hm₀ M
  let dG := m₀^2/(4*(m₀^2+|M 2|))
  have hdG : 0 < dG := by dsimp [dG]; positivity
  refine ⟨min dI (min dO dG),lt_min hdI (lt_min hdO hdG),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro n
  obtain ⟨k,q,A,hk,hInner⟩ := hIn n
  obtain ⟨_,_,B,hOp'⟩ := hOp n
  let C := 1 + max A 0 + max B 0
  let p := max q 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨k,p,C,hk,hC,?_⟩
  intro ε R R₁ T G K lam γ e₁ e₂ Φ β hT hc hu hε₁ hl hRR₁ hRadius hs hTube hV hΦ hΦB κ Ξ
  let S := Icc 0 T ×ˢ K
  let s := sample 1 S γ e₁ e₂
  let op := coefficients ε 1 s
  have hε := hs.scales.2.1
  have hG := hs.scales.1
  have hR : ε*R ≤ dO :=
    ((mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hRadius).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hrate : ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
      IsBoundedFamily k M S (fun s v ↦ (1:ℝ)⁻¹ • fderivWithin ℝ (f s) S v (1,0)) := by
    simpa only [inv_one,one_smul] using hV
  obtain ⟨_,hSmall,hOperator,_,_⟩ := hOp' hu hT hε hε₁ hR hl (Or.inl rfl)
    (IsTubeFamily.of_le hTube hk)
    (fun f hf ↦ boundedFamily_order (hrate f hf) (by omega))
  obtain ⟨hBg,hPer,_,hErr⟩ := hInner hT hc hu hε₁ hl hRR₁
    (hRadius.trans (min_le_left _ _)) (Or.inl rfl) hs hTube hrate hΦ (hΦB k le_rfl) hOperator
  have hA : A*G^q ≤ C*G^p := by
    calc
      _ ≤ max A 0*G^q := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C*G^p := mul_le_mul (by dsimp [C]; linarith [le_max_right B 0])
        (pow_le_pow_right₀ hG (le_max_left _ _)) (by positivity) hC.le
  have hB : B*G ≤ C*G^p := by
    calc
      _ ≤ max B 0*G^1 := by rw [pow_one]; gcongr; exact le_max_left _ _
      _ ≤ C*G^p := mul_le_mul (by dsimp [C]; linarith [le_max_right A 0])
        (pow_le_pow_right₀ hG (le_max_right _ _)) (by positivity) hC.le
  refine ⟨op,rfl,hOperator,by simp [op,coefficients],small_operator_mono le_rfl hB hε.le hSmall,
    small_background_mono le_rfl hA hε.le hBg,?_ ,?_⟩
  · intro l v hv y hy
    obtain ⟨h₀,h₁,h₂,h₃,_,_⟩ :=
      coefficients_periodic (a := 1) (ε := ε) (R := R) hTube.periodic l v hv y hy
    obtain ⟨hκ,hΞ⟩ := hPer l v hv y hy
    exact ⟨h₀,h₁,h₂,h₃,⟨0,by simpa only [Int.cast_zero,mul_zero,zero_mul,add_zero] using hκ⟩,hΞ⟩
  · have H := field_mono hErr le_rfl (mul_le_mul_of_nonneg_right hA (sq_nonneg ε))
    refine field_congr H (by linarith [hs.scales.2.2.2.1]) (fun v _ y _ ↦ ?_)
    simp only [κ,Ξ,op,s,S,slowRemainder,drift,tubeDefect,slowDefect,timeVelocity,
      inv_one,one_smul,vortex_eq]

end GPFilament.SeedCurve
