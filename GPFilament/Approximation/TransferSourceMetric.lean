/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperator
public import GPFilament.Approximation.UpdateOperator
import GPFilament.Basic.Equation

/-! # The spatial gradient pairing in the scaled tube -/

@[expose] public noncomputable section

open Set Function Metric Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff InnerProductSpace Gradient Matrix Topology

namespace GPFilament.TransferSource

open PhaseKernel ProfileUpdate TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev tubeRadius (m : ℝ) (M : ℕ → ℝ) : ℝ := m^2/(4*(m^2+|M 2|))

theorem tubeRadius_pos {m : ℝ} (hm : 0 < m) (M : ℕ → ℝ) : 0 < tubeRadius m M := by
  unfold tubeRadius
  positivity

theorem tubeRadius_le_one {m : ℝ} (hm : 0 < m) (M : ℕ → ℝ) : tubeRadius m M ≤ 1 := by
  apply (div_le_one (by positivity : 0 < 4*(m^2+|M 2|))).mpr
  nlinarith [sq_nonneg m,abs_nonneg (M 2)]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def metricOperator (ε c : ℝ) (K : Set (ℝ × P)) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) : TubeCoefficients (ℝ × P) :=
  coefficients ε c (sample c K γ e₁ e₂)

theorem metricOperator_bounds {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) (k : ℕ) :
    ∃ C ≥ 0, ∀ {ε c R G : ℝ} {K : Set (ℝ × P)} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³},
      IsStageScale G ε R K → ε ≤ 1/2 → ε*R ≤ tubeRadius m M → |Real.log ε| ≤ G →
      IsTubeFamily L (k+3) M m K lam γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k M K (timeVelocity c K f)) →
      IsSmallOperator k (C*G) ε K R (metricOperator ε c K γ e₁ e₂) := by
  obtain ⟨B,hB,hData⟩ := data_bound (P := P) k M
  obtain ⟨C,hSmall⟩ := small_coefficients (P := P) k hm hB
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro ε c R G K lam γ e₁ e₂ hS he₁ hR hG hf hV
  let u := sample c K γ e₁ e₂
  have hu : JetBound k (univ ×ˢ K) u B := hData hS.unique hf.curve hf.fst hf.snd hV
  have ht (p : ℝ × (ℝ × P)) (hp : p ∈ univ ×ˢ K) : m ≤ ‖tangent (u p)‖ := by
    change m ≤ ‖deriv (γ · p.2) p.1‖
    rw [(hf.framed p.2 hp.2).speed]
    exact chord_speed_lower hL hf hp.2 p.1
  have he := hS.scales.2.1
  have hF (p : ℝ × (ℝ × P)) (hp : p ∈ univ ×ˢ K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      1/2 ≤ factor (u p) (ε • y) := by
    apply factor_lower hL hm hS.unique hf hp.2
    rw [norm_smul,Real.norm_of_nonneg he.le]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le he.le).trans hR
  have H := hSmall (a := c) hS.unique hu he he₁ hR (tubeRadius_le_one hm M) hG ht hF
  have hCG := mul_le_mul_of_nonneg_right (le_max_left C 0) (zero_le_one.trans hS.scales.1)
  have he₂ := mul_le_mul_of_nonneg_left hCG (sq_nonneg ε)
  exact ⟨H.time,H.along.mono le_rfl he₂,fun j ↦ (H.mixed j).mono le_rfl he₂,
    fun j l ↦ (H.normal j l).mono le_rfl he₂,fun i ↦ (H.params i).mono le_rfl he₂,
    fun j ↦ (H.drift j).mono le_rfl (mul_le_mul_of_nonneg_left hCG he.le)⟩

/-- The non-flat part of the spatial pairing of two pulled-back first derivatives. -/
def metricTail (T : TubeCoefficients P) (v : ℝ × P) (y : ℝ²)
    (l₀ r₀ : ℂ) (l r : Fin 2 → ℂ) : ℂ :=
  T.a v y*l₀*r₀ + ∑ j, (T.a₁ j v y/2 : ℝ)*(l₀*r j+l j*r₀) +
    ∑ j, ∑ i, T.a₂ j i v y*l j*r i

private theorem basis_pair (P Q : ℝ³ →L[ℝ] ℝ) (b : OrthonormalBasis (Fin 3) ℝ ℝ³) :
    (∑ i, P (b i)*Q (b i)) = ⟪(toDual ℝ ℝ³).symm P,(toDual ℝ ℝ³).symm Q⟫_ℝ := by
  rw [← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm ((toDual ℝ ℝ³).symm Q) (b i),toDual_symm_apply,toDual_symm_apply]

def imagLog (z : ℂ) (A : ℝ³ →L[ℝ] ℂ) : ℝ³ →L[ℝ] ℝ :=
  Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ).flip z⁻¹).comp A)

theorem imagLog_apply (z : ℂ) (A : ℝ³ →L[ℝ] ℂ) (u : ℝ³) :
    imagLog z A u = (A u/z).im := rfl

theorem phase_pair_coordinates (f : ℝ³ → ℂ) (g : ℝ³ → ℝ) (x : ℝ³)
    (b : OrthonormalBasis (Fin 3) ℝ ℝ³) :
    ⟪phaseGradient f x,gradient g x⟫_ℝ = ∑ i, imagLog (f x) (fderiv ℝ f x) (b i)*fderiv ℝ g x (b i) := by
  rw [basis_pair]
  unfold gradient
  congr 1
  ext j
  have h : ((toDual ℝ ℝ³).symm (imagLog (f x) (fderiv ℝ f x))) j =
      imagLog (f x) (fderiv ℝ f x) (EuclideanSpace.single j 1) := by
    rw [← toDual_symm_apply,EuclideanSpace.inner_single_right]
    simp
  rw [h,imagLog_apply,Complex.div_im,Complex.normSq_eq_norm_sq]
  simp [phaseGradient,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

set_option maxHeartbeats 1000000 in
/-- The two normal derivatives acquire `ε`, and the horizontal derivative
acquires the local metric factor. -/
theorem pullback_first {lam ε : ℝ} {γ e₁ e₂ : ℝ → ℝ³}
    (hFr : IsFramedCurve lam γ e₁ e₂) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} {g : ℝ → ℝ² → E} (s : ℝ) (y : ℝ²)
    (hf : DifferentiableAt ℝ f (tubePoint γ e₁ e₂ s (ε • y)))
    (he : (fun p : ℝ × ℝ² ↦ f (tubePoint γ e₁ e₂ p.1 (ε • p.2))) =ᶠ[𝓝 (s,y)] uncurry g) :
    (∀ j : Fin 2, fderiv ℝ (g s) y (EuclideanSpace.single j 1) = ε •
      fderiv ℝ f (tubePoint γ e₁ e₂ s (ε • y)) (![e₁ s,e₂ s] j)) ∧
    deriv (fun s ↦ g s y) s - frameConnection e₁ e₂ s •
      (∑ j : Fin 2, rotate y j • fderiv ℝ (g s) y (EuclideanSpace.single j 1)) =
      (lam*tubeFactor lam γ e₁ e₂ s (ε • y)) •
        fderiv ℝ f (tubePoint γ e₁ e₂ s (ε • y)) (framedTangent lam γ s) := by
  let x := tubePoint γ e₁ e₂ s (ε • y)
  let A := fderiv ℝ f x
  let W := deriv γ s+(ε • y) 0 • deriv e₁ s+(ε • y) 1 • deriv e₂ s
  let L : (ℝ × ℝ²) →L[ℝ] (ℝ × ℝ²) := (fst ℝ ℝ ℝ²).prod (ε • snd ℝ ℝ ℝ²)
  have hL₀ (z : ℝ²) : L (0,z) = (0,ε • z) := rfl
  have hL₁ : L (1,0) = (1,0) := by
    have H : L (1,0) = (1, ε • (0 : ℝ²)) := rfl
    rw [H,smul_zero]
  let B := (A.comp (tubeLinear W (e₁ s) (e₂ s))).comp L
  have hInner := hFr.hasFDerivAt_tubePoint s (ε • y)
  have hPhi : HasFDerivAt (fun p : ℝ × ℝ² ↦ f (tubePoint γ e₁ e₂ p.1 (ε • p.2))) B (s,y) := by
    have hScaled : HasFDerivAt (uncurry (tubePoint γ e₁ e₂) ∘ L)
        ((tubeLinear W (e₁ s) (e₂ s)).comp L) (s,y) :=
      hInner.comp (s,y) L.hasFDerivAt
    exact hf.hasFDerivAt.comp (s,y) hScaled
  have hG := hPhi.congr_of_eventuallyEq he.symm
  have hN (j : Fin 2) : fderiv ℝ (g s) y (EuclideanSpace.single j 1) = ε • A (![e₁ s,e₂ s] j) := by
    have H := (hG.comp y (hasFDerivAt_prodMk_right s y)).fderiv
    change fderiv ℝ (g s) y = _ at H
    rw [H]
    simp only [B,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,hL₀]
    fin_cases j <;> simp [tubeLinear_apply,EuclideanSpace.single]
  refine ⟨hN,?_⟩
  have H := (hG.comp s (hasFDerivAt_prodMk_left s y)).hasDerivAt.deriv
  have hS : deriv (fun s ↦ g s y) s = A W := by
    change deriv (fun s ↦ g s y) s = _ at H
    rw [H]
    simp only [B,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,hL₁]
    simp [tubeLinear_apply]
  rw [hS]
  simp only [hN,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,smul_add,smul_smul]
  dsimp only [W]
  rw [hFr.tubeVelocity]
  simp only [map_add,map_smul,PiLp.smul_apply,smul_eq_mul,rotate,Matrix.cons_val_zero,Matrix.cons_val_one]
  module

end GPFilament.TransferSource

end
