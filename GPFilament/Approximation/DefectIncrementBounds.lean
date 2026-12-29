/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ModulationTime
public import GPFilament.Phase.ProjectionBase
public import GPFilament.Approximation.ChartForcingGradient
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Joint derivative bounds for the change of a normal projection -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.DefectIncrement

open ModulationTime MotionTaylor PhaseKernel ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev Geometry := ℝ³ × (ℝ³ × ℝ³) × ℝ

def projectNormal : Geometry →L[ℝ] ℝ³ →L[ℝ] ℝ² :=
  (LinearMap.mk₂ ℝ (fun (G : Geometry) (v : ℝ³) ↦
    (!₂[⟪v,G.2.1.1⟫_ℝ,⟪v,G.2.1.2⟫_ℝ] : ℝ²))
    (fun x y v ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i <;> simp [inner_add_right]))
    (fun c x v ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i <;> simp [real_inner_smul_right]))
    (fun x u v ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i <;> simp [inner_add_left]))
    (fun c x v ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i <;> simp [real_inner_smul_left]))).toContinuousBilinearMap

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scale_jet {k : ℕ} {S : Set X} {f : X → E} {B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : JetBound k S f B) (a : ℝ) :
    JetBound k S (fun x ↦ a • f x) (|a| * B) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.nonneg,hf.smooth.const_smul a,?_⟩
  intro i hi x hx
  change ‖iteratedFDerivWithin ℝ i (a • f) S x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hf.smooth x hx).of_le (by simp)) hS hx,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.bound i hi x hx) (abs_nonneg _)

def normalFactor (k : ℕ) : ℝ := ‖projectNormal‖*(2:ℝ)^k

theorem normalFactor_nonneg (k : ℕ) : 0 ≤ normalFactor k := by unfold normalFactor; positivity

theorem normal_increment {k : ℕ} {S : Set X} {G₀ G₁ : X → Geometry} {u₀ u₁ : X → ℝ³}
    {M A B D : ℝ} (hS : UniqueDiffOn ℝ S) (hA : A ≤ 1) (hG₀ : JetBound k S G₀ M)
    (hGd : JetBound k S (G₁-G₀) (M*A)) (hu₀ : JetBound k S u₀ B)
    (hud : JetBound k S (u₁-u₀) D) :
    JetBound k S (fun x ↦ projectNormal (G₁ x) (u₁ x)-projectNormal (G₀ x) (u₀ x))
      (normalFactor k *(2*M*D + M*A*B)) := by
  have hM := hG₀.nonneg
  have hG₁ : JetBound k S G₁ (2*M) := by
    refine ((hGd.add hG₀ hS).congr (fun x _ ↦ ?_)).mono ?_
    · simp only [Pi.sub_apply,sub_add_cancel]
    · linarith only [mul_le_of_le_one_right hM hA]
  have h₁ := hG₁.bilinear projectNormal hud hS
  have h₂ := hGd.bilinear projectNormal hu₀ hS
  refine (((h₁.add h₂ hS).mono (le_of_eq (by unfold normalFactor; ring))).congr ?_)
  intro x _
  simp only [Pi.sub_apply,map_sub,sub_apply]
  abel

def phaseFactor (k : ℕ) (M : ℝ) : ℝ :=
  normalFactor k * (2*M*((2:ℝ)^k * compositionBound k (M+M)*M) + M*compositionBound k M)

theorem phaseFactor_nonneg (k : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ phaseFactor k M := by
  unfold phaseFactor compositionBound
  have := normalFactor_nonneg k
  positivity

theorem phase_normal_increment {T M A B : ℝ} (hT : 0 < T) (hA : A ≤ 1) (hB : 0 ≤ B)
    {k : ℕ} {G₀ G₁ : ℝ × ℝ → Geometry} {β : ℝ³ → ℝ → ℝ}
    (hG₀ : JetBound k (Slab T) G₀ M) (hGd : JetBound k (Slab T) (G₁-G₀) (M*A))
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ Icc 0 T))
    (hβb : ∀ i, 1 ≤ i → i ≤ k+2 → ∀ x ∈ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ i (uncurry β) (univ ×ˢ Icc 0 T) x‖ ≤ B) :
    JetBound k (Slab T)
      (fun x ↦ projectNormal (G₁ x) (gradient (β · x.2) (G₁ x).1) -
        projectNormal (G₀ x) (gradient (β · x.2) (G₀ x).1)) (phaseFactor k M * B * A) := by
  have hK := uniqueDiffOn_Icc hT
  have hS := unique hT
  let p (x : ℝ × ℝ) := (G₀ x).1
  let d (x : ℝ × ℝ) := (G₁ x).1 - (G₀ x).1
  let P := ChartForcing.phaseGradient β (Icc 0 T)
  let u₀ (x : ℝ × ℝ) := gradient (β · x.2) (G₀ x).1
  let u₁ (x : ℝ × ℝ) := gradient (β · x.2) (G₁ x).1
  have hP : JetBound (k+1) (phaseDomain (Icc 0 T)) P B := phaseGradient_jet hK hB hβ hβb
  have hp : JetBound k (Slab T) p M := jet_clm hS hG₀ (fst ℝ ..) (ContinuousLinearMap.norm_fst_le ..)
  have hd : JetBound k (Slab T) d (M*A) :=
    jet_clm hS hGd (fst ℝ ..) (ContinuousLinearMap.norm_fst_le ..)
  have h₀ : JetBound k (Slab T) u₀ (compositionBound k M*B) :=
    (phaseComposition hK (hP.of_le_order (by omega : k ≤ k+1)) hp).congr
      (fun x hx ↦ (phaseGradient_eval hβ (G₀ x).1 hx.2).symm)
  have h₁ : JetBound k (Slab T) (u₁-u₀)
      (((2:ℝ)^k * compositionBound k (M+M)*M)*B*A) := by
    refine (phaseGradient_increment (convex_Icc 0 T) hK hA hP hp hd hG₀.nonneg).congr ?_
    intro x hx
    change gradient (β · x.2) (G₁ x).1 - gradient (β · x.2) (G₀ x).1 =
      P ((G₀ x).1 + ((G₁ x).1 - (G₀ x).1),x.2) - P ((G₀ x).1,x.2)
    dsimp only [P]
    rw [add_sub_cancel,phaseGradient_eval hβ _ hx.2,phaseGradient_eval hβ _ hx.2]
  exact (normal_increment hS hA hG₀ hGd h₀ h₁).mono (le_of_eq (by unfold phaseFactor; ring))

theorem inv_log_mem {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/3) :
    |Real.log ε|⁻¹ ∈ Icc (0:ℝ) 1 := by
  have he : ε ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    apply hε'.trans
    rw [one_div]
    exact (inv_le_inv₀ (by norm_num : (0:ℝ) < 3) (Real.exp_pos 1)).mpr Real.exp_one_lt_three.le
  have hl := (Real.log_le_log hε he).trans_eq (Real.log_exp (-1))
  have hl' : 1 ≤ |Real.log ε| := by
    simpa only [neg_neg] using (neg_le_neg hl).trans (neg_le_abs (Real.log ε))
  exact ⟨by positivity,inv_le_one_of_one_le₀ hl'⟩

end GPFilament.DefectIncrement
