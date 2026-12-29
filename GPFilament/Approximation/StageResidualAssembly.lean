/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualWave
public import GPFilament.Approximation.StageResidualNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Square majorants for the normalized core and exterior residual -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageResidual

open FarSource PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

/-- A square majorant for the finitely many complex jets at each time. -/
def ComplexSquare (T : ℝ) (n : ℕ) (B : ℝ) (f : P → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f (slab T) ∧ 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∃ a : ℝ³ → ℝ,
    Integrable (fun x ↦ a x ^ 2) ∧ (∫ x, a x ^ 2) ≤ B^2 ∧
    ∀ k ≤ n, ∀ x, ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ a x

theorem ComplexSquare.mono_order {T : ℝ} {m n : ℕ} {B : ℝ} {f : P → ℂ}
    (h : ComplexSquare T m B f) (hn : n ≤ m) : ComplexSquare T n B f := by
  refine ⟨h.1,h.2.1,fun t ht ↦ ?_⟩
  obtain ⟨a,ha,hA,hh⟩ := h.2.2 t ht
  exact ⟨a,ha,hA,fun k hk x ↦ hh k (hk.trans hn) x⟩

private theorem ComplexSquare.congr {T : ℝ} {n : ℕ} {B : ℝ} {f g : P → ℂ}
    (h : ComplexSquare T n B f) (he : EqOn g f (slab T)) : ComplexSquare T n B g := by
  refine ⟨h.1.congr he,h.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := h.2.2 t ht
  refine ⟨a,ha,hA,fun k hk x ↦ ?_⟩
  rw [he.iteratedFDerivWithin k ⟨mem_univ _,ht⟩]
  exact hh k hk x

private theorem ComplexSquare.add {T : ℝ} {n : ℕ} {B D : ℝ} {f g : P → ℂ} (hT : 0 < T)
    (hf : ComplexSquare T n B f) (hg : ComplexSquare T n D g) :
    ComplexSquare T n (2*(B+D)) (f+g) := by
  refine ⟨hf.1.add hg.1,by positivity [hf.2.1,hg.2.1],?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := hf.2.2 t ht
  obtain ⟨b,hb,hB,hb'⟩ := hg.2.2 t ht
  have ha₀ (x) := (norm_nonneg _).trans (hh 0 (Nat.zero_le n) x)
  have hb₀ (x) := (norm_nonneg _).trans (hb' 0 (Nat.zero_le n) x)
  have hma : AEStronglyMeasurable a :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (ha₀ x))
  have hmb : AEStronglyMeasurable b :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (hb₀ x))
  have hmaj (x : ℝ³) : (a x+b x)^2 ≤ 2*(a x^2+b x^2) := by nlinarith only [sq_nonneg (a x-b x)]
  have hi := (ha.add hb).const_mul 2
  have hab := hi.mono' ((hma.add hmb).pow 2) (.of_forall fun x ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hmaj x))
  refine ⟨fun x ↦ a x+b x,hab,?_,?_⟩
  · have H := integral_mono hab hi hmaj
    rw [integral_const_mul] at H
    change _ ≤ 2*∫ x, a x^2+b x^2 at H
    rw [integral_add ha hb] at H
    exact H.trans (by nlinarith only [hA,hB,sq_nonneg B,sq_nonneg D,mul_nonneg hf.2.1 hg.2.1])
  · intro k hk x
    have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    rw [iteratedFDerivWithin_add_apply ((hf.1 _ hp).of_le (by simp))
      ((hg.1 _ hp).of_le (by simp)) (Wave.slab_uniqueDiff hT) hp]
    exact (norm_add_le ..).trans (add_le_add (hh k hk x) (hb' k hk x))

private theorem ComplexSquare.of_real {T : ℝ} {n : ℕ} {B : ℝ} {f : Field}
    (hT : 0 < T) (h : Square T n B f) (L : ℝ →L[ℝ] ℂ) :
    ComplexSquare T n (‖L‖*B) (L ∘ uncurry f) := by
  refine ⟨L.contDiff.comp_contDiffOn h.1,by positivity [h.2.1],?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := h.2.2 t ht
  refine ⟨fun x ↦ ‖L‖*a x,by simpa only [mul_pow] using ha.const_mul (‖L‖^2),?_,?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  · intro k hk x
    have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    exact (L.norm_iteratedFDerivWithin_comp_left (h.1 _ hp) (Wave.slab_uniqueDiff hT) hp
      (by simp : (k : ℕ∞ω) ≤ ∞)).trans (mul_le_mul_of_nonneg_left (hh k hk x) (by positivity))

private theorem ComplexSquare.mul {T : ℝ} {n : ℕ} {B D : ℝ} {f g : P → ℂ}
    (hT : 0 < T) (hf : JetBound n (slab T) f B) (hg : ComplexSquare T n D g) :
    ComplexSquare T n (‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^n*B*D) (f*g) := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let C := ‖L‖*(2:ℝ)^n*B
  have hC : 0 ≤ C := by dsimp [C]; positivity [hf.nonneg]
  refine ⟨hf.smooth.mul hg.1,mul_nonneg hC hg.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,hA,hh⟩ := hg.2.2 t ht
  refine ⟨fun x ↦ C*a x,by simpa only [mul_pow] using ha.const_mul (C^2),?_,?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    simpa only [C,L,mul_pow] using mul_le_mul_of_nonneg_left hA (sq_nonneg C)
  · intro k hk x
    have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
    have h := bilinear_iterated_bound L (Wave.slab_uniqueDiff hT) hp
      (hf.smooth.of_le (by simp)) (hg.1.of_le (by simp)) hf.nonneg ((norm_nonneg _).trans (hh 0 (Nat.zero_le _) x))
      (fun j hj ↦ hf.bound j (hj.trans hk) _ hp) (fun j hj ↦ hh j (hj.trans hk) x) (N := k)
    refine h.trans ?_
    dsimp [C]
    have ha₀ : 0 ≤ a x := (norm_nonneg _).trans (hh 0 (Nat.zero_le n) x)
    have hb₀ := hf.nonneg
    have hpow : (2:ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) hk
    gcongr

/-- Combine the compact core with the two square-integrable components of the cut exterior. -/
theorem assemble_square {T : ℝ} (hT : 0 < T) {n : ℕ} {A B D₁ D₂ : ℝ} {f U E : P → ℂ} {H₁ H₂ : Field}
    (hCore : ComplexSquare T n A E) (hU : JetBound n (slab T) U B)
    (h₁ : Square T n D₁ H₁) (h₂ : Square T n D₂ H₂)
    (hEq : EqOn f (fun p ↦ E p + Complex.I * U p * ((H₁ p.1 p.2 : ℂ) + Complex.I * (H₂ p.1 p.2 : ℂ))) (slab T)) :
    let D := 2*(‖Complex.ofRealCLM‖*D₁+‖(Complex.I • Complex.ofRealCLM)‖*D₂)
    ComplexSquare T n (2*(A+‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^n*B*D)) f := by
  let Li := Complex.I • Complex.ofRealCLM
  have hcut := (ComplexSquare.of_real hT h₁ Complex.ofRealCLM).add hT
    (ComplexSquare.of_real hT h₂ Li)
  have hUI : JetBound n (slab T) (fun p ↦ Complex.I * U p) B := by
    let L : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
    have hL : ‖L‖ ≤ 1 := by
      simpa only [L,norm_smul,Complex.norm_I,one_mul] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
    exact ((hU.clm L (Wave.slab_uniqueDiff hT)).mono
      (mul_le_of_le_one_left hU.nonneg hL)).congr (fun _ _ ↦ rfl)
  exact (hCore.add hT (ComplexSquare.mul hT hUI hcut)).congr hEq

/-- Spatial compression cancels the inverse spatial derivative costs. Fast time contributes at most one logarithmic factor per derivative. -/
theorem compressed_jet {ε c T B G : ℝ} (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T)
    (hG : 1 ≤ G) (hcG : c ≤ ε*G) (hB : 0 ≤ B) {n : ℕ} {f : P → ℂ}
    (hf : ContDiffOn ℝ ∞ f (slab (c*T)))
    (hb : ∀ k ≤ n, ∀ x τ, τ ∈ Icc 0 T →
      ‖iteratedFDerivWithin ℝ k f (slab (c*T)) (x,c*τ)‖ ≤ B/ε^k) :
    JetBound n (slab T) (fun p ↦ f (ε • p.1,c*p.2)) (B*G^n) := by
  let L : P →L[ℝ] P := (ε • fst ℝ ℝ³ ℝ).prod (c • snd ℝ ℝ³ ℝ)
  let A := L.toContinuousAffineMap
  have hm : MapsTo A (slab T) (slab (c*T)) := fun p hp ↦
    ⟨mem_univ _,FarResidual.mul_mem hc hp.2⟩
  have hL : ‖L‖ ≤ ε*G := by
    refine opNorm_le_bound _ (by positivity) fun q ↦ ?_
    change ‖(ε • q.1,c*q.2)‖ ≤ ε*G*‖q‖
    rw [Prod.norm_def,norm_smul,norm_mul,Real.norm_of_nonneg hε.le,Real.norm_of_nonneg hc.le]
    exact max_le
      (mul_le_mul (le_mul_of_one_le_right hε.le hG) (norm_fst_le q) (norm_nonneg _) (by positivity))
      (mul_le_mul hcG (norm_snd_le q) (norm_nonneg _) (by positivity))
  refine ⟨by positivity,hf.comp A.contDiff.contDiffOn hm,?_⟩
  intro k hk p hp
  have H := affine_iterated_bound A (Wave.slab_uniqueDiff (mul_pos hc hT)) (Wave.slab_uniqueDiff hT)
    hm hp (hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  rw [ContinuousLinearMap.toContinuousAffineMap_contLinear] at H
  exact H.trans ((mul_le_mul (hb k hk (ε • p.1) p.2 hp.2)
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity)).trans (by
      rw [mul_pow]
      calc
        _ = B*G^k := by field_simp [hε.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hk) hB))

/-- Uniform jets supported in a physical ball have a square majorant on compressed space. -/
theorem core_square_compressed {R : ℝ} :
    ∃ C ≥ 0, ∀ {ε T B : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (_hB : 0 ≤ B) {n : ℕ} {f : P → ℂ},
      JetBound n (slab T) f B →
      (∀ k ≤ n, ∀ x τ, τ ∈ Icc 0 T → R < ‖ε • x‖ →
        iteratedFDerivWithin ℝ k f (slab T) (x,τ) = 0) →
      ComplexSquare T n (C*ε⁻¹^2*B) f := by
  let a := (closedBall (0:ℝ³) R).indicator (fun _ ↦ (1:ℝ))
  have ha (x : ℝ³) : a x^2 = a x := by
    by_cases h : x ∈ closedBall (0:ℝ³) R <;> simp [a,h]
  have hi : Integrable a := by
    apply (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (C := (1:ℝ)) (ne_of_lt (isCompact_closedBall (0:ℝ³) R).measure_lt_top) (by simp)
  let C := Real.sqrt (∫ x, a x)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC₂ : C^2 = ∫ x, a x := Real.sq_sqrt (integral_nonneg (fun x ↦ by
    by_cases hx : x ∈ closedBall (0:ℝ³) R <;> simp [a,hx]))
  refine ⟨C,hC,?_⟩
  intro ε T B hε hε₁ hB n f hf hz
  have hi' : Integrable fun x ↦ a (ε • x) := hi.comp_smul hε.ne'
  have hJ : Integrable fun x ↦ (B*a (ε • x))^2 := by
    simpa only [mul_pow,ha] using hi'.const_mul (B^2)
  refine ⟨hf.smooth,by positivity,fun τ hτ ↦ ⟨fun x ↦ B*a (ε • x),hJ,?_,?_⟩⟩
  · simp_rw [mul_pow,ha,integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume a ε (hR := hε.le),finrank_euclideanSpace_fin,
      smul_eq_mul,← hC₂]
    have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
    have H : (ε^3)⁻¹ ≤ (ε⁻¹^2)^2 := by
      rw [← inv_pow,← pow_mul]
      exact pow_le_pow_right₀ hεinv (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H (sq_nonneg C)) (sq_nonneg B)]
  · intro k hk x
    by_cases h : ε • x ∈ closedBall (0:ℝ³) R
    · simpa only [a,indicator_of_mem h,one_mul,mul_one] using
        hf.bound k hk (x,τ) ⟨mem_univ _,hτ⟩
    · rw [hz k hk x τ hτ (lt_of_not_ge (fun hx ↦ h (mem_closedBall_zero_iff.mpr hx))),
        norm_zero]
      change 0 ≤ B*a (ε • x)
      simp [a,h]

end GPFilament.StageResidual
