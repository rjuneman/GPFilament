/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseNormal
public import GPFilament.Phase.Quantitative

/-! # The transverse symbol in a bounded normal frame -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.RelativePhase

open PhaseKernel NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def frameRead : (ℝ³ × ℝ³) →L[ℝ] (ℝ³ →L[ℝ] ℝ²) :=
  (show (ℝ³ × ℝ³) →ₗ[ℝ] (ℝ³ →L[ℝ] ℝ²) from
    { toFun := fun w ↦ readComponents w.1 w.2
      map_add' := by
        intro a b
        ext w i
        fin_cases i <;> simp [readComponents_apply,inner_add_right]
      map_smul' := by
        intro a b
        ext w i
        fin_cases i <;> simp [readComponents_apply,real_inner_smul_right] }).toContinuousLinearMap

theorem frameRead_apply (w : ℝ³ × ℝ³) : frameRead w = readComponents w.1 w.2 := rfl

def readBound (N : ℕ) (M : ℕ → ℝ) (C : ℝ) : ℝ :=
  (2:ℝ)^N * (‖frameRead‖ * ∑ j ∈ Finset.range (N+1), |M j|) * max C 0

set_option backward.isDefEq.respectTransparency false in
theorem read_symbol {N : ℕ} {C ρ : ℝ} {a : ℤ} {b : ℕ}
    {M : ℕ → ℝ} {K : Set P} {e₁ e₂ : ℝ → P → ℝ³}
    (hu : UniqueDiffOn ℝ K) (h₁ : IsBoundedFamily N M K e₁) (h₂ : IsBoundedFamily N M K e₂)
    {f : ℝ → P → ℝ² → ℝ³} (hf : IsTubeSymbol N C ρ a b K f) :
    IsTubeSymbol N (readBound N M C) ρ a b K
      (fun s v z ↦ readComponents (e₁ s v) (e₂ s v) (f s v z)) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := puncturedDisc ρ
  let A (p : ℝ × P) := frameRead (e₁ p.1 p.2,e₂ p.1 p.2)
  let W := ∑ j ∈ Finset.range (N+1), |M j|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have huS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have he {e : ℝ → P → ℝ³} (h : IsBoundedFamily N M K e) : JetBound N S (uncurry e) W :=
    ⟨hW,h.smooth,fun j hj p hp ↦ ((h.bound j hj p hp).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (M j)) (Finset.mem_range.mpr (by omega)))⟩
  have hA : JetBound N S A (‖frameRead‖*W) := by
    change JetBound N S (frameRead ∘ fun p ↦ (uncurry e₁ p, uncurry e₂ p)) _
    simpa only [max_self] using ((he h₁).pair (he h₂) huS).clm frameRead huS
  have hV : IsOpen V := puncturedDisc_open ρ
  let T (k : ℕ) : (ℝ³ →L[ℝ] ℝ²) →ₗ[ℝ] (ℝ² [×k]→L[ℝ] ℝ³) →ₗ[ℝ] (ℝ² [×k]→L[ℝ] ℝ²) :=
    { toFun := fun a ↦ (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin k ↦ ℝ²) ℝ³ ℝ² a).toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hT (k : ℕ) (a : ℝ³ →L[ℝ] ℝ²) (w : ℝ² [×k]→L[ℝ] ℝ³) :
      ‖T k a w‖ ≤ 1 * ‖a‖ * ‖w‖ := by
    rw [one_mul]
    change ‖a.compContinuousMultilinearMap w‖ ≤ _
    exact a.norm_compContinuousMultilinearMap_le w
  let D (k : ℕ) := LinearMap.mkContinuous₂ (T k) 1 (hT k)
  constructor
  · have hm : MapsTo (Prod.fst : (ℝ × P) × ℝ² → ℝ × P) (S ×ˢ V) S := fun _ h ↦ h.1
    exact (hA.smooth.comp contDiff_fst.contDiffOn hm).clm_apply hf.smooth
  intro n k hnk s v hv z hz hzρ
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hzV : z ∈ V := ⟨hz,hzρ⟩
  let F (p : ℝ × P) := iteratedFDeriv ℝ k (f p.1 p.2) z
  have hF : ContDiffOn ℝ ∞ F S := partial_iterated_smooth huS hV hzV hf.smooth k
  have hEq : EqOn
      (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (fun y ↦ readComponents (e₁ p.1 p.2) (e₂ p.1 p.2) (f p.1 p.2 y)) z)
      (fun p ↦ D k (A p) (F p)) S := by
    intro p hp
    have hc : ContDiffOn ℝ ∞ (f p.1 p.2) V :=
      hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy ↦ ⟨hp,hy⟩)
    have hc' := (hc z hzV).contDiffAt (hV.mem_nhds hzV)
    exact (A p).iteratedFDeriv_comp_left hc' (by simp : (k : ℕ∞ω) ≤ ∞)
  rw [hEq.iteratedFDerivWithin n hp]
  let w := ‖z‖ ^ (a-k) * (1+|Real.log ‖z‖|)^b
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hh (j : ℕ) (hj : j ≤ n) : ‖iteratedFDerivWithin ℝ j F S (s,v)‖ ≤ max C 0*w := by
    have hb := hf.bound j k (by omega) s v hv z hz hzρ
    exact hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  have HI := bilinear_iterated_bound (D k) huS hp (hA.smooth.of_le (by simp)) (hF.of_le (by simp))
    hA.nonneg (mul_nonneg (le_max_right _ _) hw) (fun j hj ↦ hA.bound j (by omega) _ hp) hh
  have hk : ‖D k‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have hpow : (2:ℝ)^n ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ ‖D k‖ * (2:ℝ)^n * (‖frameRead‖*W) * (max C 0*w) := HI
    _ ≤ 1 * (2:ℝ)^N * (‖frameRead‖*W) * (max C 0*w) := by gcongr
    _ = _ := by dsimp [readBound,W,w]; ring

end GPFilament.RelativePhase

end
