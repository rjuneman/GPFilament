/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepSlab
public import GPFilament.Approximation.TubeStepEndpoints
public import GPFilament.Approximation.CurveStepBase

/-! # Stage bounds under restriction of derivative order and insertion of the wave -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Real

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slab_mono {T B : ℝ} {m n : ℕ} {f : ℝ³ → ℝ → ℝ}
    (h : HasSlabBound T m B f) (hn : n ≤ m) : HasSlabBound T n B f :=
  ⟨h.1,fun j hj ↦ h.2 j (hj.trans hn)⟩

theorem sobolev_order {T B : ℝ} {m n : ℕ} {f : ℝ³ → ℝ → ℝ}
    (h : HasSobolevBound T m B f) (hn : n ≤ m) : HasSobolevBound T n B f :=
  ⟨h.1,fun j hj ↦ h.2 j (hj.trans hn)⟩

theorem wave_order {T ε A B B' : ℝ} {m n : ℕ} {F H a b : ℝ³ → ℝ → ℝ}
    (h : IsOuterWave ε T m A B B' F H a b) (hn : n ≤ m) : IsOuterWave ε T n A B B' F H a b :=
  ⟨h.smooth,h.initial,h.wave,h.amplitude,slab_mono h.value hn,
    fun j ↦ ⟨slab_mono (h.gradient j).1 hn,sobolev_order (h.gradient j).2 hn⟩,
    ⟨slab_mono h.rate.1 hn,sobolev_order h.rate.2 hn⟩,
    ⟨slab_mono h.size.1 hn,sobolev_order h.size.2 hn⟩,
    ⟨slab_mono h.size_rate.1 hn,sobolev_order h.size_rate.2 hn⟩⟩

theorem stage_mono {w : ℝ → ℝ} {hw : IsVortexProfile w} {L r₀ ρ₀ ρ₁ G A : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {S : StageSetting} {m n : ℕ} {X : StageData}
    (h : IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X) (hn : n ≤ m) :
    IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S n G A X := by
  refine ⟨CurveStep.base_mono h.toIsStageBase hn,h.field,?_,?_⟩
  · rcases h.wave with ⟨he,ha,B,B',hB,hB₀,hB₁,hB',hB₀',hProd,hβ,hW⟩
    exact ⟨he,ha,B,B',hB,hB₀,hB₁,hB',hB₀',hProd,slab_mono hβ hn,wave_order hW hn⟩
  · rcases h.tube with ⟨Φ,βₐ,hPhase,hField,hχ,hR,A',h₀,h₁,h₂,hH⟩
    exact ⟨Φ,βₐ,⟨hPhase.1,fun k hk ↦ hPhase.2 k (hk.trans hn)⟩,hField,hχ,
      TubeComparison.field_mono hR hn le_rfl,A',h₀,h₁,h₂,hH.mono hn le_rfl⟩

set_option maxHeartbeats 1000000 in
theorem outer_ambient {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T B Dα Dβ : ℝ} {K : Set P} {A : P →L[ℝ] ℝ} {α β : ℝ³ → ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (hK : UniqueDiffOn ℝ K) (hA : ‖A‖ ≤ 1) (hm : MapsTo A K (Icc 0 T))
    (hα : ContDiffOn ℝ ∞ (uncurry α) (univ ×ˢ Icc 0 T))
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ Icc 0 T))
    (hα' : ∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (uncurry α) (univ ×ˢ Icc 0 T) z‖ ≤ Dα)
    (hβ' : HasSlabBound T (n+2) B β) (hB : B ≤ Dβ) :
    let F (x : ℝ³) (p : P) := Complex.I*α x (A p)-β x (A p)
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) ∧
    (∀ j ≤ n+1, ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
      ‖iteratedFDerivWithin ℝ j (uncurry fun x v ↦ (F x v).re) (univ ×ˢ K) z‖ ≤ B) ∧
    (∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
      ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ K) z‖ ≤ Dα+Dβ) := by
  intro F
  let V := (univ : Set ℝ³) ×ˢ K
  let a := uncurry fun x p ↦ α x (A p)
  let b := uncurry fun x p ↦ β x (A p)
  let I := Complex.I • Complex.ofRealCLM
  have ha : ContDiffOn ℝ ∞ a V := slab_smooth hm hα
  have hb : ContDiffOn ℝ ∞ b V := slab_smooth hm hβ
  have hV : UniqueDiffOn ℝ V := uniqueDiffOn_univ.prod hK
  have hI : ‖I‖ ≤ 1 := by simp [I,norm_smul]
  have hI' : ‖Complex.ofRealCLM‖ ≤ 1 := by simp
  have eF : uncurry F = (I ∘ a)-(Complex.ofRealCLM ∘ b) := rfl
  refine ⟨eF ▸ (I.contDiff.comp_contDiffOn ha).sub (Complex.ofRealCLM.contDiff.comp_contDiffOn hb),?_,?_⟩
  · have e : uncurry (fun x p ↦ (F x p).re) = -b := by
      funext z
      simp [F,b,uncurry,Complex.mul_re]
    rw [e]
    intro j hj z hz
    rw [iteratedFDerivWithin_neg_apply hV hz,norm_neg]
    exact (slab_derivative hA hm hT hK hβ j hz).trans (hβ'.2 j (by omega) _ _ (hm hz.2))
  · intro j hj hj' z hz
    rw [eF,iteratedFDerivWithin_sub_apply ((I.contDiff.comp_contDiffOn ha z hz).of_le (by simp))
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hb z hz).of_le (by simp)) hV hz]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (I.norm_iteratedFDerivWithin_comp_left (ha z hz) hV hz (by simp)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hI).trans
          ((slab_derivative hA hm hT hK hα j hz).trans (hα' j hj hj' _ ⟨mem_univ _,hm hz.2⟩)))
    · exact (Complex.ofRealCLM.norm_iteratedFDerivWithin_comp_left (hb z hz) hV hz (by simp)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hI').trans
          ((slab_derivative hA hm hT hK hβ j hz).trans ((hβ'.2 j hj' _ _ (hm hz.2)).trans hB)))

theorem stage_outer_ambient {w : ℝ → ℝ} {L r₀ ρ₁ G A B β₀ : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {S : StageSetting} {X : StageData} {n N : ℕ} {F H : ℝ³ → ℝ → ℝ}
    (hT : 0 < S.T) (hε : 0 < S.ε) (hG : 1 ≤ G)
    (hA : A ≤ S.ε^(5/4:ℝ)) (hβ₀ : β₀ ≤ S.ε^2*G) (hBε : B ≤ S.ε^2*G)
    (hm : n+2 ≤ N) (hX : IsStageBase w L r₀ ρ₁ 𝔾 b S N G A X)
    (hβ : HasSlabBound S.T N β₀ X.β) (hW : IsOuterWave S.ε S.T N A B (S.ε*A*G) F H X.a X.b) :
    let V := (univ : Set ℝ³) ×ˢ Icc 0 S.T
    HasSlabBound S.T (n+2) (2*S.ε^2*G) (X.β+X.b) ∧
    (∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ V,
      ‖iteratedFDerivWithin ℝ j (uncurry X.α) V z‖ ≤ S.ε^(5/4:ℝ)*G) ∧
    (∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ V,
      ‖iteratedFDerivWithin ℝ j (uncurry (X.α+X.a)) V z‖ ≤ 2*S.ε^(5/4:ℝ)*G) := by
  intro V
  have hv : UniqueDiffOn ℝ V := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hα (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n+2) (z : ℝ³ × ℝ) (hz : z ∈ V) :=
    hX.outer.2 j hj (hj'.trans hm) z hz
  refine ⟨⟨by positivity,?_⟩,hα,?_⟩
  · intro j hj x t ht
    have hz : (x,t) ∈ V := ⟨mem_univ _,ht⟩
    change ‖iteratedFDerivWithin ℝ j (uncurry X.β+uncurry X.b) V (x,t)‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hX.outer.1.2 _ hz).of_le (by simp))
      ((hW.smooth.2 _ hz).of_le (by simp)) hv hz]
    exact (norm_add_le _ _).trans (by
      linarith [hβ.2 j (hj.trans hm) x t ht,hW.size.1.2 j (hj.trans hm) x t ht])
  · intro j hj hj' z hz
    change ‖iteratedFDerivWithin ℝ j (uncurry X.α+uncurry X.a) V z‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hX.outer.1.1 _ hz).of_le (by simp))
      ((hW.smooth.1 _ hz).of_le (by simp)) hv hz]
    exact (norm_add_le _ _).trans (by
      linarith [hα j hj hj' z hz,hW.value.2 j (hj'.trans hm) z.1 z.2 hz.2,
        hA.trans (le_mul_of_one_le_right (Real.rpow_nonneg hε.le _) hG)])

end GPFilament.TubeStep
