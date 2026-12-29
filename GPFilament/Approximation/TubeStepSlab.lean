/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepOuter
public import GPFilament.Approximation.WaveResidualSetup
public import GPFilament.Approximation.ChartForcingGradient

/-! # Slab jets and the change between physical and fast time -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def slabProject (A : P →L[ℝ] ℝ) : (ℝ³ × P) →L[ℝ] ℝ³ × ℝ :=
  (fst ℝ ℝ³ P).prod (A.comp (snd ℝ ℝ³ P))

theorem slabProject_norm (A : P →L[ℝ] ℝ) (hA : ‖A‖ ≤ 1) :
    ‖slabProject A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change max ‖x.1‖ ‖A x.2‖ ≤ 1*‖x‖
  rw [one_mul]
  exact max_le (norm_fst_le x) ((A.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (norm_snd_le x)))

theorem slab_smooth {T : ℝ} {K : Set P} {F : ℝ³ → ℝ → E}
    {A : P →L[ℝ] ℝ} (hm : MapsTo A K (Icc 0 T))
    (hf : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry fun x v ↦ F x (A v)) (univ ×ˢ K) :=
  hf.comp (slabProject A).contDiff.contDiffOn (fun _ hz ↦ ⟨hz.1,hm hz.2⟩)

theorem slab_derivative {T : ℝ} {K : Set P} {F : ℝ³ → ℝ → E}
    {A : P →L[ℝ] ℝ} (hA : ‖A‖ ≤ 1) (hm : MapsTo A K (Icc 0 T))
    (hT : 0 < T) (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T))
    (n : ℕ) {z : ℝ³ × P} (hz : z ∈ univ ×ˢ K) :
    ‖iteratedFDerivWithin ℝ n (uncurry fun x v ↦ F x (A v)) (univ ×ˢ K) z‖ ≤
      ‖iteratedFDerivWithin ℝ n (uncurry F) (univ ×ˢ Icc 0 T) (z.1,A z.2)‖ := by
  let L := slabProject A
  have H := affine_iterated_bound (n := n) L.toContinuousAffineMap
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (uniqueDiffOn_univ.prod hK)
    (fun p hp ↦ ⟨hp.1,hm hp.2⟩) hz (hf.of_le (by simp))
  exact H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (slabProject_norm A hA)))

theorem rescale_rate {ε c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (he : c = ε*|Real.log ε|/Real.sqrt 2) {F : ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T))
    (x : ℝ³) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    fastDeriv ε (c*T) (fun x t ↦ F x (t/c)) x (c*τ) = slabRate T F x τ := by
  have hcomp (t : ℝ) : c*t/c = t := by field_simp [hc.ne']
  have hsm : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × Unit) ↦ F x (c*p.1/c))
       (univ ×ˢ tubeTimes T) := by
    have H := slab_smooth (F := F)
      (A := fst ℝ ℝ Unit) (fun p (hp : p ∈ tubeTimes T) ↦ hp.1) hF
    exact H.congr (fun z hz ↦ congrArg (F z.1) (hcomp z.2.1))
  rw [← WaveResidual.fastMap_eq (P := Unit) he hc hT uniqueDiffOn_univ
    (f := fun _ x t ↦ F x (t/c)) hsm (p := (τ,())) ⟨hτ,mem_univ _⟩ x]
  simp only [hcomp,fastMap]
  let J (t : ℝ) : ℝ³ × (ℝ × Unit) := (x,(t,()))
  have hJ : HasDerivWithinAt J (0,(1,0)) (Icc 0 T) τ :=
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).hasDerivWithinAt
  have hmap : MapsTo J (Icc 0 T) (univ ×ˢ tubeTimes T) :=
    fun _ ht ↦ ⟨mem_univ _,ht,mem_univ _⟩
  have hsm' : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × Unit) ↦ F x p.1) (univ ×ˢ tubeTimes T) := by
    exact slab_smooth (A := fst ℝ ℝ Unit) (K := tubeTimes T) (fun _ hp ↦ hp.1) hF
  have hd := (hsm'.differentiableOn (by simp) _ (hmap hτ)).hasFDerivWithinAt
  exact ((hd.comp_hasDerivWithinAt τ hJ hmap).derivWithin (uniqueDiffOn_Icc hT _ hτ)).symm

theorem axis_symbol (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T B : ℝ} {γ : ℝ → ℝ × Unit → ℝ³} {F : ℝ³ → ℝ → ℝ},
      0 < T → IsBoundedFamily n M (tubeTimes T) γ →
      ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) → HasSlabBound T n B F →
      IsSymbol n (C*B) 0 (uSet (tubeTimes T)) univ (fun v _ ↦ F (γ v.1 v.2) v.2.1) := by
  obtain ⟨J,hJ,hJet⟩ := boundedFamily_jetBound (H := ℝ × Unit) (E := ℝ³) n M
  refine ⟨ChartForcing.compositionBound n J,by unfold ChartForcing.compositionBound; positivity,?_⟩
  intro T B γ F hT hγ hF hB
  let A := fst ℝ ℝ Unit
  have hm : MapsTo A (tubeTimes T) (Icc 0 T) := fun _ h ↦ h.1
  have hD : JetBound n ((univ : Set ℝ³) ×ˢ tubeTimes T)
      (uncurry fun x p ↦ F x p.1) B :=
    ⟨hB.1,slab_smooth hm hF,fun j hj z hz ↦
      (slab_derivative (A := A) (norm_fst_le _ _ _) hm hT (time_unique hT) hF j hz).trans
        (hB.2 j hj _ _ hz.2.1)⟩
  exact frozen_symbol (uniqueDiffOn_univ.prod (time_unique hT)) isOpen_univ
    (ChartForcing.phaseComposition (time_unique hT) hD (hJet hγ))

end GPFilament.TubeStep
