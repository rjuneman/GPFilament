/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepCoordinates
public import GPFilament.Approximation.WaveResidualPhaseJets

/-! # Bounds for the outer factor composed with a family of tube maps -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual TransferSymbol PullbackSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1500000 in
theorem outer_symbol {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε R B D : ℝ} {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ : ℝ → P → ℝ³} {F : ℝ³ → P → ℂ},
      Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → ε*R ≤ 1 → 0 ≤ B → 0 ≤ D →
      IsTubeFamily L (n+3) M m K lam γ e₁ e₂ →
      ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) →
      (∀ j ≤ n+1, ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (uncurry fun x v ↦ (F x v).re) (univ ×ˢ K) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ K) z‖ ≤ D) →
      let μ := WaveResidual.pulled ε γ e₁ e₂ F
      Smooth K (ball 0 R) μ ∧ IsSymbol n (C*B) 0 (uSet K) (ball 0 R) (fun v y ↦ (μ v y).re) ∧
      (∀ j, IsSymbol n (C*ε*D) 0 (uSet K) (ball 0 R) (normalDeriv j μ)) ∧
      IsSymbol n (C*D) 0 (uSet K) (ball 0 R) (alongDeriv μ) ∧
      (∀ u, ‖u‖ ≤ 1 → IsSymbol n (C*D) 0 (uSet K) (ball 0 R) (paramDeriv K u μ)) := by
  obtain ⟨C₀,hRe⟩ := pullback_symbol (P := P) (E := ℝ) hL hm M n
  obtain ⟨J,hJ,hTube⟩ := tubeMap_jet (P := P) (n+3) M (d := 1) le_rfl
  let W := max 1 J
  let C := max 1 (max C₀ (2^n * (n+2).factorial * W^(n+2)))
  have hW : 1 ≤ W := le_max_left _ _
  refine ⟨C,le_max_left _ _,?_⟩
  intro ε R B D K lam γ e₁ e₂ F hK hKu hε hε₁ hdR hB hD hf hF hFRe hFD μ
  let Q := ℝ × P
  let S := uSet K
  let P₀ := S ×ˢ ball (0:ℝ²) 1
  let P₁ := (univ : Set ℝ³) ×ˢ K
  let A : Q × ℝ² →L[ℝ] (ℝ × ℝ²) × P :=
    ((((fst ℝ ℝ P).comp (fst ℝ Q ℝ²)).prod (snd ℝ Q ℝ²))).prod
      ((snd ℝ ℝ P).comp (fst ℝ Q ℝ²))
  have hA : ‖A‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change max (max ‖x.1.1‖ ‖x.2‖) ‖x.1.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact max_le (max_le ((norm_fst_le x.1).trans (norm_fst_le x)) (norm_snd_le x))
      ((norm_snd_le x.1).trans (norm_fst_le x))
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hP₀ : UniqueDiffOn ℝ P₀ := hS.prod isOpen_ball.uniqueDiffOn
  have hP₁ : UniqueDiffOn ℝ P₁ := uniqueDiffOn_univ.prod hKu
  have hAmap : MapsTo A P₀ (tubeDomain 1 ×ˢ K) := fun _ hx ↦ ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
  have hTube' := (hTube hKu hf).affine A.toContinuousAffineMap
    ((isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hKu) hP₀ hAmap hA
  let pr := (snd ℝ ℝ P).comp (fst ℝ Q ℝ²)
  let H (z : Q × ℝ²) := (tubeMap γ e₁ e₂ (A z),pr z)
  have hH : ContDiffOn ℝ ∞ H P₀ := hTube'.smooth.prodMk pr.contDiff.contDiffOn
  have hmH : MapsTo H P₀ P₁ := fun _ hx ↦ ⟨mem_univ _,hx.1.2⟩
  have hHjet (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n+2) (z : Q × ℝ²) (hz : z ∈ P₀) :
      ‖iteratedFDerivWithin ℝ i H P₀ z‖ ≤ W^i := by
    change ‖iteratedFDerivWithin ℝ i (fun x ↦ ((tubeMap γ e₁ e₂ ∘ ⇑A.toContinuousAffineMap) x,pr x)) P₀ z‖ ≤ _
    rw [iteratedFDerivWithin_prodMk (hTube'.smooth z hz) (pr.contDiff.contDiffOn z hz) hP₀ hz
      (by simp : (i:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
    refine max_le ((hTube'.bound i (by omega) z hz).trans
      ((le_max_right _ _).trans (le_self_pow₀ hW (by omega)))) ?_
    have hp : ‖pr‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      exact (norm_snd_le x.1).trans (norm_fst_le x)
    refine le_trans ?_ (one_le_pow₀ hW)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [← norm_iteratedFDerivWithin_fderivWithin hP₀ hz]
    have hpr : EqOn (fderivWithin ℝ pr P₀) (fun _ ↦ pr) P₀ :=
      fun x hx ↦ pr.hasFDerivWithinAt.fderivWithin (hP₀ x hx)
    rw [hpr.iteratedFDerivWithin j hz]
    by_cases hj : j = 0
    · subst j
      rw [norm_iteratedFDerivWithin_zero]
      exact hp
    · simp [iteratedFDerivWithin_const_of_ne hj]
  let g := uncurry F ∘ H
  have hg : ContDiffOn ℝ ∞ g P₀ := hF.comp hH hmH
  let D₀ := fderivWithin ℝ g P₀
  let N := (n+2).factorial * W^(n+2)
  have hD₀ : JetBound (n+1) P₀ D₀ (N*D) := by
    refine ⟨by positivity,hg.fderivWithin hP₀ (by simp),?_⟩
    intro i hi z hz
    change ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g P₀) P₀ z‖ ≤ _
    rw [norm_iteratedFDerivWithin_fderivWithin hP₀ hz]
    let F₀ := uncurry F - fun _ ↦ uncurry F (H z)
    have hF₀ : ContDiffOn ℝ ∞ F₀ P₁ := hF.sub contDiffOn_const
    have H₀ := norm_iteratedFDerivWithin_comp_le (n := i+1) hF₀ hH (by simp : (↑(i+1):ℕ∞ω) ≤ ∞)
      hP₁ hP₀ hmH hz (C := D) (D := W)
      (fun j hj ↦ by
        by_cases hjz : j = 0
        · subst j
          simpa [F₀,norm_iteratedFDerivWithin_zero] using hD
        · have e : iteratedFDerivWithin ℝ j F₀ P₁ (H z) =
              iteratedFDerivWithin ℝ j (uncurry F) P₁ (H z) := by
            exact iteratedFDerivWithin_sub_const_apply (show 1 ≤ j by omega) hP₁ (hmH hz) _
          rw [e]
          exact hFD j (by omega) (by omega) _ (hmH hz))
      (fun j hj hj' ↦ hHjet j hj (by omega) z hz)
    change ‖iteratedFDerivWithin ℝ (i+1) (g - fun _ ↦ uncurry F (H z)) P₀ z‖ ≤ _ at H₀
    have e : iteratedFDerivWithin ℝ (i+1) (g - fun _ ↦ uncurry F (H z)) P₀ z =
        iteratedFDerivWithin ℝ (i+1) g P₀ z := by
      exact iteratedFDerivWithin_sub_const_apply (show 1 ≤ i+1 by omega) hP₀ hz _
    rw [e] at H₀
    refine H₀.trans ?_
    dsimp [N]
    rw [mul_right_comm _ D]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast Nat.factorial_le (show i+1 ≤ n+2 by omega))
        (pow_le_pow_right₀ hW (by omega : i+1 ≤ n+2)) (by positivity) (by positivity)) hD
  have hμ : Smooth K (ball 0 R) μ := by
    let B₀ (x : Q × ℝ²) := (x.1,ε • x.2)
    have hB₀ : ContDiff ℝ ∞ B₀ := by unfold B₀; fun_prop
    have hMap : MapsTo B₀ (S ×ˢ ball 0 R) P₀ := by
      intro x hx
      refine ⟨hx.1,mem_ball_zero_iff.mpr ?_⟩
      rw [norm_smul,Real.norm_of_nonneg hε.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.2) hε).trans_le hdR
    exact hg.comp hB₀.contDiffOn hMap
  have hμre := (hRe (F := fun x v ↦ (F x v).re) hK hKu le_rfl hε hε₁ hdR hf (Complex.reCLM.contDiff.comp_contDiffOn hF)
    (fun j hj _ v hv _ _ ↦ hFRe j hj _ ⟨mem_univ _,hv⟩)).1
  have hEval {u : Q × ℝ²} (hu : ‖u‖ ≤ 1) :
      IsSymbol n (C*D) 0 S (ball 0 R) (fun v y ↦ D₀ (v,ε • y) u) := by
    let E := ContinuousLinearMap.apply ℝ ℂ u
    have hE : ‖E‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun f ↦ ?_
      change ‖f u‖ ≤ _
      rw [one_mul]
      exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
    have hJet := MotionTaylor.jet_clm hP₀ hD₀ E hE
    have H := (rescale_symbols (k := n) (convex_univ.prod hK) hS le_rfl hε hε₁ hdR hJet).1
    refine H.mono le_rfl ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show 2^n*N ≤ C from (by
      unfold C N
      rw [← mul_assoc]
      exact (le_max_right C₀ _).trans (le_max_right 1 _))) hD
  have hAt (v : Q) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ ball 0 R) :
      (v,ε • y) ∈ P₀ := by
    refine ⟨hv,mem_ball_zero_iff.mpr ?_⟩
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε).trans_le hdR
  -- The three coordinate directions are evaluated on a single unscaled differential.
  have hAlong (v : Q) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ ball 0 R) :
      alongDeriv μ v y = D₀ (v,ε • y) ((1,0),0) := by
    let I (s : ℝ) := ((s,v.2),ε • y)
    have hI : HasDerivWithinAt I ((1,0),0) univ v.1 :=
      ((hasDerivAt_id v.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _) |>.hasDerivWithinAt
    have hIm : MapsTo I univ P₀ := fun s _ ↦ hAt (s,v.2) ⟨mem_univ _,hv.2⟩ y hy
    exact (((hg _ (hAt v hv y hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt v.1 hI hIm |>.hasDerivAt (by simp)).deriv
  have hParam (u : P) (v : Q) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ ball 0 R) :
      paramDeriv K u μ v y = D₀ (v,ε • y) ((0,u),0) := by
    let I (p : P) := ((v.1,p),ε • y)
    let L : P →L[ℝ] Q × ℝ² := (ContinuousLinearMap.inr ℝ ℝ P).prod 0
    have hI : HasFDerivAt I L v.2 :=
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _)
    have hIm : MapsTo I K P₀ := fun p hp ↦ hAt (v.1,p) ⟨mem_univ _,hp⟩ y hy
    have HD := (((hg _ (hAt v hv y hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp v.2 hI.hasFDerivWithinAt hIm).fderivWithin (hKu v.2 hv.2)
    exact congrArg (fun L : P →L[ℝ] ℂ ↦ L u) HD
  have hNormal (j : Fin 2) (v : Q) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ ball 0 R) :
      normalDeriv j μ v y = ε * D₀ (v,ε • y) (0,EuclideanSpace.single j 1) := by
    let I (z : ℝ²) := (v,ε • z)
    let L : ℝ² →L[ℝ] Q × ℝ² := (0 : ℝ² →L[ℝ] Q).prod (ε • ContinuousLinearMap.id ℝ ℝ²)
    have hI : HasFDerivAt I L y := (hasFDerivAt_const _ _).prodMk
      (((ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt (x := y)).const_smul ε)
    have hIm : MapsTo I (ball 0 R) P₀ := fun z hz ↦ hAt v hv z hz
    have HD := (((hg _ (hAt v hv y hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp y hI.hasFDerivWithinAt hIm).hasFDerivAt (isOpen_ball.mem_nhds hy) |>.fderiv
    have HE := congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1)) HD
    simp only [ContinuousLinearMap.comp_apply] at HE
    rw [show L (EuclideanSpace.single j 1) = ε • (0,EuclideanSpace.single j 1) from by simp [L]] at HE
    change normalDeriv j μ v y = D₀ (v,ε • y) (ε • (0,EuclideanSpace.single j 1)) at HE
    rw [map_smul,Complex.real_smul] at HE
    exact HE
  refine ⟨hμ,hμre.mono le_rfl (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hB),?_,?_,?_⟩
  · intro j
    have H := (Envelope.ofSymbol (hEval (u := (0,EuclideanSpace.single j 1))
      (by simp [Prod.norm_def]))).linear hS isOpen_ball (ε • ContinuousLinearMap.id ℝ ℂ)
    refine symbol_congr (Envelope.toSymbol (H.mono (fun y _ ↦ ?_)))
      (fun p hp ↦ (hNormal j p.1 hp.1 p.2 hp.2).symm)
    rw [norm_smul,Real.norm_of_nonneg hε.le,ContinuousLinearMap.norm_id,mul_one]
    exact le_of_eq (by ring)
  · exact symbol_congr (hEval (u := ((1,0),0)) (show max (max ‖(1:ℝ)‖ ‖(0:P)‖) ‖(0:ℝ²)‖ ≤ 1 by simp))
      (fun p hp ↦ (hAlong p.1 hp.1 p.2 hp.2).symm)
  · intro u hu
    exact symbol_congr (hEval (u := ((0,u),0)) (show max (max ‖(0:ℝ)‖ ‖u‖) ‖(0:ℝ²)‖ ≤ 1 by
      simpa only [norm_zero,max_eq_right (norm_nonneg u),max_eq_left (norm_nonneg u)] using hu))
      (fun p hp ↦ (hParam u p.1 hp.1 p.2 hp.2).symm)

end GPFilament.TubeStep
