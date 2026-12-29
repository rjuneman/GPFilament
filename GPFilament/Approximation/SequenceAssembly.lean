/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SequenceGeometry
import GPFilament.Linear.TerminalTube
import GPFilament.Approximation.ApproximationRates

/-! # Assemble a sequence of stages at each small parameter into one family -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Approximation.Sequence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure TerminalBounds (L T ϱ : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (w : ℝ → ℝ)
    (N : ℕ) (M B : ℝ) (p : ℕ) (ε : ℝ) (D : TerminalStage) : Prop where
  stage : IsTerminalStage L T γ₀ N M B (B*|Real.log ε|^p) ε D
  core : ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ < 5*ϱ/(16*ε) →
    ‖D.profile ε s t y - vortex w y‖ +
      ‖fderiv ℝ (D.profile ε s t) y - fderiv ℝ (vortex w) y‖ ≤
      2*B*|Real.log ε|^p*ε*(1+‖y‖)
  modulus : ∀ t ∈ Icc 0 T, ∀ x, w (Metric.infDist x (range (D.Γ · t))/ε)/2 -
    B*|Real.log ε|^p*ε ≤ ‖D.U x t‖
  exterior : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x, r ≤ Metric.infDist x (range (D.Γ · t)) →
    |‖D.U x t‖ - 1| + ‖fderiv ℝ (D.U · t) x -
      (Complex.I * D.U x t) • Complex.ofRealCLM.comp (innerSL ℝ (loopBiotSavart L (D.Γ · t) x))‖ ≤
      B*|Real.log ε|^p*ε/r^3

structure AtScale (L T δ ϱ : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (w : ℝ → ℝ)
    (N K : ℕ) (M B ε : ℝ) (p : ℕ) (C : ℝ → ℝ) (q : ℝ → ℕ) (e : ℝ → ℝ)
    (D : ℕ → TerminalStage) (a : ℝ → ℝ → ℝ) : Prop where
  terminal : TerminalBounds L T ϱ γ₀ w N M B p ε (D K)
  law : SolvesRefinedLaw L T δ ε w γ₀ (D 0).Γ a
  residual : ∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x,
    ‖iteratedFDeriv ℝ j (gpResidual ε T (D 0).U · t) x‖ ≤ B*|Real.log ε|^p*ε^2/ε^j
  stages : ∀ k ≤ K, ContDiffOn ℝ ∞ (uncurry (D k).U) (univ ×ˢ Icc 0 T) ∧
    IsConstantSpeedFamily L T (D k).Γ ∧ IsOrientedNormalFrame L T (D k).Γ (D k).e₁ (D k).e₂ ∧
    (∀ s, (D k).Γ s 0 = γ₀ s 0) ∧ ∀ t ∈ Icc 0 T, (∀ s, (D k).U ((D k).Γ s t) t = 0) ∧
      sobolevNorm L N (fun s ↦ (D k).Γ s t - (D 0).Γ s t) ≤ B*ε*|Real.log ε|^p
  zeros : ∀ t ∈ Icc 0 T, ∀ x, (D K).U x t = 0 ↔ x ∈ range ((D K).Γ · t)
  profile : ∀ R₀, ε < e R₀ → ∀ t ∈ Icc 0 T, ∀ s, ∀ k ≤ K, ∀ j ≤ max N 1, ∀ y : ℝ²,
    ‖y‖ ≤ max 1 R₀ → ‖iteratedFDeriv ℝ j (fun z ↦ (D k).profile ε s t z - GLSolvability.vortex w z) y‖ ≤
      C R₀ * ε * |Real.log ε| ^ q R₀
  profileSmooth : ∀ t ∈ Icc 0 T, ∀ s, ∀ k ≤ K, ContDiff ℝ ∞ ((D k).profile ε s t)

theorem assemble {L T δ ϱ : ℝ} {γ₀ : ℝ → ℝ → ℝ³} {w : ℝ → ℝ}
    (hw : IsVortexProfile w) (hϱ : 0 < ϱ) {N K : ℕ} (hK : 0 < K) {M B : ℝ} (hB : 0 ≤ B)
    {p : ℕ} {C : ℝ → ℝ} {q : ℝ → ℕ} {e : ℝ → ℝ} (he : ∀ R, 0 < e R)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε ∈ Ioo 0 ε₀, ∃ D a, AtScale L T δ ϱ γ₀ w N K M B ε p C q e D a) :
    ∃ (K : ℕ) (B ε₀ : ℝ) (p : ℕ) (D : ℕ → ℝ → TerminalStage) (a : ℝ → ℝ → ℝ → ℝ),
      0 < K ∧ 0 < ε₀ ∧ IsConstruction L T γ₀ w N M B p ε₀ (D K) ∧
      (∀ ε ∈ Ioo 0 ε₀, SolvesRefinedLaw L T δ ε w γ₀ (D 0 ε).Γ (a ε) ∧
        (∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (gpResidual ε T (D 0 ε).U · t) x‖ ≤ B * |Real.log ε| ^ p * ε ^ 2 / ε ^ j) ∧
        (∀ k ≤ K, ContDiffOn ℝ ∞ (uncurry (D k ε).U) (univ ×ˢ Icc 0 T) ∧ IsConstantSpeedFamily L T (D k ε).Γ ∧ IsOrientedNormalFrame L T (D k ε).Γ (D k ε).e₁ (D k ε).e₂ ∧
          (∀ s, (D k ε).Γ s 0 = γ₀ s 0) ∧ ∀ t ∈ Icc 0 T, (∀ s, (D k ε).U ((D k ε).Γ s t) t = 0) ∧ sobolevNorm L N (fun s ↦ (D k ε).Γ s t - (D 0 ε).Γ s t) ≤ B * ε * |Real.log ε| ^ p) ∧
        ∀ t ∈ Icc 0 T, ∀ x, (D K ε).U x t = 0 ↔ x ∈ range ((D K ε).Γ · t)) ∧
      ∀ R₀ : ℝ, ∃ (C : ℝ) (q : ℕ), ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁, ∀ t ∈ Icc 0 T, ∀ s,
        (∀ k ≤ K, ‖fderiv ℝ ((D k ε).profile ε s t) 0 - fderiv ℝ (GLSolvability.vortex w) 0‖ ≤ C * ε * |Real.log ε| ^ q) ∧ ∀ j ≤ N, ∀ y : ℝ², ‖y‖ ≤ R₀ →
          (∀ k ≤ K, ‖iteratedFDeriv ℝ j (fun y ↦ (D k ε).profile ε s t y - GLSolvability.vortex w y) y‖ ≤ C * ε * |Real.log ε| ^ q) ∧
          ∀ k < K, ‖iteratedFDeriv ℝ j (fun y ↦ (D (k + 1) ε).profile ε s t y - (D k ε).profile ε s t y) y‖ ≤ C * ε * |Real.log ε| ^ q := by
  classical
  choose D' a' h' using h
  let D (k : ℕ) (ε : ℝ) := if hε : ε ∈ Ioo 0 ε₀ then D' ε hε k else ⟨0,0,0,0,0⟩
  let a (ε : ℝ) := if hε : ε ∈ Ioo 0 ε₀ then a' ε hε else 0
  have hData (ε : ℝ) (he : ε ∈ Ioo 0 ε₀) :
      AtScale L T δ ϱ γ₀ w N K M B ε p C q e (fun k ↦ D k ε) (a ε) := by
    simpa only [D,a,dite_eq_left he] using h' ε he
  refine ⟨K,B,ε₀,p,D,a,hK,hε₀,⟨fun ε he ↦ (hData ε he).terminal.stage,?_,?_,?_⟩,?_,?_⟩
  · intro R hR η hη
    obtain ⟨u,hu,hGate⟩ := TerminalTube.pow_log_small (a := 1) zero_lt_one
      (2*B*(1+R)) p (b := η/2) (half_pos hη)
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min ε₀ (min u (5*ϱ/(16*R))),
      lt_min hε₀ (lt_min hu (by positivity)),?_⟩
    intro ε he t ht s y hy
    have hε := he.2.trans_le (min_le_left _ _)
    have hεU := he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hεR := he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hePos : 0 < ε := he.1
    have hYr : ‖y‖ < 5*ϱ/(16*ε) := hy.trans_lt ((lt_div_iff₀ (by positivity : 0 < 16*ε)).mpr
      (by have H := (lt_div_iff₀ (by positivity : 0 < 16*R)).mp hεR; nlinarith only [H]))
    refine ((hData ε ⟨he.1,hε⟩).terminal.core t ht s y hYr).trans_lt ?_
    have H := hGate ε ⟨he.1,hεU⟩
    rw [Real.rpow_one] at H
    calc
      _ ≤ 2*B*|Real.log ε|^p*ε*(1+R) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hy 1) (by positivity)
      _ = 2*B*(1+R)*|Real.log ε|^p*ε := by ring
      _ ≤ η/2 := H
      _ < η := half_lt_self hη
  · intro r hr
    have hw₀ := hw.pos hr
    obtain ⟨u,hu,hGate⟩ := TerminalTube.pow_log_small (a := 1) zero_lt_one B p
      (b := w r / 4) (by positivity)
    refine ⟨w r/4,by positivity,mem_nhdsGT_iff_exists_Ioo_subset.mpr
      ⟨min ε₀ u,lt_min hε₀ hu,?_⟩⟩
    intro ε he t ht x hx
    have H := hGate ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
    rw [Real.rpow_one] at H
    have hDist : r ≤ Metric.infDist x (range ((D K ε).Γ · t))/ε := (le_div_iff₀ he.1).mpr (by rwa [mul_comm])
    have hW := hw.toGL.strictMonoOn.monotoneOn hr.le (hr.le.trans hDist) hDist
    have hV := (hData ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩).terminal.modulus t ht x
    calc
      _ ≤ w r/2 - B*|Real.log ε|^p*ε := by linarith only [H]
      _ ≤ w (Metric.infDist x (range ((D K ε).Γ · t))/ε)/2 - B*|Real.log ε|^p*ε :=
        sub_le_sub_right (div_le_div_of_nonneg_right hW (by norm_num)) _
      _ ≤ _ := hV
  · intro r hr _ η hη
    let r' := min r 1
    have hr' : 0 < r' := lt_min hr zero_lt_one
    obtain ⟨u,hu,hGate⟩ := TerminalTube.pow_log_small (a := 1) zero_lt_one (B/r'^3) p
      (b := η/2) (half_pos hη)
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min ε₀ u,lt_min hε₀ hu,?_⟩
    intro ε he t ht x hx _
    have H := hGate ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
    rw [Real.rpow_one] at H
    have hF := (hData ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩).terminal.exterior
      r' ⟨hr',min_le_right _ _⟩ t ht x ((min_le_left _ _).trans hx)
    exact hF.trans_lt ((by
      calc
        _ = (B/r'^3)*|Real.log ε|^p*ε := by ring
        _ ≤ η/2 := H : B*|Real.log ε|^p*ε/r'^3 ≤ η/2).trans_lt (by linarith))
  · intro ε hε
    have H := hData ε hε
    exact ⟨H.law,H.residual,H.stages,H.zeros⟩
  · intro R₀
    let ε₁ := min ε₀ (e R₀)
    refine ⟨2*max 0 (C R₀),q R₀,ε₁,⟨lt_min hε₀ (he R₀),min_le_left _ _⟩,?_⟩
    intro ε hε t ht s
    have H := hData ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
    have hjets (k : ℕ) (hk : k ≤ K) (j : ℕ) (hj : j ≤ max N 1) (y : ℝ²) (hy : ‖y‖ ≤ max 1 R₀) :=
      (H.profile R₀ (hε.2.trans_le (min_le_right _ _)) t ht s k hk j hj y hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 (C R₀)) hε.1.le)
          (pow_nonneg (abs_nonneg _) _))
    let J := max 0 (C R₀) * ε * |Real.log ε| ^ q R₀
    have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (le_max_left _ _) hε.1.le) (pow_nonneg (abs_nonneg _) _)
    have hJJ : J ≤ 2*max 0 (C R₀)*ε*|Real.log ε|^q R₀ := by
      calc
        _ ≤ J+J := le_add_of_nonneg_right hJ
        _ = _ := by dsimp only [J]; ring
    refine ⟨?_,?_⟩
    · intro k hk
      have hh := hjets k hk 1 (le_max_right _ _) 0 (by simp [zero_le_one.trans (le_max_left 1 R₀)])
      change ‖iteratedFDeriv ℝ 1 ((D k ε).profile ε s t - GLSolvability.vortex w) 0‖ ≤ J at hh
      rw [norm_iteratedFDeriv_one,fderiv_sub
        ((H.profileSmooth t ht s k hk).differentiable (by simp) _)
        (hw.toGL.contDiff_vortex.differentiable (by simp) _)] at hh
      exact hh.trans hJJ
    · intro j hj y hy
      have hy' := hy.trans (le_max_right 1 R₀)
      have hj' := hj.trans (le_max_left N 1)
      refine ⟨fun k hk ↦ (hjets k hk j hj' y hy').trans hJJ,?_⟩
      intro k hk
      let f := (D (k+1) ε).profile ε s t - GLSolvability.vortex w
      let g := (D k ε).profile ε s t - GLSolvability.vortex w
      have hf := (H.profileSmooth t ht s (k+1) (by omega)).sub hw.toGL.contDiff_vortex
      have hg := (H.profileSmooth t ht s k hk.le).sub hw.toGL.contDiff_vortex
      rw [show (fun z ↦ (D (k+1) ε).profile ε s t z - (D k ε).profile ε s t z) = f-g by
        funext z; simp only [Pi.sub_apply, f, g]; abel]
      rw [iteratedFDeriv_sub_apply (f := f) (g := g)
        (hf.contDiffAt (x := y).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        (hg.contDiffAt (x := y).of_le (by simp : (j : ℕ∞ω) ≤ ∞))]
      exact (norm_sub_le _ _).trans ((add_le_add (hjets (k+1) (by omega) j hj' y hy')
        (hjets k hk.le j hj' y hy')).trans_eq (by change J+J = _; dsimp only [J]; ring))

end GPFilament.Approximation.Sequence
