/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Construction
public import GPFilament.Linear.LiftData
import GPFilament.Linear.TerminalTubeScales
import GLSolvability.Proof.Profile.Estimates

/-! # The eventual properties of the family of terminal approximations -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology InnerProductSpace

namespace GPFilament.Approximation

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The estimates at a positive parameter before taking the limits required by the construction. -/
structure AtParameter (L T δ ϱ d 𝒦 : ℝ) (P : ℕ) (γ₀ : ℝ → ℝ → ℝ³) (w : ℝ → ℝ)
    (N : ℕ) (M B : ℝ) (p : ℕ) (ε : ℝ) (D : TerminalStage) (γ₁ : ℝ → ℝ → ℝ³)
    (a : ℝ → ℝ → ℝ) : Prop where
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
  law : SolvesRefinedLaw L T δ ε w γ₀ γ₁ a
  proximity : ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ D.Γ s t - γ₁ s t) ≤ B*ε*|Real.log ε|^p
  lift : ∃ (F : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), F.T = T ∧ F.ε = ε ∧ F.d = d ∧
    (∀ x, ∀ t ∈ Icc 0 T, F.V x t = D.U (ε • x) t) ∧
    ∀ t ∈ Icc 0 T, IsLiftBackground w 𝒦 P F μ t ∧ ∀ x, F.c * |F.θ x t| ≤ 𝒦

theorem assemble_family {L T δ ϱ d 𝒦 : ℝ} {P : ℕ} {γ₀ : ℝ → ℝ → ℝ³} {w : ℝ → ℝ}
    (hw : IsVortexProfile w) (hϱ : 0 < ϱ) {N : ℕ} {M B : ℝ} (hB : 0 ≤ B)
    {p : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε ∈ Ioo 0 ε₀, ∃ D γ₁ a, AtParameter L T δ ϱ d 𝒦 P γ₀ w N M B p ε D γ₁ a) :
    ∃ (D : ℝ → TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ),
      IsConstruction L T γ₀ w N M B p ε₀ D ∧
      ∀ ε ∈ Ioo 0 ε₀, (SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B*ε*|Real.log ε|^p) ∧
        ∃ (F : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), F.T = T ∧ F.ε = ε ∧ F.d = d ∧
          (∀ x, ∀ t ∈ Icc 0 T, F.V x t = (D ε).U (ε • x) t) ∧
          ∀ t ∈ Icc 0 T, IsLiftBackground w 𝒦 P F μ t ∧ ∀ x, F.c * |F.θ x t| ≤ 𝒦 := by
  classical
  choose D' γ' a' h' using h
  let D (ε : ℝ) := if he : ε ∈ Ioo 0 ε₀ then D' ε he else ⟨0,0,0,0,0⟩
  let γ (ε : ℝ) := if he : ε ∈ Ioo 0 ε₀ then γ' ε he else 0
  let a (ε : ℝ) := if he : ε ∈ Ioo 0 ε₀ then a' ε he else 0
  have hData (ε : ℝ) (he : ε ∈ Ioo 0 ε₀) :
      AtParameter L T δ ϱ d 𝒦 P γ₀ w N M B p ε (D ε) (γ ε) (a ε) := by
    simpa only [D,γ,a,dite_eq_left he] using h' ε he
  refine ⟨D,γ,a,⟨fun ε he ↦ (hData ε he).stage,?_,?_,?_⟩,?_⟩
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
    refine ((hData ε ⟨he.1,hε⟩).core t ht s y hYr).trans_lt ?_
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
    have hDist : r ≤ Metric.infDist x (range ((D ε).Γ · t))/ε := (le_div_iff₀ he.1).mpr (by rwa [mul_comm])
    have hW := hw.toGL.strictMonoOn.monotoneOn hr.le (hr.le.trans hDist) hDist
    have hV := (hData ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩).modulus t ht x
    calc
      _ ≤ w r/2 - B*|Real.log ε|^p*ε := by linarith only [H]
      _ ≤ w (Metric.infDist x (range ((D ε).Γ · t))/ε)/2 - B*|Real.log ε|^p*ε :=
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
    have hF := (hData ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩).exterior
      r' ⟨hr',min_le_right _ _⟩ t ht x ((min_le_left _ _).trans hx)
    exact hF.trans_lt ((by
      calc
        _ = (B/r'^3)*|Real.log ε|^p*ε := by ring
        _ ≤ η/2 := H : B*|Real.log ε|^p*ε/r'^3 ≤ η/2).trans_lt (by linarith))
  · intro ε he
    have H := hData ε he
    exact ⟨⟨H.law,H.proximity⟩,H.lift⟩

end GPFilament.Approximation
