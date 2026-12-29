/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveSolve
public import GPFilament.Conclusion.TerminalCurveLaw
import GPFilament.Approximation.ChartMotion
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Curve.Uniqueness

/-! # Uniform bounds of every order for the common unforced curve -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Matrix

namespace GPFilament.Approximation.Sequence

open SeedCurve TerminalCurve PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

set_option maxHeartbeats 650000 in
theorem unforced_bounds {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ α ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 α c b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ r > 0, ∃ α₀ > 0, ∃ N : ℕ → ℝ,
      ∀ {α c : ℝ}, 0 < α → α ≤ α₀ → |c| ≤ c₀ →
      ∀ {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ},
        ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T) →
        IsGraphFamily L r (Icc 0 T) u → (∀ s, u s 0 = 0) →
        (∀ s t, t ∈ Icc 0 T → chartDefect L 1 α c T 𝔾 b u g lam 0 s t = 0) →
        ∀ j, IsBoundedFamily j N (Icc 0 T) u := by
  obtain ⟨ds, hds, _, _, _, C, hC, hSolve⟩ := solve_slow_states hT h𝔾 hb hflow
  obtain ⟨ru, hru, _, hUnique⟩ := graph_path_unique h𝔾
  obtain ⟨rc, hrc, _, _, _, hChart⟩ := chart_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  let r := min ru rc
  let α₀ := min ds (min (1/2) (r/(2*(1+C 3))))
  refine ⟨r,lt_min hru hrc,α₀,lt_min hds (lt_min (by norm_num)
    (div_pos (lt_min hru hrc) (by linarith [hC 3]))), C, ?_⟩
  intro α c hα hα₀ hc u g lam hu hG hinit hdef
  have ⟨hαs,hαh,hαr⟩ : α ≤ ds ∧ α ≤ 1/2 ∧ α ≤ r/(2*(1+C 3)) := by
    simpa only [α₀,le_min_iff] using hα₀
  have hc₀ := (abs_nonneg c).trans hc
  have hα₁ : α ∈ Icc (0:ℝ) 1 := ⟨hα.le, hαh.trans (by norm_num)⟩
  have hBack := hb α hα₁ c hc
  obtain ⟨v,hv,hvJ,_⟩ := hSolve hα hαs hc
  have hvs : C 3*α < r := by
    have H := (le_div_iff₀ (show 0 < 2*(1+C 3) by linarith [hC 3])).mp hαr
    nlinarith only [H,hα,hC 3]
  have hvG := small_graph_of_jet hT hv.shape hvs (hvJ 3)
  obtain ⟨B,_,hB⟩ := seed_background_bounds hT hc₀ hb 1 1
  have hpath (z : ℝ → ℝ → State) (hz : ContDiffOn ℝ ∞ (uncurry z) (univ ×ˢ Icc 0 T))
      (hzG : IsGraphFamily L r (Icc 0 T) z) :
      ∃ (g' : ℝ → ℝ → ℝ) (lam' : ℝ → ℝ),
        IsGraphPath L T ru ρ₁ b (fun s t ↦ (z s t).1) (fun t ↦ (z 0 t).2) g' lam' := by
    obtain ⟨A,_,hA⟩ := bounded_periodic_state hT hz (fun t ht ↦ (hzG t ht).1) 9
    let N := max A B
    have hB' : IsBackgroundFamily L R 𝔞 α c 1 N (Icc 0 T) b := ⟨hBack.slice,
      CurveStep.finite_family_mono (hB hα₁ hc).1.jet le_rfl (fun _ _ ↦ le_max_right _ _),
      CurveStep.finite_family_mono (hB hα₁ hc).1.curve le_rfl (fun _ _ ↦ le_max_right _ _)⟩
    obtain ⟨_,hChart'⟩ := hChart 0 N
    obtain ⟨g',lam',hC,_,hGeom,_,_⟩ := hChart' hα₁ hc (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
      hB' (ChartForcing.graph_small_mono hzG (min_le_right _ _))
      (CurveStep.finite_family_mono hA le_rfl (fun _ _ ↦ le_max_left _ _))
    exact ⟨g',lam',chart_graph_path hT hBack hz
      (ChartForcing.graph_small_mono hzG (min_le_left _ _)) hC hGeom.smooth⟩
  obtain ⟨gu,lu,hup⟩ := hpath u hu hG
  obtain ⟨gv,lv,hvp⟩ := hpath v hv.shape.smooth hvG
  have he := hUnique hT hα hαh hBack hup hvp (graph_equation_of_defect hT hu hG hdef)
    (graph_equation_of_defect hT hv.shape.smooth hvG (hv.defect gv lv))
    (fun s ↦ by rw [hinit s,hv.initial s]) (by rw [hinit 0,hv.initial 0])
  have heq : EqOn (uncurry u) (uncurry v) (univ ×ˢ Icc 0 T) := by
    intro x hx
    apply Prod.ext
    · exact (he x.2 hx.2).1 x.1
    · exact ((hG x.2 hx.2).2.1 x.1).trans (((he x.2 hx.2).2).trans ((hvG x.2 hx.2).2.1 x.1).symm)
  intro j
  refine ⟨hu, ?_⟩
  intro k hk x hx
  rw [heq.iteratedFDerivWithin k hx]
  exact ((hvJ k).bound k le_rfl x hx).trans (mul_le_of_le_one_right (hC k) (hα₁.2))

end GPFilament.Approximation.Sequence
