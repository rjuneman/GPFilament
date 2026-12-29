/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SequenceGeometry
public import GPFilament.Conclusion.StageTerminal

/-! # Exact zeros from the scalar terminal estimates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel GPFilament.Approximation.Sequence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem scalar_zeros {w : ℝ → ℝ} (hw : IsVortexProfile w) {L : ℝ} (hL : 0 < L) :
    ∃ B > 0, ∀ {ε T R C : ℝ} {D : TerminalStage} {lam : ℝ → ℝ},
      0 < ε → 20 ≤ R → 0 ≤ C → B*C*ε ≤ 1 →
      ContDiffOn ℝ ∞ (uncurry D.U) ((univ : Set ℝ³) ×ˢ Icc 0 T) →
      ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T) →
      (∀ t ∈ Icc 0 T, IsFramedCurve (lam t) (D.Γ · t) (D.e₁ · t) (D.e₂ · t)) →
      (∀ t ∈ Icc 0 T, Periodic (D.Γ · t) L) →
      (∀ t ∈ Icc 0 T, ∀ s, D.U (D.Γ s t) t = 0) →
      (∀ t ∈ Icc 0 T, ∀ x, w (infDist x (range (D.Γ · t))/ε)/2-C*ε ≤ ‖D.U x t‖) →
      (∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ < R/4 →
        ‖iteratedFDeriv ℝ 1 (fun z : ℝ × ℝ² ↦
          D.profile ε z.1 t z.2 - GLSolvability.vortex w z.2) (s,y)‖ ≤ C*ε*(1+‖y‖)) →
      ∀ t ∈ Icc 0 T, ∀ x, D.U x t = 0 ↔ x ∈ range (D.Γ · t) := by
  obtain ⟨a,r₀,ha,hr₀,hSlope⟩ := core_slope hw
  let r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  have hw₀ : 0 < w r := hw.pos hr
  let b := min a (w r/2)
  have hb : 0 < b := lt_min ha (half_pos hw₀)
  let B := 2*(1+r)/b
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro ε T R C D lam he hR hC hGate hU hβ hFrame hPer hAxis hMod hJet
  let η := C*ε*(1+r)
  have hη : η ≤ b/2 := by
    have H' : (2*(1+r)*(C*ε))/b ≤ 1 := by
      convert hGate using 1
      dsimp [B]
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    have H'' := (div_le_one hb).mp H'
    dsimp [η]
    nlinarith only [H'']
  have hη' : η < b := hη.trans_lt (half_lt_self hb)
  have hCη : C*ε ≤ η :=
    le_mul_of_one_le_right (mul_nonneg hC he.le) (le_add_of_nonneg_right hr.le)
  have hSlope' (u : ℝ) (hu : u ∈ Ioo 0 r) : a*u ≤ w u :=
    hSlope u ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩
  have hSmooth (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      ContDiff ℝ ∞ (D.profile ε s t) := by
    let x (y : ℝ²) := tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) s (ε • y)
    have hx : ContDiff ℝ ∞ x := by unfold x tubePoint; fun_prop
    have H := hU.comp (hx.prodMk contDiff_const).contDiffOn
      (fun y (_ : y ∈ (univ : Set ℝ²)) ↦ ⟨mem_univ (x y),ht⟩)
    exact contDiff_const.mul (contDiffOn_univ.mp H)
  refine terminal_zeros hw hL he hr ha hSlope'
    (hη'.trans_le (min_le_left _ _)) (hη'.trans_le (min_le_right _ _)) hFrame hPer hAxis
    (fun t ht x ↦ (sub_le_sub_left hCη _).trans (hMod t ht x)) hSmooth ?_
  intro t ht s y hy
  let f (z : ℝ × ℝ²) := D.profile ε z.1 t z.2 - GLSolvability.vortex w z.2
  let A : ℝ² →ᴬ[ℝ] ℝ × ℝ² := freezeLeft s
  have hA : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ..
  have hU' : ContDiff ℝ ∞ (fun x ↦ D.U x t) := contDiffOn_univ.mp
    (hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x (_ : x ∈ (univ : Set ℝ³)) ↦ ⟨mem_univ x,ht⟩))
  have hs : ContDiff ℝ ∞ f := by
    have hF := hFrame t ht
    have hγ := hF.smooth
    have h₁ := hF.smooth_fst
    have h₂ := hF.smooth_snd
    have hPhase : ContDiff ℝ ∞ (D.β · t) := contDiffOn_univ.mp
      (hβ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s (_ : s ∈ (univ : Set ℝ)) ↦ ⟨mem_univ s,ht⟩))
    have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦
        tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) z.1 (ε • z.2)) := by
      unfold tubePoint
      fun_prop
    have hp : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦
        Complex.exp (-(Complex.I * (D.β z.1 t : ℂ)))) :=
      Complex.contDiff_exp.comp
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hPhase.comp contDiff_fst))).neg)
    exact (hp.mul (hU'.comp hg)).sub (hw.toGL.contDiff_vortex.comp contDiff_snd)
  have H := affine_iterated_bound A uniqueDiffOn_univ uniqueDiffOn_univ (mapsTo_univ ..)
    (mem_univ y) (hs.contDiffOn.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  have hEq : f ∘ A = D.profile ε s t - GLSolvability.vortex w := rfl
  simp only [hEq,iteratedFDerivWithin_univ] at H
  rw [norm_iteratedFDeriv_one,
    fderiv_sub ((hSmooth t ht s).differentiable (by simp) y)
      (hw.toGL.contDiff_vortex.differentiable (by simp) y)] at H
  refine H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans ?_)
  have hy' := mem_ball_zero_iff.mp hy
  exact (hJet t ht s y (hy'.trans_le (by linarith [min_le_right r₀ (1:ℝ)]))).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hy'.le 1) (mul_nonneg hC he.le))

end GPFilament.TerminalStageFamily

end
