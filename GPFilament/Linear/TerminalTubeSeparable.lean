/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeProfileCore
public import GPFilament.Linear.TerminalTubeFrameJets
import GPFilament.Approximation.ChartMotionModel

/-! # Derivatives of a fixed normal profile multiplied by a slow coefficient -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tubeJet_separable {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {a : ℝ → ℝ → ℝ} {f : ℝ² → E}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (uSet (Icc 0 T))) (hf : ContDiffOn ℝ ∞ f D)
    {y : ℝ²} (hy : y ∈ D) (i k q : ℕ) :
    ‖tubeJet T (fun s y t ↦ a s t • f y) i k q s y t‖ =
      |iteratedDeriv k (fun s ↦ iteratedDerivWithin q (a s) (Icc 0 T) t) s| *
        ‖iteratedFDeriv ℝ i f y‖ := by
  let F (p : ℝ × ℝ) (z : ℝ²) := a p.1 p.2 • f z
  have hF : ContDiffOn ℝ ∞ (uncurry F) (uSet (Icc 0 T) ×ˢ D) :=
    (ha.comp (s := uSet (Icc 0 T) ×ˢ D) contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)).smul
      (hf.comp (s := uSet (Icc 0 T) ×ˢ D) contDiff_snd.contDiffOn (fun _ hp ↦ hp.2))
  rw [tubeJet_spatial_slice (f := F) hT hD hF ht hy]
  let A (s : ℝ) := iteratedDerivWithin q (a s) (Icc 0 T) t
  have hA : ContDiff ℝ ∞ A := by
    have H (j : ℕ) : ContDiffOn ℝ ∞ (uncurry fun s t ↦ iteratedDerivWithin j (a s) (Icc 0 T) t)
        (uSet (Icc 0 T)) := by
      induction j with
      | zero => exact ha
      | succ j ih =>
        simp only [iteratedDerivWithin_succ]
        exact timeRate_smooth (g := fun s t ↦ iteratedDerivWithin j (a s) (Icc 0 T) t)
          hT uniqueDiffOn_univ ih
    exact contDiffOn_univ.mp ((H q).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ ↦ ⟨mem_univ _,ht⟩))
  have h_line (u : ℝ) : ContDiffOn ℝ ∞ (a u) (Icc 0 T) :=
    ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hv ↦ ⟨mem_univ _,hv⟩)
  have he (z : ℝ²) : iteratedDeriv k
      (fun u ↦ iteratedDerivWithin q (fun v ↦ F (u,v) z) (Icc 0 T) t) s =
        iteratedDeriv k A s • f z := by
    have htime (u : ℝ) : iteratedDerivWithin q (fun v ↦ F (u,v) z) (Icc 0 T) t = A u • f z :=
      iteratedDerivWithin_smul_const ht (uniqueDiffOn_Icc hT) (((h_line u) t ht).of_le (by simp)) (f z)
    rw [funext htime]
    exact iteratedDeriv_smul_const (hA.contDiffAt.of_le (by simp)) _
  rw [funext he]
  change ‖iteratedFDeriv ℝ i (iteratedDeriv k A s • f) y‖ = _
  rw [iteratedFDeriv_const_smul_apply ((hf.contDiffAt (hD.mem_nhds hy)).of_le (by simp)),
    norm_smul, Real.norm_eq_abs]

theorem timeJets_mixed_bound {T A₀ A₁ A₂ : ℝ} {g : ℝ → ℝ → E} {n : ℕ}
    (h : TimeJets T univ n g A₀ A₁ A₂) {k q : ℕ} (hk : k ≤ n) (hq : q ≤ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    ‖iteratedDeriv k (fun s ↦ iteratedDerivWithin q (g s) (Icc 0 T) t) s‖ ≤
      if q = 0 then A₀ else if q = 1 then A₁ else A₂ := by
  have simplify {f : ℝ → E} {B : ℝ} (hf : JetBound n univ f B) :
      ‖iteratedDeriv k f s‖ ≤ B := by
    simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      hf.bound k hk s (mem_univ _)
  interval_cases q
  · simpa only [iteratedDerivWithin_zero, ite_true] using simplify (h.value t ht)
  · simpa only [iteratedDerivWithin_one, timeRate, one_ne_zero, ite_true, ite_false]
      using simplify (h.rate t ht)
  · simp only [show (2:ℕ) = 1+1 by rfl, iteratedDerivWithin_succ (n := 1),
      iteratedDerivWithin_one, Nat.reduceAdd, Nat.reduceEqDiff, ite_false]
    exact simplify (h.accel t ht)

end GPFilament.TerminalTube
