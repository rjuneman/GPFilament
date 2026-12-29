/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseNormal

/-! # Algebra of the planar weighted estimates -/

@[expose] public section

open Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem iteratedFDeriv_sub_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℝ² → F} {n : ℕ} {x : ℝ²} (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    iteratedFDeriv ℝ n (u - v) x = iteratedFDeriv ℝ n u x - iteratedFDeriv ℝ n v x := by
  simpa only [iteratedFDerivWithin_univ] using
    iteratedFDerivWithin_sub_apply hu.contDiffWithinAt hv.contDiffWithinAt uniqueDiffOn_univ (mem_univ x)

theorem HasOrder.sub {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ} {n L : ℕ} {A B a b : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (ho : HasOrder w n A a b L u) (ho' : HasOrder w n B a b L v) :
    HasOrder w n (A + B) a b L (u - v) := by
  have huψ := contDiffOn_psi_smooth hw hu
  have hvψ := contDiffOn_psi_smooth hw hv
  have he : psi w (u - v) = psi w u - psi w v := by funext x; simp [psi, sub_div]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj y hy
    rw [iteratedFDeriv_sub_at (hu.contDiffAt.of_le (by simp)) (hv.contDiffAt.of_le (by simp))]
    exact (norm_sub_le ..).trans (add_le_add (ho.core j hj y hy) (ho'.core j hj y hy))
  · intro j hj y hy
    have hn : y ∈ ({0}ᶜ : Set ℝ²) := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy))
    have hnb := isClosed_singleton.isOpen_compl.mem_nhds hn
    have hu' : ContDiffAt ℝ j (fun x => (psi w u x).re) y :=
      Complex.reCLM.contDiff.contDiffAt.comp y ((huψ.contDiffAt hnb).of_le (by simp))
    have hv' : ContDiffAt ℝ j (fun x => (psi w v x).re) y :=
      Complex.reCLM.contDiff.contDiffAt.comp y ((hvψ.contDiffAt hnb).of_le (by simp))
    have hh : (fun x => (psi w (u - v) x).re) = (fun x => (psi w u x).re) - fun x => (psi w v x).re := by
      funext x
      simp [he]
    rw [hh, iteratedFDeriv_sub_at hu' hv']
    exact (norm_sub_le ..).trans ((add_le_add (ho.phase j hj y hy) (ho'.phase j hj y hy)).trans_eq (by ring))
  · intro j hj y hy
    have hn : y ∈ ({0}ᶜ : Set ℝ²) := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy))
    have hnb := isClosed_singleton.isOpen_compl.mem_nhds hn
    have hu' : ContDiffAt ℝ j (fun x => (psi w u x).im) y :=
      Complex.imCLM.contDiff.contDiffAt.comp y ((huψ.contDiffAt hnb).of_le (by simp))
    have hv' : ContDiffAt ℝ j (fun x => (psi w v x).im) y :=
      Complex.imCLM.contDiff.contDiffAt.comp y ((hvψ.contDiffAt hnb).of_le (by simp))
    have hh : (fun x => (psi w (u - v) x).im) = (fun x => (psi w u x).im) - fun x => (psi w v x).im := by
      funext x
      simp [he]
    rw [hh, iteratedFDeriv_sub_at hu' hv']
    exact (norm_sub_le ..).trans ((add_le_add (ho.amplitude j hj y hy) (ho'.amplitude j hj y hy)).trans_eq (by ring))

theorem HasOrder.smul {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ} {n L : ℕ} {A a b : ℝ}
    (hu : ContDiff ℝ ∞ u) (ho : HasOrder w n A a b L u) (c : ℝ) : HasOrder w n (|c| * A) a b L (c • u) := by
  have huψ := contDiffOn_psi_smooth hw hu
  have he : psi w (c • u) = c • psi w u := by funext x; simp [psi, Complex.real_smul, mul_div_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj y hy
    rw [iteratedFDeriv_const_smul_apply (hu.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ho.core j hj y hy) (abs_nonneg _)
  · intro j hj y hy
    have hn : y ∈ ({0}ᶜ : Set ℝ²) := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy))
    have hnb := isClosed_singleton.isOpen_compl.mem_nhds hn
    have hu' : ContDiffAt ℝ j (fun x => (psi w u x).re) y :=
      Complex.reCLM.contDiff.contDiffAt.comp y ((huψ.contDiffAt hnb).of_le (by simp))
    have hh : (fun x => (psi w (c • u) x).re) = c • fun x => (psi w u x).re := by funext x; simp [he]
    rw [hh, iteratedFDeriv_const_smul_apply hu', norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ho.phase j hj y hy) (abs_nonneg _)).trans_eq (by ring)
  · intro j hj y hy
    have hn : y ∈ ({0}ᶜ : Set ℝ²) := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy))
    have hnb := isClosed_singleton.isOpen_compl.mem_nhds hn
    have hu' : ContDiffAt ℝ j (fun x => (psi w u x).im) y :=
      Complex.imCLM.contDiff.contDiffAt.comp y ((huψ.contDiffAt hnb).of_le (by simp))
    have hh : (fun x => (psi w (c • u) x).im) = c • fun x => (psi w u x).im := by funext x; simp [he]
    rw [hh, iteratedFDeriv_const_smul_apply hu', norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ho.amplitude j hj y hy) (abs_nonneg _)).trans_eq (by ring)

theorem HasOrder.mono_weights {w : ℝ → ℝ} {u : ℝ² → ℂ} {n L K : ℕ} {A a b c d : ℝ}
    (ho : HasOrder w n A a b L u) (ha : a ≤ c) (hb : b ≤ d) (hL : L ≤ K) : HasOrder w n A c d K u := by
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hpow j (s t : ℝ) (hst : s ≤ t) (y : ℝ²) (hy : 1 ≤ ‖y‖) :
      A * ‖y‖ ^ (s - j) * (1 + Real.log ‖y‖) ^ L ≤ A * ‖y‖ ^ (t - j) * (1 + Real.log ‖y‖) ^ K := by
    have hl := Real.log_nonneg hy
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (sub_le_sub_right hst _)) hA)
      (pow_le_pow_right₀ (by linarith) hL) (by positivity) (by positivity)
  exact ⟨ho.core, fun j hj y hy => (ho.phase j hj y hy).trans (hpow j a c ha y hy),
    fun j hj y hy => (ho.amplitude j hj y hy).trans (hpow j b d hb y hy)⟩

end GPFilament
