/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Limits

@[expose] public section

open Filter Set
open scoped Topology ComplexConjugate

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A map of the plane that vanishes at `0`, is continuous near `0` and has at `0` a derivative with positive determinant
has a zero of degree one at `0`. -/
theorem positive_local_degree {f : ℝ² → ℂ} {A : ℝ² →L[ℝ] ℂ} (h0 : f 0 = 0)
    (hf : ∀ᶠ y in 𝓝 0, ContinuousAt f y) (hA : HasFDerivAt f A 0)
    (hdet : 0 < (conj (A (EuclideanSpace.single 0 1)) * A (EuclideanSpace.single 1 1)).im) :
    HasDegreeOneZero f := by
  let a := A (EuclideanSpace.single 0 1)
  let b := A (EuclideanSpace.single 1 1)
  -- Split the derivative into the positive and negative angular modes.
  let p := (a - Complex.I * b) / 2
  let q := (a + Complex.I * b) / 2
  have hnorm : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (conj a * b).im := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [p, q, Complex.normSq,
      Complex.mul_re, Complex.mul_im]
    ring
  have hqp : ‖q‖ < ‖p‖ := by
    change 0 < (conj a * b).im at hdet
    exact (sq_lt_sq₀ (norm_nonneg q) (norm_nonneg p)).mp (by linarith)
  have hp : p ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqp)
  let δ := (‖p‖ - ‖q‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have herror : ∀ᶠ y in 𝓝 (0 : ℝ²), ‖f y - A y‖ ≤ δ * ‖y‖ := by
    simpa [h0] using hA.isLittleO.def hδ
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hf.and herror)
  refine ⟨h0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hr0 : 0 < r := hr.1
  let y (θ : ℝ) : ℝ² := !₂[r * Real.cos θ, r * Real.sin θ]
  let e (θ : ℝ) := Complex.exp (Complex.I * (θ : ℂ))
  have he (θ : ℝ) : ‖e θ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hy (θ : ℝ) : ‖y θ‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr0.le).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hlin (θ : ℝ) : A (y θ) = (r : ℂ) * (p * e θ + q * e (-θ)) := by
    have hy' : y θ = (r * Real.cos θ) • EuclideanSpace.single 0 1 +
        (r * Real.sin θ) • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [y]
    rw [hy', map_add, map_smul, map_smul]
    change (r * Real.cos θ) • a + (r * Real.sin θ) • b = _
    simp [e, p, q, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.cos_neg, Complex.sin_neg, Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnear (θ : ℝ) : ContinuousAt f (y θ) ∧ ‖f (y θ) - A (y θ)‖ ≤ δ * r := by
    simpa only [mem_ofPred_eq, hy] using hball (show y θ ∈ Metric.ball 0 ρ by
      rw [Metric.mem_ball, dist_zero_right, hy]
      exact hr.2)
  -- The derivative remainder keeps the normalized loop in the right half-plane.
  let d (θ : ℝ) := (r : ℂ) * p * e θ
  have hd (θ : ℝ) : d θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hp) (Complex.exp_ne_zero _)
  let g (θ : ℝ) := f (y θ) / d θ
  have hg (θ : ℝ) : 0 < (g θ).re := by
    have herr : ‖f (y θ) - d θ‖ ≤ δ * r + r * ‖q‖ := by
      calc
        ‖f (y θ) - d θ‖ = ‖(f (y θ) - A (y θ)) + (r : ℂ) * q * e (-θ)‖ := by
          congr 1
          rw [hlin]
          dsimp [d]
          ring
        _ ≤ δ * r + r * ‖q‖ := by
          have h := norm_add_le (f (y θ) - A (y θ)) ((r : ℂ) * q * e (-θ))
          rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h
          exact h.trans (add_le_add_left (hnear θ).2 _)
    have hsmall : ‖g θ - 1‖ < 1 := by
      have hden : ‖d θ‖ = r * ‖p‖ := by
        simp [d, he, Real.norm_of_nonneg hr0.le]
      rw [show g θ - 1 = (f (y θ) - d θ) / d θ by
        dsimp [g]; rw [sub_div, div_self (hd θ)]]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (hd θ)), hden]
      apply herr.trans_lt
      have hm : δ + ‖q‖ < ‖p‖ := by dsimp [δ]; linarith
      simpa [mul_add, mul_comm δ r] using mul_lt_mul_of_pos_left hm hr0
    have h := Complex.abs_re_le_norm (g θ - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_lt.mp (h.trans_lt hsmall)).1]
  have hyc : Continuous y := by
    unfold y
    fun_prop
  have hgc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    refine ((hnear θ).1.comp hyc.continuousAt).div ?_ (hd θ)
    unfold d e
    fun_prop
  let α (θ : ℝ) := θ + p.arg + (g θ).arg
  refine ⟨α, ?_, ?_, ?_⟩
  · have hc : Continuous (fun θ ↦ (g θ).arg) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (Complex.continuousAt_arg (Or.inl (hg θ))).comp hgc.continuousAt
    exact ((continuous_id.add continuous_const).add hc).continuousOn
  · have hy' : y (2 * Real.pi) = y 0 := by
      simp [y, Real.cos_two_pi, Real.sin_two_pi]
    have he' : e (2 * Real.pi) = e 0 := by
      simp [e, mul_comm Complex.I]
    have hg' : g (2 * Real.pi) = g 0 := by simp [g, d, hy', he']
    simp only [α, hg', zero_add]
    ring
  · intro θ _
    change f (y θ) ≠ 0 ∧ f (y θ) = (‖f (y θ)‖ : ℂ) * Complex.exp (Complex.I * (α θ : ℂ))
    have hg0 : g θ ≠ 0 := by
      intro hz
      simpa [hz] using hg θ
    have hfactor : f (y θ) = d θ * g θ := by
      dsimp [g]; rw [mul_div_cancel₀ _ (hd θ)]
    refine ⟨?_, ?_⟩
    · rw [hfactor]
      exact mul_ne_zero (hd θ) hg0
    · have hsize : ‖f (y θ)‖ = r * ‖p‖ * ‖g θ‖ := by
        rw [hfactor]
        simp [d, he, Real.norm_of_nonneg hr0.le]
      calc
        f (y θ) = d θ * g θ := hfactor
        _ = (‖f (y θ)‖ : ℂ) * Complex.exp (Complex.I * (α θ : ℂ)) := by
          rw [hsize]
          simp only [α, d, e, Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
          rw [show Complex.I * (p.arg : ℂ) = (p.arg : ℂ) * Complex.I by ring,
            show Complex.I * ((g θ).arg : ℂ) = ((g θ).arg : ℂ) * Complex.I by ring]
          conv_lhs =>
            rw [← Complex.norm_mul_exp_arg_mul_I p, ← Complex.norm_mul_exp_arg_mul_I (g θ)]
          ring

end GPFilament

end
