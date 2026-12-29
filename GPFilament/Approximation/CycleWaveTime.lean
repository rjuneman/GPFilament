/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarResidualTime
public import GPFilament.Approximation.SlabRescale

/-! # Pullback from physical time to the fast time of a cycle -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GPFilament.CycleWave

open FarResidual (slab scale mul_mem div_mem time_slice)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev pullTime {E : Type*} (c : ℝ) (f : ℝ³ → ℝ → E) (x : ℝ³) (τ : ℝ) : E := f x (c*τ)

theorem scale_le_one {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) : scale ε ≤ 1 := by
  have hroot : 1 ≤ √(2:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hε.le
  rw [mul_sub,mul_inv_cancel₀ hε.ne',mul_one] at hmul
  unfold scale
  rw [abs_of_neg (Real.log_neg hε hε₁)]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)

theorem scale_le {ε G : ℝ} (hε : 0 < ε) (hG : |Real.log ε| ≤ G) :
    scale ε ≤ ε*G := by
  have hroot : 1 ≤ √(2:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact (div_le_self (mul_nonneg hε.le (abs_nonneg _)) hroot).trans (mul_le_mul_of_nonneg_left hG hε.le)

theorem mul_div_cancel_time {c : ℝ} (hc : 0 < c) (τ : ℝ) : c*τ/c = τ :=
  mul_div_cancel_left₀ τ hc.ne'

theorem pull_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c T : ℝ} (hc : 0 < c) {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (slab (c*T))) :
    ContDiffOn ℝ ∞ (uncurry (pullTime c f)) (slab T) := by
  let J (p : ℝ³ × ℝ) := (p.1,c*p.2)
  have hJ : ContDiff ℝ ∞ J := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hmap : MapsTo J (slab T) (slab (c*T)) := fun _ hp ↦ ⟨mem_univ _,mul_mem hc hp.2⟩
  exact hf.comp hJ.contDiffOn hmap

theorem pull_deriv {c T τ : ℝ} (hc : 0 < c) (hT : 0 < T) (hτ : τ ∈ Icc 0 T)
    {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (slab (c*T))) (x : ℝ³) :
    slabRate T (pullTime c f) x τ = c * slabRate (c*T) f x (c*τ) := by
  have hd := ((time_slice hf x).differentiableOn (by simp) _ (mul_mem hc hτ)).hasDerivWithinAt
  have hi : HasDerivWithinAt (fun t : ℝ ↦ c*t) c (Icc 0 T) τ := by
    simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul c).hasDerivWithinAt
  exact ((hd.scomp τ hi (fun _ ht ↦ mul_mem hc ht)).derivWithin (uniqueDiffOn_Icc hT _ hτ))

theorem fast_pull_eq {ε T τ : ℝ} (hc : 0 < scale ε) (hT : 0 < T) (hτ : τ ∈ Icc 0 T)
    {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (slab (scale ε*T))) (x : ℝ³) :
    fastDeriv ε (scale ε*T) f x (scale ε*τ) = slabRate T (pullTime (scale ε) f) x τ :=
  (pull_deriv hc hT hτ hf x).symm

theorem pull_bounds {c T B : ℝ} {m : ℕ} (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1)
    {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (slab (c*T)))
    (hB : HasSlabBound (c*T) (m+1) B f) :
    HasSlabBound T m B (pullTime c f) ∧ HasSlabBound T m (c*B) (slabRate T (pullTime c f)) := by
  have H (k : ℕ) (hk : k ≤ m) (x : ℝ³) (τ : ℝ) (ht : τ ∈ Icc 0 T) :=
    slab_rescale (m := m) (mul_pos hc hT) hc hc₁ hf (mul_mem hc ht) (fun i hi ↦ hB.2 i hi x _ (mul_mem hc ht)) k hk
  have hv : c*T/c = T := mul_div_cancel_time hc T
  have he (τ : ℝ) : c*τ/c = τ := mul_div_cancel_time hc τ
  refine ⟨⟨hB.1,fun k hk x τ hτ ↦ ?_⟩,⟨mul_nonneg hc.le hB.1,fun k hk x τ hτ ↦ ?_⟩⟩
  · simpa only [hv,he] using (H k hk x τ hτ).1
  · simpa only [hv,he] using (H k hk x τ hτ).2

end GPFilament.CycleWave
