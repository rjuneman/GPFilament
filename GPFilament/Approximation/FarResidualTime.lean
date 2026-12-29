/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceDerivatives
public import GPFilament.Wave.Cancellation

/-! # Time rescaling and locality of the exterior residual -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.FarResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev slab (T : ℝ) : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 T

abbrev Smooth (T : ℝ) (f : ℝ³ → ℝ → ℂ) : Prop := ContDiffOn ℝ ∞ (uncurry f) (slab T)

abbrev scale (ε : ℝ) : ℝ := ε * |Real.log ε| / √2

abbrev rescale {E : Type*} (c : ℝ) (f : ℝ³ → ℝ → E) (x : ℝ³) (t : ℝ) : E :=
  f x (t/c)

theorem scale_pos {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) : 0 < scale ε :=
  div_pos (mul_pos hε (abs_pos.mpr (Real.log_neg hε hε₁).ne)) (Real.sqrt_pos.mpr (by norm_num))

theorem scale_coeff (ε : ℝ) : √2 * ε * scale ε = ε ^ 2 * |Real.log ε| := by
  have hn : (√(2:ℝ)) ≠ 0 := by positivity
  unfold scale
  field_simp [hn]

theorem mul_mem {c T τ : ℝ} (hc : 0 < c) (hτ : τ ∈ Icc 0 T) : c*τ ∈ Icc 0 (c*T) :=
  ⟨mul_nonneg hc.le hτ.1,mul_le_mul_of_nonneg_left hτ.2 hc.le⟩

theorem div_mem {c T t : ℝ} (hc : 0 < c) (ht : t ∈ Icc 0 (c*T)) : t/c ∈ Icc 0 T :=
  ⟨div_nonneg ht.1 hc.le,(div_le_iff₀ hc).2 (by simpa only [mul_comm] using ht.2)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rescale_smooth {c T : ℝ} (hc : 0 < c) {f : ℝ³ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) :
    ContDiffOn ℝ ∞ (uncurry (rescale c f)) (slab (c*T)) := by
  let J (p : ℝ³ × ℝ) := (p.1,p.2/c)
  have hJ : ContDiff ℝ ∞ J := contDiff_fst.prodMk (contDiff_snd.div_const c)
  exact hf.comp hJ.contDiffOn (fun p hp ↦ ⟨mem_univ _,div_mem hc hp.2⟩)

theorem time_slice {T : ℝ} {f : ℝ³ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (f x) (Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)

theorem space_slice {T t : ℝ} {f : ℝ³ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f · t) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ ↦ ⟨mem_univ _,ht⟩))

theorem rescale_deriv {c T τ : ℝ} (hc : 0 < c) (hT : 0 < T) (hτ : τ ∈ Icc 0 T)
    {f : ℝ → E} (hf : DifferentiableWithinAt ℝ f (Icc 0 T) τ) :
    derivWithin (fun t ↦ f (t/c)) (Icc 0 (c*T)) (c*τ) =
      c⁻¹ • derivWithin f (Icc 0 T) τ := by
  have hval : c*τ/c = τ := by field_simp [hc.ne']
  have hd : HasDerivWithinAt f (derivWithin f (Icc 0 T) τ) (Icc 0 T) (c*τ/c) :=
    by simpa only [hval] using hf.hasDerivWithinAt
  have hdiv : HasDerivWithinAt (fun t : ℝ ↦ t/c) c⁻¹ (Icc 0 (c*T)) (c*τ) := by
    simpa only [one_div] using ((hasDerivAt_id' (c*τ)).div_const c).hasDerivWithinAt
  exact (hd.scomp (c*τ) hdiv (fun _ ht ↦ div_mem hc ht)).derivWithin
    (uniqueDiffOn_Icc (mul_pos hc hT) _ (mul_mem hc hτ))

theorem fast_eq {ε T t : ℝ} (hc : 0 < scale ε) (hT : 0 < T) (ht : t ∈ Icc 0 (scale ε*T))
    {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (x : ℝ³) :
    fastDeriv ε (scale ε*T) (rescale (scale ε) f) x t = slabRate T f x (t/scale ε) := by
  let c := scale ε
  have ht' : t/c ∈ Icc 0 T := div_mem hc ht
  have h_eq : c*(t/c) = t := by rw [← mul_div_assoc, mul_comm c, mul_div_cancel_right₀ _ (show c ≠ 0 from hc.ne')]
  have hD := rescale_deriv hc hT ht' ((time_slice hf x).differentiableOn (by simp) _ ht')
  change derivWithin (rescale c f x) (Icc 0 (c*T)) (c*(t/c)) = _ at hD
  rw [h_eq] at hD
  change c * derivWithin (rescale c f x) (Icc 0 (c*T)) t = _
  rw [hD,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  rfl

theorem fast_fast_eq {ε T t : ℝ} (hc : 0 < scale ε) (hT : 0 < T)
    (ht : t ∈ Icc 0 (scale ε*T)) {f : ℝ³ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (x : ℝ³) :
    fastDeriv ε (scale ε*T) (fastDeriv ε (scale ε*T) (rescale (scale ε) f)) x t =
      slabRate T (slabRate T f) x (t/scale ε) := by
  let c := scale ε
  have he : EqOn (fastDeriv ε (c*T) (rescale c f) x) (rescale c (slabRate T f) x) (Icc 0 (c*T)) :=
    fun _ hs ↦ fast_eq hc hT hs hf x
  change c * derivWithin (fastDeriv ε (c*T) (rescale c f) x) (Icc 0 (c*T)) t = _
  rw [derivWithin_congr he (he ht)]
  exact fast_eq hc hT ht (FarSource.smooth_rate hT hf) x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem germs {T τ : ℝ} (hτ : τ ∈ Icc 0 T) {x : ℝ³} {f g : ℝ³ → ℝ → E}
    (h : uncurry f =ᶠ[𝓝[slab T] (x,τ)] uncurry g) :
    (f · τ) =ᶠ[𝓝 x] (g · τ) ∧ f x =ᶠ[𝓝[Icc 0 T] τ] g x := by
  have C : Continuous (fun y : ℝ³ ↦ (y,τ)) := continuous_id.prodMk continuous_const
  have A : Tendsto (fun y : ℝ³ ↦ (y,τ)) (𝓝 x) (𝓝[slab T] (x,τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨C.continuousAt,Eventually.of_forall fun _ ↦ ⟨mem_univ _,hτ⟩⟩
  have C' : Continuous (fun t : ℝ ↦ (x,t)) := continuous_const.prodMk continuous_id
  have B : Tendsto (fun t : ℝ ↦ (x,t)) (𝓝[Icc 0 T] τ) (𝓝[slab T] (x,τ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨C'.continuousAt.continuousWithinAt, Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[Icc 0 T] τ, t ∈ Icc 0 T)
        (fun _ ht ↦ ⟨mem_univ _,ht⟩)⟩
  exact ⟨A.eventually h,B.eventually h⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rescale_germ {c T τ : ℝ} (hc : 0 < c) {x : ℝ³} {f g : ℝ³ → ℝ → E}
    (h : uncurry f =ᶠ[𝓝[slab T] (x,τ)] uncurry g) :
    uncurry (rescale c f) =ᶠ[𝓝[slab (c*T)] (x,c*τ)] uncurry (rescale c g) := by
  let J (p : ℝ³ × ℝ) := (p.1,p.2/c)
  have hJ : Continuous J := continuous_fst.prodMk (continuous_snd.div_const c)
  have hval : J (x,c*τ) = (x,τ) := by simp [J,hc.ne']
  have A : Tendsto J (𝓝[slab (c*T)] (x,c*τ)) (𝓝[slab T] (x,τ)) := by
    rw [← hval]
    exact tendsto_nhdsWithin_iff.mpr ⟨hJ.continuousAt.continuousWithinAt,
      Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ p in 𝓝[slab (c*T)] (x,c*τ), p ∈ slab (c*T))
        (fun _ hp ↦ ⟨mem_univ _,div_mem hc hp.2⟩)⟩
  exact A.eventually h

theorem residual_congr {ε T t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ³} {f g : ℝ³ → ℝ → ℂ}
    (h : uncurry f =ᶠ[𝓝[slab T] (x,t)] uncurry g) : gpResidual ε T f x t = gpResidual ε T g x t := by
  obtain ⟨hs,ht'⟩ := germs ht h
  simp only [gpResidual, ht'.derivWithin_eq_of_mem ht, (laplacian_congr_nhds hs).eq_of_nhds,
    hs.eq_of_nhds]

end GPFilament.FarResidual
