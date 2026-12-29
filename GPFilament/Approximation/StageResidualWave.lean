/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleWaveExterior
import GPFilament.Approximation.CycleWaveBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Recovering the cut residual from the outer wave -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.StageResidual

open FarSource PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem outerWave_order {ε T A B D : ℝ} {m n : ℕ} {F H a b : Field}
    (h : IsOuterWave ε T m A B D F H a b) (hn : n ≤ m) : IsOuterWave ε T n A B D F H a b :=
  ⟨h.smooth,h.initial,h.wave,h.amplitude,CycleWave.slab_mono h.value hn le_rfl,
    fun j ↦ ⟨CycleWave.slab_mono (h.gradient j).1 hn le_rfl,
      CycleWave.sobolev_mono (h.gradient j).2 hn le_rfl⟩,
    ⟨CycleWave.slab_mono h.rate.1 hn le_rfl,CycleWave.sobolev_mono h.rate.2 hn le_rfl⟩,
    ⟨CycleWave.slab_mono h.size.1 hn le_rfl,CycleWave.sobolev_mono h.size.2 hn le_rfl⟩,
    ⟨CycleWave.slab_mono h.size_rate.1 hn le_rfl,CycleWave.sobolev_mono h.size_rate.2 hn le_rfl⟩⟩

theorem cutReal_eq {ε T : ℝ} (hε : 0 < ε) (hc : 0 < FarResidual.scale ε) (hT : 0 < T)
    {χ : Field} {U : ℝ³ → ℝ → ℂ}
    (hCut : ContDiffOn ℝ ∞ (uncurry (cutResidual ε (FarResidual.scale ε*T) χ U))
      (slab (FarResidual.scale ε*T))) {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    let c := FarResidual.scale ε
    let H₂ := CycleWave.imagResidual ε T c χ U
    CycleWave.realResidual ε T c χ U x τ = ε ^ 2 *
      (slabRate T H₂ x τ / (√2 * ε) +
        ⟪phaseGradient (U · (c*τ)) x, gradient (H₂ · τ) x⟫_ℝ -
        CycleWave.source ε T c χ U x τ) := by
  dsimp only
  rw [CycleWave.source_eq hc hT hCut hτ]
  field_simp [hε.ne']
  ring

private theorem outerAmplitude_eq {ε T A B D : ℝ} {m : ℕ} {F H a b : Field}
    (hw : IsOuterWave ε T m A B D F H a b) {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    H x τ = 2 * b x τ - (√2 * ε) * slabRate T a x τ := by
  rw [hw.amplitude x τ hτ]
  ring

/-- The imaginary cut residual has finite-order square-integrable jets from the amplitude and phase rate alone. -/
theorem outerImag_square {ε T A B D : ℝ} (hε : 0 ≤ ε) (hT : 0 < T) {m : ℕ} {F H a b : Field}
    (hw : IsOuterWave ε T m A B D F H a b) :
    Square T m (2 * ((2:ℝ) * (m+1)*B + (√2 * ε) * (m+1)*A)) H := by
  have hb := square_of_sobolev hT hw.smooth.2 hw.size.2
  have ha := square_of_sobolev hT (smooth_rate hT hw.smooth.1) hw.rate.2
  have hp : 0 ≤ √2 * ε := by positivity
  have hs := square_add hT (square_scale hT 2 hb) (square_scale hT (-(√2 * ε)) ha)
  have he : |-(√2 * ε)| = √2 * ε := by rw [abs_neg,abs_of_nonneg hp]
  rw [he, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hs
  have hh : Square T m (2*(2*((m+1)*B)+(√2*ε)*((m+1)*A))) H :=
    hs.congr (fun x τ hτ ↦ by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg] using
        (outerAmplitude_eq hw (x := x) (τ := τ) hτ))
  convert hh using 1
  ring

/-- The wave equation recovers the source in the same Sobolev scale as the first derivatives of the phase. -/
theorem outerSource_square {ε T A B D : ℝ} (hT : 0 < T) {m : ℕ} {F H a b : Field}
    (hw : IsOuterWave ε T (m+1) A B D F H a b) :
    Square T m (30 * (m+2) * A) F := by
  let Q := ((m:ℝ)+2)*A
  have hQ : 0 ≤ Q := by positivity [hw.rate.2.1]
  have ht := square_of_sobolev hT (smooth_rate hT hw.smooth.1) hw.rate.2
  have hx (i : Fin 3) := square_of_sobolev hT (smooth_dx hT hw.smooth.1 i) (hw.gradient i).2
  have hτ : Square T m Q (rate T (rate T a)) := by
    simpa only [Q,Nat.cast_add,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num,add_assoc] using ht.rate hT
  have hx' (i : Fin 3) : Square T m Q (dx i (dx i a)) := by
    simpa only [Q,Nat.cast_add,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num,add_assoc] using (hx i).dx hT i
  have hneg : Square T m Q ((-1:ℝ) • rate T (rate T a)) := by
    simpa only [abs_neg,abs_one,one_mul] using square_scale hT (-1) hτ
  have hsum := square_add hT (square_add hT hneg (hx' 0)) (square_add hT (hx' 1) (hx' 2))
  refine (hsum.mono le_rfl (show 2*(2*(Q+Q)+2*(Q+Q)) ≤ 30*(m+2)*A by
    calc
      _ ≤ 30*Q := by linarith
      _ = _ := by dsimp [Q]; ring)).congr ?_
  intro x τ hτ'
  rw [← hw.wave x τ hτ', FarSource.lap_eq hw.smooth.1 x hτ', Fin.sum_univ_three]
  change -slabRate T (slabRate T a) x τ + _ = (-1:ℝ)*rate T (rate T a) x τ + _ + (_ + _)
  change -rate T (rate T a) x τ + _ = _
  ring

/-- Scale space and leave the fast time unchanged. -/
def scaledSpace (ε : ℝ) (f : Field) : Field := fun x τ ↦ f (ε • x) τ

/-- Spatial compression of a square majorant loses at most two inverse powers in its square root. -/
theorem square_scaledSpace {ε T A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T)
    {m : ℕ} {f : Field} (hf : Square T m A f) :
    Square T m (ε⁻¹^2*A) (scaledSpace ε f) := by
  let L : (ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ) := (ε • fst ℝ ℝ³ ℝ).prod (snd ℝ ℝ³ ℝ)
  let A' := L.toContinuousAffineMap
  have hm : MapsTo A' (slab T) (slab T) := fun _ h ↦ ⟨mem_univ _,h.2⟩
  have hL : ‖L‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(ε • x.1,x.2)‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def,norm_smul,Real.norm_of_nonneg hε.le]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans (norm_fst_le x)) (norm_snd_le x)
  refine ⟨hf.1.comp L.contDiff.contDiffOn hm,by positivity [hf.2.1],?_⟩
  intro τ hτ
  obtain ⟨H,hi,hI,hH⟩ := hf.2.2 τ hτ
  refine ⟨fun x ↦ H (ε • x),hi.comp_smul hε.ne',?_,?_⟩
  · rw [Measure.integral_comp_smul_of_nonneg volume (fun x ↦ H x ^ 2) ε (hR := hε.le)]
    rw [finrank_euclideanSpace_fin,smul_eq_mul,← inv_pow,mul_pow,← pow_mul]
    norm_num
    have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
    have hp : (ε^3)⁻¹ ≤ (ε^4)⁻¹ := by
      simpa only [inv_pow] using pow_le_pow_right₀ hεinv (show (3:ℕ) ≤ 4 by norm_num)
    exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans
      (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  · intro k hk x
    have hU := Wave.slab_uniqueDiff hT
    have he := affine_iterated_bound A' hU hU hm (show (x,τ) ∈ slab T from ⟨mem_univ x,hτ⟩)
      (hf.1.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact (he.trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg L) hL))).trans (hH k hk (ε • x))

/-- The normalized real part of the cut residual is a square-integrable combination
of the source, the wave rate, and the bounded drift times the amplitude gradient. -/
theorem realResidual_square {ε T A B D J : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T)
    {m : ℕ} {F H a b Y : Field} {K : Fin 3 → Field}
    (hw : IsOuterWave ε T (m+1) A B D F H a b)
    (hK : ∀ i, Bounded T m J (K i))
    (hY : ∀ x t, t ∈ Icc 0 T →
      Y x t = (ε / √2) * scaledSpace ε (rate T H) x t -
        ε^2 * scaledSpace ε F x t +
        ∑ i, (K i) x t * scaledSpace ε (dx i H) x t) :
    let Q := 2 * ((2:ℝ) * (m+2)*B + (√2 * ε) * (m+2)*A)
    Square T m (24 * ε⁻¹^2 * (Q + 30*(m+2)*A + (2:ℝ)^m*J*Q)) Y := by
  let Q := 2 * ((2:ℝ) * (m+2)*B + (√2 * ε) * (m+2)*A)
  let Z := ε⁻¹^2
  have hH : Square T (m+1) Q H := by
    simpa only [Q,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1 = 2 by norm_num] using
      outerImag_square hε.le hT hw
  have hF := outerSource_square hT hw
  have hJ := (hK 0).2.1
  have hq := hH.2.1
  have ha := hw.rate.2.1
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have hcoeff : 0 ≤ ε/√2 := by positivity
  have hcoeff' : ε / √2 ≤ 1 := (div_le_one (by positivity)).2
    (hε₁.trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]))
  have hTime₀ := square_scale hT (ε/√2) (square_scaledSpace hε hε₁ hT (hH.rate hT))
  have hTime : Square T m (Z*Q) ((ε/√2) • scaledSpace ε (rate T H)) :=
    hTime₀.mono le_rfl (by rw [abs_of_nonneg hcoeff]; exact mul_le_of_le_one_left (by positivity) hcoeff')
  have hSource₀ := square_scale hT (-(ε^2)) (square_scaledSpace hε hε₁ hT hF)
  have he2 : ε^2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hSource : Square T m (Z*(30*(m+2)*A)) ((-(ε^2)) • scaledSpace ε F) :=
    hSource₀.mono le_rfl (by
      rw [abs_neg,abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_of_le_one_left (by positivity) he2)
  have hProd (i : Fin 3) := square_mul hT (hK i) (square_scaledSpace hε hε₁ hT (hH.dx hT i))
  have hProd' (i : Fin 3) :
      Square T m (Z*((2:ℝ)^m*J*Q)) (K i * scaledSpace ε (dx i H)) := by
    convert hProd i using 1
    dsimp [Z]
    ring
  have hProdSum := square_add hT (hProd' 0) (square_add hT (hProd' 1) (hProd' 2))
  have hAll := square_add hT (square_add hT hTime hSource) hProdSum
  dsimp only
  refine (hAll.mono le_rfl ?_).congr ?_
  · have hZQ : 0 ≤ Z*Q := mul_nonneg hz hq
    have hZF : 0 ≤ Z*(30*(m+2)*A) := by positivity
    have hZP : 0 ≤ Z*((2:ℝ)^m*J*Q) := by positivity
    change _ ≤ 24*Z*(Q + 30*(m+2)*A + (2:ℝ)^m*J*Q)
    nlinarith only [hZQ,hZF,hZP]
  · intro x τ hτ
    rw [hY x τ hτ,Fin.sum_univ_three]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
    ring

end GPFilament.StageResidual
