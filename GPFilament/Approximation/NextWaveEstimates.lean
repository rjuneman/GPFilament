/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.NextWaveDipole
public import GPFilament.Wave.Mixed
import GPFilament.Approximation.TransferSourceTime
import all GPFilament.Wave.Mixed
import all GPFilament.Wave.KirchhoffFormula

/-! # Combining the wave estimates on the fast-time slab -/

@[expose] public noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace GPFilament.NextWave

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure WaveBounds (T : ℝ) (n : ℕ) (B : ℝ) (a : Field) : Prop where
  bounded : Bounded T n B a
  energy : ∀ k, 1 ≤ k → k ≤ n → ∀ t ∈ Icc 0 T,
    Integrable (fun x ↦ jet T a k x t ^ 2) ∧ (∫ x, jet T a k x t ^ 2) ≤ B^2

theorem WaveBounds.congr {T B : ℝ} {n : ℕ} {a b : Field} (h : WaveBounds T n B a)
    (he : ∀ x t, t ∈ Icc 0 T → b x t = a x t) : WaveBounds T n B b := by
  refine ⟨h.bounded.congr he, fun k hk hn t ht ↦ ?_⟩
  simpa only [jet_congr he k _ ht] using h.energy k hk hn t ht

theorem WaveBounds.add {T A B : ℝ} (hT : 0 < T) {n : ℕ} {a b : Field}
    (ha : WaveBounds T n A a) (hb : WaveBounds T n B b) :
    WaveBounds T n (2 * (A+B)) (a+b) := by
  have ha0 := ha.bounded.2.1
  have hb0 := hb.bounded.2.1
  have hpos := add_nonneg ha0 hb0
  refine ⟨(weighted_add hT ha.bounded hb.bounded).mono le_rfl (by linarith) (fun _ ↦ zero_le_one), ?_⟩
  intro k hk hn t ht
  obtain ⟨hai,hA⟩ := ha.energy k hk hn t ht
  obtain ⟨hbi,hB⟩ := hb.energy k hk hn t ht
  let M (x : ℝ³) := 2 * (jet T a k x t ^ 2 + jet T b k x t ^ 2)
  have hi : Integrable M := (hai.add hbi).const_mul 2
  have hle (x : ℝ³) : jet T (a+b) k x t ^ 2 ≤ M x := by
    have hp : (x,t) ∈ FarSource.slab T := ⟨mem_univ _, ht⟩
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (TransferSource.sum_jet (Wave.slab_uniqueDiff hT) hp (ha.bounded.1 _ hp) (hb.bounded.1 _ hp) k) 2).trans ?_
    dsimp [M]
    nlinarith only [sq_nonneg (jet T a k x t - jet T b k x t)]
  have hs := (jet_measurable (f := a+b) hT (ha.bounded.1.add hb.bounded.1) k ht).pow 2
  have H := hi.mono' hs.aestronglyMeasurable (.of_forall fun x ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hle x))
  refine ⟨H, (integral_mono H hi hle).trans ?_⟩
  dsimp only [M]
  rw [integral_const_mul, integral_add hai hbi]
  nlinarith only [hA, hB, sq_nonneg A, sq_nonneg B, mul_nonneg ha0 hb0]

theorem WaveBounds.direction {T B : ℝ} (hT : 0 < T) {n : ℕ} {a : Field} (h : WaveBounds T (n+1) B a)
    {v : ℝ³ × ℝ} (hv : ‖v‖ ≤ 1) :
    HasSobolevBound T n B (FarSource.direction T v a) := by
  refine ⟨h.bounded.2.1, fun k hk t ht ↦ ?_⟩
  obtain ⟨hi,hI⟩ := h.energy (k+1) (by omega) (by omega) t ht
  have he (x : ℝ³) : jet T (FarSource.direction T v a) k x t ^ 2 ≤ jet T a (k+1) x t ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (dir_jet hT hv h.bounded.1 k x ht) 2
  have hm := (jet_measurable hT (direction_smooth hT v h.bounded.1) k ht).pow 2
  have hdi := hi.mono' hm.aestronglyMeasurable (.of_forall fun x ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he x))
  exact ⟨hdi, (integral_mono hdi hi he).trans hI⟩

theorem WaveBounds.square_direction {T B : ℝ} (hT : 0 < T) {n : ℕ} {a : Field}
    (h : WaveBounds T (n+1) B a) {v : ℝ³ × ℝ} (hv : ‖v‖ ≤ 1) :
    Square T n (((n:ℝ)+1)*B) (FarSource.direction T v a) :=
  square_of_sobolev hT (direction_smooth hT _ h.bounded.1) (h.direction hT hv)

private theorem fast_length {ε T G : ℝ} (he : 0 < ε) (hG : 1 ≤ G)
    (hlen : ε * (1+T) ≤ G) : √(1+T) * ε ≤ G * √ε := by
  have hsqrt : √G ≤ G := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith, by nlinarith⟩
  calc
    √(1+T) * ε = √(1+T) * (√ε * √ε) := by rw [Real.mul_self_sqrt he.le]
    _ = √(ε*(1+T)) * √ε := by rw [Real.sqrt_mul he.le]; ring
    _ ≤ G * √ε := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hlen).trans hsqrt) (Real.sqrt_nonneg _)

theorem wave_congr {T : ℝ} {f g : Field} (he : ∀ x t, t ∈ Icc 0 T → f x t = g x t)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : kirchhoff f x t = kirchhoff g x t :=
  GPFilament.kirchhoff_congr he x ht

theorem wave_add {T : ℝ} (hT : 0 < T) {f g : Field} (hf : Smooth T f) (hg : Smooth T g)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    kirchhoff (f+g) x t = kirchhoff f x t + kirchhoff g x t :=
  kirchhoff_add_on hT hf hg (show (x,t) ∈ FarSource.slab T from ⟨mem_univ _,ht⟩)

theorem mixed_scaled (n : ℕ) (L S : ℝ) (hL : 0 ≤ L) (hS : 0 ≤ S) :
    ∃ C ≥ 0, ∀ {ε T G A : ℝ} {f g : Field}, 0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G →
      ε*(1+T) ≤ G → Real.log (2+T) ≤ G → 0 ≤ A →
      Cubic T (n+5) (L*G*(ε*A)) f → Square T (n+5) (S*G*(ε^2*A)) g →
      WaveBounds T n (C*G^3*(√ε*A)) (kirchhoff (f+g)) := by
  obtain ⟨K,hK⟩ := mixed_wave (n+2)
  let C := |K| * (L+S)
  refine ⟨C, by positivity, fun {ε T G A f g} he he₁ hT hG hlen hlog hA hf hg ↦ ?_⟩
  have hG0 : 0 ≤ G := by linarith
  have hlog0 : 0 ≤ Real.log (2+T) := Real.log_nonneg (by linarith)
  have hlen' := fast_length he hG hlen
  have he' : ε ≤ √ε := by
    apply (Real.le_sqrt he.le he.le).mpr
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  obtain ⟨hE,hP⟩ := hK hT hf.1 hg.1 hf.2.2 (hg.sobolevBound hT)
  have hloc : √(1+T) * Real.log (2+T) * (L*G*(ε*A)) ≤ L*G^3*(√ε*A) := by
    calc
      _ = (√(1+T)*ε) * Real.log (2+T) * (L*G*A) := by ring
      _ ≤ (G*√ε)*G*(L*G*A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hlen' hlog hlog0 (by positivity)) (by positivity)
      _ = _ := by ring
  have hsob : (1+T)*(S*G*(ε^2*A)) ≤ S*G^3*(√ε*A) := by
    calc
      _ = (ε*(1+T))*ε*(S*G*A) := by ring
      _ ≤ G*√ε*(S*G*A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hlen he' he.le hG0) (by positivity)
      _ = S*G^2*(√ε*A) := by ring
      _ ≤ _ := by gcongr; nlinarith
  let E := √(1+T) * Real.log (2+T) * (L*G*(ε*A)) + (1+T)*(S*G*(ε^2*A))
  let P := Real.log (2+T) * (L*G*(ε*A)) + (1+T)*(S*G*(ε^2*A))
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hPE : P ≤ E := by
    have hsqrt : 1 ≤ √(1+T) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
    dsimp only [P,E]
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hlog0 hsqrt) (by positivity)) _
  have hEn : 0 ≤ E := hP0.trans hPE
  have hEmax : |K| * E ≤ C*G^3*(√ε*A) :=
    (mul_le_mul_of_nonneg_left (add_le_add hloc hsob) (abs_nonneg K)).trans_eq (by unfold C; ring)
  refine ⟨⟨kirchhoff_contDiffOn hT (hf.1.add hg.1), by positivity, ?_⟩, ?_⟩
  · intro k hk x t ht
    rw [Pi.one_apply,mul_one]
    exact (hP k (by omega) x t ht).trans ((mul_le_mul (le_abs_self K) hPE hP0 (abs_nonneg K)).trans hEmax)
  · intro k hk hn t ht
    obtain ⟨hi,hb⟩ := hE k hk (by omega) t ht
    exact ⟨hi, hb.trans (by
      rw [← sq_abs, abs_mul, abs_of_nonneg hEn]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg K) hEn) hEmax 2)⟩

theorem dipole_scaled {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (j : Fin 3) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε T G A : ℝ} {c : Fin 3 → ℝ → ℝ}, 0 < ε → 0 < T → 1 ≤ G →
      ε*(1+T) ≤ G → 0 ≤ A → ContDiffOn ℝ ∞ (c j) (Icc 0 T) →
      (∀ k ≤ n+5, ∀ t ∈ Icc 0 T, |iteratedDerivWithin k (c j) (Icc 0 T) t| ≤ ε*A) →
      WaveBounds T n (C*G^3*(√ε*A)) (kirchhoff (dipoleSource η c j)) := by
  obtain ⟨K,hK⟩ := dipole_wave hη hs j (n+2)
  obtain ⟨D,_,hD⟩ := dipole_source_bound hη hs (n+5) j
  refine ⟨|K|, abs_nonneg _, fun {ε T G A c} he hT hG hlen hA hc hb ↦ ?_⟩
  have h0 : 0 ≤ √(1+T)*(ε*A) := by positivity
  have hm : |K| * (√(1+T)*(ε*A)) ≤ |K| * G^3*(√ε*A) := by
    calc
      _ = |K| * ((√(1+T)*ε)*A) := by ring
      _ ≤ |K| * ((G*√ε)*A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (fast_length he hG hlen) hA) (abs_nonneg _)
      _ ≤ _ := by
        rw [show |K| * (G * √ε * A) = |K| * G * (√ε*A) by ring]
        have hpow : G ≤ G^3 := by
          simpa only [pow_one] using (pow_le_pow_right₀ hG (show (1:ℕ) ≤ 3 by decide))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (by positivity)
  obtain ⟨hE,hP⟩ := hK hT hc (fun k hk t ht ↦ hb k (by omega) t ht)
  have hf : Bounded T (n+5) (D*(ε*A)) (dipoleSource η c j) := hD hT (by positivity) hc hb
  refine ⟨⟨kirchhoff_contDiffOn hT hf.1, by positivity, ?_⟩, ?_⟩
  · intro k hk x t ht
    rw [Pi.one_apply,mul_one]
    exact (hP k (by omega) x t ht).trans (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_abs_self K) h0).trans hm)
  · intro k hk hn t ht
    obtain ⟨hi,hb⟩ := hE k hk (by omega) t ht
    refine ⟨hi,hb.trans ?_⟩
    rw [mul_assoc K, ← sq_abs, abs_mul, abs_of_nonneg h0]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg K) h0) hm 2

end GPFilament.NextWave
