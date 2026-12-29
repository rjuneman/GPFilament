/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingMeanZero
public import GPFilament.Inner.MatchingModeData
import GPFilament.Planar.ModeSum
import all GPFilament.Planar.ModeGreen
import all GPFilament.Planar.InverseKernelWeights

/-! # Decay of the inverse with zero phase mean -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function Asymptotics
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament

open EuclideanSpace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Matching

private theorem modeWeight_small {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    1/2 ≤ modeWeight (-1) r := by
  have H := (inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (by linarith : 0 < 1+r)).mpr
    (by linarith : 1+r ≤ 2)
  have hl : 1 ≤ (1+Real.log (1+r))^2 := by
    have := Real.log_nonneg (by linarith : 1 ≤ 1+r)
    nlinarith
  unfold modeWeight
  rw [Real.rpow_neg_one]
  exact ((show (1:ℝ)/2 = (2:ℝ)⁻¹ by norm_num).trans_le H).trans
    (le_mul_of_one_le_right (by positivity) hl)

private theorem modeWeight_large {r : ℝ} (hr : 1 ≤ r) :
    r⁻¹ * (1+Real.log r)^2 ≤ 2 * modeWeight (-1) r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hi : r⁻¹ ≤ 2 * (1+r)⁻¹ := by
    field_simp [hr₀.ne',show 1+r ≠ 0 by positivity]
    linarith
  have hl := pow_le_pow_left₀ (by linarith [Real.log_nonneg hr] : 0 ≤ 1+Real.log r)
    (by linarith [Real.log_le_log hr₀ (show r ≤ 1+r by linarith)] :
      1+Real.log r ≤ 1+Real.log (1+r)) 2
  unfold modeWeight
  rw [Real.rpow_neg_one,← mul_assoc]
  exact mul_le_mul hi hl (sq_nonneg _) (by positivity)

private theorem exteriorWeight_large {r : ℝ} (hr : 1 ≤ r) :
    exteriorWeight r ≤ 18 * modeWeight (-1) r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hl : modeLog r ≤ 3*(1+Real.log r) := by
    unfold modeLog
    linarith [Real.log_nonneg hr]
  have H : exteriorWeight r ≤ 9 * (r⁻¹ * (1+Real.log r)^2) := by
    unfold exteriorWeight
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold modeLog; linarith [Real.log_nonneg hr]) hl 2) (by positivity)).trans_eq (by ring)
  exact H.trans ((mul_le_mul_of_nonneg_left (modeWeight_large hr) (by norm_num)).trans_eq (by ring))

set_option maxHeartbeats 800000 in
private theorem exists_decaying_fixed_block {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (k : ℕ) (l : ModeType) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : planarSource} {A : ℝ},
      HasOrder w 0 A (-3) (-1) 0 h → SatisfiesOrthogonality w h →
      (∀ r > 0, phaseMean w h r = 0) →
      HasOrder w 1 A 0 (-1) 2 (normalizedLowInverse hw h) →
      ∀ r > 0, let v := planarModeCoeff (psi w (normalizedLowInverse hw h)) k l r
        |v 0| ≤ C*A*modeWeight (-1) r ∧ |v 1| ≤ C*A*modeWeight (-1) r := by
  obtain ⟨B,hB,hsmall⟩ := mode_small_bound hw
  obtain ⟨D,hD,hsource⟩ := exists_planar_mode_source hw 0
  obtain ⟨G,hG,hprofile⟩ := exists_logDeriv_order hw 0
  obtain ⟨T,hT,htrans⟩ := translation_amplitude hw l
  let E := max 4 T
  have hE : 0 ≤ E := (show (0:ℝ) ≤ 4 by norm_num).trans (le_max_left ..)
  let J := 8+D+16*G+2*(k:ℝ)*E
  have hJ : 0 ≤ J := by unfold J; positivity
  let C := max (2*B) (18*J+8)
  have hC : 0 ≤ C := (mul_nonneg (by norm_num) hB).trans (le_max_left ..)
  refine ⟨C,hC,fun {h A} hh horth hmean ho ↦ ?_⟩
  let u := normalizedLowInverse hw h
  let v := planarModeCoeff (psi w u) k l
  let v' := planarModeCoeff (radialDeriv (psi w u)) k l
  let f := planarModeCoeff (psi w h) k l
  have hu := normalizedLowInverse_spec hw h
  have hA := (norm_nonneg _).trans (hh.core 0 le_rfl 0 (by simp))
  have hSource : IsModeSource (-1) (-1) (D*A) f := by
    simpa only [Nat.cast_zero,pow_zero,div_one,show (-1:ℝ)-2 = -3 by norm_num] using
      hsource (p := -1) (q := -1) (PlanarSource.smooth h) (PlanarSource.compact h)
        (by simpa only [show (-1:ℝ)-2 = -3 by norm_num] using hh) k l
  have hSm := hsmall hu.1 hu.2.2.2.1 ho k l
  have hData := mode_exterior_data hw hu.1 ho k l
  have hR : ∀ r > 0, r ≤ 1 → ∀ i : Fin 2, |v r i| ≤ C*A*modeWeight (-1) r := by
    intro r hr hr₁ i
    have H := (EuclideanSpace.abs_apply_le_norm _ i).trans (hSm r hr hr₁)
    exact H.trans (by
      calc
        _ = (2*B*A)*(1/2) := by ring
        _ ≤ (2*B*A)*modeWeight (-1) r := mul_le_mul_of_nonneg_left (modeWeight_small hr hr₁) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show 2*B ≤ C from le_max_left ..) hA)
          (by unfold modeWeight; positivity))
  have hExt : ∀ r ≥ 1, |v r 1| ≤ C*A*modeWeight (-1) r := by
    intro r hr
    have H := (hData r hr).2.1
    refine H.trans ?_
    have h := mul_le_mul_of_nonneg_left (modeWeight_large hr) (show 0 ≤ 4*A by positivity)
    have h₈ : 8 ≤ C := by
      exact (by linarith : (8:ℝ) ≤ 18*J+8).trans (le_max_right ..)
    calc
      _ = 4*A*(r⁻¹*(1+Real.log r)^2) := by ring
      _ ≤ 4*A*(2*modeWeight (-1) r) := h
      _ = 8*A*modeWeight (-1) r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₈ hA)
        (by unfold modeWeight; positivity)
  intro r hr
  by_cases hr₁ : r ≤ 1
  · exact ⟨hR r hr hr₁ 0,hR r hr hr₁ 1⟩
  have hr₁' : 1 ≤ r := (lt_of_not_ge hr₁).le
  refine ⟨?_,hExt r hr₁'⟩
  by_cases hk : k = 0
  · simp only [hk,planarModeCoeff,ite_true,normalized_modeZero_phase_zero hw h hmean r hr,abs_zero]
    unfold modeWeight
    positivity
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hmode : IsRegularMode w k l.sign f v v' := by
    simpa only [ite_eq_right hk] using isRegularMode_planarModeCoeff hw hu.1 hu.2.1 hu.2.2.1 k l
  have hODE := phaseMode_equation hmode
  have hinit : |v 1 0| ≤ J*A := by
    have H := (hData 1 le_rfl).1
    simp only [Real.log_one,add_zero,one_pow,mul_one] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by unfold J; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hE]) hA)
  have hgrow : (fun r ↦ v r 0) =o[atTop] id := by
    refine (IsBigO.of_bound (8*A) ?_).trans_isLittleO logSquare_littleO
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hss
    rw [Real.norm_eq_abs (v s 0),Real.norm_of_nonneg (sq_nonneg (1+Real.log s))]
    exact (hData s hss).1
  have hF (s : ℝ) (hs : 1 ≤ s) : |eulerMode k (fun t ↦ v t 0) s| ≤
      (J*A)*s⁻¹^3*((((k:ℝ)^2)-1)*modeLog s^2+modeLog s) := by
    have hs₀ := zero_lt_one.trans_le hs
    let W := ((k:ℝ)^2-1)*modeLog s^2+modeLog s
    let ℓ := 1+Real.log s
    have hle : 1 ≤ ℓ := by unfold ℓ; linarith [Real.log_nonneg hs]
    have hW₁ : modeLog s ≤ W := by
      have hh : 0 ≤ (k:ℝ)^2-1 := by nlinarith
      exact le_add_of_nonneg_left (mul_nonneg hh (sq_nonneg _))
    have hW₂ : 1 ≤ W := (by unfold modeLog; linarith [Real.log_nonneg hs] : 1 ≤ modeLog s).trans hW₁
    have hlog : ℓ ≤ s := by unfold ℓ; linarith [Real.log_le_sub_one_of_pos hs₀]
    have hrinv := inv_le_one_of_one_le₀ hs
    have hL : ℓ ≤ modeLog s := by unfold ℓ modeLog; linarith
    have hL' : s⁻¹*ℓ^2 ≤ W := by
      have H : s⁻¹*ℓ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (inv_mul_cancel₀ hs₀.ne')
      calc
        _ = (s⁻¹*ℓ)*ℓ := by ring
        _ ≤ 1*ℓ := mul_le_mul_of_nonneg_right H (zero_le_one.trans hle)
        _ ≤ W := by rw [one_mul]; exact hL.trans hW₁
    have hAmp : |v s 1| ≤ E*A*s⁻¹*W := by
      by_cases hk' : k = 1
      · have H := htrans hh horth ho hu.1 hu.2.1 hu.2.2.1 s hs
        have hHv : |v s 1| ≤ T*A*s⁻¹*modeLog s := by
          simpa [v,hk',planarModeCoeff] using H
        exact hHv.trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show T ≤ E from le_max_right ..) hA)
            (by positivity)) hW₁ (by unfold modeLog; linarith [Real.log_nonneg hs]) (by positivity))
      · have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have hww : ℓ^2 ≤ W := by
          have H1 : 1 ≤ (k:ℝ)^2-1 := by nlinarith
          have H2 : 0 ≤ modeLog s := (zero_le_one.trans hle).trans hL
          calc
            _ ≤ modeLog s^2 := pow_le_pow_left₀ (zero_le_one.trans hle) hL 2
            _ ≤ ((k:ℝ)^2-1)*modeLog s^2 := le_mul_of_one_le_left (sq_nonneg _) H1
            _ ≤ W := le_add_of_nonneg_right H2
        exact (hData s hs).2.1.trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 4 ≤ E from le_max_left ..) hA)
            (by positivity)) hww (sq_nonneg _) (by positivity))
    have hβ : |deriv w s/w s| ≤ G*s⁻¹^3 := by
      have H := hprofile 0 le_rfl s hs
      simpa only [iteratedDeriv_zero,Nat.cast_zero,sub_zero,Real.rpow_neg hs₀.le,
        show (3:ℝ) = ((3:ℕ):ℝ) from rfl,Real.rpow_natCast,inv_pow] using H
    have hσ : |l.sign| = 1 := by cases l <;> norm_num [ModeType.sign]
    have hsrc : |f s 0| ≤ D*A*s⁻¹^3 := by
      have H := (hSource.outer s hs).1
      simpa only [show (-1:ℝ)-2 = -3 by norm_num,Real.rpow_neg hs₀.le,
        show (3:ℝ) = ((3:ℕ):ℝ) from rfl,Real.rpow_natCast,inv_pow] using H
    have hcouple : |2 * l.sign * (k:ℝ) * s⁻¹^2 * v s 1| ≤
        (2*(k:ℝ)*E)*A*s⁻¹^3*W := by
      simp only [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
        abs_of_nonneg (inv_nonneg.mpr hs₀.le),show |(2:ℝ)| = 2 by norm_num,hσ,mul_one]
      calc
        _ ≤ 2*(k:ℝ)*s⁻¹^2*(E*A*s⁻¹*W) := by gcongr
        _ = _ := by ring
    have hdy : |2 * (deriv w s/w s) * v' s 0| ≤ (16*G)*A*s⁻¹^3*W := by
      simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num]
      calc
        _ ≤ 2*(G*s⁻¹^3)*(8*A*s⁻¹*ℓ^2) := by gcongr; exact (hData s hs).2.2
        _ = (16*G)*A*s⁻¹^3*(s⁻¹*ℓ^2) := by ring
        _ ≤ _ := by gcongr
    have he := (hODE s hs₀).2.2
    rw [he]
    refine ((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)).trans ?_
    have hsrc' := hsrc.trans (le_mul_of_one_le_right (by positivity : 0 ≤ D*A*s⁻¹^3) hW₂)
    have hJ' : D+16*G+2*(k:ℝ)*E ≤ J := by unfold J; linarith
    calc
      _ ≤ D*A*s⁻¹^3*W + (16*G)*A*s⁻¹^3*W + (2*(k:ℝ)*E)*A*s⁻¹^3*W :=
        add_le_add (add_le_add hsrc' hdy) hcouple
      _ = (D+16*G+2*(k:ℝ)*E)*A*s⁻¹^3*W := by ring
      _ ≤ _ := by gcongr

  have H := mode_abs_bound hk₁ (mul_nonneg hJ hA)
    (fun s hs ↦ ⟨(hODE s hs).1.differentiableAt,(hODE s hs).2.1⟩) hgrow hinit hF r hr₁'
  refine H.trans ?_
  calc
    _ ≤ (J*A)*(18*modeWeight (-1) r) :=
      mul_le_mul_of_nonneg_left (exteriorWeight_large hr₁') (mul_nonneg hJ hA)
    _ = (18*J)*A*modeWeight (-1) r := by ring
    _ ≤ _ := by
      have : 18*J ≤ C := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 8)).trans (le_max_right ..)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hA)
        (by unfold modeWeight; positivity)

set_option maxHeartbeats 600000 in
private theorem exists_decaying_blocks {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {h : planarSource} {A : ℝ},
      HasOrder w n A (-3) (-1) 0 h → SatisfiesOrthogonality w h →
      (∀ r > 0, phaseMean w h r = 0) →
      HasOrder w 1 A 0 (-1) 2 (normalizedLowInverse hw h) →
      ∀ (k : ℕ) (l : ModeType) r, 0 < r →
        let v := planarModeCoeff (psi w (normalizedLowInverse hw h)) k l r
        let B := C*A / (max 1 (k:ℝ))^n * (1+k)
        |v 0| ≤ B * modeWeight (-1) r ∧ |v 1| ≤ B * modeWeight (-1) r := by
  obtain ⟨K,D,hD,htail⟩ := exists_planar_high_tail_bound hw (p := -1) (q := -1) le_rfl n
  let I := Fin K × Fin 2
  choose B hB hb using fun i : I ↦ exists_decaying_fixed_block hw i.1 (modeTypeOfFin i.2)
  let C₀ := ∑ i : I, B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ hB i
  let C := max 1 (max D ((max 1 (K:ℝ))^n*C₀))
  refine ⟨C,le_max_left ..,fun {h A} hh hort hm ho k l r hr ↦ ?_⟩
  have hA := (norm_nonneg _).trans (hh.core 0 (Nat.zero_le _) 0 (by simp))
  have hc : 0 ≤ C := zero_le_one.trans (le_max_left ..)
  let u := normalizedLowInverse hw h
  have hu := normalizedLowInverse_spec hw h
  let W := modeWeight (-1) r
  have hW : 0 ≤ W := by unfold W modeWeight; positivity
  let d := (max 1 (k:ℝ))^n
  have hd : 0 < d := pow_pos (zero_lt_one.trans_le (le_max_left ..)) _
  have hlog : (1+r)^(-1:ℝ) ≤ W := by
    unfold W modeWeight
    have H := Real.log_nonneg (by linarith : 1 ≤ 1+r)
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  by_cases hk : K ≤ k
  · obtain ⟨a,b⟩ := htail (PlanarSource.smooth h) (PlanarSource.compact h)
      (by simpa only [show (-1:ℝ)-2 = -3 by norm_num] using hh) hu.1 hu.2.1 hu.2.2.1 k hk l r hr
    have hDC : D ≤ C := (le_max_left ..).trans (le_max_right ..)
    have hD' : D*A/d ≤ C*A/d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hA) hd.le
    have heq : max (-1:ℝ) (-1-2) = -1 := by norm_num
    rw [heq] at b
    refine ⟨a.trans ?_,b.trans ?_⟩
    · calc
        _ ≤ (C*A/d)*W := mul_le_mul hD' hlog (by positivity) (by positivity)
        _ ≤ _ := by
          change (C*A/d)*W ≤ (C*A/d*(1+(k:ℝ)))*W
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))) hW
    · have h₁ : 0 ≤ 1+(k:ℝ) := by positivity
      have H := mul_le_mul (mul_le_mul_of_nonneg_left hD' h₁) hlog (by positivity) (by positivity)
      exact H.trans_eq (by change _ = (C*A/d*(1+(k:ℝ)))*W; ring)
  · let i : I := (⟨k,lt_of_not_ge hk⟩,modeTypeFin l)
    have hlow := hb i (hh.mono (Nat.zero_le _) le_rfl) hort hm ho r hr
    have hhB : B i ≤ C₀ := Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ i)
    have hDK : d ≤ (max 1 (K:ℝ))^n := pow_le_pow_left₀ (by positivity)
      (max_le_max le_rfl (by exact_mod_cast (lt_of_not_ge hk).le)) _
    have hCb : B i*d ≤ C := (mul_le_mul hhB hDK hd.le hC₀).trans (by
      rw [mul_comm C₀]
      exact (le_max_right ..).trans (le_max_right ..))
    have hCC : B i ≤ C/d := (le_div_iff₀ hd).mpr hCb
    have H : B i*A*W ≤ (C*A/d*(1+(k:ℝ)))*W := by
      calc
        _ ≤ (C/d)*A*W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hA) hW
        _ = (C*A/d)*W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))) hW
    have he : modeTypeOfFin i.2 = l := modeTypeOfFin_modeTypeFin l
    rw [he] at hlow
    exact ⟨hlow.1.trans H,hlow.2.trans H⟩

end Matching

/-- The normalized inverse decays in both components when the source has zero phase mean. -/
theorem decaying_inverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ (C : ℝ) (L : ℕ), ∀ {h : planarSource} {A : ℝ},
      HasOrder w (4 * m + 32) A (-3) (-1) 0 h → SatisfiesOrthogonality w h →
      (∀ r > 0, phaseMean w h r = 0) →
      HasOrder w m (C * A) (-1) (-1) L (normalizedLowInverse hw h) := by
  obtain ⟨B,hB,horder⟩ := Matching.exists_lowInverse_order hw 1
  obtain ⟨D,hD,hblocks⟩ := Matching.exists_decaying_blocks hw (4*m+20)
  obtain ⟨E,_,hfinal⟩ := exists_hasOrder_of_blocks hw (p := -1) (q := -1) le_rfl m
  let P := max 1 B
  refine ⟨E*(D*P),2,fun {h A} hh ho hm ↦ ?_⟩
  have hA := (norm_nonneg _).trans (hh.core 0 (Nat.zero_le _) 0 (by simp))
  have hsmall : HasOrder w 24 A (-2) (-1) 0 h :=
    (hh.mono (by omega) le_rfl).mono_weights (by norm_num) le_rfl le_rfl
  have hu := normalizedLowInverse_spec hw h
  have huO : HasOrder w 1 (P*A) 0 (-1) 2 (normalizedLowInverse hw h) :=
    (horder hsmall ho).mono le_rfl (mul_le_mul_of_nonneg_right (show B ≤ P from le_max_right ..) hA)
  have hhP : HasOrder w (4*m+20) (P*A) (-3) (-1) 0 h :=
    hh.mono (by omega) (le_mul_of_one_le_left hA (le_max_left ..))
  have hhD : HasOrder w (4*m+20) (D*(P*A)) ((-1:ℝ)-2) (-1) 0 h := by
    simpa only [show (-1:ℝ)-2 = -3 by norm_num] using
      hhP.mono le_rfl (le_mul_of_one_le_left (by positivity) hD)
  have H := hfinal (PlanarSource.smooth h) hu.1 hu.2.1 hhD
    (fun k l r hr ↦ by
      simpa only [show max (-1:ℝ) (-1-2) = -1 by norm_num, mul_assoc] using hblocks hhP ho hm huO k l r hr)
  simpa only [show max (-1:ℝ) (-1-2) = -1 by norm_num,mul_assoc] using H

end GPFilament

end
