/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.ModeProjection
public import GPFilament.Planar.PolarCartesian
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation
import Mathlib.Analysis.PSeries

/-! # Summing the weighted angular estimates -/

@[expose] public section

open Set Metric
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The phase and amplitude radial weights before restriction to the exterior. -/
def modeWeight (s r : ℝ) : ℝ := (1 + r) ^ s * (1 + Real.log (1 + r)) ^ 2

private theorem summable_mode_weight {n : ℕ} (hn : 3 ≤ n) :
    Summable fun j : ℤ => (1 + (j.natAbs : ℝ)) / (max 1 (j.natAbs : ℝ)) ^ n := by
  have hs : Summable fun k : ℕ => (1 + (k : ℝ)) / (max 1 (k : ℝ)) ^ n := by
    apply (summable_nat_add_iff 1).mp
    have hseries : Summable fun k : ℕ => (2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left 2
    refine hseries.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    let a : ℝ := ((k + 1 : ℕ) : ℝ)
    have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast (show 1 ≤ k + 1 by omega)
    have ha₀ := zero_lt_one.trans_le ha
    calc
      (1 + a) / (max 1 a) ^ n ≤ (2 * a) / a ^ n := by rw [max_eq_right ha]; gcongr; linarith
      _ ≤ (2 * a) / a ^ 3 := div_le_div_of_nonneg_left (by positivity) (pow_pos ha₀ _) (pow_le_pow_right₀ ha hn)
      _ = 2 * (1 / a ^ 2) := by field_simp [ha₀.ne']
  apply Summable.of_nat_of_neg
  · simpa only [Int.natAbs_natCast] using hs
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hs

private theorem summable_differentiated_mode_weight {n d : ℕ} (hd : d + 3 ≤ n) :
    Summable fun j : ℤ => (j.natAbs : ℝ) ^ d * ((1 + (j.natAbs : ℝ)) / (max 1 (j.natAbs : ℝ)) ^ n) := by
  refine (summable_mode_weight (show 3 ≤ n - d by omega)).of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
  let k := (j.natAbs : ℝ)
  let M := max 1 k
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j.natAbs) (le_max_right (1 : ℝ) k) d
  change k ^ d * ((1 + k) / M ^ n) ≤ _
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  change M ^ d * ((1 + k) / M ^ n) = (1 + k) / M ^ (n - d)
  rw [← Nat.sub_add_cancel (show d ≤ n by omega), pow_add]
  have he : n - d + d - d = n - d := by omega
  rw [he]
  field_simp [hM.ne']

private theorem modeWeight_le_exterior (s : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    modeWeight s r ≤ max 1 ((2 : ℝ) ^ s) * (1 + Real.log 2) ^ 2 * (r ^ s * (1 + Real.log r) ^ 2) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hW : (1 + r) ^ s ≤ max 1 ((2 : ℝ) ^ s) * r ^ s := by
    rcases le_total 0 s with hs | hs
    · have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + r) (show 1 + r ≤ 2 * r by linarith) hs
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr₀.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _))
    · exact (Real.rpow_le_rpow_of_nonpos hr₀ (by linarith : r ≤ 1 + r) hs).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hr₀.le _) (le_max_left ..))
  have hL : 1 + Real.log (1 + r) ≤ (1 + Real.log 2) * (1 + Real.log r) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + r) (show 1 + r ≤ 2 * r by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr₀.ne'] at h
    nlinarith [Real.log_nonneg hr, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  unfold modeWeight
  exact (mul_le_mul hW (pow_le_pow_left₀ (by have := Real.log_nonneg (show 1 ≤ 1 + r by linarith); linarith) hL 2)
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- A solution with summable normalized block bounds has the planar order-zero estimate. -/
theorem exists_hasOrder_zero_of_blocks {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℝ² → ℂ} {A : ℝ}, 0 ≤ A → ContDiff ℝ ∞ u →
      (∀ (k : ℕ) (l : ModeType) r, 0 < r →
        |planarModeCoeff (psi w u) k l r 0| ≤ A / (max 1 (k : ℝ)) ^ n * (1 + k) * modeWeight a r ∧
        |planarModeCoeff (psi w u) k l r 1| ≤ A / (max 1 (k : ℝ)) ^ n * (1 + k) * modeWeight b r) →
      HasOrder w 0 (C * A) a b 2 u := by
  let d (s : ℝ) := max 1 ((2 : ℝ) ^ s) * (1 + Real.log 2) ^ 2
  let L : ℝ := ∑' j : ℤ, (1 + (j.natAbs : ℝ)) / (max 1 (j.natAbs : ℝ)) ^ n
  have hL : 0 ≤ L := tsum_nonneg (fun _ => by positivity)
  have hc : ContinuousOn (fun r => modeWeight a r + modeWeight b r) (Icc 0 5) := by
    have h (s : ℝ) : ContinuousOn (modeWeight s) (Icc 0 5) := by
      unfold modeWeight
      refine (continuousOn_const.add continuousOn_id |>.rpow_const (fun r hr => ?_)).mul ?_
      · exact Or.inl (by have hr₀ : 0 ≤ r := hr.1; dsimp; positivity)
      · exact (continuousOn_const.add ((continuousOn_const.add continuousOn_id).log
          (fun r hr => by have hr₀ : 0 ≤ r := hr.1; dsimp; positivity))).pow 2
    exact (h a).add (h b)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := 2 * L * max (max B 0) (max (d a) (d b))
  have hC : 0 ≤ C := mul_nonneg (by positivity) ((le_max_right B 0).trans (le_max_left ..))
  refine ⟨C, hC, fun {u A} hA hu hbound => ?_⟩
  have hpoint y (hy : y ≠ 0) :
      |(psi w u y).re| ≤ 2 * L * A * modeWeight a ‖y‖ ∧ |(psi w u y).im| ≤ 2 * L * A * modeWeight b ‖y‖ := by
    let r := ‖y‖
    have hr : 0 < r := norm_pos_iff.mpr hy
    have hψ := (contDiffOn_psi_smooth hw hu).continuousOn.mono (show sphere (0 : ℝ²) r ⊆ {0}ᶜ by
      intro x hx
      exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hx])))
    obtain ⟨t, ht⟩ := EuclideanSpace.exists_polar y
    let U (s : ℝ) (k : ℕ) := (A * modeWeight s r) * ((1 + (k : ℝ)) / (max 1 (k : ℝ)) ^ n)
    have hs s : Summable (fun j : ℤ => U s j.natAbs) := (summable_mode_weight hn).mul_left _
    have he (s : ℝ) (k : ℕ) : A / (max 1 (k : ℝ)) ^ n * (1 + k) * modeWeight s r = U s k := by unfold U; ring
    have h₁ k l := (hbound k l r hr).1.trans_eq (he a k)
    have h₂ k l := (hbound k l r hr).2.trans_eq (he b k)
    have h := abs_re_im_le_of_planarModeCoeff hr hψ h₁ h₂ (hs a) (hs b) t
    change EuclideanSpace.polar r t = y at ht
    rw [ht] at h
    have hsum s : 2 * ∑' j : ℤ, U s j.natAbs = 2 * L * A * modeWeight s r := by
      unfold U L
      rw [tsum_mul_left]
      ring
    rwa [hsum a, hsum b] at h
  have hcore y (hy : 0 < ‖y‖) (hy₅ : ‖y‖ ≤ 5) : ‖u y‖ ≤ C * A := by
    have hy' := norm_pos_iff.mp hy
    have hb := hpoint y hy'
    have hψ : ‖psi w u y‖ ≤ 2 * L * A * (modeWeight a ‖y‖ + modeWeight b ‖y‖) :=
      (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hb.1 hb.2).trans_eq (by ring))
    have he : u y = (Complex.I * GLSolvability.vortex w y) * psi w u y := by
      rw [psi, mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy'))]
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq hy']
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw.lt_one hy).le).trans (hψ.trans ?_)
    have hbc : modeWeight a ‖y‖ + modeWeight b ‖y‖ ≤ max (max B 0) (max (d a) (d b)) :=
      (le_abs_self _).trans ((hB _ ⟨hy.le, hy₅⟩).trans ((le_max_left ..).trans (le_max_left ..)))
    exact (mul_le_mul_of_nonneg_left hbc (by positivity)).trans_eq (by unfold C; ring)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj y hy
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [norm_iteratedFDeriv_zero]
    by_cases h : y = 0
    · subst y
      have hmem : (0 : ℝ²) ∈ closure (ball 0 5 ∩ ({0}ᶜ : Set ℝ²)) := by
        rw [mem_closure_iff_nhdsWithin_neBot]
        have hball : ball (0 : ℝ²) 5 ∈ 𝓝 (0 : ℝ²) := ball_mem_nhds _ (by norm_num)
        have he : 𝓝[ball 0 5 ∩ ({0}ᶜ : Set ℝ²)] (0 : ℝ²) = 𝓝[≠] (0 : ℝ²) :=
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hball)
        rw [he]
        infer_instance
      exact ContinuousWithinAt.closure_le hmem hu.continuous.norm.continuousWithinAt continuousWithinAt_const
        (fun y hy => hcore y (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hy.2)) (mem_ball_zero_iff.mp hy.1).le)
    · exact hcore y (norm_pos_iff.mpr h) hy
  · intro j hj y hy
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero]
    have h := (hpoint y (norm_pos_iff.mp (zero_lt_one.trans_le hy))).1
    refine h.trans ((mul_le_mul_of_nonneg_left (modeWeight_le_exterior a hy) (by positivity)).trans ?_)
    have hd : d a ≤ max (max B 0) (max (d a) (d b)) := (le_max_left ..).trans (le_max_right ..)
    calc
      _ = (2 * L * d a) * A * ‖y‖ ^ a * (1 + Real.log ‖y‖) ^ 2 := by unfold d; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by positivity)) hA) (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  · intro j hj y hy
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero]
    have h := (hpoint y (norm_pos_iff.mp (zero_lt_one.trans_le hy))).2
    refine h.trans ((mul_le_mul_of_nonneg_left (modeWeight_le_exterior b hy) (by positivity)).trans ?_)
    have hd : d b ≤ max (max B 0) (max (d a) (d b)) := (le_max_right ..).trans (le_max_right ..)
    calc
      _ = (2 * L * d b) * A * ‖y‖ ^ b * (1 + Real.log ‖y‖) ^ 2 := by unfold d; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by positivity)) hA) (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)

private theorem source_polarJets {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) {a b : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → HasOrder w (4 * m + 20) A a b 0 h →
      ∀ t, |t| ≤ Real.pi →
        HasRadialAngularBounds m (4 * m) (C * A) a (polarRayJet (fun x : ℝ × ℝ => (psi w h (EuclideanSpace.polar x.1 x.2)).re) t) ∧
        HasRadialAngularBounds m (4 * m) (C * A) b (polarRayJet (fun x : ℝ × ℝ => (psi w h (EuclideanSpace.polar x.1 x.2)).im) t) := by
  obtain ⟨C, hC, hjet⟩ := exists_polar_source_jet_bound (4 * m + 20)
  refine ⟨C, hC, fun {h A} hh ho t ht => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hψ := contDiffOn_psi_smooth hw hh
  have hr' : ContDiffOn ℝ ∞ (fun x => (psi w h x).re) {0}ᶜ := Complex.reCLM.contDiff.comp_contDiffOn hψ
  have hi' : ContDiffOn ℝ ∞ (fun x => (psi w h x).im) {0}ᶜ := Complex.imCLM.contDiff.comp_contDiffOn hψ
  have h₁ := hjet hA hr'
    (fun j hj x hx => by simpa only [pow_zero, mul_one] using ho.phase j hj x hx)
  have h₂ := hjet hA hi'
    (fun j hj x hx => by simpa only [pow_zero, mul_one] using ho.amplitude j hj x hx)
  have hweight s r (hr : 1 ≤ r) : r ^ s ≤ radialLogWeight s r := by
    unfold radialLogWeight
    exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hr) _)
      (by have := Real.log_nonneg (show 1 ≤ 1 + r by linarith); nlinarith)
  constructor <;> intro j hj k hk r hr
  · exact (h₁ j k (by omega) t ht r hr).trans (mul_le_mul_of_nonneg_left (hweight _ _ hr) (mul_nonneg hC hA))
  · exact (h₂ j k (by omega) t ht r hr).trans (mul_le_mul_of_nonneg_left (hweight _ _ hr) (mul_nonneg hC hA))

private theorem exists_base_polarJets_of_blocks {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℝ² → ℂ} {A : ℝ}, 0 ≤ A → ContDiff ℝ ∞ u →
      (∀ (k : ℕ) (l : ModeType) r, 0 < r →
        |planarModeCoeff (psi w u) k l r 0| ≤ A / (max 1 (k : ℝ)) ^ (N + 20) * (1 + k) * modeWeight a r ∧
        |planarModeCoeff (psi w u) k l r 1| ≤ A / (max 1 (k : ℝ)) ^ (N + 20) * (1 + k) * modeWeight b r) →
      ∀ t, HasRadialAngularBounds 0 N (C * A) a (polarRayJet (fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).re) t) ∧
        HasRadialAngularBounds 0 N (C * A) b (polarRayJet (fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).im) t) := by
  let Λ (k : ℕ) := (1 + (k : ℝ)) / (max 1 (k : ℝ)) ^ (N + 20)
  let S (d : ℕ) : ℝ := ∑' k : ℤ, (k.natAbs : ℝ) ^ d * Λ k.natAbs
  have hS (d : ℕ) : 0 ≤ S d := tsum_nonneg fun _ => by unfold Λ; positivity
  let L : ℝ := ∑ d : Fin (N + 1), S d
  have hL : 0 ≤ L := Finset.sum_nonneg fun d _ => hS d
  let D := max (max 1 ((2 : ℝ) ^ a)) (max 1 ((2 : ℝ) ^ b))
  have hD : 0 ≤ D := zero_le_one.trans ((le_max_left ..).trans (le_max_left ..))
  let C := 2 * L * D
  refine ⟨C, by unfold C; positivity, fun {u A} hA hu hbound t => ?_⟩
  have hψ := contDiffOn_psi_smooth hw hu
  have hr' : ContDiffOn ℝ ∞ (fun x => (psi w u x).re) {0}ᶜ := Complex.reCLM.contDiff.comp_contDiffOn hψ
  have hi' : ContDiffOn ℝ ∞ (fun x => (psi w u x).im) {0}ᶜ := Complex.imCLM.contDiff.comp_contDiffOn hψ
  have hU₀ := contDiffOn_polarPullback hr'
  have hV₀ := contDiffOn_polarPullback hi'
  have hpoint d (hd : d ≤ N) r (hr : 1 ≤ r) :
      |iteratedDeriv d (fun t => (psi w u (EuclideanSpace.polar r t)).re) t| ≤ C * A * radialLogWeight a r ∧
      |iteratedDeriv d (fun t => (psi w u (EuclideanSpace.polar r t)).im) t| ≤ C * A * radialLogWeight b r := by
    have hr₀ := zero_lt_one.trans_le hr
    let M (s : ℝ) (k : ℕ) := A * modeWeight s r * Λ k
    have he (s : ℝ) (k : ℕ) : A / (max 1 (k : ℝ)) ^ (N + 20) * (1 + k) * modeWeight s r = M s k := by unfold M Λ; ring
    have hs s : Summable (fun k : ℤ => (k.natAbs : ℝ) ^ d * M s k.natAbs) := by
      simpa only [M, mul_left_comm, mul_assoc (A * modeWeight s r)] using
        (summable_differentiated_mode_weight (show d + 3 ≤ N + 20 by omega)).mul_left (A * modeWeight s r)
    have hp := abs_iteratedDeriv_re_im_le_of_planarModeCoeff hr₀ hψ d
      (fun k l => (hbound k l r hr₀).1.trans_eq (he a k)) (fun k l => (hbound k l r hr₀).2.trans_eq (he b k)) (hs a) (hs b) t
    have hsum s (hs : max 1 ((2 : ℝ) ^ s) ≤ D) :
        2 * (∑' k : ℤ, (k.natAbs : ℝ) ^ d * M s k.natAbs) ≤ C * A * radialLogWeight s r := by
      have hW : modeWeight s r ≤ D * radialLogWeight s r := by
        have hpow : (1 + r) ^ s ≤ max 1 ((2 : ℝ) ^ s) * r ^ s := by
          by_cases h : 0 ≤ s
          · have h' := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + r) (show 1 + r ≤ 2 * r by linarith) h
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr₀.le] at h'
            exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _))
          · exact (Real.rpow_le_rpow_of_nonpos hr₀ (by linarith : r ≤ 1 + r) (le_of_not_ge h)).trans
              (le_mul_of_one_le_left (Real.rpow_nonneg hr₀.le _) (le_max_left ..))
        exact (mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hr₀.le _)))
          (sq_nonneg (1 + Real.log (1 + r)))).trans_eq (by unfold radialLogWeight; ring)
      have hSL : S d ≤ L := Finset.single_le_sum (fun (j : Fin (N + 1)) _ => hS (j : ℕ))
        (Finset.mem_univ (⟨d, by omega⟩ : Fin (N + 1)))
      have heq : (fun k : ℤ => (k.natAbs : ℝ) ^ d * M s k.natAbs) =
          fun k => (A * modeWeight s r) * ((k.natAbs : ℝ) ^ d * Λ k.natAbs) := by funext k; unfold M; ring
      rw [heq, tsum_mul_left]
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hW hA) hSL (hS d)
        (mul_nonneg hA (mul_nonneg hD (radialLogWeight_nonneg _ hr₀.le)))
      exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans_eq (by unfold C; ring)
    exact ⟨hp.1.trans (hsum a (le_max_left ..)), hp.2.trans (hsum b (le_max_right ..))⟩
  constructor <;> intro j hj k hk r hr <;> have he : j = 0 := Nat.eq_zero_of_le_zero hj <;> subst j
  · rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, polarRayJet, iterate_polarPartial_angular hU₀ k (zero_lt_one.trans_le hr)]
    exact (hpoint k (by omega) r hr).1
  · rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, polarRayJet, iterate_polarPartial_angular hV₀ k (zero_lt_one.trans_le hr)]
    exact (hpoint k (by omega) r hr).2

private theorem radialLogWeight_le_exterior (s : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    radialLogWeight s r ≤ (1 + Real.log 2) ^ 2 * (r ^ s * (1 + Real.log r) ^ 2) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hL : 1 + Real.log (1 + r) ≤ (1 + Real.log 2) * (1 + Real.log r) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + r) (show 1 + r ≤ 2 * r by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr₀.ne'] at h
    nlinarith [Real.log_nonneg hr, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := Real.log_nonneg (show 1 ≤ 1 + r by linarith); linarith) hL 2)
    (Real.rpow_nonneg hr₀.le s)).trans_eq (by ring)

/-- The exterior and interior derivative estimates for a corrected solution with summable angular blocks. -/
theorem exists_hasOrder_of_blocks {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hq : q ≤ p) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h u : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ u →
      (∀ y, linearizedOp w u y = h y) → HasOrder w (4 * m + 20) A (p - 2) q 0 h →
      (∀ (k : ℕ) (l : ModeType) r, 0 < r →
        |planarModeCoeff (psi w u) k l r 0| ≤ A / (max 1 (k : ℝ)) ^ (4 * m + 20) * (1 + k) * modeWeight p r ∧
        |planarModeCoeff (psi w u) k l r 1| ≤ A / (max 1 (k : ℝ)) ^ (4 * m + 20) * (1 + k) * modeWeight (max q (p - 2)) r) →
      HasOrder w m (C * A) p (max q (p - 2)) 2 u := by
  let b := max q (p - 2)
  have hb₁ : p - 2 ≤ b := le_max_right ..
  have hb₂ : b ≤ p := max_le hq (by linarith)
  obtain ⟨B, hB, hbase⟩ := exists_base_polarJets_of_blocks hw p b (4 * m)
  obtain ⟨D, hD, hsource⟩ := source_polarJets hw m (a := p - 2) (b := q)
  obtain ⟨E, hE, hradial⟩ := exists_coupled_radial_angular_bounds hw p b hb₁ hb₂ m
  obtain ⟨P, hP, hphase⟩ := exists_cartesian_jet_bound_of_polar m p
  obtain ⟨Q, hQ, hamp⟩ := exists_cartesian_jet_bound_of_polar m b
  obtain ⟨Z, hZ, hzero⟩ := exists_hasOrder_zero_of_blocks hw p b (show 3 ≤ 4 * m + 20 by omega)
  obtain ⟨K, hK, hcore⟩ := exists_core_bound_of_orders hw m (p - 2) q p b 2
  let T := max B D
  have hT : 0 ≤ T := hD.trans (le_max_right ..)
  let S := max 1 Z
  have hS : 0 ≤ S := zero_le_one.trans (le_max_left ..)
  let R := (1 + Real.log 2) ^ 2
  have hR : 0 ≤ R := sq_nonneg _
  let C := max (K * S) (max P Q * (E * T) * R)
  refine ⟨C, (mul_nonneg hK hS).trans (le_max_left ..), fun {h u A} hh hu he ho hbound => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hzero' := hzero hA hu hbound
  have hSA := le_mul_of_one_le_left hA (le_max_left 1 Z)
  have hcore' := hcore hh hu he (ho.mono (by omega) hSA)
    (hzero'.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) hA))
  have hTA : 0 ≤ T * A := by positivity
  let U := fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).re
  let V := fun x : ℝ × ℝ => (psi w u (EuclideanSpace.polar x.1 x.2)).im
  let F := fun x : ℝ × ℝ => (psi w h (EuclideanSpace.polar x.1 x.2)).re
  let G := fun x : ℝ × ℝ => (psi w h (EuclideanSpace.polar x.1 x.2)).im
  have hu₁ := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hu)
  have hu₂ := Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hu)
  have hh₁ := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hh)
  have hh₂ := Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hh)
  have hradial' t (ht : |t| ≤ Real.pi) :
      HasRadialAngularBounds m (4 * m) (E * (T * A)) p (polarRayJet U t) ∧
      HasRadialAngularBounds m (4 * m) (E * (T * A)) b (polarRayJet V t) := by
    obtain ⟨hU₀, hV₀⟩ := hbase hA hu hbound t
    obtain ⟨hF₀, hG₀⟩ := hsource hh ho t ht
    obtain ⟨h₁, h₂⟩ := radial_equations_polarRayJet hw hu hh he t
    have hBT := mul_le_mul_of_nonneg_right (le_max_left B D) hA
    have hDT := mul_le_mul_of_nonneg_right (le_max_right B D) hA
    exact hradial hTA (contDiffOn_polarRayJet (contDiffOn_polarPullback hu₁) t)
      (contDiffOn_polarRayJet (contDiffOn_polarPullback hu₂) t)
      (contDiffOn_polarRayJet (contDiffOn_polarPullback hh₁) t)
      (contDiffOn_polarRayJet (contDiffOn_polarPullback hh₂) t) h₁ h₂
      (hU₀.mono_factor hBT) (hV₀.mono_factor hBT) (hF₀.mono_factor hDT)
      ((hG₀.mono_factor hDT).mono_exponent hTA (le_max_left ..))
  have hETA := mul_nonneg (zero_le_one.trans hE) hTA
  have hphase' := hphase hETA hu₁ (fun t ht => (hradial' t ht).1)
  have hamp' := hamp hETA hu₂ (fun t ht => (hradial' t ht).2)
  refine ⟨fun j hj y hy => (hcore' j hj y hy).trans ((show K * (S * A) = (K * S) * A by ring).trans_le
    (mul_le_mul_of_nonneg_right (le_max_left ..) hA)), ?_, ?_⟩
  · intro j hj y hy
    have h := hphase' j hj y hy
    refine h.trans ((mul_le_mul_of_nonneg_left (radialLogWeight_le_exterior (p - j) hy) (mul_nonneg hP hETA)).trans ?_)
    have hPC : P * (E * T) * R ≤ C := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left P Q) (mul_nonneg (zero_le_one.trans hE) hT)) hR).trans (le_max_right ..)
    exact (show _ = (P * (E * T) * R) * A * ‖y‖ ^ (p - j) * (1 + Real.log ‖y‖) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC hA)
        (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
  · intro j hj y hy
    have h := hamp' j hj y hy
    refine h.trans ((mul_le_mul_of_nonneg_left (radialLogWeight_le_exterior (b - j) hy) (mul_nonneg hQ hETA)).trans ?_)
    have hQC : Q * (E * T) * R ≤ C := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right P Q) (mul_nonneg (zero_le_one.trans hE) hT)) hR).trans (le_max_right ..)
    exact (show _ = (Q * (E * T) * R) * A * ‖y‖ ^ (b - j) * (1 + Real.log ‖y‖) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQC hA)
        (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
end GPFilament
