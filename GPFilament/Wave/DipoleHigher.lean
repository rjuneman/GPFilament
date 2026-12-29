/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleEnergy
import all GPFilament.Wave.DipoleEnergy
import all GPFilament.Wave.DipoleSignal
import all GPFilament.Wave.DipoleBalance
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.Commute
import all GPFilament.Wave.Energy
import Mathlib.Algebra.Order.Chebyshev

/-! # Higher dipole energy bounds by commuting the wave equation -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Wave


local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "J" => Fin 3 ⊕ Unit
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)
local notation "future" => Set.prod (Set.univ : Set ℝ³) (Ioi (0 : ℝ))

private def timePower : ℕ → (P → ℝ) → (P → ℝ)
  | 0, f => f
  | b+1, f => dir temporal (timePower b f)

private theorem timePower_smooth {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (b : ℕ) :
    ContDiff ℝ ∞ (timePower b f) := by
  induction b with
  | zero => exact hf
  | succ b ih => exact dir_smooth ih _

private theorem eqOn_dir_future {f g : P → ℝ} (he : EqOn f g future) (v : P) :
    EqOn (dir v f) (dir v g) future := fun _p hp ↦
  congrArg (fun L : P →L[ℝ] ℝ ↦ L v)
    ((he.eventuallyEq_of_mem ((isOpen_univ.prod isOpen_Ioi).mem_nhds hp)).fderiv_eq)

private theorem eqOn_timePower_future {f g : P → ℝ} (he : EqOn f g future) (b : ℕ) :
    EqOn (timePower b f) (timePower b g) future := by
  induction b with
  | zero => exact he
  | succ b ih => exact eqOn_dir_future ih temporal

private theorem extend_future_eq {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) (he : EqOn f g future)
    {p : P} (hp : 0 ≤ p.2) : f p = g p := by
  have hh := he.closure hf hg
  change EqOn f g (closure ((univ : Set ℝ³) ×ˢ Ioi (0 : ℝ))) at hh
  rw [closure_prod_eq,closure_univ,closure_Ioi] at hh
  exact hh ⟨mem_univ _,hp⟩

private theorem timePower_dir {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (b : ℕ) (v : P) :
    timePower b (dir v f) = dir v (timePower b f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change dir temporal (timePower b (dir v f)) = dir v (dir temporal (timePower b f))
    rw [ih,dir_comm (timePower_smooth hf _) temporal v]

private theorem iteratedDeriv_smooth {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (b : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv b c) := by
  change ContDiff ℝ ∞ (fun t ↦ iteratedFDeriv ℝ b c t (fun _ ↦ 1))
  have hh : ContDiff ℝ ∞ (iteratedFDeriv ℝ b c) := hc.iteratedFDeriv_right (by simp)
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp hh

private theorem timePower_coeff {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {V : ℝ³ → ℝ}
    (hV : ContDiff ℝ ∞ V) (b : ℕ) :
    timePower b (fun p ↦ c p.2*V p.1) = fun p ↦ iteratedDeriv b c p.2 * V p.1 := by
  have hf : ContDiff ℝ ∞ (fun p : P ↦ c p.2*V p.1) := (hc.comp contDiff_snd).mul (hV.comp contDiff_fst)
  induction b with
  | zero => simp [timePower]
  | succ b ih =>
    funext p
    have hh := (dir_time (timePower_smooth hf b) p.1 p.2).deriv
    change dir temporal (timePower b _) (p.1,p.2) = _
    rw [← hh,ih]
    change deriv (fun s ↦ iteratedDeriv b c s*V p.1) p.2 = _
    have hcb : Differentiable ℝ (iteratedDeriv b c) :=
      (iteratedDeriv_smooth hc b).differentiable (by simp)
    rw [deriv_mul_const (hcb _),iteratedDeriv_succ]

private theorem timePower_waveOp {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (b : ℕ) :
    timePower b (waveOp f) = waveOp (timePower b f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change dir temporal (timePower b (waveOp f)) = waveOp (dir temporal (timePower b f))
    rw [ih,dir_waveOp (timePower_smooth hf _) temporal]

private def L2Bound (f : ℝ³ → ℝ) (B : ℝ) : Prop :=
  Integrable (fun x ↦ f x^2) ∧ (∫ x, f x^2) ≤ B^2

private theorem L2Bound.mono {f : ℝ³ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hBC : B ≤ C)
    (h : L2Bound f B) : L2Bound f C :=
  ⟨h.1,h.2.trans (pow_le_pow_left₀ hB hBC _)⟩

private theorem L2Bound.neg {f : ℝ³ → ℝ} {B : ℝ} (h : L2Bound f B) :
    L2Bound (fun x ↦ -f x) B := by
  unfold L2Bound at h ⊢
  simpa only [neg_sq]

private theorem L2Bound.sum {I : Type*} [Fintype I] {f : I → ℝ³ → ℝ} {B : ℝ}
    (_hB : 0 ≤ B) (h : ∀ i, L2Bound (f i) B) (hc : ∀ i, Continuous (f i)) :
    L2Bound (fun x ↦ ∑ i, f i x) ((Fintype.card I : ℝ)*B) := by
  let N := (Fintype.card I : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hdom (x : ℝ³) : (∑ i, f i x)^2 ≤ N * ∑ i, f i x^2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := fun i ↦ f i x)
  have hi := (integrable_finsetSum Finset.univ (fun i _ ↦ (h i).1)).const_mul N
  have hj := hi.mono' ((continuous_finsetSum _ (fun i _ ↦ hc i)).pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hdom x))
  refine ⟨hj,(integral_mono hj hi hdom).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ ↦ (h i).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ (h i).2)) hN).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change N*(N*B^2) = (N*B)^2
  ring

private theorem L2Bound.source {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (j : Fin 3) : ∃ K ≥ 0, ∀ {a A : ℝ}, 0 ≤ A → |a| ≤ A →
      L2Bound (fun x ↦ a*newtonPotential (densityDir η j) x) (K*A) := by
  obtain ⟨D,hD,hh⟩ := potential_decay (densityDir_smooth hη j) (densityDir_compact hs j) 2
    (Or.inr ⟨rfl,integral_direction_zero hη hs _⟩)
  let K := D*√(∫ x, decayWeight 2 x^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,fun {a A} hA ha ↦ ?_⟩
  have hc : Continuous (fun x ↦ (a * newtonPotential (densityDir η j) x)^2) := (continuous_const.mul
    (potential_smooth_deriv (densityDir_smooth hη j) (densityDir_compact hs j)).1.continuous).pow 2
  have hdom (x : ℝ³) : (a*newtonPotential (densityDir η j) x)^2 ≤ (A*D)^2*decayWeight 2 x^2 := by
    rw [← sq_abs,abs_mul, ← mul_pow,mul_assoc A D]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul ha (hh x) (abs_nonneg _)
      hA) _
  have hi := decayWeight_sq_integrable.const_mul ((A*D)^2)
  have hi' := hi.mono' hc.aestronglyMeasurable
    (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hdom x))
  refine ⟨hi',(integral_mono hi' hi hdom).trans_eq ?_⟩
  dsimp [K]
  simp only [integral_const_mul,mul_pow,Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
  ring

private theorem controlled_timePower (b : ℕ) {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (j : Fin 3) (v : J) :
    ∃ C ≥ 0, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T → ContDiff ℝ ∞ c →
      (∀ k ≤ b, ∀ s ∈ Icc 0 T, |iteratedDeriv k c s| ≤ A) → ∀ t ∈ Icc 0 T,
      L2Bound (fun x ↦ dir (energyCoordinates v) (timePower b (potentialWave (densityDir η j) c)) (x,t))
        (C*√(1+T)*A) := by
  induction b generalizing η v with
  | zero =>
    obtain ⟨C,hC,h⟩ := potentialWave_dir_energy hη hs
    refine ⟨C,hC,fun {T A c} hT hc hAc t ht ↦ ?_⟩
    obtain ⟨hi,hb⟩ := h hT hc (fun t ht ↦ by simpa using hAc 0 le_rfl t ht) j t ht
    let W := potentialWave (densityDir η j) c
    let u (x : ℝ³) := dir (energyCoordinates v) W (x,t)
    have hc' : Continuous (fun x ↦ u x^2) := ((dir_smooth (potentialWave_smooth
      (densityDir_smooth hη j) (densityDir_compact hs j) hc) _).continuous.comp
        (continuous_id.prodMk continuous_const)).pow _
    have hdom (x : ℝ³) : u x^2 ≤ energyDensity W (x,t) := by
      cases v with
      | inl i =>
        exact (Finset.single_le_sum (f := fun i ↦ dir (spatial i) W (x,t)^2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
      | inr i => exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hi' := hi.mono' hc'.aestronglyMeasurable (.of_forall fun x ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hdom x))
    exact ⟨hi',(integral_mono hi' hi hdom).trans hb⟩
  | succ b ih =>
    have hηD (i : Fin 3) := densityDir_smooth hη i
    have hsD (i : Fin 3) := densityDir_compact hs i
    have hηj := hηD j
    have hsj := hsD j
    let W (c : ℝ → ℝ) := potentialWave (densityDir η j) c
    let V := newtonPotential (densityDir η j)
    have hW {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) := potentialWave_smooth hηj hsj hc
    have hV := (potential_smooth_deriv hηj hsj).1
    have hEq {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i : Fin 3) :
        EqOn (dir (spatial i) (timePower b (W c)))
          (timePower b (potentialWave (densityDir (densityDir η i) j) c)) future := by
      rw [← timePower_dir (hW hc)]
      exact eqOn_timePower_future
        (fun p hp ↦ (potentialWave_space hηj hsj hc i hp.2.le).trans (by rw [densityDir_comm hη])) b
    cases v with
    | inl i =>
      obtain ⟨C,hC,h⟩ := ih (hηD i) (hsD i) (.inr ())
      refine ⟨C,hC,fun {T A c} hT hc hAc t ht ↦ ?_⟩
      have he (x : ℝ³) :
          dir (spatial i) (timePower (b+1) (W c)) (x,t) =
            dir temporal (timePower b (potentialWave (densityDir (densityDir η i) j) c)) (x,t) := by
        change dir (spatial i) (dir temporal (timePower b (W c))) (x,t) = _
        rw [dir_comm (timePower_smooth (hW hc) b) (spatial i) temporal]
        exact extend_future_eq (dir_smooth (dir_smooth (timePower_smooth (hW hc) b) _) _).continuous
          (dir_smooth (timePower_smooth (potentialWave_smooth (densityDir_smooth (hηD i) j)
            (densityDir_compact (hsD i) j) hc) b) _).continuous (eqOn_dir_future (hEq hc i) temporal) ht.1
      have hh := h hT hc (fun k hk ↦ hAc k (by omega)) t ht
      exact (show L2Bound _ _ from hh) |> fun hh ↦ by
        change L2Bound (fun x ↦ dir (spatial i) (timePower (b+1) (W c)) (x,t)) _
        simp_rw [he]
        exact hh
    | inr i =>
      have hhelpers (i : Fin 3) := ih (hηD i) (hsD i) (.inl i)
      choose C hC hCi using hhelpers
      obtain ⟨D,hD,hDb⟩ := L2Bound.source hη hs j
      let K := (∑ i, C i) + D
      have hK : 0 ≤ K := add_nonneg (Finset.sum_nonneg fun i _ ↦ hC i) hD
      refine ⟨4*K,by positivity,fun {T A c} hT hc hAc t ht ↦ ?_⟩
      have hA := (abs_nonneg _).trans (hAc 0 (Nat.zero_le _) 0 ⟨le_rfl,hT.le⟩)
      let H (i : Fin 3) := dir (spatial i) (timePower b (potentialWave (densityDir (densityDir η i) j) c))
      let S (x : ℝ³) := iteratedDeriv b c t*V x
      have hHS (i : Fin 3) := dir_smooth (timePower_smooth (potentialWave_smooth
        (densityDir_smooth (hηD i) j) (densityDir_compact (hsD i) j) hc) b) (spatial i)
      have hsum : EqOn (waveOp (timePower b (W c))) (fun p ↦ iteratedDeriv b c p.2 * V p.1) future := by
        rw [← timePower_waveOp (hW hc),← timePower_coeff hc hV]
        exact eqOn_timePower_future (fun p hp ↦
          kirchhoff_waveOp (G := fun x s ↦ c s*V x) (potentialSource_smooth hηj hsj hc) p hp.2.le) b
      have he (x : ℝ³) :
          dir temporal (timePower (b+1) (W c)) (x,t) = (∑ i, H i (x,t))-S x := by
        have hsrc := extend_future_eq (waveOp_smooth (timePower_smooth (hW hc) b)).continuous
          (((iteratedDeriv_smooth hc b).continuous.comp continuous_snd).mul
          (hV.continuous.comp continuous_fst)) hsum (p := (x,t)) ht.1
        have hsp (i : Fin 3) : dir (spatial i) (dir (spatial i) (timePower b (W c))) (x,t) = H i (x,t) :=
          extend_future_eq ((dir_smooth (dir_smooth (timePower_smooth (hW hc) b) _) _).continuous)
            (hHS i).continuous (eqOn_dir_future (hEq hc i) (spatial i)) ht.1
        change (∑ i, dir (spatial i) (dir (spatial i) (timePower b (W c))) (x,t)) -
          dir temporal (dir temporal (timePower b (W c))) (x,t) = S x at hsrc
        simp_rw [hsp] at hsrc
        change dir temporal (dir temporal (timePower b (W c))) (x,t) = _
        linarith
      let F (i : J) (x : ℝ³) := Sum.elim (fun i ↦ H i (x,t)) (fun _ ↦ -S x) i
      have hFb (i : J) : L2Bound (F i) (K*√(1+T)*A) := by
        cases i with
        | inl i =>
          have hCK : C i ≤ K := (Finset.single_le_sum (f := C) (fun i _ ↦ hC i) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_right hD)
          exact (hCi i hT hc (fun k hk ↦ hAc k (by omega)) t ht).mono
            (mul_nonneg (mul_nonneg (hC i) (Real.sqrt_nonneg _)) hA)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)) hA)
        | inr i =>
          have hDK : D ≤ K := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hC i)
          have hh := (hDb hA (hAc b (by omega) t ht)).neg
          exact hh.mono (by positivity) (mul_le_mul_of_nonneg_right
            (hDK.trans (le_mul_of_one_le_right hK (Real.one_le_sqrt.mpr (by linarith)))) hA)
      have hFc (i : J) : Continuous (F i) := by
        cases i with
        | inl i => exact (hHS i).continuous.comp (continuous_id.prodMk continuous_const)
        | inr i => exact (continuous_const.mul hV.continuous).neg
      have hF := L2Bound.sum (by positivity : 0 ≤ K*√(1+T)*A) hFb hFc
      have hsumF (x : ℝ³) : (∑ i, F i x) = (∑ i, H i (x,t)) - S x := by
        simp [F,Fintype.sum_sum_type,sub_eq_add_neg]
      simp_rw [hsumF,← he] at hF
      have hcard : Fintype.card J = 4 := by simp
      rw [hcard] at hF
      push_cast at hF
      change L2Bound (fun x ↦ dir temporal (timePower (b+1) (W c)) (x,t)) (4*K*√(1+T)*A)
      simpa only [mul_assoc] using hF

end GPFilament.Wave

end
