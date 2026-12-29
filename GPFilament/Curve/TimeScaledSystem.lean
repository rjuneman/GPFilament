/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledEstimates

/-! # Time reconstruction for a finite sum of matrix and multiplier terms -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

namespace TimeScaled

variable {T : ℝ}

omit [FiniteDimensional ℂ F] in
theorem uniformSeq_add {V W : ℝ → ℤ → F} (hv : UniformSeq T V) (hw : UniformSeq T W) :
    UniformSeq T (fun t ↦ V t + W t) := by
  intro s
  obtain ⟨A,hA⟩ := hv s
  obtain ⟨B,hB⟩ := hw s
  refine ⟨A+B,fun t ht ↦ ⟨rapid_add (hA t ht).1 (hB t ht).1,?_⟩⟩
  exact (seqNorm_add s (hA t ht).1 (hB t ht).1).trans (add_le_add (hA t ht).2 (hB t ht).2)

omit [FiniteDimensional ℂ F] in
theorem uniformSeq_sum {ι : Type*} (s : Finset ι) (V : ι → ℝ → ℤ → F)
    (h : ∀ i ∈ s, UniformSeq T (V i)) : UniformSeq T (fun t ↦ ∑ i ∈ s, V i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun q ↦ ⟨0,fun _ _ ↦ by simp only [Finset.sum_empty,seqNorm_zero,le_rfl, and_true]; exact rapid_zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact uniformSeq_add (h i (by simp)) (ih fun k hk ↦ h k (by simp [hk]))

omit [FiniteDimensional ℂ F] in
theorem seqNorm_sum {ι : Type*} (q : ℝ) (s : Finset ι) (v : ι → ℤ → F)
    (h : ∀ i ∈ s, IsRapid (v i)) :
    seqNorm q (∑ i ∈ s, v i) ≤ ∑ i ∈ s, seqNorm q (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,seqNorm_zero,le_rfl]
  | insert i s hi ih =>
    have H k (hk : k ∈ s) := h k (Finset.mem_insert_of_mem hk)
    have hR : IsRapid (∑ k ∈ s, v k) :=
      uniformRapid (uniformSeq_sum (T := 1) s (fun k _ ↦ v k)
        (fun k hk q ↦ ⟨seqNorm q (v k),fun _ _ ↦ ⟨H k hk,le_rfl⟩⟩))
        (t := 0) ⟨le_rfl,zero_le_one⟩
    simp only [Finset.sum_insert hi]
    exact (seqNorm_add q (h i (Finset.mem_insert_self i s)) hR).trans (add_le_add le_rfl (ih H))

omit [FiniteDimensional ℂ F] in
theorem diagonalJet {D : ℤ → ℂ} {W : ℝ → ℤ → F} {j : ℕ} (hT : 0 < T)
    (hs : ∀ k, ContDiffOn ℝ j (W · k) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    seqJet T (fun x k ↦ D k • W x k) j t = fun k ↦ D k • seqJet T W j t k := by
  funext k
  exact iteratedDerivWithin_fun_const_smul ht (uniqueDiffOn_Icc hT) (D k) (hs k t ht)

def gain (N : ℕ) (K c : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => gain N K c j * (1 + N * productConstant K c j * K)

theorem one_le_gain (N : ℕ) {K c : ℝ} (hK : 0 ≤ K) (j : ℕ) : 1 ≤ gain N K c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp := productConstant_nonneg (c := c) hK j
    have H : 1 ≤ 1 + (N : ℝ) * productConstant K c j * K :=
      le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le ih H

theorem gain_mono (N : ℕ) {K c : ℝ} (hK : 0 ≤ K) : Monotone (gain N K c) :=
  monotone_nat_of_le_succ fun j ↦ by
    have H := productConstant_nonneg (c := c) hK j
    rw [gain]
    exact le_mul_of_one_le_right (zero_le_one.trans (one_le_gain N hK j))
      (le_add_of_nonneg_right (by positivity))

end TimeScaled

open TimeScaled

/-- C17, time derivatives: a solution of a linear system of order `α` in space inherits the scaled bounds in time from the scaled bounds in space. -/
theorem time_scaled (N : ℕ) (K c α : ℝ) (hα : 2 ≤ α) : ∃ C ≥ 1, ∀ {T A μ : ℝ} {B : Fin N → ℝ → OpMatrix F} {D : Fin N → ℤ → ℂ}
    {H W : ℝ → ℤ → F}, 0 < T → 0 ≤ A → 1 ≤ μ → (∀ i, IsSmoothMatrix T (B i)) → (∀ i n, ‖D i n‖ ≤ K * freqWeight n ^ α) → IsSmoothSeq T H →
    (∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, IsRapid (W t) ∧ seqNorm s (W t) ≤ R) →
    (∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (W · n) (∑ i, (B i t).apply (fun k ↦ D i k • W t k) n + H t n) (Icc 0 T) t) →
    (∀ i (j : ℕ) (q : ℝ), 0 ≤ q → 2 * j + q ≤ c → ∀ t ∈ Icc 0 T, (iteratedDerivWithin j (B i) (Icc 0 T) t).mass q ≤ K * μ ^ (2 * j + q)) →
    (∀ q : ℝ, 0 ≤ q → q ≤ c → ∀ t ∈ Icc 0 T, seqNorm q (W t) ≤ A * μ ^ q) →
    (∀ (j : ℕ) (q : ℝ), 0 ≤ q → 2 * j + q ≤ c → ∀ t ∈ Icc 0 T,
      seqNorm q (fun n ↦ iteratedDerivWithin j (H · n) (Icc 0 T) t) ≤ A * μ ^ (2 * j + q)) →
    IsSmoothSeq T W ∧ ∀ (j : ℕ) (q : ℝ), 0 ≤ q → α * j + q ≤ c → ∀ t ∈ Icc 0 T,
      seqNorm q (fun n ↦ iteratedDerivWithin j (W · n) (Icc 0 T) t) ≤ C * A * μ ^ (α * j + q) := by
  let K' := max K 0
  let J := ⌊max c 0⌋₊
  let C := ∑ j ∈ Finset.range (J+1), gain N K' c j
  have hK : 0 ≤ K' := le_max_right _ _
  have hC (j : ℕ) (hj : j ≤ J) : gain N K' c j ≤ C :=
    Finset.single_le_sum (fun k _ ↦ zero_le_one.trans (one_le_gain N hK k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨C,(one_le_gain N hK 0).trans (hC 0 (Nat.zero_le _)),?_⟩
  intro T A μ B D H W hT hA hμ hB hD hH hW hODE hBs hWs hHs
  have hD' (i : Fin N) (n : ℤ) : ‖D i n‖ ≤ K' * freqWeight n ^ α :=
    (hD i n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (freqWeight_pos n).le _))
  let V (i : Fin N) (t : ℝ) (k : ℤ) := D i k • W t k
  let RHS (t : ℝ) : ℤ → F := (∑ i, (B i t).apply (V i t)) + H t
  have hd := uniqueDiffOn_Icc hT
  have hDeriv (n : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      derivWithin (W · n) (Icc 0 T) t = RHS t n := by
    simpa only [RHS,Finset.sum_apply,Pi.add_apply,V] using (hODE t ht n).derivWithin (hd t ht)
  have h₀ (n : ℤ) : ContDiffOn ℝ (0 : ℕ) (W · n) (Icc 0 T) :=
    contDiffOn_zero.mpr (fun t ht ↦ (hODE t ht n).continuousWithinAt)
  have Aux (m : ℕ) :
      (∀ n, ContDiffOn ℝ m (W · n) (Icc 0 T)) ∧ (∀ j ≤ m, UniformSeq T (seqJet T W j)) ∧
      ∀ j ≤ m, ∀ q : ℝ, 0 ≤ q → α*j+q ≤ c → ∀ t ∈ Icc 0 T,
        seqNorm q (seqJet T W j t) ≤ gain N K' c j * A * μ ^ (α*j+q) := by
    induction m with
    | zero =>
      refine ⟨h₀,fun j hj ↦ ?_,fun j hj q hq hqc t ht ↦ ?_⟩
      · obtain rfl := Nat.eq_zero_of_le_zero hj
        simpa only [UniformSeq,seqJet_zero] using hW
      · obtain rfl := Nat.eq_zero_of_le_zero hj
        simpa only [seqJet_zero,gain,one_mul,Nat.cast_zero,mul_zero,zero_add] using
          hWs q hq (by simpa using hqc) t ht
    | succ m ih =>
      obtain ⟨hWm,hUm,hSm⟩ := ih
      have hVm (i : Fin N) (k : ℤ) : ContDiffOn ℝ m (V i · k) (Icc 0 T) :=
        contDiffOn_const.smul (hWm k)
      have hdV (i : Fin N) (j : ℕ) (hj : j ≤ m) {t : ℝ} (ht : t ∈ Icc 0 T) :
          seqJet T (V i) j t = fun k ↦ D i k • seqJet T W j t k :=
        diagonalJet hT (fun k ↦ (hWm k).of_le (by exact_mod_cast hj)) ht
      have hUV (i : Fin N) (j : ℕ) (hj : j ≤ m) : UniformSeq T (seqJet T (V i) j) := by
        intro s
        obtain ⟨R,hR⟩ := hUm j hj (s+α)
        refine ⟨K'*R,fun t ht ↦ ?_⟩
        rw [hdV i j hj ht]
        obtain ⟨hV,hVb⟩ := diagonal_bound (q := s) (D i) hK (hD' i) (hR t ht).1
        exact ⟨hV,hVb.trans (mul_le_mul_of_nonneg_left (hR t ht).2 hK)⟩
      have ha (i : Fin N) := contDiff_action (m := m) hT (hB i) (hVm i) (hUV i)
      have hHr (n : ℤ) : ContDiffOn ℝ m (fun t ↦ RHS t n) (Icc 0 T) := by
        simp only [RHS,Finset.sum_apply,Pi.add_apply]
        exact (ContDiffOn.sum fun i _ ↦ (ha i).1 n).add ((hH.1 n).of_le (by simp))
      have hWs' (n : ℤ) : ContDiffOn ℝ (m+1 : ℕ) (W · n) (Icc 0 T) := by
        rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_derivWithin hd]
        exact ⟨fun t ht ↦ (hODE t ht n).differentiableWithinAt, by simp,
          (hHr n).congr (fun t ht ↦ hDeriv n t ht)⟩
      have hTop (t : ℝ) (ht : t ∈ Icc 0 T) :
          seqJet T W (m+1) t = (∑ i, actionJet (T := T) (B i) (V i) m t) + seqJet T H m t := by
        funext n
        simp only [seqJet,Finset.sum_apply,Pi.add_apply,iteratedDerivWithin_succ']
        rw [iteratedDerivWithin_congr (fun x hx ↦ hDeriv n x hx) ht]
        have he (x : ℝ) : RHS x n = (∑ i, (B i x).apply (V i x) n) + H x n := by
          simp only [RHS,Pi.add_apply,Finset.sum_apply]
        simp only [he]
        have e₁ : ContDiffWithinAt ℝ m (fun x ↦ ∑ i, (B i x).apply (V i x) n) (Icc 0 T) t :=
          (ContDiffOn.sum fun i _ ↦ (ha i).1 n) t ht
        rw [iteratedDerivWithin_fun_add ht hd e₁ ((hH.1 n t ht).of_le (by simp)),
          iteratedDerivWithin_fun_sum ht hd (fun i _ ↦ (ha i).1 n t ht)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact congrFun ((ha i).2 m le_rfl t ht) n
      have hProd (i : Fin N) := actionJet_uniform (j := m) (hB i) (hUV i)
      have hUniform : UniformSeq T (seqJet T W (m+1)) := by
        let Z (t : ℝ) := (∑ i, actionJet (T := T) (B i) (V i) m t) + seqJet T H m t
        obtain hZ := uniformSeq_add (uniformSeq_sum Finset.univ
          (fun i t ↦ actionJet (T := T) (B i) (V i) m t) (fun i _ ↦ hProd i)) (hH.2 m)
        intro s
        obtain ⟨R,hR⟩ := hZ s
        exact ⟨R,fun t ht ↦ by rw [hTop t ht]; exact hR t ht⟩
      refine ⟨hWs',fun j hj ↦ ?_,fun j hj q hq hqc t ht ↦ ?_⟩
      · rcases eq_or_lt_of_le hj with rfl | hh
        · exact hUniform
        · exact hUm j (by omega)
      rcases eq_or_lt_of_le hj with rfl | hh
      swap
      · exact hSm j (by omega) q hq hqc t ht
      let S := α*(m+1 : ℕ)+q
      let Z (i : Fin N) := actionJet (T := T) (B i) (V i) m t
      let P := productConstant K' c m
      have hG := one_le_gain N (c := c) hK m
      have hA' : 0 ≤ gain N K' c m * A * K' * μ^α := by positivity
      have hsC : q ≤ c := by linarith [mul_nonneg (by linarith : 0 ≤ α) (Nat.cast_nonneg (m+1))]
      have hM (i : Fin N) (p : ℕ × ℕ) (hp : p ∈ orders m) (s : ℝ) (hs : 0 ≤ s) (hsq : s ≤ q) :
          (matJet T (B i) p.1 t).mass s ≤ K' * μ^(2*p.1+s) := by
        have h : p.1 ≤ m := by have H := orders_weight m hp; omega
        have he : 2*(p.1 : ℝ)+s ≤ c := by
          push_cast at hqc
          nlinarith only [hqc,hα,hsq,show (p.1:ℝ) ≤ m by exact_mod_cast h,
            mul_nonneg (sub_nonneg.mpr hα) (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
        exact (hBs i p.1 s hs he t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hVb (i : Fin N) (p : ℕ × ℕ) (hp : p ∈ orders m) (s : ℝ) (hs : 0 ≤ s) (hsq : s ≤ q) :
          seqNorm s (seqJet T (V i) p.2 t) ≤ (gain N K' c m * A * K' * μ^α) * μ^(α*p.2+s) := by
        have h : p.2 ≤ m := by have H := orders_weight m hp; omega
        have hh : α*(p.2 : ℝ)+(s+α) ≤ c := by
          have hp' : (p.2 : ℝ) ≤ m := by exact_mod_cast h
          have hs' := mul_le_mul_of_nonneg_left hp' (by linarith : 0 ≤ α)
          push_cast at hqc
          linarith only [hs',hqc,hsq]
        rw [hdV i p.2 h ht]
        have hb := (diagonal_bound (q := s) (D i) hK (hD' i) (uniformRapid (hUm p.2 h) ht)).2
        have hgain := gain_mono N (c := c) hK h
        have hWb := (hSm p.2 h (s+α) (by linarith) hh t ht).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgain hA) (by positivity))
        refine hb.trans ((mul_le_mul_of_nonneg_left hWb hK).trans_eq ?_)
        have he : α*(p.2 : ℝ)+(s+α) = α+(α*p.2+s) := by ring
        rw [he,Real.rpow_add (zero_lt_one.trans_le hμ)]
        ring
      have hZi (i : Fin N) : seqNorm q (Z i) ≤ P * (gain N K' c m * A * K') * μ^S := by
        have HH := actionJet_bound hK hA' hμ hα hq hsC
          (fun p _ ↦ (Classical.choose_spec ((hB i).2 p.1 0) t ht).1)
          (fun p hp ↦ uniformRapid (hUV i p.2 (by have he := orders_weight m hp; omega)) ht)
          (fun p hp ↦ ⟨by simpa only [add_zero] using hM i p hp 0 le_rfl hq,hM i p hp q hq le_rfl⟩)
          (fun p hp ↦ ⟨by simpa only [add_zero] using hVb i p hp 0 le_rfl hq,hVb i p hp q hq le_rfl⟩)
        refine HH.trans_eq ?_
        have hS : S = α+(α*m+q) := by dsimp only [S]; push_cast; ring
        have hμS : μ^S = μ^α * μ^(α*m+q) := by rw [hS,Real.rpow_add (zero_lt_one.trans_le hμ)]
        rw [hμS]
        dsimp only [P]
        ring
      have hH₁ : seqNorm q (seqJet T H m t) ≤ A * μ^S := by
        have e : 2*(m:ℝ)+q ≤ S := by
          dsimp only [S]
          push_cast
          nlinarith only [hα,mul_nonneg (sub_nonneg.mpr hα) (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
        exact (hHs m q hq (e.trans hqc) t ht).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hμ e) hA)
      have hR (i : Fin N) : IsRapid (Z i) := uniformRapid (hProd i) ht
      have hRsum : IsRapid (∑ i, Z i) := uniformRapid
        (uniformSeq_sum Finset.univ (fun i t ↦ actionJet (T := T) (B i) (V i) m t)
          (fun i _ ↦ hProd i)) ht
      rw [hTop t ht]
      calc
        _ ≤ seqNorm q (∑ i, Z i) + seqNorm q (seqJet T H m t) :=
          seqNorm_add q hRsum (uniformRapid (hH.2 m) ht)
        _ ≤ (∑ i, seqNorm q (Z i)) + A * μ^S :=
          add_le_add (seqNorm_sum q Finset.univ Z (fun i _ ↦ hR i)) hH₁
        _ ≤ (∑ _i : Fin N, P * (gain N K' c m * A * K') * μ^S) + A * μ^S :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ hZi i) le_rfl
        _ = ((N:ℝ) * P * (gain N K' c m * A * K') + A) * μ^S := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          ring
        _ ≤ gain N K' c (m+1) * A * μ^S := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [gain]
          change (N:ℝ) * P * (gain N K' c m * A * K') + A ≤ gain N K' c m * (1+N*P*K') * A
          nlinarith only [mul_nonneg (sub_nonneg.mpr hG) hA]
  refine ⟨⟨fun n ↦ contDiffOn_infty.mpr (fun m ↦ (Aux m).1 n),fun j s ↦ (Aux j).2.1 j le_rfl s⟩,?_⟩
  intro j q hq hj t ht
  exact ((Aux j).2.2 j le_rfl q hq hj t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC j (time_order_le hα hq hj)) hA)
      (by positivity))

end GPFilament

end
