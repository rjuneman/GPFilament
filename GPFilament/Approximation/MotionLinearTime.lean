/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseData

/-! # Time derivatives with one factor of the forcing scale per derivative -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.MotionLinear

open TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {T : ℝ}

/-- Uniform coefficient bounds through the indicated time and space orders. -/
def JetMassBound (T : ℝ) (J s : ℕ) (M : ℝ) (B : ℝ → Mat) : Prop :=
  IsSmoothMatrix T B ∧ ∀ j ≤ J, ∀ p ≤ s, ∀ t ∈ Icc 0 T, (matJet T B j t).mass p ≤ M

theorem apply_jet_le (hT : 0 < T) {J s : ℕ} {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    {B : ℝ → Mat} {V : ℝ → ℤ → ℂ³} (hB : JetMassBound T J s M B) (hV : IsSmoothSeq T V)
    {j p : ℕ} (hj : j ≤ J) (hp : p ≤ s) {t : ℝ} (ht : t ∈ Icc 0 T)
    (h : ∀ i ≤ j, seqNorm p (seqJet T V i t) ≤ A) :
    seqNorm p (seqJet T (fun τ ↦ (B τ).apply (V τ)) j t) ≤ productConstant M s J * A := by
  have he := (contDiff_action (m := j) hT hB.1
    (fun n ↦ (hV.1 n).of_le (by simp)) (fun k _ ↦ hV.2 k)).2 j le_rfl t ht
  rw [he]
  have horders (q : ℕ × ℕ) (hq : q ∈ orders j) : q.1 ≤ j ∧ q.2 ≤ j := by
    have := orders_weight j hq
    omega
  have hb (q : ℕ × ℕ) (hq : q ∈ orders j) :
      (matJet T B q.1 t).mass 0 ≤ M ∧ (matJet T B q.1 t).mass p ≤ M :=
    ⟨by simpa only [Nat.cast_zero] using hB.2 _ ((horders q hq).1.trans hj) 0 (Nat.zero_le _) t ht,
      hB.2 _ ((horders q hq).1.trans hj) p hp t ht⟩
  have hv (q : ℕ × ℕ) (hq : q ∈ orders j) :
      seqNorm 0 (seqJet T V q.2 t) ≤ A ∧ seqNorm p (seqJet T V q.2 t) ≤ A := by
    have H := h _ (horders q hq).2
    exact ⟨(((uniformRapid (hV.2 q.2) ht).square p).norm_mono (Nat.cast_nonneg p)).trans H,H⟩
  have H := actionJet_bound (μ := 1) (α := 2) (c := s) hM hA le_rfl le_rfl
    (Nat.cast_nonneg p) (by exact_mod_cast hp)
    (fun q _ ↦ (Classical.choose_spec (hB.1.2 q.1 0) t ht).1)
    (fun q _ ↦ uniformRapid (hV.2 q.2) ht)
    (fun q hq ↦ by simpa only [Real.one_rpow,mul_one] using hb q hq)
    (fun q hq ↦ by simpa only [Real.one_rpow,mul_one] using hv q hq)
  exact (by simpa only [Real.one_rpow,mul_one] using H :
    seqNorm p (actionJet (T := T) B V j t) ≤ productConstant M s j * A).trans
      (mul_le_mul_of_nonneg_right (productConstant_mono hM hj) hA)

private theorem diagonal_smooth (hT : 0 < T) {W : ℝ → ℤ → ℂ³} (hW : IsSmoothSeq T W)
    (D : ℤ → ℂ) {K : ℝ} (hK : 0 ≤ K) (hD : ∀ k, ‖D k‖ ≤ K * freqWeight k ^ (3 : ℝ)) :
    IsSmoothSeq T (fun t k ↦ D k • W t k) := by
  refine ⟨fun k ↦ contDiffOn_const.smul (f := fun _ ↦ D k) (hW.1 k),fun j q ↦ ?_⟩
  obtain ⟨R,hR⟩ := hW.2 j (q + 3)
  refine ⟨K * R,fun t ht ↦ ?_⟩
  change IsRapid (seqJet T (fun τ k ↦ D k • W τ k) j t) ∧
    seqNorm q (seqJet T (fun τ k ↦ D k • W τ k) j t) ≤ K * R
  rw [diagonalJet hT (fun k ↦ (hW.1 k).of_le (by simp)) ht]
  obtain ⟨hr,hn⟩ := diagonal_bound (q := q) D hK hD (hR t ht).1
  exact ⟨hr,hn.trans (mul_le_mul_of_nonneg_left (hR t ht).2 hK)⟩

private theorem solution_jet_succ (hT : 0 < T) {n : ℕ} {W H : ℝ → ℤ → ℂ³}
    {X : Fin n → ℝ → ℤ → ℂ³} (hH : IsSmoothSeq T H) (hX : ∀ i, IsSmoothSeq T (X i))
    (hODE : ∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (W · k)
      ((∑ i, X i t k) + H t k) (Icc 0 T) t) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    seqJet T W (j+1) t = (∑ i, seqJet T (X i) j t) + seqJet T H j t := by
  funext k
  simp only [seqJet,Finset.sum_apply,Pi.add_apply,iteratedDerivWithin_succ']
  have hd := uniqueDiffOn_Icc hT
  rw [iteratedDerivWithin_congr (fun τ hτ ↦ (hODE τ hτ k).derivWithin (hd τ hτ)) ht]
  have hs (i : Fin n) : ContDiffWithinAt ℝ j (X i · k) (Icc 0 T) t :=
    (hX i |>.1 k t ht).of_le (by simp)
  have hsum : ContDiffWithinAt ℝ j (fun τ ↦ ∑ i, X i τ k) (Icc 0 T) t :=
    ContDiffWithinAt.sum (fun i _ ↦ hs i)
  rw [iteratedDerivWithin_fun_add ht hd hsum ((hH.1 k t ht).of_le (by simp)),
    iteratedDerivWithin_fun_sum ht hd (fun i _ ↦ hs i)]

/-- A third-order system costs three spatial derivatives at each step. The first
time derivative uses only the spatial estimate and the forcing without time derivatives. -/
theorem time_jet_bound (hT : 0 < T) (n J s : ℕ) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ G ≥ 1, ∀ {A μ : ℝ} {B : Fin n → ℝ → Mat} {D : Fin n → ℤ → ℂ}
      {W H : ℝ → ℤ → ℂ³}, 0 ≤ A → 1 ≤ μ → (∀ i, JetMassBound T J s M (B i)) →
      (∀ i k, ‖D i k‖ ≤ K * freqWeight k ^ (3 : ℝ)) → IsSmoothSeq T W → IsSmoothSeq T H →
      (∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (W · k)
        ((∑ i, (B i t).apply (fun l ↦ D i l • W t l) k) + H t k) (Icc 0 T) t) →
      (∀ p ≤ s, ∀ t ∈ Icc 0 T, seqNorm p (W t) ≤ A) →
      (∀ j ≤ J, ∀ p ≤ s, ∀ t ∈ Icc 0 T, seqNorm p (seqJet T H j t) ≤ A * μ^j) →
      ∀ j ≤ J+1, ∀ p, 3*j+p ≤ s → ∀ t ∈ Icc 0 T,
        seqNorm p (seqJet T W j t) ≤ G * A * μ^(j-1) := by
  let P := productConstant M s J
  have hP : 0 ≤ P := productConstant_nonneg hM _
  let g := 1 + (n : ℝ) * (P * K)
  have hg : 1 ≤ g := le_add_of_nonneg_right (by positivity)
  refine ⟨g^(J+1),one_le_pow₀ hg,?_⟩
  intro A μ B D W H hA hμ hB hD hW hH hODE hW₀ hF
  let V (i : Fin n) (t : ℝ) (k : ℤ) := D i k • W t k
  let X (i : Fin n) (t : ℝ) := (B i t).apply (V i t)
  have hV (i : Fin n) : IsSmoothSeq T (V i) := diagonal_smooth hT hW _ hK (hD i)
  have hX (i : Fin n) : IsSmoothSeq T (X i) := LinearInverse.smooth_action hT (hB i).1 (hV i)
  have hμ₀ : 0 ≤ μ := zero_le_one.trans hμ
  have hInd (j : ℕ) (hj : j ≤ J+1) (p : ℕ) (hp : 3*j+p ≤ s) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm p (seqJet T W j t) ≤ g^j * A * μ^(j-1) := by
    induction j using Nat.strong_induction_on generalizing p with
    | ind j ih =>
      cases j with
      | zero => simpa only [seqJet_zero,pow_zero,one_mul,Nat.zero_sub,mul_one] using hW₀ p (by omega) t ht
      | succ j =>
        let U := g^j * A * μ^j
        have hU : 0 ≤ U := by dsimp [U]; positivity
        have hKU : 0 ≤ K * U := mul_nonneg hK hU
        have hXb (i : Fin n) : seqNorm p (seqJet T (X i) j t) ≤ P * (K * U) := by
          apply apply_jet_le hT hM hKU (hB i) (hV i) (by omega) (by omega) ht
          intro k hk
          have hjet : seqJet T (V i) k t = fun l ↦ D i l • seqJet T W k t l :=
            diagonalJet hT (fun l ↦ (hW.1 l).of_le (by simp)) ht
          rw [hjet]
          have hb := (diagonal_bound (q := p) (D i) hK (hD i) (uniformRapid (hW.2 k) ht)).2
          have hcast : ((p : ℝ) + 3) = ((p+3 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast] at hb
          refine hb.trans (mul_le_mul_of_nonneg_left ((ih k (by omega) (by omega) (p+3) (by omega)).trans ?_) hK)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hk) hA)
            (pow_le_pow_right₀ hμ (by omega)) (by positivity) (by positivity)
        have hHr (i : Fin n) : IsRapid (seqJet T (X i) j t) := uniformRapid ((hX i).2 j) ht
        have hSum : IsRapid (∑ i, seqJet T (X i) j t) :=
          uniformRapid (uniformSeq_sum Finset.univ (fun i ↦ seqJet T (X i) j)
            (fun i _ ↦ (hX i).2 j)) ht
        rw [solution_jet_succ hT hH hX hODE j ht]
        calc
          _ ≤ seqNorm p (∑ i, seqJet T (X i) j t) + seqNorm p (seqJet T H j t) :=
            seqNorm_add p hSum (uniformRapid (hH.2 j) ht)
          _ ≤ (∑ _i : Fin n, P * (K * U)) + A * μ^j :=
            add_le_add ((seqNorm_sum p _ _ (fun i _ ↦ hHr i)).trans
              (Finset.sum_le_sum (fun i _ ↦ hXb i))) (hF j (by omega) p (by omega) t ht)
          _ ≤ g^(j+1) * A * μ^(j+1-1) := by
            simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]
            have hAU : A * μ^j ≤ U := by
              dsimp only [U]
              exact mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_left hA (one_le_pow₀ hg)) (by positivity)
            calc
              _ ≤ (n : ℝ) * (P * (K * U)) + U := add_le_add le_rfl hAU
              _ = _ := by dsimp only [U,g]; rw [pow_succ]; ring
  intro j hj p hp t ht
  exact (hInd j hj p hp t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hj) hA) (by positivity))

end GPFilament.MotionLinear

end
