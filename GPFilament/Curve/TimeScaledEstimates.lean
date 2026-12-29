/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledProducts
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniform scaled estimates for products -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

namespace TimeScaled

theorem orders_length (j : ℕ) : (orders j).length = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [orders,List.length_append,List.length_map,ih,pow_succ]; omega

/-- All relevant time orders fit in this finite range. -/
theorem time_order_le {c α q : ℝ} {j : ℕ} (hα : 2 ≤ α) (hq : 0 ≤ q)
    (hj : α*j+q ≤ c) : j ≤ ⌊max c 0⌋₊ := by
  apply Nat.le_floor
  have H := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ α by linarith) (Nat.cast_nonneg j)
  simp only [one_mul] at H
  exact (show (j : ℝ) ≤ c by linarith).trans (le_max_left _ _)

/-- The coefficient of the product estimate at time order `j`. -/
def productConstant (K c : ℝ) (j : ℕ) : ℝ := (2 : ℝ)^j * (2 * (2 : ℝ) ^ max c 0 * K)

theorem productConstant_nonneg {K c : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    0 ≤ productConstant K c j := by unfold productConstant; positivity

theorem productConstant_mono {K c : ℝ} (hK : 0 ≤ K) : Monotone (productConstant K c) := by
  intro i j hij
  unfold productConstant
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by positivity)

theorem actionJet_bound {T K A μ c α q : ℝ} {B : ℝ → OpMatrix F} {V : ℝ → ℤ → F}
    {j : ℕ} {t : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hμ : 1 ≤ μ) (hα : 2 ≤ α) (hq : 0 ≤ q) (hqc : q ≤ c)
    (hB : ∀ p ∈ orders j, IsRapid (fun l ↦ matJet T B p.1 t l))
    (hV : ∀ p ∈ orders j, IsRapid (seqJet T V p.2 t))
    (hb : ∀ p ∈ orders j, (matJet T B p.1 t).mass 0 ≤ K * μ ^ (2*(p.1:ℝ)) ∧
        (matJet T B p.1 t).mass q ≤ K * μ ^ (2*(p.1:ℝ)+q))
    (hv : ∀ p ∈ orders j, seqNorm 0 (seqJet T V p.2 t) ≤ A * μ ^ (α*p.2) ∧
        seqNorm q (seqJet T V p.2 t) ≤ A * μ ^ (α*p.2+q)) :
    seqNorm q (actionJet (T := T) B V j t) ≤ productConstant K c j * A * μ ^ (α*j+q) := by
  let Z (p : ℕ × ℕ) := (matJet T B p.1 t).apply (seqJet T V p.2 t)
  let M := K*A * μ ^ (α*j+q)
  let E := 2 * (2:ℝ)^max c 0 * M
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have H (p : ℕ × ℕ) (hp : p ∈ orders j) := action_bound q hq (matJet T B p.1 t)
    (seqJet T V p.2 t) (hB p hp) (hV p hp)
  have he (p : ℕ × ℕ) (hp : p ∈ orders j) : seqNorm q (Z p) ≤ E := by
    have hj : (p.1 : ℝ) + p.2 = j := by exact_mod_cast orders_weight j hp
    have hj' : 2 * (p.1 : ℝ) + α*p.2 ≤ α*j := by
      rw [← hj,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg p.1)) le_rfl
    have hmul {x y u v : ℝ} (hx : x ≤ K * μ^u) (hy : y ≤ A * μ^v)
        (hy₀ : 0 ≤ y) (huv : u+v ≤ α*j+q) : x*y ≤ M := by
      calc
        _ ≤ (K * μ^u) * (A * μ^v) := mul_le_mul hx hy hy₀ (by positivity)
        _ = K*A * μ^(u+v) := by rw [Real.rpow_add hμ₀]; ring
        _ ≤ M := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hμ huv) (mul_nonneg hK hA)
    have h₁ := hmul (u := 2*(p.1:ℝ)) (v := α*p.2+q)
      (hb p hp).1 (hv p hp).2 (seqNorm_nonneg q _) (by linarith only [hj'])
    have h₂ := hmul (u := 2*(p.1:ℝ)+q) (v := α*p.2)
      (hb p hp).2 (hv p hp).1 (seqNorm_nonneg 0 _) (by linarith only [hj'])
    calc
      _ ≤ _ := (H p hp).2
      _ ≤ (2:ℝ)^q * (M+M) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
      _ ≤ (2:ℝ)^max c 0 * (M+M) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hqc.trans (le_max_left _ _))) (add_nonneg hM hM)
      _ = E := by dsimp only [E]; ring
  change seqNorm q ((orders j).map Z).sum ≤ _
  refine (seqNorm_listSum q (orders j) Z (fun p hp ↦ (H p hp).1)).trans ?_
  calc
    _ ≤ ((orders j).map fun _ ↦ E).sum := list_le_sum _ _ _ he
    _ = _ := by
      have hsum (l : List (ℕ × ℕ)) : (l.map fun _ ↦ E).sum = (l.length : ℝ) * E := by
        induction l with
        | nil => simp
        | cons p l ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring
      rw [hsum,orders_length,Nat.cast_pow]
      norm_num only [Nat.cast_ofNat]
      dsimp only [E,M,productConstant]
      ring

end TimeScaled

open TimeScaled

/-- C17, products: a matrix whose derivatives of weight `2j + q` are at most `K μ^{2j+q}` keeps the scaled bounds of a sequence. -/
theorem apply_scaled (K c α : ℝ) (hα : 2 ≤ α) : ∃ C ≥ 1, ∀ {T A μ : ℝ} {B : ℝ → OpMatrix F} {V : ℝ → ℤ → F}, 0 < T → 0 ≤ A → 1 ≤ μ →
    IsSmoothMatrix T B → IsSmoothSeq T V →
    (∀ (j : ℕ) (q : ℝ), 0 ≤ q → 2 * j + q ≤ c → ∀ t ∈ Icc 0 T, (iteratedDerivWithin j B (Icc 0 T) t).mass q ≤ K * μ ^ (2 * j + q)) →
    (∀ (j : ℕ) (q : ℝ), 0 ≤ q → α * j + q ≤ c → ∀ t ∈ Icc 0 T,
      seqNorm q (fun n ↦ iteratedDerivWithin j (V · n) (Icc 0 T) t) ≤ A * μ ^ (α * j + q)) →
    IsSmoothSeq T (fun t ↦ (B t).apply (V t)) ∧ ∀ (j : ℕ) (q : ℝ), 0 ≤ q → α * j + q ≤ c → ∀ t ∈ Icc 0 T,
      seqNorm q (fun n ↦ iteratedDerivWithin j (fun t ↦ (B t).apply (V t) n) (Icc 0 T) t) ≤ C * A * μ ^ (α * j + q) := by
  let K' := max K 0
  let m := ⌊max c 0⌋₊
  let C := max 1 (productConstant K' c m)
  refine ⟨C,le_max_left _ _,?_⟩
  intro T A μ B V hT hA hμ hB hV hbs hvs
  have hu (j : ℕ) : UniformSeq T (seqJet T V j) := hV.2 j
  have hf (m : ℕ) := contDiff_action (m := m) hT hB (fun n ↦ (hV.1 n).of_le (by simp))
    (fun j _ ↦ hu j)
  have htAll (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqJet T (fun x ↦ (B x).apply (V x)) j t = actionJet (T := T) B V j t :=
    (hf j).2 j le_rfl t ht
  refine ⟨⟨fun n ↦ contDiffOn_infty.mpr (fun k ↦ (hf k).1 n),fun j s ↦ ?_⟩,?_⟩
  · obtain ⟨R,H⟩ := actionJet_uniform (j := j) hB (fun b _ ↦ hu b) s
    refine ⟨R, fun t ht ↦ ?_⟩
    change IsRapid (seqJet T (fun x ↦ (B x).apply (V x)) j t) ∧
      seqNorm s (seqJet T (fun x ↦ (B x).apply (V x)) j t) ≤ R
    rw [htAll j t ht]
    exact H t ht
  · intro j q hq hj t ht
    change seqNorm q (seqJet T (fun x ↦ (B x).apply (V x)) j t) ≤ _
    rw [htAll j t ht]
    have hqc : q ≤ c := by linarith [mul_nonneg (by linarith : 0 ≤ α) (Nat.cast_nonneg j)]
    have hk : 0 ≤ K' := le_max_right _ _
    have hb (p : ℕ × ℕ) (hp : p ∈ orders j) (s : ℝ) (hs : 0 ≤ s) (hsq : s ≤ q) :
        (matJet T B p.1 t).mass s ≤ K' * μ ^ (2*p.1+s) := by
      have hh : p.1 ≤ j := by have H := orders_weight j hp; omega
      have hh' : (p.1 : ℝ) ≤ j := by exact_mod_cast hh
      have hc : 2*(p.1 : ℝ)+s ≤ c :=
        (add_le_add (mul_le_mul_of_nonneg_left hh' (by norm_num)) hsq).trans
          ((add_le_add (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg j)) le_rfl).trans hj)
      exact (hbs p.1 s hs hc t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hv (p : ℕ × ℕ) (hp : p ∈ orders j) (s : ℝ) (hs : 0 ≤ s) (hsq : s ≤ q) :
        seqNorm s (seqJet T V p.2 t) ≤ A * μ ^ (α*p.2+s) := by
      have h : p.2 ≤ j := by have H := orders_weight j hp; omega
      exact hvs p.2 s hs ((add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h)
        (by linarith : 0 ≤ α)) hsq).trans hj) t ht
    have H := actionJet_bound hk hA hμ hα hq hqc
      (fun p _ ↦ (Classical.choose_spec (hB.2 p.1 0) t ht).1)
      (fun p _ ↦ uniformRapid (hu p.2) ht)
      (fun p hp ↦ ⟨by simpa only [add_zero] using hb p hp 0 le_rfl hq,hb p hp q hq le_rfl⟩)
      (fun p hp ↦ ⟨by simpa only [add_zero] using hv p hp 0 le_rfl hq,hv p hp q hq le_rfl⟩)
    have hC : productConstant K' c j ≤ C :=
      (productConstant_mono (c := c) hk (time_order_le hα hq hj)).trans (le_max_right _ _)
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA) (by positivity))

end GPFilament

end
