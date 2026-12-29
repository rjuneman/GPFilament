/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.PolarEquation
import GPFilament.Planar.RadialWeights

/-! # Scaling the radial coordinate in polar derivative estimates -/

@[expose] public section

open Set Function Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Linear rescaling of the radial coordinate. -/
def polarRadialScale (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem polarRadialScale_apply (r : ℝ) (x : ℝ × ℝ) :
    polarRadialScale r x = (r * x.1, x.2) := rfl

theorem polarRadialScale_mem {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (hx : x ∈ polarDomain) :
    polarRadialScale r x ∈ polarDomain := mul_pos hr hx

theorem contDiffOn_polarRadialScale_comp {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u polarDomain) : ContDiffOn ℝ ∞ (u ∘ polarRadialScale r) polarDomain :=
  hu.comp (polarRadialScale r).contDiff.contDiffOn (fun _ hx => polarRadialScale_mem hr hx)

private theorem polarPartial_scale {u : ℝ × ℝ → ℝ} {a : ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (polarRadialScale a x)) (i : Fin 2) :
    polarPartial i (u ∘ polarRadialScale a) x = (if i = 0 then a else 1) * polarPartial i u (polarRadialScale a x) := by
  have h := (hu.hasFDerivAt.comp x (polarRadialScale a).hasFDerivAt).fderiv
  rw [polarPartial, h]
  have hdir : polarRadialScale a (coordDirection i) = (if i = 0 then a else 1) • coordDirection i := by
    fin_cases i <;> simp [coordDirection]
  rw [ContinuousLinearMap.comp_apply, hdir, map_smul]
  rfl

private theorem polarPartial_smul {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (c : ℝ) (i : Fin 2) :
    polarPartial i (c • u) x = c * polarPartial i u x := by
  have h := (hu.hasFDerivAt.const_smul c).fderiv
  simp [polarPartial, h, smul_eq_mul]

private theorem iterate_polarPartial_scale {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u polarDomain) (i : Fin 2) (d : ℕ) :
    EqOn ((polarPartial i)^[d] (u ∘ polarRadialScale a))
      (((if i = 0 then a else 1) ^ d) • ((polarPartial i)^[d] u ∘ polarRadialScale a)) polarDomain := by
  induction d with
  | zero => intro x _; simp
  | succ d ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [polarPartial_congr hx ih i, polarPartial_smul, polarPartial_scale, Pi.smul_apply, smul_eq_mul, pow_succ]
    · simp only [Function.comp_apply]; ring
    · exact ((contDiffOn_iterate_polarPartial hu i d).contDiffAt
        (isOpen_polarDomain.mem_nhds (polarRadialScale_mem ha hx))).differentiableAt (by simp)
    · exact ((contDiffOn_polarRadialScale_comp ha (contDiffOn_iterate_polarPartial hu i d)).contDiffAt
        (isOpen_polarDomain.mem_nhds hx)).differentiableAt (by simp)

private theorem iterate_polarPartial_congr {u v : ℝ × ℝ → ℝ} (h : EqOn u v polarDomain) (i : Fin 2) (d : ℕ) :
    EqOn ((polarPartial i)^[d] u) ((polarPartial i)^[d] v) polarDomain := by
  induction d with
  | zero => exact h
  | succ d ih =>
    simp only [Function.iterate_succ_apply']
    exact fun _ hx => polarPartial_congr hx ih i

/-- Each radial derivative of a rescaled pullback contributes one factor of the scale. -/
theorem mixedPolar_scale {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u polarDomain) (j k : ℕ) {x : ℝ × ℝ} (hx : x ∈ polarDomain) :
    (polarPartial 0)^[j] ((polarPartial 1)^[k] (u ∘ polarRadialScale a)) x =
      a ^ j * (polarPartial 0)^[j] ((polarPartial 1)^[k] u) (polarRadialScale a x) := by
  have hθ : EqOn ((polarPartial 1)^[k] (u ∘ polarRadialScale a))
      ((polarPartial 1)^[k] u ∘ polarRadialScale a) polarDomain := by
    simpa using iterate_polarPartial_scale ha hu 1 k
  rw [iterate_polarPartial_congr hθ 0 j hx]
  simpa only [ite_true, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using
    iterate_polarPartial_scale ha (contDiffOn_iterate_polarPartial hu 1 k) 0 j hx

private theorem exists_polarMap_jet_bound (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ j ≤ n, ∀ t : ℝ, |t| ≤ Real.pi →
      ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => EuclideanSpace.polar x.1 x.2) (1, t)‖ ≤ B := by
  let P := fun x : ℝ × ℝ => EuclideanSpace.polar x.1 x.2
  let K := ({1} : Set ℝ) ×ˢ Icc (-Real.pi) Real.pi
  have hk : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hb (j : Fin (n + 1)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ (j : ℕ) P x‖ ≤ M := by
    obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn (contDiff_polarMap.continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max B 0, le_max_right .., fun x hx => (hB x hx).trans (le_max_left ..)⟩
  choose M hM hm using hb
  refine ⟨max 1 (∑ j, M j), le_max_left .., fun j hj t ht => ?_⟩
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hm i (1, t) ⟨mem_singleton _, abs_le.mp ht⟩).trans
    ((Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ i)).trans (le_max_right ..))

/-- Weighted Cartesian source derivatives control the mixed polar derivatives along any ray. -/
theorem exists_polar_source_jet_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f : ℝ² → ℝ} {A s : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ f {0}ᶜ →
      (∀ j ≤ n, ∀ x, 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ j f x‖ ≤ A * ‖x‖ ^ (s - j)) →
      ∀ j k, j + k ≤ n → ∀ t : ℝ, |t| ≤ Real.pi → ∀ r, 1 ≤ r →
        |iteratedDeriv j (polarRayJet (fun x : ℝ × ℝ => f (EuclideanSpace.polar x.1 x.2)) t k) r| ≤
          C * A * r ^ (s - j) := by
  obtain ⟨B, hB, hP⟩ := exists_polarMap_jet_bound n
  let C := (n.factorial : ℝ) * B ^ n
  have hB₀ := zero_le_one.trans hB
  refine ⟨C, by unfold C; positivity, fun {f A s} hA hf hbound j k hjk t ht r hr => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  let P := fun x : ℝ × ℝ => EuclideanSpace.polar x.1 x.2
  let X := fun x : ℝ × ℝ => f (P x)
  let L : ℝ² →L[ℝ] ℝ² := r • ContinuousLinearMap.id ℝ ℝ²
  let U := L ⁻¹' ({0}ᶜ : Set ℝ²)
  let x : ℝ × ℝ := (1, t)
  have hx : x ∈ polarDomain := show (0 : ℝ) < 1 from one_pos
  have hXL : X ∘ polarRadialScale r = (f ∘ L) ∘ P := by
    funext y
    change f (EuclideanSpace.polar (r * y.1) y.2) = f (L (EuclideanSpace.polar y.1 y.2))
    congr 1
    ext i
    fin_cases i <;> simp [EuclideanSpace.polar, L, mul_assoc]
  have hU₀ : IsOpen ({0}ᶜ : Set ℝ²) := isClosed_singleton.isOpen_compl
  have hU : IsOpen U := hU₀.preimage L.continuous
  have hL : ‖L‖ ≤ r := by
    unfold L
    rw [norm_smul, Real.norm_of_nonneg hr₀.le]
    exact mul_le_of_le_one_right hr₀.le ContinuousLinearMap.norm_id_le
  have hnorm : ‖L (P x)‖ = r := by
    change ‖r • EuclideanSpace.polar 1 t‖ = r
    rw [norm_smul, EuclideanSpace.norm_polar_of_pos one_pos, Real.norm_of_nonneg hr₀.le, mul_one]
  have hpx : L (P x) ∈ ({0}ᶜ : Set ℝ²) := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [hnorm]))
  have hl := hf.comp_continuousLinearMap L
  have houter i (hi : i ≤ j + k) : ‖iteratedFDerivWithin ℝ i (f ∘ L) U (P x)‖ ≤ A * r ^ s := by
    rw [iteratedFDerivWithin_of_isOpen _ hU hpx]
    have h := norm_iteratedFDeriv_comp_linear_le hU₀ (hf.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) L hpx
    refine h.trans ((mul_le_mul (hbound i (hi.trans hjk) _ (by rwa [hnorm]))
      (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity)).trans_eq ?_)
    rw [hnorm, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr₀, sub_add_cancel]
  have hinner i (hi : 1 ≤ i) (hin : i ≤ j + k) : ‖iteratedFDeriv ℝ i P x‖ ≤ B ^ i :=
    (hP i (hin.trans hjk) t ht).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi)
  let V := P ⁻¹' U
  have hV : IsOpen V := hU.preimage contDiff_polarMap.continuous
  have hxV : x ∈ V := hpx
  have hcomp := norm_iteratedFDerivWithin_comp_le (f := P) (t := U) (s := V) (n := j + k) (D := B) hl
    (contDiff_polarMap.contDiffOn : ContDiffOn ℝ ∞ P V) (by simp) hU.uniqueDiffOn hV.uniqueDiffOn
    (fun _ hy => hy) hxV houter
    (fun i hi hin => by rw [iteratedFDerivWithin_of_isOpen _ hV hxV]; exact hinner i hi hin)
  rw [iteratedFDerivWithin_of_isOpen _ hV hxV] at hcomp
  have hh : ‖iteratedFDeriv ℝ (j + k) (X ∘ polarRadialScale r) x‖ ≤ C * A * r ^ s := by
    rw [hXL]
    refine hcomp.trans ?_
    have hfac : ((j + k).factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hjk
    calc
      _ = ((j + k).factorial : ℝ) * B ^ (j + k) * (A * r ^ s) := by ring
      _ ≤ (n.factorial : ℝ) * B ^ n * (A * r ^ s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hfac (pow_le_pow_right₀ hB hjk) (by positivity) (by positivity)) (by positivity)
      _ = _ := by unfold C; ring
  have hX : ContDiffOn ℝ ∞ X polarDomain := contDiffOn_polarPullback hf
  have hmix := norm_mixedPolar_le_iteratedFDeriv (contDiffOn_polarRadialScale_comp hr₀ hX) j k hx
  rw [mixedPolar_scale hr₀ hX j k hx] at hmix
  have hxr : polarRadialScale r x = (r, t) := by simp [x]
  rw [hxr, iterate_polarPartial_radial (contDiffOn_iterate_polarPartial hX 1 k) j hr₀, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (pow_nonneg hr₀.le j)] at hmix
  have hd : |iteratedDeriv j (polarRayJet X t k) r| ≤ C * A * r ^ s / r ^ j :=
    (le_div_iff₀ (pow_pos hr₀ j)).mpr ((mul_comm _ _).trans_le (hmix.trans hh))
  refine hd.trans_eq ?_
  rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_neg hr₀.le, ← Real.rpow_add hr₀]
  rfl

end GPFilament
