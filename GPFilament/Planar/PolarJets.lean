/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.RadialModeInduction
public import GPFilament.Planar.ModeSource
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Mixed derivatives on a polar coordinate domain -/

@[expose] public section

open Set Function Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate domain with positive radial component. -/
def polarDomain : Set (ℝ × ℝ) := {x | 0 < x.1}

theorem isOpen_polarDomain : IsOpen polarDomain := isOpen_Ioi.preimage continuous_fst

/-- The unit vector for the radial or angular coordinate of the polar chart. -/
def coordDirection (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

/-- A partial derivative in a coordinate of the polar domain. -/
def polarPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 2) (u : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ u x (coordDirection i)

theorem contDiffOn_polarPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ ∞ u polarDomain) (i : Fin 2) :
    ContDiffOn ℝ ∞ (polarPartial i u) polarDomain :=
  (hu.fderiv_of_isOpen isOpen_polarDomain (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_iterate_polarPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ ∞ u polarDomain) (i : Fin 2) (d : ℕ) :
    ContDiffOn ℝ ∞ ((polarPartial i)^[d] u) polarDomain := by
  induction d with
  | zero => exact hu
  | succ d ih => rw [Function.iterate_succ_apply']; exact contDiffOn_polarPartial ih i

theorem polarPartial_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℝ × ℝ → F} {x : ℝ × ℝ} (hx : x ∈ polarDomain) (he : EqOn u v polarDomain) (i : Fin 2) :
    polarPartial i u x = polarPartial i v x := by
  unfold polarPartial
  rw [(he.eventuallyEq_of_mem (isOpen_polarDomain.mem_nhds hx)).fderiv_eq]

theorem polarPartial_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ ∞ u polarDomain) (i j : Fin 2) :
    EqOn (polarPartial i (polarPartial j u)) (polarPartial j (polarPartial i u)) polarDomain := by
  intro x hx
  have h := hu.contDiffAt (isOpen_polarDomain.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x := (h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  unfold polarPartial
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (h.isSymmSndFDerivAt (by simp)) (coordDirection i) (coordDirection j)

theorem iterate_polarPartial_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ ∞ u polarDomain) (i j : Fin 2) (d : ℕ) :
    EqOn ((polarPartial i)^[d] (polarPartial j u)) (polarPartial j ((polarPartial i)^[d] u)) polarDomain := by
  induction d with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply']
    intro x hx
    rw [polarPartial_congr hx ih i, polarPartial_comm (contDiffOn_iterate_polarPartial hu i d) i j hx]

theorem polarPartial_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} {r t : ℝ} (hu : DifferentiableAt ℝ u (r, t)) :
    polarPartial 0 u (r, t) = deriv (fun s => u (s, t)) r := by
  have h := (hu.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))).deriv
  simpa [polarPartial, coordDirection, Function.comp_def] using h.symm

theorem polarPartial_angular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} {r t : ℝ} (hu : DifferentiableAt ℝ u (r, t)) :
    polarPartial 1 u (r, t) = deriv (fun s => u (r, s)) t := by
  have h := (hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))).deriv
  simpa [polarPartial, coordDirection, Function.comp_def] using h.symm

theorem iterate_polarPartial_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ ∞ u polarDomain) (d : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (polarPartial 0)^[d] u (r, t) = iteratedDeriv d (fun s => u (s, t)) r := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ,
      polarPartial_radial ((contDiffOn_iterate_polarPartial hu 0 d).contDiffAt
        (isOpen_polarDomain.mem_nhds (show (r, t) ∈ polarDomain from hr)) |>.differentiableAt (by simp))]
    apply EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with s hs using ih hs

theorem iterate_polarPartial_angular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ ∞ u polarDomain) (d : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (polarPartial 1)^[d] u (r, t) = iteratedDeriv d (fun s => u (r, s)) t := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ,
      polarPartial_angular ((contDiffOn_iterate_polarPartial hu 1 d).contDiffAt
        (isOpen_polarDomain.mem_nhds (show (r, t) ∈ polarDomain from hr)) |>.differentiableAt (by simp))]
    rw [show (fun s => (polarPartial 1)^[d] u (r, s)) = iteratedDeriv d (fun s => u (r, s)) from funext ih]

theorem polarPartial_add {u v : ℝ × ℝ → ℝ} (i : Fin 2) {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    polarPartial i (u + v) x = polarPartial i u x + polarPartial i v x := by simp [polarPartial, fderiv_add hu hv]

theorem polarPartial_radialFactor (a : ℝ → ℝ) {u : ℝ × ℝ → ℝ} {r t : ℝ}
    (hu : DifferentiableAt ℝ u (r, t)) (ha : DifferentiableAt ℝ a r) :
    polarPartial 1 ((a ∘ Prod.fst) * u) (r, t) = a r * polarPartial 1 u (r, t) := by
  rw [polarPartial_angular ((ha.comp (r, t) differentiableAt_fst).mul hu), polarPartial_angular hu]
  have h : HasDerivAt (fun s => u (r, s)) (fderiv ℝ u (r, t) (0, 1)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))
  simp only [Function.comp_def, Pi.mul_apply]
  rw [h.deriv, (h.const_mul (a r)).deriv]

/-- The polar map is smooth as a function of its two coordinates. -/
theorem contDiff_polarMap : ContDiff ℝ ∞ (fun x : ℝ × ℝ => EuclideanSpace.polar x.1 x.2) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ![x.1 * Real.cos x.2, x.1 * Real.sin x.2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun x : ℝ × ℝ => x.1 * Real.cos x.2)
      fun_prop
    · change ContDiff ℝ ∞ (fun x : ℝ × ℝ => x.1 * Real.sin x.2)
      fun_prop
  exact e.contDiff.comp h

/-- The pullback of a smooth exterior field is smooth in both polar coordinates. -/
theorem contDiffOn_polarPullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ² → F} (hu : ContDiffOn ℝ ∞ u {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => u (EuclideanSpace.polar x.1 x.2)) polarDomain := by
  exact hu.comp contDiff_polarMap.contDiffOn fun x hx => mem_compl_singleton_iff.mpr (norm_pos_iff.mp
    (by rw [EuclideanSpace.norm_polar_of_pos (show 0 < x.1 from hx)]; exact hx))

private theorem mixedPolar_eq_coord_jet {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain)
    (j k : ℕ) : ∃ v : Fin (j + k) → ℝ × ℝ, (∀ i, ‖v i‖ = 1) ∧
      EqOn ((polarPartial 0)^[j] ((polarPartial 1)^[k] u))
        (fun x => iteratedFDeriv ℝ (j + k) u x v) polarDomain := by
  have hstep {n : ℕ} {f : ℝ × ℝ → ℝ} {v : Fin n → ℝ × ℝ}
      (hv : EqOn f (fun x => iteratedFDeriv ℝ n u x v) polarDomain) (i : Fin 2) :
      EqOn (polarPartial i f) (fun x => iteratedFDeriv ℝ (n + 1) u x (Fin.cons (coordDirection i) v)) polarDomain := by
    intro x hx
    rw [polarPartial_congr hx hv i]
    have hd := (hu.contDiffAt (isOpen_polarDomain.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (show (n : ℕ∞ω) < ∞ by simp)
    change _ = iteratedFDeriv ℝ (n + 1) u x (Fin.cons (coordDirection i) v)
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp [polarPartial]
  have hnorm i : ‖coordDirection i‖ = 1 := by fin_cases i <;> simp [coordDirection, Prod.norm_def]
  have hbase k : ∃ v : Fin k → ℝ × ℝ, (∀ i, ‖v i‖ = 1) ∧
      EqOn ((polarPartial 1)^[k] u) (fun x => iteratedFDeriv ℝ k u x v) polarDomain := by
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun x _ => by simp⟩
    | succ k ih =>
      obtain ⟨v, hnv, hv⟩ := ih
      refine ⟨Fin.cons (coordDirection 1) v, ?_, ?_⟩
      · intro i
        cases i using Fin.cases
        · exact hnorm 1
        · exact hnv _
      · simpa only [Function.iterate_succ_apply'] using hstep hv 1
  induction j with
  | zero => rw [Nat.zero_add]; exact hbase k
  | succ j ih =>
    rw [Nat.succ_add]
    obtain ⟨v, hnv, hv⟩ := ih
    refine ⟨Fin.cons (coordDirection 0) v, ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · exact hnorm 0
      · exact hnv _
    · simpa only [Function.iterate_succ_apply'] using hstep hv 0

/-- A mixed partial is bounded by the norm of the corresponding Fréchet derivative. -/
theorem norm_mixedPolar_le_iteratedFDeriv {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain)
    (j k : ℕ) {x : ℝ × ℝ} (hx : x ∈ polarDomain) :
    ‖(polarPartial 0)^[j] ((polarPartial 1)^[k] u) x‖ ≤ ‖iteratedFDeriv ℝ (j + k) u x‖ := by
  obtain ⟨v, hnv, hv⟩ := mixedPolar_eq_coord_jet hu j k
  rw [hv hx]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans_eq (by simp [hnv])

private theorem coordJet_eq_mixedPolar {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain)
    {n : ℕ} (v : Fin n → Fin 2) : ∃ j k : ℕ, j + k = n ∧
      EqOn (fun x => iteratedFDeriv ℝ n u x (fun i => coordDirection (v i)))
        ((polarPartial 0)^[j] ((polarPartial 1)^[k] u)) polarDomain := by
  induction n with
  | zero => exact ⟨0, 0, rfl, fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨j, k, hk, h⟩ := ih (Fin.tail v)
    have hstep : EqOn (fun x => iteratedFDeriv ℝ (n + 1) u x (fun i => coordDirection (v i)))
        (polarPartial (v 0) ((polarPartial 0)^[j] ((polarPartial 1)^[k] u))) polarDomain := by
      intro x hx
      have hd := (hu.contDiffAt (isOpen_polarDomain.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (show (n : ℕ∞ω) < ∞ by simp)
      change iteratedFDeriv ℝ (n + 1) u x (fun i => coordDirection (v i)) = _
      rw [hd.iteratedFDeriv_succ_apply_left']
      exact polarPartial_congr hx h (v 0)
    by_cases h0 : v 0 = 0
    · rw [h0] at hstep
      exact ⟨j + 1, k, by omega, by simpa only [Function.iterate_succ_apply'] using hstep⟩
    · have h1 : v 0 = 1 := Fin.eq_one_of_ne_zero (v 0) h0
      rw [h1] at hstep
      refine ⟨j, k + 1, by omega, hstep.trans ?_⟩
      rw [Function.iterate_succ_apply']
      exact (iterate_polarPartial_comm (contDiffOn_iterate_polarPartial hu 1 k) 0 1 j).symm

/-- Bounds on the mixed polar partials control the norm of the full coordinate derivative. -/
theorem norm_iteratedFDeriv_le_of_mixedPolar {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u polarDomain)
    (n : ℕ) {x : ℝ × ℝ} (hx : x ∈ polarDomain) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j k, j + k = n → ‖(polarPartial 0)^[j] ((polarPartial 1)^[k] u) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ (2 : ℝ) ^ n * A := by
  let a (z : ℝ × ℝ) (i : Fin 2) := if i = 0 then z.1 else z.2
  let T := iteratedFDeriv ℝ n u x
  have hnorm z i : ‖a z i‖ ≤ ‖z‖ := by
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..
  have he (z : ℝ × ℝ) : z = ∑ i : Fin 2, a z i • coordDirection i := by
    simp [Fin.sum_univ_two, a, coordDirection]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : m = fun i => ∑ j : Fin 2, a (m i) j • coordDirection j := funext (fun i => he (m i))
  have hT : T m = ∑ v : Fin n → Fin 2, T (fun i => a (m i) (v i) • coordDirection (v i)) := by
    conv_lhs => rw [hm]
    exact T.toMultilinearMap.map_sum _
  rw [hT]
  have hterm (v : Fin n → Fin 2) : ‖T (fun i => a (m i) (v i) • coordDirection (v i))‖ ≤ A * ∏ i, ‖m i‖ := by
    obtain ⟨j, k, hk, hv⟩ := coordJet_eq_mixedPolar hu v
    rw [T.map_smul_univ, norm_smul, norm_prod]
    exact (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hnorm (m i) (v i)))
      ((show ‖T (fun i => coordDirection (v i))‖ ≤ A from (congrArg norm (hv hx)).trans_le (hb j k hk)))
      (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (by ring)
  calc
    _ ≤ ∑ v : Fin n → Fin 2, ‖T (fun i => a (m i) (v i) • coordDirection (v i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → Fin 2, (A * ∏ i, ‖m i‖) := Finset.sum_le_sum (fun v _ => hterm v)
    _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring

end GPFilament
