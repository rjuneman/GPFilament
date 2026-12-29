/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorModel
public import GPFilament.Planar.Angular

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament.TubeOperator

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem data_bound (k : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {K : Set (ℝ × P)} {a : ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³},
    UniqueDiffOn ℝ K → IsBoundedFamily (k+3) M K γ → IsBoundedFamily (k+3) M K e₁ →
    IsBoundedFamily (k+3) M K e₂ →
    (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k M K (timeVelocity a K f)) →
    JetBound k (univ ×ˢ K) (sample a K γ e₁ e₂) B := by
  obtain ⟨B,hB,h⟩ := boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) (k+3) M
  obtain ⟨D,hD,ht⟩ := boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) k M
  refine ⟨max B D,hB.trans (le_max_left _ _),?_⟩
  intro K a γ e₁ e₂ hK hγ h₁ h₂ hV
  have hs : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hK
  have hγ' := spatial_jetBound (f := γ) (N := k+2) hK (h hγ)
  have hγ'' := spatial_jetBound (f := fun s v ↦ deriv (γ · v) s) (N := k+1) hK hγ'
  have hγ''' := spatial_jetBound (f := fun s v ↦ deriv (deriv (γ · v)) s) (N := k) hK hγ''
  have h₁' := spatial_jetBound (f := e₁) (N := k+2) hK (h h₁)
  have h₁'' := spatial_jetBound (f := fun s v ↦ deriv (e₁ · v) s) (N := k+1) hK h₁'
  have h₂' := spatial_jetBound (f := e₂) (N := k+2) hK (h h₂)
  have H := (hγ'.of_le_order (show k ≤ k+2 by omega)).pair
    ((hγ''.of_le_order (show k ≤ k+1 by omega)).pair
    (hγ'''.pair
    (((h h₁).of_le_order (show k ≤ k+3 by omega)).pair
    (((h h₂).of_le_order (show k ≤ k+3 by omega)).pair
    ((h₁'.of_le_order (show k ≤ k+2 by omega)).pair
    ((h₂'.of_le_order (show k ≤ k+2 by omega)).pair
    ((h₁''.of_le_order (show k ≤ k+1 by omega)).pair
    ((ht (hV γ (by simp))).pair
    ((ht (hV e₁ (by simp))).pair (ht (hV e₂ (by simp))) hs) hs) hs) hs) hs) hs) hs) hs) hs) hs
  apply (H.mono (by simp only [← max_assoc,max_self]; exact le_rfl)).congr
  intro p hp
  unfold sample
  rfl

theorem curvature_bound {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {k : ℕ} {M : ℕ → ℝ} {K : Set (ℝ × P)} {a : ℝ}
    {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hK : UniqueDiffOn ℝ K) (hf : IsTubeFamily L (k+3) M m K lam γ e₁ e₂)
    {v : ℝ × P} (hv : v ∈ K) (s : ℝ) (j : Fin 2) :
    |curvature (sample a K γ e₁ e₂ (s,v)) j| ≤ |M 2| / m^2 := by
  have h := hf.framed v hv
  have hSpeed := chord_speed_lower hL hf hv s
  have H := slice_bound hK hf.curve hv (show 2 ≤ k+3 by omega) s
  rw [iteratedDeriv_succ' (n := 1),iteratedDeriv_one] at H
  have hnorm : ‖![e₁ s v,e₂ s v] j‖ = 1 := (h.orthonormal s).norm_eq_one j
  unfold curvature
  change |⟪deriv (deriv (γ · v)) s, ![e₁ s v,e₂ s v] j⟫_ℝ /
    ‖deriv (γ · v) s‖^2| ≤ _
  rw [h.speed,abs_div,abs_of_nonneg (sq_nonneg (lam v))]
  exact (div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (by rw [hnorm,mul_one]; exact H.trans (le_abs_self _))) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hSpeed 2))

theorem factor_lower {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {k : ℕ} {M : ℕ → ℝ} {K : Set (ℝ × P)} {a : ℝ}
    {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hK : UniqueDiffOn ℝ K) (hf : IsTubeFamily L (k+3) M m K lam γ e₁ e₂)
    {v : ℝ × P} (hv : v ∈ K) (s : ℝ) (z : ℝ²)
    (hz : ‖z‖ ≤ m^2/(4*(m^2+|M 2|))) :
    1/2 ≤ factor (sample a K γ e₁ e₂ (s,v)) z := by
  have hb (j : Fin 2) : curvature (sample a K γ e₁ e₂ (s,v)) j * z j ≤ 1/4 := by
    calc
      _ ≤ |curvature (sample a K γ e₁ e₂ (s,v)) j| * |z j| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (|M 2|/m^2) * (m^2/(4*(m^2+|M 2|))) :=
        mul_le_mul (curvature_bound hL hm hK hf hv s j)
          ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j : |z j| ≤ ‖z‖).trans hz)
          (abs_nonneg _) (by positivity)
      _ ≤ 1/4 := by
        have h₀ : m^2 ≠ 0 := (sq_pos_of_pos hm).ne'
        have h₁ : 0 < m^2+|M 2| := by positivity
        field_simp [h₀,h₁.ne']
        nlinarith
  unfold factor
  rw [Fin.sum_univ_two]
  linarith [hb 0,hb 1]

theorem scaledTime_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set P} {T a : ℝ} (hT : 0 < T) (ha : 0 < a) {f : ℝ × P → E}
    {t : ℝ} (ht : t ∈ Icc 0 T) {q : P} (hq : q ∈ K)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 T ×ˢ K) (t,q)) :
    derivWithin (fun x ↦ f (x/a,q)) (Icc 0 (a*T)) (a*t) =
      a⁻¹ • fderivWithin ℝ f (Icc 0 T ×ˢ K) (t,q) (1,0) := by
  let A (x : ℝ) : ℝ × P := (x/a,q)
  have he : A (a*t) = (t,q) := by dsimp [A]; congr 1; field_simp
  have hmap : MapsTo A (Icc 0 (a*T)) (Icc 0 T ×ˢ K) := by
    intro x hx
    refine ⟨⟨div_nonneg hx.1 ha.le, (div_le_iff₀ ha).mpr ?_⟩,hq⟩
    simpa [mul_comm] using hx.2
  have hx : a*t ∈ Icc 0 (a*T) := ⟨mul_nonneg ha.le ht.1,mul_le_mul_of_nonneg_left ht.2 ha.le⟩
  have hA : HasDerivAt A (a⁻¹,0) (a*t) := by
    simpa only [one_div] using
      ((hasDerivAt_id' (a*t)).div_const a).prodMk (hasDerivAt_const _ q)
  have hd := hf.hasFDerivWithinAt
  have H := hd.comp_hasDerivWithinAt_of_eq (a*t) hA.hasDerivWithinAt hmap he.symm
  have H' := H.derivWithin (uniqueDiffOn_Icc (mul_pos ha hT) _ hx)
  change derivWithin (f ∘ A) _ _ = _
  rw [H']
  change fderivWithin ℝ f _ (t,q) (a⁻¹,0) = _
  rw [show ((a⁻¹,0) : ℝ × P) = a⁻¹ • ((1,0) : ℝ × P) by simp, map_smul]

theorem timeVelocity_periodic {K : Set (ℝ × P)} {f : ℝ → ℝ × P → ℝ³}
    {a L : ℝ} (hf : ∀ v ∈ K, Periodic (f · v) L)
    (s : ℝ) {v : ℝ × P} (hv : v ∈ K) :
    timeVelocity a K f (s+L) v = timeVelocity a K f s v := by
  unfold timeVelocity
  have h : EqOn (f (s+L)) (f s) K := fun p hp ↦ hf p hp s
  rw [fderivWithin_congr h (h hv)]

end GPFilament.TubeOperator
