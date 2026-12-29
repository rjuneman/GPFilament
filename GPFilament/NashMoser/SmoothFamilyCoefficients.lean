/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyProduct
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Taylor estimates for the coefficients along the small solution family -/

@[expose] public section

open Function Filter Asymptotics
open scoped Topology BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {P X Y I : Type*} [NormedAddCommGroup P] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
variable {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y}
  {C : ℕ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {r : ℝ} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
  {A : JetSeq X Y} {Ψ : X → Y → X} {S : ℝ → X → X} {a : P}
  {z : P → X} {dz : P → X}

theorem first_bound {U : Type*} {p : Seminorm ℝ X} {f : U → X} {g : U → ℝ}
    (h : (fun b ↦ p (f b)) =O[⊤] g) : ∃ B ≥ 0, ∀ b, p (f b) ≤ B*|g b| := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨max B 0,le_max_right _ _,fun b ↦ ?_⟩
  have h := eventually_top.mp hB b
  rw [Real.norm_of_nonneg (apply_nonneg _ _),Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

theorem coefficient_taylor (HA : HasHigherTameJets K r N M Φ D Q A) (n j : ℕ)
    (hzr : ∀ᶠ h in 𝓝 0, N 0 (z (a+h)) ≤ r)
    (hz : HasGradeDeriv (N (n+1)) z dz a) :
    ∃ B ≥ 0, ∃ E : P → ℝ, E =o[𝓝 0] (fun h ↦ ‖h‖) ∧
      (∀ v, M n (A j (z a) v) ≤ B*∏ i, N (n+1) (v i)) ∧
      (∀ h v, M n (A (j+1) (z a) (Fin.cons (dz h) v)) ≤ (B*‖h‖)*∏ i, N (n+1) (v i)) ∧
      ∀ᶠ h in 𝓝 0, ∀ v, M n (A j (z (a+h)) v - A j (z a) v -
        A (j+1) (z a) (Fin.cons (dz h) v)) ≤ E h*∏ i, N (n+1) (v i) := by
  let p := N (n+1)
  let Δ (h : P) := z (a+h)-z a
  let L := p (z a)+1
  have hz0 : N 0 (z a) ≤ r := by simpa only [add_zero] using hzr.self_of_nhds
  have hΔ : (fun h ↦ p (Δ h)) =O[𝓝 0] fun h ↦ ‖h‖ := hz.sub_isBigO
  have hnear : ∀ᶠ h in 𝓝 0, p (z (a+h)) ≤ L := by
    have h := (isLittleO_one_iff ℝ).mp (hΔ.trans_isLittleO norm_isLittleO_one)
    filter_upwards [h.eventually_le_const one_pos] with h hh
    exact (by rw [show z (a+h)=Δ h+z a by unfold Δ; abel]; exact map_add_le_add p _ _ :
      p (z (a+h)) ≤ p (Δ h)+p (z a)).trans (by unfold L; linarith)
  have hL : p (z a) ≤ L := by unfold L; linarith
  obtain ⟨T,hT,hTd⟩ := first_bound hz.bound
  let k₀ := max 0 (K n j L)
  let k₁ := max 0 (K n (j+1) L)
  have hk₀ : 0 ≤ k₀ := le_max_left _ _
  have hk₁ : 0 ≤ k₁ := le_max_left _ _
  let B := k₀+k₁*T
  let E (h : P) := k₀*(p (Δ h)*p (Δ h))+k₁*p (Δ h-dz h)
  have hSq : (fun h : P ↦ ‖h‖*‖h‖) =o[𝓝 0] fun h ↦ ‖h‖ :=
    by simpa using norm_isLittleO_one.mul_isBigO (isBigO_refl (fun h : P ↦ ‖h‖) _)
  have hE : E =o[𝓝 0] fun h ↦ ‖h‖ :=
    (((hΔ.mul hΔ).trans_isLittleO hSq).const_mul_left k₀).add (hz.error.const_mul_left k₁)
  refine ⟨B,by unfold B; positivity,E,hE,?_,?_,?_⟩
  · intro v
    exact (HA.bound n j L (z a) hz0 hL v).trans
      (mul_le_mul_of_nonneg_right ((le_max_right 0 _).trans (le_add_of_nonneg_right (mul_nonneg hk₁ hT)))
        (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _))
  · intro h v
    have hBd := HA.bound n (j+1) L (z a) hz0 hL (Fin.cons (dz h) v)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] at hBd
    have h' := mul_le_mul (le_max_right 0 (K n (j+1) L))
      (hTd h) (apply_nonneg p _) hk₁
    rw [abs_of_nonneg (norm_nonneg _)] at h'
    have h'' : K n (j+1) L * p (dz h) ≤ B*‖h‖ :=
      (h'.trans_eq (mul_assoc ..).symm).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk₀ : k₁*T ≤ B) (norm_nonneg _))
    rw [← mul_assoc] at hBd
    exact hBd.trans (mul_le_mul_of_nonneg_right h'' (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _))
  · filter_upwards [hzr,hnear] with h hh hhb v
    have heq : z a+Δ h = z (a+h) := by unfold Δ; abel
    have hr := HA.remainder n j L (z a) (Δ h) hz0 (by rwa [heq]) hL (by rwa [heq]) v
    rw [heq,pow_two] at hr
    have hr' := hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 _)
      (mul_nonneg (apply_nonneg p _) (apply_nonneg p _))) (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _))
    have hnext := HA.bound n (j+1) L (z a) hz0 hL (Fin.cons (Δ h-dz h) v)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,← mul_assoc] at hnext
    have hnext' := hnext.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right 0 _) (apply_nonneg p _)) (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _))
    have he' : A (j+1) (z a) (Fin.cons (Δ h-dz h) v) =
        A (j+1) (z a) (Fin.cons (Δ h) v)-A (j+1) (z a) (Fin.cons (dz h) v) := by
      simp only [← MultilinearMap.curryLeft_apply, map_sub,sub_apply]
    rw [he'] at hnext'
    let J := A j (z (a+h)) v - A j (z a) v
    have hid : J-A (j+1) (z a) (Fin.cons (dz h) v) =
        (J-A (j+1) (z a) (Fin.cons (Δ h) v)) +
          (A (j+1) (z a) (Fin.cons (Δ h) v)-A (j+1) (z a) (Fin.cons (dz h) v)) := by abel
    change M n (J-A (j+1) (z a) (Fin.cons (dz h) v)) ≤ _
    rw [hid]
    exact ((map_add_le_add _ _ _).trans (add_le_add hr' hnext')).trans_eq (by unfold E p; ring)

theorem uniform_tame_product (HA : HasHigherTameJets K r N M Φ D Q A) (n j : ℕ)
    (hzr : ∀ᶠ h in 𝓝 0, N 0 (z (a+h)) ≤ r)
    (hz : HasGradeDeriv (N (n+1)) z dz a)
    {f df : Fin j → P → I → X} (hf : ∀ i, UniformDeriv (N (n+1)) a (f i) (df i)) :
    UniformDeriv (M n) a (fun b v ↦ A j (z b) (fun i ↦ f i b v)) (fun h v ↦
      A (j+1) (z a) (Fin.cons (dz h) (fun i ↦ f i a v)) +
        ∑ i, A j (z a) (update (fun k ↦ f k a v) i (df i h v))) := by
  let G (h : P) := (A (j+1) (z a)).curryLeft (dz h)
  rcases coefficient_taylor HA n j hzr hz with ⟨B,hB,E,hE,h₀,h₁,h₂⟩
  exact uniform_multilinear_product (G := G) hB h₀ h₁ hE h₂ hf

theorem linearisation_taylor (HA : HasHigherTameJets K r N M Φ D Q A) (n : ℕ)
    (hzr : ∀ᶠ h in 𝓝 0, N 0 (z (a+h)) ≤ r)
    (hz : HasGradeDeriv (N (n+1)) z dz a) :
    ∃ B ≥ 0, ∃ E : P → ℝ, E =o[𝓝 0] (fun h ↦ ‖h‖) ∧
      (∀ h v, M n (Q (z a) (dz h) v) ≤ (B*‖h‖)*N (n+1) v) ∧
      ∀ᶠ h in 𝓝 0, ∀ v, M n (D (z (a+h)) v - D (z a) v - Q (z a) (dz h) v) ≤ E h*N (n+1) v := by
  have hz0 : N 0 (z a) ≤ r := by simpa only [add_zero] using hzr.self_of_nhds
  rcases coefficient_taylor HA n 1 hzr hz with ⟨B,hB,E,hE,_,h₁,h₂⟩
  refine ⟨B,hB,E,hE,?_,?_⟩
  · intro h v
    have h' := h₁ h ![v]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h'
    change M n (A 2 (z a) ![dz h,v]) ≤ (B*‖h‖)*N (n+1) v at h'
    rwa [HA.two _ _ _ hz0] at h'
  · filter_upwards [hzr,h₂] with h hh herr
    intro v
    have h' := herr ![v]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h'
    change M n (A 1 (z (a+h)) ![v]-A 1 (z a) ![v]-A 2 (z a) ![dz h,v]) ≤
      E h*N (n+1) v at h'
    rwa [HA.one _ _ hh,HA.one _ _ hz0,HA.two _ _ _ hz0] at h'

end GPFilament.NashMoser.SmoothFamily

end
