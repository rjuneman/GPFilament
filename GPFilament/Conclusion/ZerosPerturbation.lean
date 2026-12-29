/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZerosCalculus

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology ComplexConjugate

namespace GPFilament.Zeros

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def perturbation (D : TerminalStage) (ε : ℝ) (η : ℝ³ → ℝ → ℂ) (s t : ℝ) (y : ℝ²) : ℂ :=
  phaseFactor (D.β s t) * η (tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) s (ε • y)) t

theorem profile_smooth {T ε : ℝ} {D : TerminalStage}
    (hU : ContDiffOn ℝ ∞ (uncurry D.U) (univ ×ˢ Icc 0 T))
    (hΓ : ContDiffOn ℝ ∞ (uncurry D.Γ) (univ ×ˢ Icc 0 T))
    (h₁ : ContDiffOn ℝ ∞ (uncurry D.e₁) (univ ×ˢ Icc 0 T))
    (h₂ : ContDiffOn ℝ ∞ (uncurry D.e₂) (univ ×ˢ Icc 0 T))
    (hβ : ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ D.profile ε z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc 0 T) ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  let X : (ℝ × ℝ) × ℝ² → ℝ³ × ℝ := fun z ↦
    (tubePoint (D.Γ · z.1.2) (D.e₁ · z.1.2) (D.e₂ · z.1.2) z.1.1 (ε • z.2),z.1.2)
  have hX : ContDiffOn ℝ ∞ X (S ×ˢ univ) := by
    have H (f : ℝ → ℝ → ℝ³) (hf : ContDiffOn ℝ ∞ (uncurry f) S) :
        ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ f z.1.1 z.1.2) (S ×ˢ univ) :=
      hf.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
    exact (((H D.Γ hΓ).add ((by fun_prop : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ² ↦ (ε • z.2) 0) (S ×ˢ univ)).smul (H D.e₁ h₁))).add
      ((by fun_prop : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ (ε • z.2) 1) (S ×ˢ univ)).smul
        (H D.e₂ h₂))).prodMk (by fun_prop)
  have hβ' : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ D.β z.1.1 z.1.2) (S ×ˢ univ) :=
    hβ.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  exact (phaseFactor_smooth.comp_contDiffOn hβ').mul (hU.comp hX (fun z hz ↦ ⟨mem_univ _,hz.1.2⟩))

theorem perturbation_smooth {T ε : ℝ} {D : TerminalStage} {η : ℝ³ → ℝ → ℂ}
    (hη : ContDiffOn ℝ ∞ (uncurry η) (univ ×ˢ Icc 0 T))
    (hΓ : ContDiffOn ℝ ∞ (uncurry D.Γ) (univ ×ˢ Icc 0 T))
    (h₁ : ContDiffOn ℝ ∞ (uncurry D.e₁) (univ ×ˢ Icc 0 T))
    (h₂ : ContDiffOn ℝ ∞ (uncurry D.e₂) (univ ×ˢ Icc 0 T))
    (hβ : ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦ perturbation D ε η z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc 0 T) ×ˢ univ) := by
  let D' : TerminalStage := {D with U := η}
  exact profile_smooth (D := D') hη hΓ h₁ h₂ hβ

theorem perturbation_jets (B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    ∃ C ≥ 1, ∀ {ε t ρ ν : ℝ} {D : TerminalStage} {η : ℝ³ → ℝ → ℂ},
      0 ≤ ε → ε ≤ 1 → 0 ≤ ρ → 1 ≤ ν →
      ContDiff ℝ ∞ (D.Γ · t) → ContDiff ℝ ∞ (D.e₁ · t) → ContDiff ℝ ∞ (D.e₂ · t) →
      ContDiff ℝ ∞ (D.β · t) → ContDiff ℝ ∞ (η · t) →
      (∀ j ≤ m, ∀ s, ‖iteratedDeriv j (D.Γ · t) s‖ ≤ B ∧
        ‖iteratedDeriv j (D.e₁ · t) s‖ ≤ B ∧ ‖iteratedDeriv j (D.e₂ · t) s‖ ≤ B) →
      (∀ j ≤ m, 1 ≤ j → ∀ s, |iteratedDeriv j (D.β · t) s| ≤ ν) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (η · t) x‖ ≤ ρ) →
      ∀ j ≤ m, ∀ s y, ‖y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ² ↦ perturbation D ε η z.1 t z.2) (s,y)‖ ≤
          C*ρ*ν^j := by
  let K := max 1 (B+2*(2:ℝ)^m*B)
  let A : ℝ := m.factorial
  let C := (2:ℝ)^m*A^2*K^m
  have hK : 1 ≤ K := le_max_left _ _
  have hA : 1 ≤ A := by
    change (1:ℝ) ≤ (m.factorial : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
  have hC : 1 ≤ C := by
    dsimp [C]
    simpa only [one_mul] using mul_le_mul
      (mul_le_mul (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m))
        (one_le_pow₀ hA (n := 2)) zero_le_one (by positivity))
      (one_le_pow₀ hK (n := m)) zero_le_one (by positivity)
  refine ⟨C,hC,?_⟩
  intro ε t ρ ν D η hε hε' hρ hν hΓ h₁ h₂ hβ hη hD hβj hηj j hj s y hy
  let X (z : ℝ × ℝ²) := tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) z.1 (ε • z.2)
  let φ (z : ℝ × ℝ²) := phaseFactor (D.β z.1 t)
  let e (z : ℝ × ℝ²) := η (X z) t
  have hX : ContDiff ℝ ∞ X := by unfold X tubePoint; fun_prop
  have he : ContDiff ℝ ∞ e := hη.comp hX
  have hφ : ContDiff ℝ ∞ φ := phaseFactor_smooth.comp (hβ.comp contDiff_fst)
  have heB (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i e (s,y)‖ ≤ A*ρ*K^m := by
    have H := norm_iteratedFDeriv_comp_le hη hX (by simp : (i:ℕ∞ω) ≤ ∞) (s,y) (C := ρ) (D := K)
      (fun l hl ↦ hηj l ((hl.trans hi).trans hj) _)
      (fun l hl hl' ↦ (chart_jets hΓ h₁ h₂ hε hε' hB hD l ((hl'.trans hi).trans hj) (s,y) hy).trans
        ((le_max_right _ _).trans (le_self_pow₀ hK (by omega))))
    exact H.trans (by dsimp [A]; gcongr <;> omega)
  have hφB (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i φ (s,y)‖ ≤ A*ν^i :=
    phase_jets hβ hν (fun l hl hl' ↦ hβj l hl hl' s) (hi.trans hj) y
  have H := weighted_product (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    hφ he (show 0 ≤ A by positivity) (show 0 ≤ A*ρ*K^m by positivity) (zero_le_one.trans hν)
    hφB (fun i hi ↦ (heB i hi).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hν)))
  change _ ≤ (2:ℝ)^m*A^2*K^m*ρ*ν^j
  exact H.trans (by
    calc
      _ = (2:ℝ)^j*A^2*K^m*ρ*ν^j := by ring
      _ ≤ _ := by gcongr; norm_num)

theorem displacement_jets {p : ℕ} {ε E B : ℝ} (hε : 0 ≤ ε) (hE : 0 ≤ E) (hB : 0 ≤ B)
    {f e₁ e₂ : ℝ → ℝ³} {ζ : ℝ → ℝ²} (hζ : ContDiff ℝ ∞ ζ)
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂)
    (hζB : ∀ j ≤ p, ∀ s, ‖iteratedDeriv j ζ s‖ ≤ E)
    (he : ∀ j ≤ p, ∀ s, ‖iteratedDeriv j e₁ s‖ ≤ B ∧ ‖iteratedDeriv j e₂ s‖ ≤ B)
    {j : ℕ} (hj : j ≤ p) (s : ℝ) :
    ‖iteratedDeriv j (fun u ↦ tubePoint f e₁ e₂ u (ε • ζ u) - f u) s‖ ≤
      ε*(2*(2:ℝ)^p*E*B) := by
  let L (i : Fin 2) : ℝ² →L[ℝ] ℝ := ε • EuclideanSpace.proj i
  have hl (i : Fin 2) (u : ℝ²) : L i u = (ε • u) i := rfl
  have hn (i : Fin 2) : ‖L i‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun z ↦ ?_
    rw [hl,PiLp.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hε
  have hP (i : Fin 2) (n : ℕ) (hn' : n ≤ j) :
      ‖iteratedFDeriv ℝ n (L i ∘ ζ) s‖ ≤ (ε*E)*1^n := by
    rw [one_pow,mul_one]
    exact ((L i).norm_iteratedFDeriv_comp_left hζ.contDiffAt (by simp)).trans
      (mul_le_mul (hn i) (by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hζB n (hn'.trans hj) s)
        (norm_nonneg _) hε)
  have h₁' := weighted_product (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³) ContinuousLinearMap.opNorm_lsmul_le
    ((L 0).contDiff.comp hζ) h₁ (mul_nonneg hε hE) hB zero_le_one (hP 0)
    (fun n hn ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,one_pow,mul_one]; exact (he n (hn.trans hj) s).1)
  have h₂' := weighted_product (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³) ContinuousLinearMap.opNorm_lsmul_le
    ((L 1).contDiff.comp hζ) h₂ (mul_nonneg hε hE) hB zero_le_one (hP 1)
    (fun n hn ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,one_pow,mul_one]; exact (he n (hn.trans hj) s).2)
  have heq : (fun u ↦ tubePoint f e₁ e₂ u (ε • ζ u) - f u) =
      (fun u ↦ (L 0 ∘ ζ) u • e₁ u) + (fun u ↦ (L 1 ∘ ζ) u • e₂ u) := by
    funext u
    change f u + (ε • ζ u) 0 • e₁ u + (ε • ζ u) 1 • e₂ u - f u = _
    rw [← hl,← hl]
    simp only [Pi.add_apply,Function.comp_apply]
    abel
  rw [heq,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedFDeriv_add_apply (i := j)
    (f := fun u ↦ (L 0 ∘ ζ) u • e₁ u) (g := fun u ↦ (L 1 ∘ ζ) u • e₂ u)
    ((((L 0).contDiff.comp hζ).smul h₁).contDiffAt.of_le (by simp))
    ((((L 1).contDiff.comp hζ).smul h₂).contDiffAt.of_le (by simp))]
  refine (norm_add_le _ _).trans ((add_le_add h₁' h₂').trans ?_)
  simp only [one_pow,mul_one]
  calc
    _ = ε*(2*(2:ℝ)^j*E*B) := by ring
    _ ≤ _ := by gcongr; norm_num

end GPFilament.Zeros
