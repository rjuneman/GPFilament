/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateBackground

/-! # Estimates for the operator and its product terms -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

variable {w : ℝ → ℝ} {a b : ℝ} {N m : ℕ} {V : Region}
variable {A B : Rate} {p q : ℝ} {f g : Field ℂ}

abbrev errorRate (k : ℕ) (A : Rate) : Rate := fun d ↦ d.ε*d.G^k*A d

theorem errorRate_mono {i j : ℕ} (h : i ≤ j) {x : ℝ} (hx : 0 ≤ x) (d : Input) :
    d.ε*d.G^i*x ≤ d.ε*d.G^j*x :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d.scale.scales.1 h) d.eps_pos.le) hx

theorem small_le_error (d : Input) {x : ℝ} (hx : 0 ≤ x) :
    small d*x ≤ errorRate 6 (fun _ ↦ x) d := by
  simpa only [pow_one] using errorRate_mono (by decide : 1 ≤ 6) hx d

theorem jet_order {f : Field ℂ} (hV : ∀ d, IsOpen (V d))
    (h : Estimate (Good w N a b) (m+1) V A p f)
    (hA : ∀ d, Good w N a b d → 0 ≤ A d) (i : Direction) :
    Estimate (Good w N a b) m V A (p-i.normalCount) (J i f) :=
  Estimate.derivative hV h hA good_tau i

theorem gamma_sym_error_bound (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N)
    (hA : ∀ d, Good w N a b d → 0 ≤ A d) (hB : ∀ d, Good w N a b d → 0 ≤ B d)
    (hf : ∀ i, Estimate (Good w N a b) m V A (p-i.normalCount) (J i f))
    (hg : ∀ i, Estimate (Good w N a b) m V B (q-i.normalCount) (J i g)) :
    Estimate (Good w N a b) m V (fun d ↦ d.ε*d.G^2*A d*B d) (p+q-1)
      (fun d ↦ symGammaError d.T d.K (f d) (g d)) := by
  have h₁ := gammaError_bound hV hsub hm hA hB hf hg
  have h₂ := (gammaError_bound hV hsub hm hB hA hg hf).reindex
    (B := fun d ↦ d.ε*d.G^2*A d*B d) (fun _ _ ↦ by ring) (show q+p-1=p+q-1 by ring)
  exact (h₁.add hV h₂).congr (fun _ _ _ _ ↦ rfl)

theorem flat_normal_op (hV : ∀ d, IsOpen (V d))
    (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (h : ∀ i, Estimate (Good w N a b) (m+1) V A p (J (.normal i) f)) :
    Estimate (Good w N a b) m V A (p-1) (fun d ↦ op flat d.K (f d)) := by
  have H := Estimate.sum hV (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
    (jet_order hV (h i) hA (.normal i)).reindex (fun _ _ ↦ rfl)
      (show p-(Direction.normal i).normalCount = p-1 by simp [Direction.normalCount])) hA
  exact H.congr (fun d _ z _ ↦ by
    change (∑ i, J (.normal i) (J (.normal i) f) d z.1 z.2) = op flat d.K (f d) z.1 z.2
    simp [J,op,secondSum,firstSum,flat,D])

theorem noTime_of_jet (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (h : ∀ i, Estimate (Good w N a b) (m+1) V A (p-i.normalCount) (J i f)) :
    Estimate (Good w N a b) m V (errorRate 2 A) (p-1)
      (fun d ↦ nonTimeOp d.T d.K (f d)) :=
  nonTime_bound hV hsub hm hA
    (fun i ↦ (h i).mono (Nat.le_succ m) le_rfl hA (fun _ _ ↦ le_rfl))
    (fun i j ↦ (jet_order hV (h j) hA i).reindex (fun _ _ ↦ rfl)
      (show p-j.normalCount-i.normalCount=p-i.normalCount-j.normalCount by ring))

theorem opError_for_core (hm : m ≤ N)
    (hA : ∀ d, Good w N a b d → 0 ≤ A d)
    (h : Estimate (Good w N a b) (m+2) core A 0 f) :
    Estimate (Good w N a b) m core (errorRate 2 A) 0 (fun d ↦ opError d.T d.K (f d)) := by
  have h₁ := (noTime_for core_open core_full hm hA h).order (q := 0)
    (by norm_num) (fun d hd ↦ mul_nonneg (mul_nonneg d.eps_pos.le (sq_nonneg _)) (hA d hd))
  have h' := h.mono (show m+1 ≤ m+2 by omega) le_rfl hA (fun _ _ ↦ le_rfl)
  have h₂ := (timeOp_bound core_open (jet_order core_open h' hA .time)).reindex
    (fun _ _ ↦ rfl) (show (0:ℝ)-Direction.time.normalCount = 0 by simp [Direction.normalCount])
  have h₂' := h₂.scale (B := errorRate 2 A) (c := 1) zero_le_one (fun d hd ↦ by
    simp only [one_mul]
    simpa only [pow_zero,mul_one] using errorRate_mono (by decide : 0 ≤ 2) (hA d hd) d)
  exact (h₁.add core_open h₂').congr (fun d _ z _ ↦ (opError_formula d.T d.K (f d) z.1 z.2).symm)

theorem gamma_with_flat
    (hV : ∀ d, IsOpen (V d))
    (h₁ : Estimate (Good w N a b) m V A p (fun d ↦ gamma flat d.K (f d) (g d)))
    (h₂ : Estimate (Good w N a b) m V A p (fun d ↦ gammaError d.T d.K (f d) (g d))) :
    Estimate (Good w N a b) m V A p (fun d ↦ gamma d.T d.K (f d) (g d)) := by
  exact (h₁.add hV h₂).congr (fun d _ z _ ↦ by
    change gamma flat d.K (f d) (g d) z.1 z.2 +
      (gamma d.T d.K (f d) (g d) z.1 z.2 - gamma flat d.K (f d) (g d) z.1 z.2) = gamma d.T d.K (f d) (g d) z.1 z.2
    ring)

theorem sym_of_gamma (hV : ∀ d, IsOpen (V d))
    (h₁ : Estimate (Good w N a b) m V A p (fun d ↦ gamma d.T d.K (f d) (g d)))
    (h₂ : Estimate (Good w N a b) m V A p (fun d ↦ gamma d.T d.K (g d) (f d))) :
    Estimate (Good w N a b) m V A p (fun d ↦ symGamma d.T d.K (f d) (g d)) :=
  (h₁.add hV h₂).congr (fun _ _ _ _ ↦ rfl)

end GPFilament.ProfileUpdate
