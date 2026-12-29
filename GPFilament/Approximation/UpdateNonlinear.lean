/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateProfiles
public import GPFilament.Approximation.UpdateIncrement

/-! # Quadratic bounds for the potential increment -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.ProfileUpdate

abbrev CoreBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Input → Prop) (m : ℕ) (A : Rate) (f : Field E) :=
  Estimate S m core A 0 f

abbrev rateProduct (A B : Rate) : Rate := fun d ↦ A d * B d

variable {S : Input → Prop} {m : ℕ} {A B : Rate}

namespace CoreBound

theorem mul {f g : Field ℂ} (h : CoreBound S m A f) (h' : CoreBound S m B g) :
    CoreBound S m (rateProduct A B) (fun d ↦ f d*g d) :=
  (Estimate.mul core_open h h').reindex (fun _ _ ↦ rfl) (zero_add _)

theorem realMul {f g : Field ℝ} (h : CoreBound S m A f) (h' : CoreBound S m B g) :
    CoreBound S m (rateProduct A B) (fun d ↦ f d*g d) :=
  (Estimate.mul_real core_open h h').reindex (fun _ _ ↦ rfl) (zero_add _)

theorem scalar {f : Field ℂ} (h : CoreBound S m A f) (c : ℂ) :
    CoreBound S m A (fun d v y ↦ c*f d v y) :=
  Estimate.scalar core_open h c

theorem ofReal {f : Field ℝ} (h : CoreBound S m A f) :
    CoreBound S m A (fun d v y ↦ (f d v y : ℂ)) :=
  h.linear core_open Complex.ofRealCLM

theorem re {f : Field ℂ} (h : CoreBound S m A f) :
    CoreBound S m A (fun d v y ↦ (f d v y).re) :=
  h.linear core_open Complex.reCLM

theorem add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Field E}
    (h : CoreBound S m A f) (h' : CoreBound S m A g) :
    CoreBound S m A (fun d v y ↦ f d v y + g d v y) :=
  Estimate.add core_open h h'

theorem sub {f g : Field ℂ} (h : CoreBound S m A f) (h' : CoreBound S m A g) :
    CoreBound S m A (fun d v y ↦ f d v y - g d v y) := by
  exact (h.add (CoreBound.scalar h' (-1))).congr (fun _ _ _ _ ↦ by
    simp [uncurry,sub_eq_add_neg])

theorem inner {f g : Field ℂ} (h : CoreBound S m A f) (h' : CoreBound S m B g) :
    CoreBound S m (rateProduct A B) (fun d v y ↦ (⟪f d v y,g d v y⟫_ℝ : ℂ)) := by
  have H := Estimate.bilinear core_open (innerSL ℝ (E := ℂ)) h h'
  exact (H.reindex (fun _ _ ↦ rfl) (zero_add _)).linear core_open Complex.ofRealCLM

theorem normSq {f : Field ℂ} (h : CoreBound S m A f) (h' : CoreBound S m B f) :
    CoreBound S m (rateProduct A B) (fun d v y ↦ ((‖f d v y‖^2 : ℝ) : ℂ)) :=
  (inner h h').congr (fun _ _ _ _ ↦ by simp [uncurry])

theorem unit_of_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E}
    (h : CoreBound S m small f) : CoreBound S m uniform f :=
  h.scale (c := 1) zero_le_one (fun d _ ↦ by simpa only [one_mul] using d.scale.scales.2.2.1)

theorem prod_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E}
    (h : CoreBound S m (rateProduct A uniform) f) : CoreBound S m A f :=
  h.reindex (fun _ _ ↦ mul_one _) rfl

theorem one_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E}
    (h : CoreBound S m (rateProduct uniform A) f) : CoreBound S m A f :=
  h.reindex (fun _ _ ↦ one_mul _) rfl

theorem swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E}
    (h : CoreBound S m (rateProduct B A) f) : CoreBound S m (rateProduct A B) f :=
  h.reindex (fun _ _ ↦ mul_comm _ _) rfl

theorem cubic {f : Field ℂ} (h : CoreBound S m uniform f) :
    CoreBound S m uniform (fun d v y ↦ ProfileUpdate.cubic (f d v y)) :=
  (((normSq h h).prod_one).mul h).prod_one

theorem cubicChange {f k : Field ℂ} (hf : CoreBound S m uniform f)
    (hk : CoreBound S m uniform k) (hkB : CoreBound S m B k) :
    CoreBound S m B (fun d v y ↦ ProfileUpdate.cubicChange (f d v y) (k d v y)) := by
  have h₁ := ((inner hf hkB).one_prod.scalar 2).add (normSq hk hkB).one_prod
  exact ((h₁.mul (hf.add hk)).prod_one.add (((normSq hf hf).prod_one.mul hkB).one_prod)).congr
    (fun _ _ _ _ ↦ rfl)

theorem cubicError {W k₀ k : Field ℂ} (hW : CoreBound S m uniform W)
    (h₀ : CoreBound S m small k₀) (hk : CoreBound S m small k) (hkB : CoreBound S m B k) :
    CoreBound S m (rateProduct small B) (fun d v y ↦ ProfileUpdate.cubicError (W d v y) (k₀ d v y) (k d v y)) := by
  have h₀u := h₀.unit_of_small
  have hku := hk.unit_of_small
  have h₁ := ((((inner hW h₀).one_prod.scalar 2).add (normSq h₀u h₀).one_prod).mul hkB)
  have h₂ := ((inner h₀ hkB).scalar 2 |>.mul hW).prod_one
  have h₃ := (((inner (hW.add h₀u) hkB).one_prod.scalar 2).mul (h₀.add hk)).swap
  have h₄ := ((normSq hk hkB).mul ((hW.add h₀u).add hku)).prod_one
  exact (((h₁.add h₂).add h₃).add h₄).congr (fun _ _ _ _ ↦ rfl)

theorem exp_small {f : Field ℝ} (h : CoreBound S m small f) :
    CoreBound S m uniform (fun d v y ↦ Real.exp (2*f d v y)) :=
  (Estimate.smoothMap core_open (fun x : ℝ ↦ Real.exp (2*x)) (by fun_prop) h.unit_of_small)

theorem exp_sub_small {f : Field ℝ} (h : CoreBound S m small f) :
    CoreBound S m small (fun d v y ↦ Real.exp (2*f d v y)-1) :=
  Estimate.real_factor core_open h (r := 2) le_rfl (fun d _ ↦ mul_nonneg d.eps_pos.le d.G_pos.le)
    (fun d _ ↦ d.scale.scales.2.2.1)

theorem quadraticExp {f : Field ℝ} (hf : CoreBound S m small f) (hfB : CoreBound S m B f) :
    CoreBound S m (rateProduct small B) (fun d v y ↦ Real.exp (2*f d v y)-1-2*f d v y) := by
  let L : ℝ →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h₁ := hf.linear core_open L
  have h₂ := hfB.linear core_open L
  have h₃ := Estimate.smoothMap core_open expTwo expTwo_smooth (unit_of_small h₁)
  exact ((realMul (realMul h₁ h₂) h₃).prod_one).congr (fun d _ z _ ↦ by
    change (2*f d z.1 z.2)*(2*f d z.1 z.2)*expTwo (2*f d z.1 z.2) =
      Real.exp (2*f d z.1 z.2)-1-2*f d z.1 z.2
    rw [← pow_two,expTwo_mul])

theorem potentialRemainder {W k₀ k μ l : Field ℂ}
    (hW : CoreBound S m uniform W) (h₀ : CoreBound S m small k₀)
    (hk : CoreBound S m small k) (hkB : CoreBound S m B k)
    (hμ : CoreBound S m small (fun d v y ↦ (μ d v y).re))
    (hl : CoreBound S m small l) (hlB : CoreBound S m B l) :
    CoreBound S m (rateProduct small B)
      (fun d v y ↦ analyticalRemainder (W d v y) (k₀ d v y) (k d v y) (μ d v y) (l d v y)) := by
  have h₁ := (exp_sub_small hμ).ofReal.mul (cubicChange (hW.add h₀.unit_of_small) hk.unit_of_small hkB)
  have h₂ := cubicError hW h₀ hk hkB
  have h₃a := (exp_sub_small hμ).ofReal.mul (hlB.re.ofReal.scalar 2)
  have h₃b := ((exp_small hμ).ofReal.mul (quadraticExp hl.re hlB.re).ofReal).one_prod
  have h₃ := ((h₃a.add h₃b).mul (cubic ((hW.add h₀.unit_of_small).add hk.unit_of_small))).prod_one
  have h₄ := ((hlB.re.ofReal.scalar 2).mul (cubicChange hW
    (h₀.add hk).unit_of_small (h₀.add hk))).swap
  exact (((h₁.scalar (-1)).sub h₂).sub h₃ |>.sub h₄).congr (fun d hd z hz ↦ by
    simp only [uncurry,Pi.mul_apply]
    rw [analyticalRemainder_eq]
    push_cast
    ring)

end CoreBound
end GPFilament.ProfileUpdate
