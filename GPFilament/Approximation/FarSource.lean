/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceData
import GPFilament.Approximation.FarSourceSplit

/-! # The next wave source outside the tube -/

@[expose] public noncomputable section

open Set Function Real
open scoped ContDiff

namespace GPFilament

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A7, the far field (Lemma 6.4): outside the tube the source of the next wave is the sum of a part with cubic decay of the size `ε A`, of the leading part `D` of the second time derivative of
the phase of the curve, and of a square integrable part of the size `ε² A`. The imaginary part of the residual is square integrable, of the size `ε² A`. -/
theorem far_source (m : ℕ) : ∃ (p : ℕ) (C : ℝ), ∀ {ε T G A B β₀ : ℝ} {V : ℝ³ → ℝ → ℝ³} {α β a b Φ D R : ℝ³ → ℝ → ℝ},
    0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → ε * G ≤ 1 → 0 ≤ A → A ≤ ε → B ≤ ε ^ 2 * G → B ≤ A * G → β₀ ≤ ε ^ 2 * G → β₀ * B ≤ ε ^ 3 * A * G →
      ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T) → (∀ f ∈ ({α, β, a, b, Φ, R} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) →
      (∀ j, HasCubicDecay T (m + 4) G fun x t ↦ V x t j) → (∀ j, HasSlabBound T (m + 4) (ε * G) (slabDeriv α j)) → HasSlabBound T (m + 4) β₀ β →
      (∀ j, HasSlabBound T (m + 4) A (slabDeriv a j) ∧ HasSobolevBound T (m + 4) A (slabDeriv a j)) →
      HasSlabBound T (m + 4) A (slabRate T a) → HasSobolevBound T (m + 4) A (slabRate T a) →
      HasSlabBound T (m + 4) B b → HasSobolevBound T (m + 4) B b →
      HasSlabBound T (m + 4) (ε * A * G) (slabRate T b) → HasSobolevBound T (m + 4) (ε * A * G) (slabRate T b) →
      (∀ j, HasCubicDecay T (m + 4) (A * G) (slabDeriv Φ j)) →
      (∀ k ≤ m + 4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T Φ)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * A * G * (1 + ‖x‖ ^ 2)⁻¹) →
      (∀ x, ∀ t ∈ Icc 0 T, slabRate T (slabRate T Φ) x t = D x t + R x t) → HasCubicDecay T m (ε * A * G) R →
        HasSlabBound T (m + 1) (C * G ^ p * (ε ^ 2 * A)) (farImag ε T V α β a b Φ) ∧ HasSobolevBound T (m + 1) (C * G ^ p * (ε ^ 2 * A)) (farImag ε T V α β a b Φ) ∧
        ∃ F₁ F₂ : ℝ³ → ℝ → ℝ, ContDiffOn ℝ ∞ (uncurry F₁) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (uncurry F₂) (univ ×ˢ Icc 0 T) ∧
          (∀ x, ∀ t ∈ Icc 0 T, farSource ε T V α β a b Φ x t = F₁ x t + D x t + F₂ x t) ∧
          HasCubicDecay T m (C * G ^ p * (ε * A)) F₁ ∧ HasSobolevBound T m (C * G ^ p * (ε ^ 2 * A)) F₂ := by
  obtain ⟨Cb,hCb,hbnd⟩ := imag_bound (m := m)
  obtain ⟨Cs,hCs,hsob⟩ := imag_square (m := m)
  obtain ⟨Cy,hCy,hy⟩ := partY_bound (m := m)
  obtain ⟨Cf,hCf,hf⟩ := partS_bound (m := m)
  let C := Cb+Cs+Cy+Cf
  refine ⟨3,C,?_⟩
  intro ε T G A B β₀ V α β a b Φ D R he he₁ hT hG heG hA hAe hBe hBA hβe hβB hV hF
    hVj hα hβ ha haB haS hb hbS hbt hbtS hΦ hΦt hΦtt hR
  let i : Input m :=
    ⟨ε,T,G,A,B,β₀,V,α,β,a,b,Φ,D,R,he,he₁,hT,hG,heG,hA,hAe,hBe,hBA,hβe,hβB,hV,hF,
      hVj,hα,hβ,ha,haB,haS,hb,hbS,hbt,hbtS,hΦ,hΦt,hΦtt,hR⟩
  have hg : G^2 ≤ G^3 := pow_le_pow_right₀ hG (by norm_num)
  have hE : E i ≤ G^3*(ε^2*A) :=
    (mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg ε) hA)).trans_eq (mul_comm _ _)
  have hY : Ysize i ≤ G^3*(ε*A) :=
    (mul_le_mul_of_nonneg_left hg (mul_nonneg he.le hA)).trans_eq (mul_comm _ _)
  have hC (a : ℝ) (ha : a ≤ C) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
      a*u ≤ C*v := mul_le_mul ha hv hu (by dsimp only [C]; positivity)
  have hfinal : Final i = G^3*(ε^2*A) := by change ε^2*A*G^3 = _; ring
  have hFb := ((hbnd i).congr (fun x t ht ↦ imag_eq i x ht)).mono le_rfl
    (hC Cb (by dsimp only [C]; linarith) (by positivity [ep i,an i]) hE) (fun _ ↦ zero_le_one)
  have hFs := ((hsob i).congr (fun x t ht ↦ imag_eq i x ht)).mono le_rfl
    (hC Cs (by dsimp only [C]; linarith) (by positivity [ep i,an i]) hE)
  have hY' := (hy i).mono le_rfl
    (hC Cy (by dsimp only [C]; linarith) (by positivity [ep i,an i]) hY) Wave.weight_nonneg
  have hF' := (hf i).mono le_rfl
    (hC Cf (by dsimp only [C]; linarith) (by positivity [ep i,an i]) hfinal.le)
  refine ⟨?_,?_,partY i,partS i,hY'.1,hF'.1,(fun x t ht ↦ source_eq i x ht),?_,?_⟩
  · simpa only [mul_assoc] using hFb.slabBound
  · simpa only [mul_assoc] using hFs.sobolevBound hT
  · simpa only [mul_assoc] using
      (show HasCubicDecay T m (C*(G^3*(ε*A))) (partY i) from hY'.2.2)
  · simpa only [mul_assoc] using hF'.sobolevBound hT

end GPFilament
