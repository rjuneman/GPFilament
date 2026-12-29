/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathMatricesJets
public import GPFilament.Curve.PathMatricesMajorant
public import GPFilament.Curve.TimeScaledTranslate

/-! # Tame matrix bounds along a graph path -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

open PathMatrices CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

namespace PathMatrices

variable {L T : ℝ} [Fact (0 < L)]

private def decodeJets : C(AddCircle L,JetModel) →L[ℝ] C(AddCircle L,LinearJet) :=
  jetModel.symm.toContinuousLinearMap.compLeftContinuous ℝ _

private theorem decodeJets_translate (a : ℝ) (u : C(AddCircle L,JetModel)) :
    decodeJets (translateCircle a u) = translateCircle a (decodeJets u) := by
  apply ContinuousMap.ext
  intro x
  rfl

private theorem decodeJets_circle {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z : graphSpace L T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    decodeJets (circleAt (linearJetPath hT hb δ 𝔠 z) t) =
      toCircle L (linearJet T δ 𝔠 b (fun s t ↦ graphOf z t s) (meanOf z) t) := by
  let v := linearJetPath hT hb δ 𝔠 z
  have H := funext (fun s ↦ linearJetPath_decode hT hb δ 𝔠 z s t ht)
  change (fun s ↦ jetModel.symm ((v : ℝ → ℝ → JetModel) s t)) = _ at H
  rw [← H]
  apply ContinuousMap.ext
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  change jetModel.symm (circleAt v t (s : AddCircle L)) = _
  rw [circleAt_apply]
  symm
  exact toCircle_apply (jetModel.symm.continuous.comp (pathSpace.smooth_space v t).smooth.continuous)
    (fun s ↦ congrArg jetModel.symm (pathSpace.periodic v t s)) s

private theorem translated_matrix_bounds (hT : 0 < T) {U K : Set C(AddCircle L,JetModel)}
    (hU : IsOpen U) {Q : C(AddCircle L,JetModel) → OpMatrix ℂ³}
    (hQ : ContDiffOn ℝ ∞ Q U) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ D ≥ 0, Even m → ∀ v : pathSpace L T JetModel,
      (∀ t ∈ Icc 0 T, ∀ a, translateCircle a (circleAt v t) ∈ K) →
      let G (a t : ℝ) := Q (translateCircle a (circleAt v t))
      ContDiffOn ℝ ∞ (uncurry G) (timeSlab T) ∧
        ∀ j p, 2*j+p ≤ m → ∀ t ∈ Icc 0 T,
          ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (G · t) 0) (Icc 0 T) t‖ ≤
            D * (1+pathSeminorm Fact.out hT (m+2) v) := by
  by_cases hm : Even m
  · obtain ⟨D,hD⟩ := translate_tame Fact.out hT hU hQ hK hKU 0 hm
    refine ⟨max D 0,le_max_right _ _,fun _ v hv ↦ ?_⟩
    have H := hD v Fin.elim0 hv
    simp only [iteratedFDeriv_zero_apply,Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_empty,
      mul_one,add_zero] at H
    exact ⟨H.1,fun j p hj t ht ↦ (H.2 j p hj 0 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · exact ⟨0,le_rfl,fun H ↦ (hm H).elim⟩

end PathMatrices

open PathMatrices in
set_option maxHeartbeats 600000 in
/-- C18: a smooth map of the jets of C8 with values in the matrices, compatible with translations, along a path over `z`. The masses of its time
derivatives are tame in `z`; the constants do not depend on `δ` and `𝔠`. -/
theorem matrix_along_path {L T R 𝔞 A : ℝ} [Fact (0 < L)] (hT : 0 < T) {b : ℝ → Background} {W F : Set C(AddCircle L, LinearJet)}
    {𝒬 : C(AddCircle L, LinearJet) → OpMatrix ℂ³} (hW : IsOpen W) (hFW : F ⊆ W) (hF : IsClosed F) (hFt : ∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F)
    (h𝒬 : ContDiffOn ℝ ∞ 𝒬 W) (h𝒬t : ∀ a : ℝ, ∀ u ∈ W, OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (translateCircle a u))) :
    ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ} {z : graphSpace L T}, IsBackgroundPath L T R 𝔞 δ 𝔠 b → graphSeminorm Fact.out hT 0 z ≤ A →
      let u := fun t ↦ toCircle L (linearJet T δ 𝔠 b (fun s t ↦ graphOf z t s) (meanOf z) t)
      (∀ t ∈ Icc 0 T, u t ∈ F) →
      IsSmoothMatrix T (fun t ↦ 𝒬 (u t)) ∧ ∀ m, Even m → ∀ j p : ℕ, 2 * j + p ≤ m → ∀ t ∈ Icc 0 T,
        (iteratedDerivWithin j (fun t ↦ 𝒬 (u t)) (Icc 0 T) t).mass p ≤ C m * (1 + pathSeminorm Fact.out hT (m + 10) z.1) := by
  have hL : 0 < L := Fact.out
  by_cases hb₀ : IsBackgroundPath L T R 𝔞 0 0 b
  · choose J hJ hJet using fun m ↦ linearJetPath_bound hL hT hb₀ m
    let B := J 2 * (1 + max A 0)
    have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (hJ 2) (by positivity)
    obtain ⟨r,hr⟩ := slices_lipschitz (L := L) (E := JetModel) hT B hB
    let D₀ : C(AddCircle L,JetModel) →L[ℝ] C(AddCircle L,LinearJet) := decodeJets
    let U := D₀ ⁻¹' W
    let K := {v : C(AddCircle L,JetModel) | (∀ x, ‖v x‖ ≤ r) ∧ LipschitzWith r v} ∩ (D₀ ⁻¹' F)
    have hU : IsOpen U := hW.preimage D₀.continuous
    have hK : IsCompact K := (isCompact_lipschitz_ball r).inter_right (hF.preimage D₀.continuous)
    have hKU : K ⊆ U := fun _ h ↦ hFW h.2
    let Q := 𝒬 ∘ D₀
    have hQ : ContDiffOn ℝ ∞ Q U := h𝒬.comp D₀.contDiff.contDiffOn (mapsTo_preimage _ _)
    choose D hD hTame using fun m ↦ translated_matrix_bounds hT hU hQ hK hKU m
    let M (m : ℕ) := D m * (1 + J (m+2))
    let C (m : ℕ) := 2^m * (1 + (max 1 L)^m) * M m
    refine ⟨C,?_⟩
    intro δ 𝔠 z hb hz u hu
    obtain ⟨hδ,h𝔠⟩ := background_parameter_bounds hT hb
    let v := linearJetPath hT hb₀ δ 𝔠 z
    have hv (m : ℕ) : pathSeminorm hL hT m v ≤ J m * (1+pathSeminorm hL hT (m+8) z.1) :=
      hJet m δ 𝔠 hδ h𝔠 z
    have hv₂ : pathSeminorm hL hT 2 v ≤ B := (hv 2).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (((isGraded_path hL hT).mono (by decide : 2+8 ≤ 40) z.1).trans
          (hz.trans (le_max_left _ _)))) (hJ 2))
    have he (t : ℝ) (ht : t ∈ Icc 0 T) : decodeJets (circleAt v t) = u t :=
      decodeJets_circle hT hb₀ δ 𝔠 z ht
    have hk (t : ℝ) (ht : t ∈ Icc 0 T) (a : ℝ) :
        translateCircle a (circleAt v t) ∈ K := by
      refine ⟨hr v hv₂ a t,?_⟩
      change decodeJets (translateCircle a (circleAt v t)) ∈ F
      rw [decodeJets_translate,he t ht]
      exact hFt a _ (hu t ht)
    let G (a t : ℝ) := Q (translateCircle a (circleAt v t))
    have hG : ContDiffOn ℝ ∞ (uncurry G) (timeSlab T) :=
      (hTame 0 (by decide) v hk).1
    have hGt (a t : ℝ) (ht : t ∈ Icc 0 T) : OpMatrix.IsTranslate L a (𝒬 (u t)) (G a t) := by
      change OpMatrix.IsTranslate L a (𝒬 (u t)) (𝒬 (decodeJets (translateCircle a (circleAt v t))))
      rw [decodeJets_translate,he t ht]
      exact h𝒬t a _ (hFW (hu t ht))
    obtain ⟨hS,hMass⟩ := mass_le_of_translate hL hT hG hGt
    refine ⟨hS,fun m hm j p hj t ht ↦ ?_⟩
    let Z := pathSeminorm hL hT (m+10) z.1
    have hZ : 0 ≤ Z := apply_nonneg _ _
    have hV : 1+pathSeminorm hL hT (m+2) v ≤ (1+J (m+2))*(1+Z) := by
      calc
        _ ≤ 1 + J (m+2)*(1+Z) := add_le_add le_rfl (hv (m+2))
        _ ≤ _ := by nlinarith only [hZ]
    have hBnd (p : ℕ) (hp : 2*j+p ≤ m) :
        ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (G · t) 0) (Icc 0 T) t‖ ≤ M m * (1+Z) :=
      ((hTame m hm v hk).2 j p hp t ht).trans
        ((mul_le_mul_of_nonneg_left hV (hD m)).trans_eq (by dsimp only [M]; ring))
    have h₀ : ‖iteratedDerivWithin j (G 0) (Icc 0 T) t‖ ≤ M m * (1+Z) := by
      simpa only [iteratedDeriv_zero] using hBnd 0 (by omega)
    have hpow : L^p ≤ (max 1 L)^m :=
      (pow_le_pow_left₀ hL.le (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    have htwo : (2:ℝ)^p ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    have hR : 0 ≤ M m * (1+Z) := (norm_nonneg _).trans h₀
    calc
      _ ≤ 2^p * (‖iteratedDerivWithin j (G 0) (Icc 0 T) t‖ +
          L^p * ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (G · t) 0) (Icc 0 T) t‖) :=
        hMass j p t ht
      _ ≤ 2^m * (M m * (1+Z) + (max 1 L)^m * (M m * (1+Z))) :=
        mul_le_mul htwo (add_le_add h₀
          (mul_le_mul hpow (hBnd p hj) (norm_nonneg _) (by positivity))) (by positivity) (by positivity)
      _ = C m * (1+Z) := by dsimp only [C]; ring
  · exact ⟨0,fun hb _ ↦ (hb₀ (background_zero_params hb)).elim⟩

end GPFilament

end
