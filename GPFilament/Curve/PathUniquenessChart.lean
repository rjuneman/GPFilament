/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartStatements
public import GPFilament.Curve.LinearInversePrincipalMatrix
public import GPFilament.Curve.PathMatrices
public import GPFilament.Curve.LinearInverseAdmissible

/-! # Chart coefficients along a given small graph path -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.PathUniqueness

open CurveMap PathMatrices TimeScaled LinearInverse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)]

/-- The chart matrices along a given path with small derivatives through order three. -/
theorem chart_matrices_of_path {R ρ ρ₁ : ℝ}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    (h₈ : HasChartEquation L R ρ ρ₁ 𝔾) (h₁₉ : HasChartCoefficients L R ρ ρ₁) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {T 𝔞 δ c : ℝ} {b : ℝ → Background} {z : graphSpace L T}
      {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < δ →
      IsBackgroundPath L T R 𝔞 δ c b →
      IsGraphPath L T r ρ₁ b (fun s t ↦ graphOf z t s) (meanOf z) g lam →
      ∃ (S S' A M Q P : ℝ → Mat),
        let f := fun s t ↦ graphOf z t s
        let sys := chartSystem L δ c b f g lam Q
        IsSmoothMatrix T S ∧ IsSmoothMatrix T S' ∧ IsSmoothMatrix T A ∧ IsSmoothMatrix T M ∧
        IsSmoothMatrix T Q ∧ IsSmoothMatrix T P ∧
        (∀ t ∈ Icc 0 T, ∀ n, (freqWeight n^(3 : ℝ) : ℝ) • P t 0 n = sys.P t n) ∧
        (∀ t ∈ Icc 0 T, ∀ j k, A t j k = sys.A t j ∧ M t j k = sys.M t j) ∧
        (∀ t ∈ Icc 0 T, ∀ V : ℤ → ℂ³, IsRapid V → HasMeanMode V →
          HasMeanMode ((S t).apply V) ∧ HasMeanMode ((S' t).apply V) ∧ HasMeanMode ((Q t).apply V) ∧
          (S t).apply ((S' t).apply V) = V ∧ (S' t).apply ((S t).apply V) = V) ∧
        ∀ {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ},
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, βy p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Function.Periodic (y · t) L) →
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (r p.1 p.2, βr p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Function.Periodic (r · t) L) →
          (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin βy (Icc 0 T) t)) =
            fderiv ℝ 𝔾 (toCircle L fun s ↦ (stateJet (f · t) (meanOf z t) s, backgroundJet (b t) δ c s))
              (toCircle L fun s ↦ (stateJet (y · t) (βy t) s, 0)) +
              toCircle L fun s ↦ (r s t, βr t)) →
          ∀ t ∈ Icc 0 T, ∀ n : ℤ,
            HasDerivWithinAt (fun τ ↦ (S τ).apply (directionCoeff L (y · τ) (βy τ)) n)
              (sys.apply δ⁻¹ t ((S t).apply (directionCoeff L (y · t) (βy t))) n +
                (S t).apply (directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t := by
  classical
  obtain ⟨r₈,hr₈,hr₈ρ,W₈,F₈,S,S',Q,hW₈,hFW₈,hF₈,hFT₈,hS,hS',hQ,hWt₈,hInv,hEq⟩ := h₈
  obtain ⟨r₁₉,hr₁₉,_,W₁₉,F₁₉,A,M,ell,θ,hW₁₉,hFW₁₉,hF₁₉,hFT₁₉,hA,hM,he,hθ,hpos,hWt₁₉,hCoeff⟩ := h₁₉
  refine ⟨min r₈ r₁₉, lt_min hr₈ hr₁₉, (min_le_left _ _).trans hr₈ρ, ?_⟩
  intro T 𝔞 δ c b z g lam hT hδ hb hgraph
  have hb₀ : IsBackgroundPath L T R 𝔞 0 0 b :=
    by
      refine ⟨hb.smooth, fun t ht ↦ ⟨(hb.slice t ht).1, ?_, (hb.slice t ht).2.2⟩, hb.rate⟩
      intro s
      exact (by simp [backgroundJet, Prod.norm_def] : ‖backgroundJet (b t) 0 0 s‖ ≤
        ‖backgroundJet (b t) δ c s‖).trans_lt ((hb.slice t ht).2.1 s)
  let W := W₈ ∩ W₁₉
  let F := F₈ ∩ F₁₉
  have hW : IsOpen W := hW₈.inter hW₁₉
  have hFW : F ⊆ W := fun x hx ↦ ⟨hFW₈ hx.1,hFW₁₉ hx.2⟩
  have hF : IsClosed F := hF₈.inter hF₁₉
  have hFT (a : ℝ) (x : C(AddCircle L,LinearJet)) (hx : x ∈ F) : translateCircle a x ∈ F :=
    ⟨hFT₈ a x hx.1,hFT₁₉ a x hx.2⟩
  let f := fun s t ↦ graphOf z t s
  let u := fun t ↦ toCircle L (linearJet T δ c b f (meanOf z) t)
  have hG₈ : IsGraphPath L T r₈ ρ₁ b f (meanOf z) g lam :=
    ⟨hgraph.smooth,hgraph.chart,fun t ht ↦ ⟨fun s i hi ↦ ((hgraph.small t ht).1 s i hi).trans_le (min_le_left _ _),
      (hgraph.small t ht).2.trans_le (min_le_left _ _)⟩⟩
  have hG₁₉ : IsGraphPath L T r₁₉ ρ₁ b f (meanOf z) g lam :=
    ⟨hgraph.smooth,hgraph.chart,fun t ht ↦ ⟨fun s i hi ↦ ((hgraph.small t ht).1 s i hi).trans_le (min_le_right _ _),
      (hgraph.small t ht).2.trans_le (min_le_right _ _)⟩⟩
  have hEq' := hEq hT hδ hb hG₈
  have hC' := hCoeff (Q := fun t ↦ Q (u t)) hT hδ hb hG₁₉
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : u t ∈ F := ⟨(hEq'.1 t ht).1,(hC' t ht).1⟩
  have tame {N : C(AddCircle L,LinearJet) → Mat} (hN : ContDiffOn ℝ ∞ N W)
      (hNt : ∀ a : ℝ, ∀ x ∈ W, OpMatrix.IsTranslate L a (N x) (N (translateCircle a x))) :
      IsSmoothMatrix T (fun t ↦ N (u t)) := by
    obtain ⟨_, H⟩ := matrix_along_path (A := graphSeminorm Fact.out hT 0 z)
      hT (b := b) (R := R) (𝔞 := 𝔞) hW hFW hF hFT hN hNt
    exact (H hb le_rfl hu).1
  obtain ⟨P,hP,hPt,_,hPval⟩ :=
    principal_matrix_of_jet (W := W) (T := T) (a := 3) (by norm_num)
      (he.mono inter_subset_right) (hθ.mono inter_subset_right)
      (fun x hx ↦ hpos x hx.2) (fun v x hx ↦ (hWt₁₉ v x hx.2).2.2.2)
  refine ⟨fun t ↦ S (u t),fun t ↦ S' (u t),fun t ↦ A (u t),fun t ↦ M (u t),
    fun t ↦ Q (u t),fun t ↦ P (u t),?_,?_,?_,?_,?_,tame hP hPt,?_,
    fun t ht ↦ (hC' t ht).2.2.2,fun t ht ↦ hInv _ (hFW (hu t ht)).1,hEq'.2⟩
  · exact tame (hS.mono inter_subset_left) (fun a x h ↦ (hWt₈ a x h.1).2.1)
  · exact tame (hS'.mono inter_subset_left) (fun a x h ↦ (hWt₈ a x h.1).2.2.1)
  · exact tame (hA.mono inter_subset_right) (fun a x h ↦ (hWt₁₉ a x h.2).2.1)
  · exact tame (hM.mono inter_subset_right) (fun a x h ↦ (hWt₁₉ a x h.2).2.2.1)
  · exact tame (hQ.mono inter_subset_left) (fun a x h ↦ (hWt₈ a x h.1).2.2.2)
  · intro t ht n
    have H := hPval hT hb₀ δ c z ht (hFW (hu t ht)) n
    change (freqWeight n^(3 : ℝ) : ℝ) • P (u t) 0 n = principalBlock _ at H
    rw [(hC' t ht).2.1,(hC' t ht).2.2.1,principalBlock_apply] at H
    simpa only [chartSystem,f] using H

end GPFilament.PathUniqueness

end
