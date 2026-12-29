/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartStatements
public import GPFilament.Curve.LinearInverseRecovery
public import GPFilament.Curve.LinearInverseAdmissible

/-! # A common low ball for the matrix coefficients of the chart equation -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open CurveMap PathMatrices TimeScaled

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)]

/-- The uniform matrix estimate from C18 along a particular graph. -/
def MatrixPathBound (hT : 0 < T) (z : graphSpace L T) (C : ℕ → ℝ) (Q : ℝ → Mat) : Prop :=
  IsSmoothMatrix T Q ∧ ∀ m, Even m → ∀ j p : ℕ, 2*j+p ≤ m → ∀ t ∈ Icc 0 T,
    (iteratedDerivWithin j Q (Icc 0 T) t).mass p ≤ C m * (1+pathSeminorm Fact.out hT (m+10) z.1)

theorem MatrixPathBound.enlarge {hT : 0 < T} {z : graphSpace L T}
    {C D : ℕ → ℝ} {M : ℝ → Mat} (hM : MatrixPathBound hT z C M) (hCD : ∀ m, C m ≤ D m) :
    MatrixPathBound hT z D M :=
  ⟨hM.1,fun m hm j p hj t ht ↦ (hM.2 m hm j p hj t ht).trans
    (mul_le_mul_of_nonneg_right (hCD m) (by positivity))⟩

/-- Uniform recovery of the chart, including the C8 and C19 identities and
all of the time-dependent matrix bounds needed by C9 and C17. -/
theorem chart_matrix_paths (hT : 0 < T) {R ρ ρ₁ 𝔞 : ℝ} (hρ₁ : 0 < ρ₁)
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    {b : ℝ → Background} (hb₀ : IsBackgroundPath L T R 𝔞 0 0 b)
    (h₈ : HasChartEquation L R ρ ρ₁ 𝔾) (h₁₉ : HasChartCoefficients L R ρ ρ₁) :
    ∃ r > 0, ∃ C : ℕ → ℝ, ∃ CP : ℝ → ℕ → ℝ,
      (∀ m, 0 ≤ C m) ∧ (∀ a m, 0 ≤ CP a m) ∧
      ∀ {δ c : ℝ} {z : graphSpace L T}, 0 < δ → IsBackgroundPath L T R 𝔞 δ c b →
      graphSeminorm Fact.out hT 0 z ≤ r →
      ∃ (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (S S' A M Q : ℝ → Mat) (P : ℝ → ℝ → Mat),
        let f := fun s t ↦ graphOf z t s
        let sys := chartSystem L δ c b f g lam Q
        MatrixPathBound hT z C S ∧ MatrixPathBound hT z C S' ∧ MatrixPathBound hT z C A ∧
        MatrixPathBound hT z C M ∧ MatrixPathBound hT z C Q ∧
        MatrixPathBound hT z C (fun t ↦ compress (Q t)) ∧
        (∀ a, 2 < a → MatrixPathBound hT z (CP a) (P a)) ∧
        (∀ a, 2 < a → ∀ t ∈ Icc 0 T, ∀ j k, j ≠ 0 → P a t j k = 0) ∧
        (∀ a, 2 < a → ∀ t ∈ Icc 0 T, ∀ n, (freqWeight n^a : ℝ) • P a t 0 n = sys.P t n) ∧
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
  obtain ⟨r₈,hr₈,_,W₈,F₈,S,S',Q,hW₈,hFW₈,hF₈,hFT₈,hS,hS',hQ,hWt₈,hInv,hEq⟩ := h₈
  obtain ⟨r₁₉,hr₁₉,_,W₁₉,F₁₉,A,M,ell,θ,hW₁₉,hFW₁₉,hF₁₉,hFT₁₉,hA,hM,he,hθ,hpos,hWt₁₉,hCoeff⟩ := h₁₉
  have hR : 0 < R := (norm_nonneg _).trans_lt ((hb₀.slice 0 ⟨le_rfl,hT.le⟩).2.1 0)
  obtain ⟨r,hr,hrec⟩ := recover_graph_path hT hR (lt_min hr₈ hr₁₉) hρ₁ hb₀
  let W := W₈ ∩ W₁₉
  let F := F₈ ∩ F₁₉
  have hW : IsOpen W := hW₈.inter hW₁₉
  have hFW : F ⊆ W := fun x hx ↦ ⟨hFW₈ hx.1,hFW₁₉ hx.2⟩
  have hF : IsClosed F := hF₈.inter hF₁₉
  have hFT (a : ℝ) (x : C(AddCircle L,LinearJet)) (hx : x ∈ F) : translateCircle a x ∈ F :=
    ⟨hFT₈ a x hx.1,hFT₁₉ a x hx.2⟩
  have tame {N : C(AddCircle L,LinearJet) → Mat} (hN : ContDiffOn ℝ ∞ N W)
      (hNt : ∀ a : ℝ, ∀ x ∈ W, OpMatrix.IsTranslate L a (N x) (N (translateCircle a x))) :=
    matrix_along_path (A := r) hT (b := b) (R := R) (𝔞 := 𝔞) hW hFW hF hFT hN hNt
  obtain ⟨CS,hCS⟩ := tame (hS.mono inter_subset_left) (fun a x h ↦ (hWt₈ a x h.1).2.1)
  obtain ⟨CS',hCS'⟩ := tame (hS'.mono inter_subset_left) (fun a x h ↦ (hWt₈ a x h.1).2.2.1)
  obtain ⟨CQ,hCQ⟩ := tame (hQ.mono inter_subset_left) (fun a x h ↦ (hWt₈ a x h.1).2.2.2)
  obtain ⟨Cproj,hCproj⟩ := tame ((compress.restrictScalars ℝ).contDiff.comp_contDiffOn
    (hQ.mono inter_subset_left)) (fun a x h ↦ compress_translate (hWt₈ a x h.1).2.2.2)
  obtain ⟨CA,hCA⟩ := tame (hA.mono inter_subset_right) (fun a x h ↦ (hWt₁₉ a x h.2).2.1)
  obtain ⟨CM,hCM⟩ := tame (hM.mono inter_subset_right) (fun a x h ↦ (hWt₁₉ a x h.2).2.2.1)
  have hprincipal (a : ℝ) (ha : 2 < a) :=
    principal_matrix_of_jet (W := W) (T := T) ha (he.mono inter_subset_right) (hθ.mono inter_subset_right)
      (fun x hx ↦ hpos x hx.2) (fun v x hx ↦ (hWt₁₉ v x hx.2).2.2.2)
  choose P hP hPt hPdiag hPval using hprincipal
  have pbound (a : ℝ) (ha : 2 < a) := tame (hP a ha) (hPt a ha)
  choose CP hCP using pbound
  let K (m : ℕ) := |CS m| + |CS' m| + |CA m| + |CM m| + |CQ m| + |Cproj m|
  let KP (a : ℝ) (m : ℕ) := if ha : 2 < a then |CP a ha m| else 0
  refine ⟨r,hr,K,KP,fun m ↦ by dsimp [K]; positivity,fun a m ↦ by dsimp [KP]; split <;> positivity,?_⟩
  intro δ c z hδ hb hz
  obtain ⟨g,lam,hgraph⟩ := hrec z hz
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
  let MP (a t : ℝ) := if ha : 2 < a then P a ha (u t) else 0
  refine ⟨g,lam,fun t ↦ S (u t),fun t ↦ S' (u t),fun t ↦ A (u t),fun t ↦ M (u t),fun t ↦ Q (u t),MP,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,fun t ht ↦ (hC' t ht).2.2.2,
    fun t ht ↦ hInv _ (hFW (hu t ht)).1,hEq'.2⟩
  · exact MatrixPathBound.enlarge (hCS hb hz hu) (fun m ↦ by dsimp [K]; linarith only [le_abs_self (CS m), abs_nonneg (CS' m),abs_nonneg (CA m),abs_nonneg (CM m),abs_nonneg (CQ m),abs_nonneg (Cproj m)])
  · exact MatrixPathBound.enlarge (hCS' hb hz hu) (fun m ↦ by dsimp [K]; linarith only [le_abs_self (CS' m), abs_nonneg (CS m),abs_nonneg (CA m),abs_nonneg (CM m),abs_nonneg (CQ m),abs_nonneg (Cproj m)])
  · exact MatrixPathBound.enlarge (hCA hb hz hu) (fun m ↦ by dsimp [K]; linarith only [le_abs_self (CA m), abs_nonneg (CS' m),abs_nonneg (CS m),abs_nonneg (CM m),abs_nonneg (CQ m),abs_nonneg (Cproj m)])
  · exact MatrixPathBound.enlarge (hCM hb hz hu) (fun m ↦ by dsimp [K]; linarith only [le_abs_self (CM m), abs_nonneg (CS' m),abs_nonneg (CA m),abs_nonneg (CS m),abs_nonneg (CQ m),abs_nonneg (Cproj m)])
  · exact MatrixPathBound.enlarge (hCQ hb hz hu) (fun m ↦ by dsimp [K]; linarith only [le_abs_self (CQ m), abs_nonneg (CS' m),abs_nonneg (CA m),abs_nonneg (CM m),abs_nonneg (CS m),abs_nonneg (Cproj m)])
  · exact MatrixPathBound.enlarge (hCproj hb hz hu) (fun m ↦ by dsimp [K]; linarith only [le_abs_self (Cproj m), abs_nonneg (CS' m),abs_nonneg (CA m),abs_nonneg (CM m),abs_nonneg (CQ m),abs_nonneg (CS m)])
  · intro a ha
    simpa only [MP,KP,dite_eq_left ha] using MatrixPathBound.enlarge (hCP a ha hb hz hu) (fun m ↦ le_abs_self (CP a ha m))
  · intro a ha t ht j k hj
    simpa only [MP,dite_eq_left ha] using hPdiag a ha _ (hFW (hu t ht)) j k hj
  · intro a ha t ht n
    have H := hPval a ha hT hb₀ δ c z ht (hFW (hu t ht)) n
    change (freqWeight n^a : ℝ) • P a ha (u t) 0 n = principalBlock _ at H
    rw [(hC' t ht).2.1,(hC' t ht).2.2.1,principalBlock_apply] at H
    simpa only [MP,dite_eq_left ha,chartSystem,f] using H

end GPFilament.LinearInverse

end
