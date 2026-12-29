/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseFamilyInput
import GPFilament.Planar.InverseFamilyEval
import all Mathlib.Analysis.Normed.Operator.Extend
import all Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! # Joint smoothness and differentiation of inverse families -/

@[expose] public section

open Set Filter Function Metric
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def PlanarLocalBounds (K : planarSource →ₗ[ℝ] (ℝ² → ℂ)) : Prop :=
  ∀ (R S : ℝ) (m : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : planarSource) (A : ℝ), 0 ≤ A →
    (∀ x : ℝ², R ≤ ‖x‖ → (h : ℝ² → ℂ) x = 0) →
    (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (h : ℝ² → ℂ) x‖ ≤ A) →
    ∀ j ≤ m, ∀ x, ‖x‖ ≤ S → ‖iteratedFDeriv ℝ j (K h) x‖ ≤ B * A

private def solutionJetLinear {R : ℝ} (K : planarSource →ₗ[ℝ] (ℝ² → ℂ))
    (hK : ∀ h, ContDiff ℝ ∞ (K h)) (j : ℕ) (y : ℝ²) :
    supportedPlanarSource R →ₗ[ℝ] (ℝ² [×j]→L[ℝ] ℂ) where
  toFun h := iteratedFDeriv ℝ j (K h) y
  map_add' h k := by
    change iteratedFDeriv ℝ j (K ((h : planarSource) + k)) y = _
    rw [map_add, iteratedFDeriv_add_apply ((hK h).contDiffAt.of_le (by simp))
      ((hK k).contDiffAt.of_le (by simp))]
  map_smul' c h := by
    change iteratedFDeriv ℝ j (K (c • (h : planarSource))) y = _
    rw [map_smul, iteratedFDeriv_const_smul_apply ((hK h).contDiffAt.of_le (by simp))]
    rfl

private def solutionJetExtension {R : ℝ} (K : planarSource →ₗ[ℝ] (ℝ² → ℂ))
    (hK : ∀ h, ContDiff ℝ ∞ (K h)) (m j : ℕ) (y : ℝ²) :
    ClosedPlanarJetSpace R m →L[ℝ] (ℝ² [×j]→L[ℝ] ℂ) := by
  let L := LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := ↥(supportedPlanarSource R)) (Eₗ := ClosedPlanarJetSpace R m) (F := ℝ² [×j]→L[ℝ] ℂ)
    (solutionJetLinear (R := R) K hK j y) (closedPlanarJet (R := R) m)
  exact L

private theorem solutionJet_bound {K : planarSource →ₗ[ℝ] (ℝ² → ℂ)} (hK : ∀ h, ContDiff ℝ ∞ (K h))
    (hb : PlanarLocalBounds K) (R S : ℝ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ y, ‖y‖ ≤ S → ∀ h : supportedPlanarSource R,
      ‖solutionJetLinear K hK j y h‖ ≤ B * ‖closedPlanarJet m h‖ := by
  obtain ⟨B, hB, hbound⟩ := hb (R + 1) S m
  refine ⟨B, hB, fun j hj y hy h => ?_⟩
  exact hbound h _ (norm_nonneg _) (fun x hx => supportedPlanarSource_zero h (by linarith))
    (fun l hl x => norm_iteratedFDeriv_le_planarJet h l hl x) j hj y hy

private theorem solutionJetExtension_eq {K : planarSource →ₗ[ℝ] (ℝ² → ℂ)} (hK : ∀ h, ContDiff ℝ ∞ (K h))
    {R B : ℝ} {m j : ℕ} {y : ℝ²}
    (hb : ∀ h : supportedPlanarSource R, ‖solutionJetLinear K hK j y h‖ ≤ B * ‖closedPlanarJet m h‖)
    (h : supportedPlanarSource R) :
    solutionJetExtension K hK m j y (closedPlanarJet m h) = iteratedFDeriv ℝ j (K h) y := by
  have hL := LinearMap.extendOfNorm_eq (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ↥(supportedPlanarSource R))
    (Eₗ := ClosedPlanarJetSpace R m) (F := ℝ² [×j]→L[ℝ] ℂ)
    (f := solutionJetLinear (R := R) K hK j y) (e := closedPlanarJet (R := R) m)
    (denseRange_closedPlanarJet (R := R) m) ⟨B, hb⟩ h
  exact hL

private def evaluationZeroJet (R : ℝ) (x : closedBall (0 : ℝ²) R) : ClosedPlanarJetSpace R 0 →L[ℝ] ℂ :=
  (continuousMultilinearCurryFin0 ℝ ℝ² ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousMap.evalCLM ℝ x ∘L
      ContinuousLinearMap.proj (⟨0, Nat.zero_lt_succ 0⟩ : Fin (0 + 1)) ∘L
        (ClosedPlanarJet R 0).subtypeL ∘L (closedPlanarJetEquiv R 0).toContinuousLinearMap

private theorem evaluationZeroJet_apply (R : ℝ) (x : closedBall (0 : ℝ²) R) (h : supportedPlanarSource R) :
    evaluationZeroJet R x (closedPlanarJet 0 h) = ((h : planarSource) : ℝ² → ℂ) x := by
  change (iteratedFDeriv ℝ 0 ((h : planarSource) : ℝ² → ℂ) x).curry0 = _
  exact iteratedFDeriv_zero_apply _

private theorem evaluationZeroJet_separates {R : ℝ} {u v : ClosedPlanarJetSpace R 0}
    (h : ∀ x : closedBall (0 : ℝ²) R, evaluationZeroJet R x u = evaluationZeroJet R x v) : u = v := by
  apply (closedPlanarJetEquiv R 0).injective
  apply Subtype.ext
  funext j
  have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by
    have := j.isLt
    omega)
  subst j
  apply ContinuousMap.ext
  intro x
  exact (continuousMultilinearCurryFin0 ℝ ℝ² ℂ).injective (h x)

private theorem contDiffOn_solutionJetExtension {K : planarSource →ₗ[ℝ] (ℝ² → ℂ)}
    (hK : ∀ h, ContDiff ℝ ∞ (K h)) (hb : PlanarLocalBounds K) (T S : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (solutionJetExtension (R := T) K hK (n + 2) 0) (ball (0 : ℝ²) S) := by
  obtain ⟨B, hB, hbound⟩ := solutionJet_bound hK hb T S (n + 2)
  let e : supportedPlanarSource T →ₗ[ℝ] ClosedPlanarJetSpace T (n + 2) := closedPlanarJet (n + 2)
  let u (h : supportedPlanarSource T) : ℝ² → ℂ := K (h : planarSource)
  have he : DenseRange e := denseRange_closedPlanarJet (R := T) (n + 2)
  have hus (h : supportedPlanarSource T) : ContDiff ℝ ∞ (u h) := hK (h : planarSource)
  let J (j : ℕ) (x : ℝ²) := solutionJetLinear (R := T) K hK j x
  have hJ (j : ℕ) (_ : j ≤ n + 2) (x : ℝ²) (_ : x ∈ ball (0 : ℝ²) S) (h : supportedPlanarSource T) :
      J j x h = iteratedFDeriv ℝ j (u h) x := rfl
  have hbound' (j : ℕ) (hj : j ≤ n + 2) (x : ℝ²) (hx : x ∈ ball (0 : ℝ²) S) (h : supportedPlanarSource T) :
      ‖J j x h‖ ≤ B * ‖e h‖ := hbound j hj x (mem_ball_zero_iff.mp hx).le h
  let completeJet (j : ℕ) : CompleteSpace (ℝ² [×j]→L[ℝ] ℂ) :=
    ContinuousMultilinearMap.instCompleteSpace (𝕜 := ℝ) (E := fun _ : Fin j => ℝ²) (F := ℂ)
  have heval := @contDiffOn_extendOfNorm_evaluation
    (ClosedPlanarJetSpace T (n + 2)) ℝ² ℂ ↥(supportedPlanarSource T)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    e he u hus S B hB n completeJet J hJ hbound'
  exact heval

private theorem planarInverse_contDiffOn_family {K : planarSource →ₗ[ℝ] (ℝ² → ℂ)}
    (hK : ∀ h, ContDiff ℝ ∞ (K h)) (hb : PlanarLocalBounds K)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ} {H : P → planarSource}
    (hU : Convex ℝ U) (hu : UniqueDiffOn ℝ U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × ℝ² => (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ))
    (hR : ∀ a ∈ U, ∀ x, R ≤ ‖x‖ → (H a : ℝ² → ℂ) x = 0) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ² => K (H z.1) z.2) (U ×ˢ univ) := by
  classical
  let T := max R 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right ..)
  let H₀ (a : P) : supportedPlanarSource T := if ha : a ∈ U then
    ⟨H a, fun x hx => hR a ha x ((le_max_left R 1).trans hx.le)⟩ else 0
  have hH₀ (a : P) (ha : a ∈ U) : (H₀ a : planarSource) = H a := by simp [H₀, ha]
  have hHs : ContDiffOn ℝ ∞ (fun z : P × ℝ² => ((H₀ z.1 : planarSource) : ℝ² → ℂ) z.2) (U ×ˢ univ) :=
    hH.congr fun z hz => by rw [hH₀ z.1 hz.1]
  rw [contDiffOn_infty]
  intro n
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let S := ‖z.2‖ + 1
  let V := ball (0 : ℝ²) S
  refine ⟨univ ×ˢ V, isOpen_univ.prod isOpen_ball, ⟨mem_univ _, mem_ball_zero_iff.mpr (by unfold S; linarith)⟩, ?_⟩
  have hset : (U ×ˢ (univ : Set ℝ²)) ∩ ((univ : Set P) ×ˢ V) = U ×ˢ V := by ext x; simp
  rw [hset]
  have hJ := contDiffOn_closedPlanarJet_family hT hU hu (n + 2) hHs
  let L (j : ℕ) (x : ℝ²) := solutionJetExtension (R := T) K hK (n + 2) j x
  have hLs : ContDiffOn ℝ n (L 0) V := contDiffOn_solutionJetExtension hK hb T S n
  have hLprod : ContDiffOn ℝ n (fun x : P × ℝ² => L 0 x.2) (U ×ˢ V) :=
    hLs.comp contDiff_snd.contDiffOn (fun _ hx => hx.2)
  have hJprod : ContDiffOn ℝ n (fun x : P × ℝ² => closedPlanarJet (n + 2) (H₀ x.1)) (U ×ˢ V) :=
    (hJ.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hF := hLprod.clm_apply hJprod
  let C := (continuousMultilinearCurryFin0 ℝ ℝ² ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  refine (C.contDiff.comp_contDiffOn hF).congr (fun x hx => ?_)
  obtain ⟨B, _, hB⟩ := solutionJet_bound hK hb T S (n + 2)
  have he := solutionJetExtension_eq hK (hB 0 (Nat.zero_le _) x.2 (mem_ball_zero_iff.mp hx.2).le) (H₀ x.1)
  change K (H x.1) x.2 = C (solutionJetExtension K hK (n + 2) 0 x.2 (closedPlanarJet (n + 2) (H₀ x.1)))
  rw [he]
  change K (H x.1) x.2 = (iteratedFDeriv ℝ 0 (K (H₀ x.1)) x.2).curry0
  rw [hH₀ x.1 hx.1]
  exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (0 : Fin 0 → ℝ²)).symm

private theorem planarInverse_fderivWithin_family {K : planarSource →ₗ[ℝ] (ℝ² → ℂ)}
    (hK : ∀ h, ContDiff ℝ ∞ (K h)) (hb : PlanarLocalBounds K)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ} {H : P → planarSource}
    (hU : Convex ℝ U) (hu : UniqueDiffOn ℝ U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × ℝ² => (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ))
    (hR : ∀ a ∈ U, ∀ x, R ≤ ‖x‖ → (H a : ℝ² → ℂ) x = 0) :
    ∀ a ∈ U, ∀ (v : P) (H' : planarSource),
        (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a => (H a : ℝ² → ℂ) y) U a v) →
        ∀ y, fderivWithin ℝ (fun a => K (H a) y) U a v = K H' y := by
  classical
  let T := max R 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right ..)
  let H₀ (a : P) : supportedPlanarSource T := if ha : a ∈ U then
    ⟨H a, fun x hx => hR a ha x ((le_max_left R 1).trans hx.le)⟩ else 0
  have hH₀ (a : P) (ha : a ∈ U) : (H₀ a : planarSource) = H a := by simp [H₀, ha]
  have hHs : ContDiffOn ℝ ∞ (fun z : P × ℝ² => ((H₀ z.1 : planarSource) : ℝ² → ℂ) z.2) (U ×ˢ univ) :=
    hH.congr fun z hz => by rw [hH₀ z.1 hz.1]
  intro a ha v H' hH' y
  have hH'₀ (x : ℝ²) (hx : T < ‖x‖) : (H' : ℝ² → ℂ) x = 0 := by
    rw [hH']
    have h := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℂ) a U).congr
      (fun b hb => hR b hb x ((le_max_left R 1).trans hx.le))
      (hR a ha x ((le_max_left R 1).trans hx.le))
    rw [h.fderivWithin (hu a ha)]
    rfl
  let g : supportedPlanarSource T := ⟨H', hH'₀⟩
  let f (b : P) := closedPlanarJet 0 (H₀ b)
  have hf := (contDiffOn_closedPlanarJet_family hT hU hu 0 hHs a ha).differentiableWithinAt (by simp)
  let d := fderivWithin ℝ f U a
  have hd : HasFDerivWithinAt f d U a := hf.hasFDerivWithinAt
  have hde : d v = closedPlanarJet 0 g := by
    apply evaluationZeroJet_separates
    intro x
    have he := (evaluationZeroJet T x).comp_hasFDerivWithinAt hd
    have he' := he.congr (fun b hb => by
      change (H b : ℝ² → ℂ) x = evaluationZeroJet T x (closedPlanarJet 0 (H₀ b))
      rw [evaluationZeroJet_apply, hH₀ b hb]) (by
      change (H a : ℝ² → ℂ) x = evaluationZeroJet T x (closedPlanarJet 0 (H₀ a))
      rw [evaluationZeroJet_apply, hH₀ a ha])
    have hEq := congrArg (fun (l : P →L[ℝ] ℂ) => l v) (he'.fderivWithin (hu a ha))
    exact hEq.symm.trans (by rw [evaluationZeroJet_apply]; exact (hH' x).symm)
  obtain ⟨B, _, hB⟩ := solutionJet_bound hK hb T ‖y‖ 0
  let C := (continuousMultilinearCurryFin0 ℝ ℝ² ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let L := C ∘L solutionJetExtension (R := T) K hK 0 0 y
  have hL (h : supportedPlanarSource T) : L (closedPlanarJet 0 h) = K h y := by
    change C (solutionJetExtension K hK 0 0 y (closedPlanarJet 0 h)) = _
    rw [solutionJetExtension_eq hK (hB 0 le_rfl y le_rfl) h]
    change (iteratedFDeriv ℝ 0 (K (h : planarSource)) y).curry0 = _
    exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (0 : Fin 0 → ℝ²)
  have hLf := (L.comp_hasFDerivWithinAt hd).congr (fun b hb => by
    change K (H b) y = L (closedPlanarJet 0 (H₀ b))
    rw [hL, hH₀ b hb]) (by
    change K (H a) y = L (closedPlanarJet 0 (H₀ a))
    rw [hL, hH₀ a ha])
  rw [hLf.fderivWithin (hu a ha), ContinuousLinearMap.comp_apply, hde, hL]

theorem planarInverse_smooth_family {K : planarSource →ₗ[ℝ] (ℝ² → ℂ)}
    (hK : ∀ h, ContDiff ℝ ∞ (K h)) (hb : PlanarLocalBounds K)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ} {H : P → planarSource}
    (hU : Convex ℝ U) (hu : UniqueDiffOn ℝ U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × ℝ² => (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ))
    (hR : ∀ a ∈ U, ∀ x, R ≤ ‖x‖ → (H a : ℝ² → ℂ) x = 0) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ² => K (H z.1) z.2) (U ×ˢ univ) ∧
      ∀ a ∈ U, ∀ (v : P) (H' : planarSource),
        (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a => (H a : ℝ² → ℂ) y) U a v) →
        ∀ y, fderivWithin ℝ (fun a => K (H a) y) U a v = K H' y :=
  ⟨planarInverse_contDiffOn_family hK hb hU hu hH hR, planarInverse_fderivWithin_family hK hb hU hu hH hR⟩

end GPFilament
