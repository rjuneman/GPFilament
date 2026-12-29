/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRealTest
public import GPFilament.Curve.CoordinateEquationAt

/-! # Reality of the loop coordinates and their time derivative -/

@[expose] public noncomputable section

open Function Set Filter
open scoped ContDiff ENNReal Topology

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

theorem coordinateMaps_real {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {p : CoordinateInput L} (hp : p = coordinateInput (input L b f β δ 𝔠)) (hD : p ∈ coordinateDomain S) :
    IsRealMatrix (toLoop S p) ∧ IsRealMatrix (toBackground S p) := by
  let u := input L b f β δ 𝔠
  let Γ := b.graph f g
  let e := b.loopFrame L lam f g
  let T := framedTangent lam Γ
  let A := frameCorrection b e.1 e.2 T
  let B := tangentCorrection b T
  let C := liftRow lam Γ e.1 e.2
  have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have he₁ : IsSmoothPeriodic L e.1 := ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩
  have he₂ : IsSmoothPeriodic L e.2 := ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hG (s : ℝ) : graphRows S 1 (by decide) u (s : AddCircle L) = deriv (deriv Γ) s := by
    rw [graphRows_actual S hb hf.smooth hf.periodic rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  have hv := recoveryValues_eval S h.loopDomain hb hf.smooth hf.periodic rfl h.speed hG (loop_frame_actual S hb h).2
  have hcor : correction S p = multiplyField (L := L) A + composition (multiplyField (L := L) B)
      (composition (tangentialPrimitive L) (multiplyField (L := L) C)) := by
    rw [hp]
    exact buildCoordinateCorrection_actual S hb hf.smooth hf.periodic rfl h.loopDomain hv
  have hA (s : ℝ) : IsRealEnd (A s) := by
    unfold A frameCorrection
    apply realEnd_sub
    · exact realColumns (conjTriple_complexTriple _ _) (conjTriple_complexTriple _ _) (conjTriple_complexTriple _ _)
    · intro z
      rfl
  have hB (s : ℝ) : IsRealEnd (B s) := by
    unfold B tangentCorrection
    refine realColumns (map_zero _) (map_zero _) ?_
    rw [map_sub]
    unfold backgroundComponents
    rw [conjTriple_complexTriple,conjTriple_complexTriple]
  have hC (s : ℝ) : IsRealEnd (C s) := by
    unfold C liftRow
    exact realColumns (conjTriple_complexTriple _ _) (conjTriple_complexTriple _ _) (map_zero _)
  have hc : IsRealMatrix (correction S p) := by
    rw [hcor]
    exact (multiplication_real (frameCorrection_smooth_periodic hb he₁ he₂ hT) hA).add
      ((multiplication_real (tangentCorrection_smooth_periodic hb hT) hB).comp
        ((tangentialPrimitive_real L).comp (multiplication_real (liftRow_smooth_periodic hΓ he₁ he₂) hC)))
  exact ⟨coordinateMatrix_real hc hD.2,recoveryMatrix_real hc⟩

omit [Fact (0 < L)] in
/-- Evaluate one entry on one vector as a real bounded linear map. -/
def realMatrixEval (j k : ℤ) (z : ℂ³) : Mat →L[ℝ] ℂ³ :=
  let E : Mat →L[ℂ] EndC :=
    lp.evalCLM ℂ (fun _ : ℤ ↦ EndC) ∞ k ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ EndC) ∞) 1 j
  (((ContinuousLinearMap.apply ℂ ℂ³) z).comp E).restrictScalars ℝ

omit [Fact (0 < L)] in
theorem matrixDerivWithin_real {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {A : ℝ → Mat} {D : Mat} (hA : HasDerivWithinAt A D (Icc 0 T) t)
    (hreal : ∀ τ ∈ Icc 0 T, IsRealMatrix (A τ)) : IsRealMatrix D := by
  intro j k z
  let P := conjTriple ∘L realMatrixEval j k z
  let Q := realMatrixEval (-j) (-k) (conjTriple z)
  have hP := P.hasFDerivAt.comp_hasDerivWithinAt t hA
  have hQ := Q.hasFDerivAt.comp_hasDerivWithinAt t hA
  have he : (P ∘ A) =ᶠ[𝓝[Icc 0 T] t] (Q ∘ A) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hreal τ hτ j k z
  have hh := hP.congr_of_eventuallyEq he.symm (hreal t ht j k z).symm
  exact ((hh.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
    (hQ.derivWithin (uniqueDiffOn_Icc hT t ht)))

theorem timeCoordinateTerm_real {T a δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²}
    {β : ℝ → ℝ} (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hD : coordinatePathInput (toCircle L (linearJet T δ 𝔠 b f β t)) ∈ coordinateDomain S)
    (hA : ∀ τ ∈ Icc 0 T, IsRealMatrix (toLoop S (coordinatePathInput (toCircle L (linearJet T δ 𝔠 b f β τ)))))
    (hB : IsRealMatrix (toBackground S (coordinatePathInput (toCircle L (linearJet T δ 𝔠 b f β t))))) :
    IsRealMatrix (timeCoordinateTerm S (coordinatePathInput (toCircle L (linearJet T δ 𝔠 b f β t)))
      (coordinatePathRate (toCircle L (linearJet T δ 𝔠 b f β t)))) := by
  have hD₀ := coordinatePath_matrix_deriv S hT hb hf hper ht hD
  exact (matrixDerivWithin_real hT ht hD₀ hA).comp hB

theorem directionFourier_real (u : Path L (ℝ² × ℝ)) :
    fourierConj (directionFourier u) = directionFourier u := by
  apply fourierConj_coefficient
  intro x
  exact conjTriple_complexTriple _ _

end GPFilament.Coordinate
