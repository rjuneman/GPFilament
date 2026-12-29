/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMaps

/-! # The varying coordinate term preserves the mean-mode subspace -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology

namespace GPFilament.Coordinate

open FieldChart FieldRecovery OpMatrix

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

theorem toLoop_commutes {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) :
    composition meanProjection (toLoop S p) = composition (toLoop S p) meanProjection :=
  inverse_commutes ((norm_recoveryMatrix_sub_identity (correction S p)).trans_lt hp.2)
    (recoveryMatrix_commutes (correction S p))

theorem toLoop_fderiv_commutes {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) (v : CoordinateInput L) :
    composition meanProjection (fderiv ℝ (toLoop S) p v) =
      composition (fderiv ℝ (toLoop S) p v) meanProjection := by
  let E : Mat →L[ℝ] Mat := (composition meanProjection).restrictScalars ℝ
  let F : Mat →L[ℝ] Mat := (composition (F := ℂ³)).flip meanProjection |>.restrictScalars ℝ
  have h := (((toLoop_smooth S).differentiableOn (by simp) _ hp).differentiableAt
    ((coordinateDomain_open S).mem_nhds hp)).hasFDerivAt
  have he : (E ∘ toLoop S) =ᶠ[𝓝 p] (F ∘ toLoop S) := by
    filter_upwards [(coordinateDomain_open S).mem_nhds hp] with x hx
    exact toLoop_commutes S hx
  have hE := E.hasFDerivAt.comp p h
  have hF := F.hasFDerivAt.comp p h
  exact DFunLike.congr_fun ((hE.congr_of_eventuallyEq he.symm).unique hF) v

theorem timeCoordinateTerm_meanMode {p : CoordinateInput L} (hp : p ∈ coordinateDomain S)
    (v : CoordinateInput L) {W : ℤ → ℂ³} {B : ℝ}
    (hW : ∀ n, ‖W n‖ ≤ B) (hmean : HasMeanMode W) :
    HasMeanMode ((timeCoordinateTerm S p v).apply W) := by
  rw [timeCoordinateTerm,composition_action _ _ hW]
  exact hasMeanMode_of_commutes (toLoop_fderiv_commutes S hp v)
    (hasMeanMode_of_commutes (recoveryMatrix_commutes _) hmean hW) (apply_bound _ hW)

end GPFilament.Coordinate
