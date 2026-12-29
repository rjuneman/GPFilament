/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.NonlinearLimit
import all GPFilament.Conclusion.NonlinearLimit
import all GPFilament.Conclusion.NonlinearIteration
import all GPFilament.Conclusion.NonlinearBounds
import all GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Analysis.Evolution
import all GPFilament.Analysis.SchrodingerCauchy

/-! # Exact smooth solutions near an approximate solution -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace GPFilament

open Sobolev Schrodinger Conclusion

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

/-- The linear solution estimate yields an exact smooth correction in a small Sobolev ball. -/
theorem nonlinear_ball {m : ℕ} (hm : 4 ≤ m) :
    ∃ C : ℝ, ∀ {c T K A r ρ : ℝ} {V : U}, 0 < c → 0 < T → IsSlabBounded T V →
      1 ≤ K → (∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (V · t) x‖ ≤ K) →
      IsSlabSobolev T (rescaledResidual c T V) → (∀ t ∈ Icc 0 T, hNorm m (rescaledResidual c T V · t) ≤ r) →
      1 ≤ A → HasLinearBound c T (fun x t ↦ 1 - 2*‖V x t‖^2) (fun x t ↦ -V x t^2) m A →
      ρ ≤ 1 → 2*A*r ≤ ρ → C*K*A*ρ ≤ 1 →
      ∃ Φ, IsSlabSobolev T Φ ∧ (∀ x, Φ x 0 = 0) ∧ (∀ t ∈ Icc 0 T, hNorm m (Φ · t) ≤ ρ) ∧
        ∀ x, ∀ t ∈ Icc 0 T, rescaledResidual c T (V+Φ) x t = 0 := by
  obtain ⟨D,hD,hDb⟩ := remainder_diff_norm (m := m) (by omega)
  refine ⟨4*D,fun {c T K A r ρ V} hc hT hV hK hVK hR hr hA hL hρ hrad hsmall ↦ ?_⟩
  let R := rescaledResidual c T V
  have hA₀ := zero_le_one.trans hA
  have hr₀ := (hNorm_nonneg _ _).trans (hr 0 ⟨le_rfl,hT.le⟩)
  have hρ₀ : 0 ≤ ρ := (show 0 ≤ 2*A*r by positivity).trans hrad
  have hLin : HasLinearBound c T (linearA V) (linearB V) m A := by
    rw [linearA_eq,linearB_eq]
    exact hL
  obtain ⟨W,hW₀,hW,hin,he⟩ := nonlinear_iterates hc hT hV hR
  obtain ⟨hball,hbase⟩ := iterates_ball hT hD hV hR hK hr hA hLin hρ hrad hsmall
    (fun hW hZ t ht ↦ hDb hT hK hV hW hZ t ht (fun k hk x ↦ hVK k hk t ht x)) hW₀ hW hin he
  have hu := iterates_uniform hc hT hm hV hR hW₀ hW hin he hρ₀ hball
  have hs := iterates_spatial_cauchy hc hT hm hV hR hW hin he hbase hu
  have hC (k : ℕ) := through_slab_cauchy hT k (iterates_time_cauchy hc hT hV hR hs he k)
  obtain ⟨Φ,hΦ,hΦj,hΦ₀⟩ := sobolev_scale hT hW (fun k η hη ↦ hC k η hη)
  have hinit (x : ℝ³) : Φ x 0 = 0 :=
    tendsto_nhds_unique (hΦ₀ x 0 ⟨le_rfl,hT.le⟩) (tendsto_const_nhds.congr' (.of_forall fun n ↦ (hin n x).symm))
  have hshift (k : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N, ∀ n ≥ N, SlabBound T k η (W (n+1)-Φ) := by
    obtain ⟨N,hN⟩ := hΦj k η hη
    exact ⟨N,fun n hn ↦ hN (n+1) (by omega)⟩
  have hsol := solution_of_slab_limit hT (fun n ↦ hW (n+1)) hΦ hshift
    (fun x t ht ↦ correction_tendsto V R x t (hΦ₀ x t ht)) he
  exact ⟨Φ,hΦ,hinit,limit_ball hT m hW hΦ hΦj hball,fun x t ht ↦ exact_of_remainder hT hV hΦ hsol ht x⟩

end GPFilament

end
