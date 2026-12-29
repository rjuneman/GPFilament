/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldMatchingTrade
public import GPFilament.Approximation.InnerFieldDirections
public import GPFilament.Approximation.InnerResidualCutCorrection
public import GPFilament.Approximation.TubeOperatorSmall

/-! # Symbols supported in the matching region -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem matching_difference_envelope (n : ℕ) :
    ∃ B ≥ 0, ∀ {R : ℝ} {S : Set Q} {D : Set ℝ²}, 20 ≤ R →
      UniqueDiffOn ℝ S → IsOpen D → D ⊆ ball 0 R →
      Envelope n S D (fun _ y ↦ 1-matchingCutoff (R/2) y) (fun _ ↦ B) := by
  obtain ⟨A,hA,hCut⟩ := matching_envelope (Q := Q) n
  let L : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  refine ⟨A+1,by positivity,?_⟩
  intro R S D hR hS hD hSub
  refine ((((hCut hR hS hD hSub).linear hS hD L).add hS hD
    (Envelope.const (Q := Q) (m := n) (S := S) (D := D) (1:ℝ))).congr ?_).mono ?_
  · intro z hz
    change -matchingCutoff (R/2) z.2 + 1 = 1-matchingCutoff (R/2) z.2
    ring
  · intro y hy
    simp [L]

theorem cut_error_trade (n : ℕ) :
    ∃ B ≥ 0, ∀ {R ε G A p : ℝ} {S : Set Q} {D : Set ℝ²} {f : Q → ℝ² → ℝ},
      20 ≤ R → 0 < ε → 1 ≤ G → 1 ≤ G*ε*R → 0 ≤ A →
      UniqueDiffOn ℝ S → IsOpen D → D ⊆ ball 0 R → IsSymbol n A (p-1) S D f →
      IsSymbol n (B*A*ε^2*G) p S D (fun v y ↦ ε*(1-matchingCutoff (R/2) y)*f v y) := by
  obtain ⟨C,hC,h⟩ := matching_difference_envelope (Q := Q) n
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let B := 4*‖L‖*(2:ℝ)^n*C
  refine ⟨B,by unfold B; positivity,?_⟩
  intro R ε G A p S D f hR hε hG hAnn hA hS hD hSub hf
  let c := ‖L‖*(2:ℝ)^n*C*A
  have hc : 0 ≤ c := by unfold c; positivity
  have H := Envelope.bilinear hS hD L (h hR hS hD hSub) (Envelope.ofSymbol hf)
  have H' : IsSymbol n c (p-1) S D (fun v y ↦ (1-matchingCutoff (R/2) y)*f v y) :=
    Envelope.toSymbol (H.mono (by intro y hy; unfold c; ring_nf; rfl))
  have H'' := TubeOperator.symbol_scale hS hD H' hε.le
  have hTrade := matching_trade hD hε (show 0 < R by linarith) hG hAnn hc H'' (by
    intro v hv y hy hyr
    change ε*((1-matchingCutoff (R/2) y)*f v y) = 0
    rw [Matching.cutoff_one (show 0 < R/2 by linarith) (show ‖y‖ ≤ 7/8*(R/2) by linarith),sub_self,zero_mul,mul_zero])
  refine symbol_congr (hTrade.mono le_rfl ?_) ?_
  · unfold c B
    ring_nf
    rfl
  · intro z hz
    change ε*((1-matchingCutoff (R/2) z.2)*f z.1 z.2) = ε*(1-matchingCutoff (R/2) z.2)*f z.1 z.2
    ring

end GPFilament.InnerField
