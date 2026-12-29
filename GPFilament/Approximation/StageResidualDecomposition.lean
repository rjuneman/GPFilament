/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.CurveStepBounds

/-! # The cut core and normalized outer parts of a stage residual -/

@[expose] public noncomputable section

open Set Metric Function Filter GLSolvability
open scoped ContDiff Topology

namespace GPFilament.StageResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem core_pullback {w : ℝ → ℝ} (hw : IsVortexProfile w) {L : ℝ} {S : StageSetting}
    {X : StageData} {b : ℝ → Background} {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}
    {v : ℝ × ℝ} {y : ℝ²} (hχ : X.χ (stagePoint L b S X v y) (S.c*v.2) = matchingCutoff 8 y) :
    (X.χ (stagePoint L b S X v y) (S.c*v.2) : ℂ) *
        gpResidual S.ε (S.c*S.T) X.U (stagePoint L b S X v y) (S.c*v.2) =
      Complex.exp (stageExponent w L b S X Φ βₐ v y + logPart w (stageCorrection hw L b S X v) y) *
        ((matchingCutoff 8 y : ℂ) * fieldResidual hw L b S X Φ βₐ X.U v y) := by
  rw [hχ]
  unfold fieldResidual
  rw [mul_left_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- The decomposition holds on the closed slab, including at the zeros of the stage field. -/
theorem residual_decomposition {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T))
    (hχ : ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 T))
    (hz : ∀ x, ∀ t ∈ Icc 0 T, U x t = 0 →
      ∀ᶠ q in 𝓝[(univ : Set ℝ³) ×ˢ Icc 0 T] (x,t), uncurry χ q = 1)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    gpResidual ε T U x t = (χ x t : ℂ)*gpResidual ε T U x t +
      Complex.I * U x t * cutResidual ε T χ U x t := by
  obtain ⟨_,_,H⟩ := cut_source_smooth hε hT hU hχ hz
  have he : (((cutResidual ε T χ U x t).re : ℂ) + Complex.I * ((cutResidual ε T χ U x t).im : ℂ)) =
      cutResidual ε T χ U x t := by
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  exact sub_eq_iff_eq_add.mp (he ▸ H x t ht)

/-- A bound for the slow axis localizes the core cutoff in a fixed spatial ball. -/
theorem core_zero_of_far {L T c r R : ℝ} {Γ γ : ℝ → ℝ → ℝ³}
    {α β χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hF : IsExteriorField L T c r Γ γ α β χ U)
    (hΓ : ∀ s τ, τ ∈ Icc 0 T → ‖Γ s (c*τ)‖ ≤ R)
    {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hx : R+r ≤ ‖x‖) : χ x (c*τ) = 0 := by
  refine (hF x τ hτ (fun s ↦ ?_)).1
  have h := norm_add_le (x-Γ s (c*τ)) (Γ s (c*τ))
  rw [sub_add_cancel] at h
  linarith [hΓ s τ hτ]

/-- Outside a fixed ball the compressed cut core is identically zero near every slab point. -/
theorem compressed_core_zero {L ε T c r R : ℝ} {Γ γ : ℝ → ℝ → ℝ³}
    {α β χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hF : IsExteriorField L T c r Γ γ α β χ U)
    (hΓ : ∀ s τ, τ ∈ Icc 0 T → ‖Γ s (c*τ)‖ ≤ R) (hr : r ≤ 1)
    (k : ℕ) {x : ℝ³} {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hx : R+1 < ‖ε • x‖) :
    iteratedFDerivWithin ℝ k
      (fun p : ℝ³ × ℝ ↦ (χ (ε • p.1) (c*p.2) : ℂ) * gpResidual ε (c*T) U (ε • p.1) (c*p.2))
      ((univ : Set ℝ³) ×ˢ Icc 0 T) (x,τ) = 0 := by
  let S : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 T
  let E (p : ℝ³ × ℝ) := (χ (ε • p.1) (c*p.2) : ℂ) * gpResidual ε (c*T) U (ε • p.1) (c*p.2)
  change iteratedFDerivWithin ℝ k E S (x,τ) = 0
  have ht : (x,τ) ∈ S := mem_prod.mpr ⟨mem_univ x,hτ⟩
  let O : Set (ℝ³ × ℝ) := {p | R+1 < ‖ε • p.1‖}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_fst.const_smul ε).norm
  have hN : O ∈ 𝓝 (x,τ) := hO.mem_nhds hx
  have heq : E =ᶠ[𝓝[S] (x,τ)] (0 : (ℝ³ × ℝ) → ℂ) := by
    filter_upwards [nhdsWithin_le_nhds hN,self_mem_nhdsWithin] with z hz hzT
    have hz' : R+r ≤ ‖ε • z.1‖ :=
      (add_le_add_right hr R).trans (show R+1 < ‖ε • z.1‖ from hz).le
    have hcut := core_zero_of_far hF hΓ (mem_prod.mp hzT).2 hz'
    simp [E,hcut]
  rw [(heq.iteratedFDerivWithin (𝕜 := ℝ) k).eq_of_nhdsWithin ht]
  exact congrFun (iteratedFDerivWithin_zero (𝕜 := ℝ) (i := k)) _

end GPFilament.StageResidual
