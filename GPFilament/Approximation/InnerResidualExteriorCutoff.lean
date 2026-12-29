/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCommutator
public import GPFilament.Approximation.InnerResidualLeadingTail
public import GPFilament.Approximation.InnerFieldGlobalSymbols
public import GPFilament.Approximation.InnerResidualCoarseOperator

/-! # The cut-off first-profile source terms in the exterior region -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open LeadingProfile WaveResidual SymbolCalculus PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem exterior_cutoff_correction_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {K : Set P} {ε R R₁ G : ℝ} {k b : ℝ × P → ℝ²},
      UniqueDiffOn ℝ K → 0 < ε → 20 ≤ R → R ≤ R₁ → 1 ≤ G → 1 ≤ G*ε*R →
      Real.log R ≤ G → Real.log R₁ ≤ G →
      JetBound (n+1) (uSet K) k A → JetBound (n+1) (uSet K) b (A*G) →
      let f : Family P := fun v y ↦ (ε : ℂ) * firstCorrection hw R₁ (k v) (b v) y
      let F : Family P := fun v y ↦ ε*(1-(matchingCutoff (R/2) y : ℂ)) *
        leadingSource w R₁ (k v) (b v) y + cutoffCommutator R (f v) y
      IsSymbol n (B*ε^2*G^p) (-2) (uSet K) (exteriorDisc R) (fun v y ↦ (GLSolvability.psi w (F v) y).re) ∧
        IsSymbol n (B*ε^2*G^p) 0 (uSet K) (exteriorDisc R) (fun v y ↦ (GLSolvability.psi w (F v) y).im) := by
  obtain ⟨C,hC,hSource⟩ := leadingSource_exterior_symbol (Q := ℝ × P) hw n
  obtain ⟨D,hD,hTrade⟩ := cut_error_trade (Q := ℝ × P) n
  obtain ⟨J,hJ,hCom⟩ := cutoffCommutator_symbol (P := P) hw n
  obtain ⟨E,hE,p,hCorr⟩ := uncut_correction_from_frame_bounds (P := P) hw (n+1) hA
  let B := D*C*A+2*J*E
  let q := max 2 (p+1)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,q,?_⟩
  intro K ε R R₁ G k b hK hε hR hRR₁ hG hAnn hLog hLog₁ hk hb
  dsimp only
  let S := uSet K
  let V := exteriorDisc R
  let f : Family P := fun v y ↦ (ε : ℂ) * firstCorrection hw R₁ (k v) (b v) y
  let F : Family P := fun v y ↦ ε*(1-(matchingCutoff (R/2) y : ℂ)) *
    leadingSource w R₁ (k v) (b v) y + cutoffCommutator R (f v) y
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have hsub : V ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
    fun y hy ↦ ⟨(by norm_num : (1:ℝ) < 3).trans hy.1,hy.2⟩
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  obtain ⟨hr,hi⟩ := hSource hS hR (show 8 ≤ R₁ by linarith) hG hLog hA (hk.of_le_order (Nat.le_succ n))
    (b := b)
  have hr' := hTrade hR hε hG hAnn (show 0 ≤ C*A*G by positivity) hS hV (exteriorDisc_subset R)
    (show IsSymbol n (C*A*G) ((-2:ℝ)-1) S V _ from by simpa only [show (-2:ℝ)-1 = -3 by norm_num] using hr)
  have hi' := hTrade hR hε hG hAnn (show 0 ≤ C*A*G by positivity) hS hV (exteriorDisc_subset R)
    (show IsSymbol n (C*A*G) ((0:ℝ)-1) S V _ from by simpa only [zero_sub] using hi)
  have hf := hCorr hε hR hRR₁ hLog₁ hG hK hk hb
  have hf' : IsSymbol (n+1) (ε*(2*E*G^p)) (-1) S V (fun v ↦ GLSolvability.psi w (f v)) :=
    (combine_psi_symbols hS hV (restrict_normal hf.phase hV hsub)
      (restrict_normal hf.amplitude hV hsub)).mono le_rfl (by ring_nf; rfl)
  have hfSmooth (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ V) :
      ContDiffAt ℝ ∞ (f v) y := by
    have H : ContDiff ℝ ∞ (firstCorrection hw R₁ (k v) (b v)) := by
      change ContDiff ℝ ∞ ((fun p : (ℝ² × ℝ²) × ℝ² ↦
        firstCorrection hw R₁ p.1.1 p.1.2 p.2) ∘ fun z ↦ ((k v,b v),z))
      exact (firstCorrection_equation hw (show 8 ≤ R₁ by linarith)).1.comp
        (contDiff_const.prodMk contDiff_id)
    exact ((contDiff_const (c := (ε:ℂ))).mul H).contDiffAt
  have H := hCom hR hε hG hAnn (show 0 ≤ 2*E*G^p by positivity) hK hV (exteriorDisc_subset R)
    (fun _ hy ↦ hy.1) hfSmooth hf'
  have Hr := Envelope.toSymbol ((Envelope.ofSymbol H).re hS hV)
  have Hi := symbol_nonpositive_order (show 0 ≤ J*(2*E*G^p)*ε^2*G by positivity)
    (by norm_num : (-2:ℝ) ≤ 0) (Envelope.toSymbol ((Envelope.ofSymbol H).im hS hV))
  have hBudget : D*(C*A*G)*ε^2*G + J*(2*E*G^p)*ε^2*G ≤ B*ε^2*G^q := by
    calc
      _ = (D*C*A*G^2+2*J*E*G^(p+1))*ε^2 := by rw [pow_succ]; ring
      _ ≤ (D*C*A*G^q+2*J*E*G^q)*ε^2 := by
        have h₁ := pow_le_pow_right₀ hG (le_max_left 2 (p+1))
        have h₂ := pow_le_pow_right₀ hG (le_max_right 2 (p+1))
        gcongr
      _ = _ := by unfold B; ring
  refine ⟨symbol_congr ((hr'.add hS hV Hr).mono le_rfl hBudget) ?_,
    symbol_congr ((hi'.add hS hV Hi).mono le_rfl hBudget) ?_⟩
  all_goals
    intro z hz
    have he : (ε : ℂ)*(1-(matchingCutoff (R/2) z.2 : ℂ)) =
        ((ε*(1-matchingCutoff (R/2) z.2) : ℝ) : ℂ) := by push_cast; rfl
    simp only [uncurry,GLSolvability.psi,add_div,mul_div_assoc,he,f]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [add_zero]

end GPFilament.InnerField
