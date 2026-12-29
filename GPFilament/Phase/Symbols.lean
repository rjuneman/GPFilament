/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Derivatives

/-! # Operations on the punctured-tube estimates -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff
open scoped Topology ContDiff

namespace GPFilament.IsTubeSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N b : ℕ} {a : ℤ} {ρ σ C D : ℝ} {K : Set P} {f g : ℝ → P → ℝ² → E}

theorem shrink (h : IsTubeSymbol N C ρ a b K f) (hσ : σ ≤ ρ) :
    IsTubeSymbol N C σ a b K f :=
  ⟨h.smooth.mono (fun _ hx ↦ ⟨hx.1,hx.2.1,hx.2.2.trans_le hσ⟩),
    fun n k hnk s v hv z hz hz' ↦ h.bound n k hnk s v hv z hz (hz'.trans_le hσ)⟩

theorem congr (h : IsTubeSymbol N C ρ a b K f)
    (he : ∀ s v, v ∈ K → ∀ z, 0 < ‖z‖ → ‖z‖ < ρ → g s v z = f s v z) :
    IsTubeSymbol N C ρ a b K g := by
  refine ⟨h.smooth.congr (fun p hp ↦ he p.1.1 p.1.2 hp.1.2 p.2 hp.2.1 hp.2.2),?_⟩
  intro n k hnk s v hv z hz hz'
  let V : Set ℝ² := {w | 0 < ‖w‖ ∧ ‖w‖ < ρ}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzV : z ∈ V := ⟨hz,hz'⟩
  have hEq : EqOn (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (g p.1 p.2) z)
      (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (f p.1 p.2) z) (univ ×ˢ K) := by
    intro p hp
    have H : g p.1 p.2 =ᶠ[𝓝 z] f p.1 p.2 :=
      mem_of_superset (hV.mem_nhds hzV) (fun w hw ↦ he p.1 p.2 hp.2 w hw.1 hw.2)
    exact (H.iteratedFDeriv ℝ k).eq_of_nhds
  rw [hEq.iteratedFDerivWithin n (show (s,v) ∈ univ ×ˢ K from ⟨mem_univ _,hv⟩)]
  exact h.bound n k hnk s v hv z hz hz'

open PhaseKernel in
theorem add (hu : UniqueDiffOn ℝ K) (hf : IsTubeSymbol N C ρ a b K f)
    (hg : IsTubeSymbol N D ρ a b K g) :
    IsTubeSymbol N (C+D) ρ a b K (fun s v z ↦ f s v z + g s v z) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  intro n k hnk s v hv z hz hz'
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {w | 0 < ‖w‖ ∧ ‖w‖ < ρ}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzV : z ∈ V := ⟨hz,hz'⟩
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hF := partial_iterated_smooth hS hV hzV hf.smooth k
  have hG := partial_iterated_smooth hS hV hzV hg.smooth k
  have he : EqOn (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (fun w ↦ f p.1 p.2 w + g p.1 p.2 w) z)
      (fun p ↦ iteratedFDeriv ℝ k (f p.1 p.2) z + iteratedFDeriv ℝ k (g p.1 p.2) z) S := by
    intro p hp
    have hm : MapsTo (freezeLeft (J := ℝ²) p) V (S ×ˢ V) := fun _ hz ↦ ⟨hp,hz⟩
    have H := (hf.smooth.comp (freezeLeft p).contDiff.contDiffOn hm z hzV).contDiffAt (hV.mem_nhds hzV)
    have G := (hg.smooth.comp (freezeLeft p).contDiff.contDiffOn hm z hzV).contDiffAt (hV.mem_nhds hzV)
    exact fun_iteratedFDeriv_add_apply (H.of_le (by simp)) (G.of_le (by simp))
  rw [he.iteratedFDerivWithin n hp,
    fun_iteratedFDerivWithin_add_apply ((hF.of_le (by simp)) _ hp) ((hG.of_le (by simp)) _ hp) hS hp]
  exact (norm_add_le _ _).trans (by
    rw [add_mul,add_mul]
    exact add_le_add (hf.bound n k hnk s v hv z hz hz') (hg.bound n k hnk s v hv z hz hz'))

open PhaseKernel in
theorem const_smul (hu : UniqueDiffOn ℝ K) (hf : IsTubeSymbol N C ρ a b K f) (r : ℝ) :
    IsTubeSymbol N (|r| * C) ρ a b K (fun s v z ↦ r • f s v z) := by
  refine ⟨hf.smooth.const_smul r,?_⟩
  intro n k hnk s v hv z hz hz'
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {w | 0 < ‖w‖ ∧ ‖w‖ < ρ}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzV : z ∈ V := ⟨hz,hz'⟩
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hF := partial_iterated_smooth hS hV hzV hf.smooth k
  have he : EqOn (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (fun w ↦ r • f p.1 p.2 w) z)
      (r • fun p ↦ iteratedFDeriv ℝ k (f p.1 p.2) z) S := by
    intro p hp
    have hm : MapsTo (freezeLeft (J := ℝ²) p) V (S ×ˢ V) := fun _ hz ↦ ⟨hp,hz⟩
    have H := (hf.smooth.comp (freezeLeft p).contDiff.contDiffOn hm z hzV).contDiffAt (hV.mem_nhds hzV)
    exact iteratedFDeriv_const_smul_apply (H.of_le (by simp))
  rw [he.iteratedFDerivWithin n hp,
    iteratedFDerivWithin_const_smul_apply ((hF.of_le (by simp)) _ hp) hS hp,
    norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf.bound n k hnk s v hv z hz hz') (abs_nonneg _)).trans_eq
    (by ring)

end GPFilament.IsTubeSymbol

end
