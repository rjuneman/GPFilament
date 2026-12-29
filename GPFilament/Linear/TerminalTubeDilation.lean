/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeTimeOps
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.CalculusJets

/-! # The factors of the normal and time dilations in mixed derivatives -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem normal_affine {D : Set ℝ²} (hD : IsOpen D) {g : ℝ² → E}
    (hg : ContDiffOn ℝ ∞ g D) (a : ℝ) {y : ℝ²} (hy : a • y ∈ D) (i : ℕ) :
    iteratedFDeriv ℝ i (fun z ↦ g (a • z)) y = a ^ i • iteratedFDeriv ℝ i g (a • y) := by
  let A : ℝ² →ᴬ[ℝ] ℝ² := (a • ContinuousLinearMap.id ℝ ℝ²).toContinuousAffineMap
  let V := A ⁻¹' D
  have hV : IsOpen V := hD.preimage A.continuous
  have hyV : y ∈ V := hy
  change iteratedFDeriv ℝ i (g ∘ A) y = a ^ i • iteratedFDeriv ℝ i g (A y)
  rw [← iteratedFDerivWithin_of_isOpen i hV hyV,
    affine_iterated A hD.uniqueDiffOn hV.uniqueDiffOn (fun _ hz ↦ hz) hyV (hg.of_le (by simp)),
    iteratedFDerivWithin_of_isOpen i hD (show A y ∈ D from hy)]
  ext u
  change iteratedFDeriv ℝ i g (a • y) (fun j ↦ a • u j) = a ^ i • iteratedFDeriv ℝ i g (a • y) u
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ i g (a • y)).map_smul_univ (fun _ ↦ a) u

theorem tubeJet_normal_dilate {T t s : ℝ} (_hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {f : (ℝ × ℝ) → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (a : ℝ) {y : ℝ²} (hy : a • y ∈ D) (i k q : ℕ) :
    tubeJet T (fun s y t ↦ f (s,t) (a • y)) i k q s y t =
      a ^ i • tubeJet T (fun s y t ↦ f (s,t) y) i k q s (a • y) t := by
  let F (p : ℝ × ℝ) := iteratedFDeriv ℝ i (f p) (a • y)
  let J (u : ℝ) := iteratedDeriv k (fun v ↦ F (v,u)) s
  have he : EqOn (fun t ↦ iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i
      (fun z ↦ f (s,t) (a • z)) y) s) (fun t ↦ a ^ i • J t) (Icc 0 T) := by
    intro u hu'
    have h : (fun s ↦ iteratedFDeriv ℝ i (fun z ↦ f (s,u) (a • z)) y) =
        fun s ↦ a ^ i • F (s,u) :=
      funext (fun v ↦ normal_affine hD (smooth_section_left hf ⟨mem_univ _,hu'⟩) a hy i)
    change iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (fun z ↦ f (s,u) (a • z)) y) s =
      a ^ i • iteratedDeriv k (fun v ↦ F (v,u)) s
    rw [h, iteratedDeriv_fun_const_smul_field]
  unfold tubeJet
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_fun_const_smul_field]

theorem dilated_tubeJet_bound {T T' c t s a : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hc : 0 < c) (he : c * T' = T) (ha : 0 ≤ a) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {f : (ℝ × ℝ) → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T') ×ˢ D))
    {y : ℝ²} (hy : a • y ∈ D) (i k q : ℕ) :
    ‖tubeJet T (fun s y t ↦ f (s,t/c) (a • y)) i k q s y t‖ ≤
      c⁻¹ ^ q * (a ^ i * ‖iteratedFDerivWithin ℝ (q + k + i) (uncurry f)
        (uSet (Icc 0 T') ×ˢ D) ((s,t/c),a • y)‖) := by
  let V : Set ℝ² := (fun z ↦ a • z) ⁻¹' D
  have hV : IsOpen V := hD.preimage (continuous_id.const_smul a)
  have hpf : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ f p (a • y))) (uSet (Icc 0 T') ×ˢ V) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.const_smul a)).contDiffOn (fun _ hp ↦ ⟨hp.1,hp.2⟩)
  have hτ := ModulationTime.div_mem hc he ht
  apply (slow_time_mixed_bound hT hT' hc he hV hpf ht (show y ∈ V from hy) i k q).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hc.le) _)
  rw [tubeJet_normal_dilate hT' hτ hD hf a hy, norm_smul, Real.norm_of_nonneg (pow_nonneg ha _)]
  exact mul_le_mul_of_nonneg_left (tubeJet_bound hT' hD hf hτ hy i k q) (pow_nonneg ha _)

end GPFilament.TerminalTube
