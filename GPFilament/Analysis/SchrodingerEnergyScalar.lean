/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerEnergyIntegral
import all GPFilament.Analysis.SchrodingerEnergyIntegral
import all GPFilament.Analysis.SchrodingerJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.ProjIcc

/-! # The scalar Schrödinger energy inequality -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate Laplacian Interval

noncomputable section

namespace GPFilament.Schrodinger

open SobolevEmbedding

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem norm_product_integrable {f g : ℝ³ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : Integrable fun x ↦ ‖f x‖^2)
    (hg' : Integrable fun x ↦ ‖g x‖^2) : Integrable fun x ↦ ‖f x‖*‖g x‖ :=
  integrable_mul_of_sq hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using hf')
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using hg')

private theorem product_integrable {f g : ℝ³ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : Integrable fun x ↦ ‖f x‖^2)
    (hg' : Integrable fun x ↦ ‖g x‖^2) : Integrable fun x ↦ f x*g x :=
  (norm_product_integrable hf hg hf' hg').mono' (hf.mul hg).aestronglyMeasurable
    (.of_forall fun x ↦ (norm_mul (f x) (g x)).le)

private theorem slice_cont {T : ℝ} {F : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (F · t) :=
  hf.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    (fun x ↦ show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩)

private theorem spatial_work_zero {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, ((dir T (spaceDir i) (dir T (spaceDir i) F) x t) * conj (F x t)).im) = 0 := by
  let v := spaceDir i
  let G := dir T v F
  let H := dir T v G
  have hG := dir_sobolev hT v (spaceDir_norm i).le hF
  have hH := dir_sobolev hT v (spaceDir_norm i).le hG
  let f (x : ℝ³) := conj (F x t)
  let g (x : ℝ³) := G x t
  let f' (x : ℝ³) := conj (G x t)
  let g' (x : ℝ³) := H x t
  have cf : Continuous f := Complex.conjLIE.continuous.comp (slice_cont hF.1 ht)
  have cg : Continuous g := slice_cont hG.1 ht
  have cf' : Continuous f' := Complex.conjLIE.continuous.comp cg
  have cg' : Continuous g' := slice_cont hH.1 ht
  have if' : Integrable (fun x ↦ ‖f' x‖^2) := by simpa [f', G] using energy_slice_integrable hG ht
  have if₀ : Integrable (fun x ↦ ‖f x‖^2) := by simpa [f] using energy_slice_integrable hF ht
  have ig₀ := energy_slice_integrable hG ht
  have ig' := energy_slice_integrable hH ht
  let L : ℝ³ →L[ℝ] P := (ContinuousLinearMap.id ℝ ℝ³).prod 0
  let A (x : ℝ³) := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderivWithin ℝ (uncurry F) (slab T) (x,t)).comp L)
  let B (x : ℝ³) := (fderivWithin ℝ (uncurry G) (slab T) (x,t)).comp L
  have hA (x : ℝ³) : HasFDerivAt f (A x) x :=
    Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (space_hasFDeriv hT hF.1 x ht)
  have hB (x : ℝ³) : HasFDerivAt g (B x) x := space_hasFDeriv hT hG.1 x ht
  have hh : (∫ x, f x * g' x) = -(∫ x, f' x * g x) :=
    integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (v := spaceBasis i)
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := f) (g := g) (f' := A) (g' := B)
      (product_integrable cf' cg if' ig₀) (product_integrable cf cg' if₀ ig')
      (product_integrable cf cg if₀ ig₀) (fun x _ ↦ hA x) (fun x _ ↦ hB x)
  have he := congrArg Complex.im hh
  have he₁ := Complex.imCLM.integral_comp_comm (μ := volume) (product_integrable cf cg' if₀ ig')
  have he₂ := Complex.imCLM.integral_comp_comm (μ := volume) (product_integrable cf' cg if' ig₀)
  change (∫ x, (f x * g' x).im) = (∫ x, f x * g' x).im at he₁
  change (∫ x, (f' x * g x).im) = (∫ x, f' x * g x).im at he₂
  rw [Complex.neg_im, ← he₁, ← he₂] at he
  have hz (x : ℝ³) : (f' x * g x).im = 0 := by
    change (conj (G x t) * G x t).im = 0
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
  simp_rw [hz, integral_zero, neg_zero] at he
  change (∫ x, (g' x * f x).im) = 0
  simpa only [mul_comm] using he

/-- The free equation bounds the derivative of the zeroth squared norm by the forcing. -/
private theorem scalar_work_bound {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {F W : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) (hW : IsSlabSobolev T W)
    (he : IsSchrodingerSolution c T 0 0 F W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    work (dir T timeDir W) W t ≤ (2/c) * (√(energy F t) * √(energy W t)) := by
  let v (i : Fin 3) := dir T (spaceDir i) (dir T (spaceDir i) W)
  let h (x : ℝ³) := (F x t * conj (W x t)).im
  let q (i : Fin 3) (x : ℝ³) := (v i x t * conj (W x t)).im
  have hw (x : ℝ³) :
      2 * (dir T timeDir W x t * conj (W x t)).re = (2/c) * (h x - ∑ i, q i x) := by
    have H := he x t ht
    simp only [Pi.zero_apply, zero_mul, add_zero] at H
    rw [(time_hasDeriv hT hW.1 x ht).derivWithin (uniqueDiffOn_Icc hT t ht),
      laplacian_slice hT hW.1 x ht] at H
    have him := congrArg (fun z : ℂ ↦ (z * conj (W x t)).im) H
    simp only [add_mul, Complex.add_im, Finset.sum_mul, Complex.im_sum] at him
    have hmul : (Complex.I * (c:ℂ) * dir T timeDir W x t * conj (W x t)).im =
        c * (dir T timeDir W x t * conj (W x t)).re := by
      rw [mul_assoc (Complex.I * (c:ℂ)), mul_assoc]
      rw [Complex.I_mul_im]
      simp [Complex.mul_re]
    rw [hmul] at him
    dsimp [h,q,v]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hc.ne').mpr
    linarith only [him]
  have cW := slice_cont hW.1 ht
  have cW' : Continuous (fun x ↦ conj (W x t)) := Complex.conjLIE.continuous.comp cW
  have iW := energy_slice_integrable hW ht
  have iW' : Integrable (fun x ↦ ‖conj (W x t)‖^2) := by simpa using iW
  have ih : Integrable h :=
    Complex.imCLM.integrable_comp (product_integrable (slice_cont hF.1 ht) cW'
      (energy_slice_integrable hF ht) iW')
  have iq (i : Fin 3) : Integrable (q i) := by
    have hh := dir_sobolev hT _ (spaceDir_norm i).le (dir_sobolev hT _ (spaceDir_norm i).le hW)
    exact Complex.imCLM.integrable_comp (product_integrable (slice_cont hh.1 ht) cW'
      (energy_slice_integrable hh ht) iW')
  have heq : work (dir T timeDir W) W t = (2/c) * ∫ x, h x := by
    unfold work
    simp_rw [hw]
    rw [integral_const_mul, integral_sub ih (integrable_finsetSum Finset.univ fun i _ ↦ iq i),
      integral_finsetSum Finset.univ fun i _ ↦ iq i]
    simp only [q,v,spatial_work_zero hT hW _ ht, Finset.sum_const_zero, sub_zero]
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmaj (x : ℝ³) : h x ≤ ‖F x t‖*‖W x t‖ := by
    dsimp [h]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (by simp))
  refine (integral_mono ih (norm_product_integrable (slice_cont hF.1 ht) cW
    (energy_slice_integrable hF ht) iW) hmaj).trans ?_
  have hb := integral_mul_le_sqrt (slice_cont hF.1 ht).norm.aestronglyMeasurable
    cW.norm.aestronglyMeasurable
    (energy_slice_integrable hF ht) iW
  simpa [energy, Real.norm_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using hb

private theorem scalar_energy {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {F W : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) (hW : IsSlabSobolev T W)
    (he : IsSchrodingerSolution c T 0 0 F W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(energy W t) ≤ √(energy W 0) + c⁻¹ * ∫ s in 0..t, √(energy F s) := by
  let d := work (dir T timeDir W) W
  have hd := work_continuous hT (dir_sobolev hT timeDir timeDir_norm.le hW) hW
  have hE := energy_continuous hT hW
  have hB := (energy_continuous hT hF).sqrt.const_mul c⁻¹
  let B (s : ℝ) := c⁻¹ * √(energy F s)
  let d' (s : ℝ) := d (projIcc 0 T hT.le s)
  have hd' : Continuous d' := hd.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) (fun s ↦ (projIcc 0 T hT.le s).2)
  have heq (s : ℝ) (hs : s ∈ Icc 0 T) : energy W s = energy W 0 + ∫ r in 0..s, d' r := by
    have hh := energy_balance hT hW hs
    have hi : (∫ r in 0..s, d' r) = ∫ r in 0..s, d r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      exact congrArg d (congrArg Subtype.val (projIcc_of_mem hT.le (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans hs.2⟩)))
    rw [hi]
    linarith
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (energy W) (d s) s := by
    have hd_eq : d' s = d s := congrArg d (congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)))
    have hh := (intervalIntegral.integral_hasDerivAt_right (hd'.intervalIntegrable 0 s)
      hd'.stronglyMeasurable.stronglyMeasurableAtFilter hd'.continuousAt).const_add (energy W 0)
    rw [hd_eq] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact heq r (Ioo_subset_Icc_self hr)
  have hη (η : ℝ) (hη : 0 < η) :
      √(energy W t + η) - √(energy W 0 + η) ≤ ∫ s in 0..t, B s := by
    have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := fun s ↦
      d s / (2 * √(energy W s + η))) ht.1 ((hE.mono hs).add continuousOn_const).sqrt
      (fun s hs' ↦ ?_) ((hB.mono hs).integrableOn_compact isCompact_Icc) (fun s hs' ↦ ?_)
    · exact (((hderiv s ⟨hs'.1,hs'.2.trans_le ht.2⟩).add_const η).sqrt
        (ne_of_gt (by linarith [energy_nonneg W s]))).hasDerivWithinAt
    · have hpos : 0 < √(energy W s + η) := Real.sqrt_pos.2 (by linarith [energy_nonneg W s])
      apply (div_le_iff₀ (by positivity : 0 < 2 * √(energy W s + η))).mpr
      refine (scalar_work_bound hc hT hF hW he ⟨hs'.1.le,hs'.2.le.trans ht.2⟩).trans ?_
      dsimp [B]
      calc
        _ ≤ (2/c) * (√(energy F s) * √(energy W s + η)) := by gcongr; linarith
        _ = _ := by ring
  have hlim : Tendsto (fun η : ℝ ↦ √(energy W t + η) - √(energy W 0 + η))
      (𝓝[Ioi 0] 0) (𝓝 (√(energy W t) - √(energy W 0))) := by
    have hu : Continuous (fun η : ℝ ↦ √(energy W t + η) - √(energy W 0 + η)) :=
      (continuous_const.add continuous_id).sqrt.sub (continuous_const.add continuous_id).sqrt
    have hu' := hu.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
    unfold ContinuousWithinAt at hu'
    simpa only [add_zero] using hu'
  have hmem : ∀ᶠ η : ℝ in 𝓝[Ioi 0] 0, η ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have hle := le_of_tendsto hlim (hmem.mono fun η h ↦ hη η h)
  dsimp only [B] at hle
  rw [intervalIntegral.integral_const_mul] at hle
  exact sub_le_iff_le_add'.mp hle

end GPFilament.Schrodinger

end
