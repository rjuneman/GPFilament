/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Evolution
public import GPFilament.Analysis.RoughFourier
import all GPFilament.Analysis.Evolution

/-! # Mild Schrödinger solutions with Sobolev forcing -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ³)

/-- Duhamel's formula for `i c Φ_t + ΔΦ + a Φ + b Φ̄ = F` with `Φ(0) = 0`. -/
def IsMildSolution (c T : ℝ) (a b : ℝ³ → ℝ → ℂ) (F Φ : ℝ → H^{1}(ℝ³)) : Prop :=
  ∀ t ∈ Icc 0 T, sobolevToL2 (Φ t) = ∫ s in 0..t, schrodingerFlow c (t - s) ((Complex.I / c : ℂ) •
    (mulL2 (a · s) (sobolevToL2 (Φ s)) + mulL2 (b · s) (star (sobolevToL2 (Φ s))) - sobolevToL2 (F s)))

namespace Rough

set_option maxHeartbeats 1800000

variable {T : ℝ}

theorem symbol_bound {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Icc 0 T → ‖a x t‖ ≤ C := by
  obtain ⟨C,hC⟩ := ha.2 0
  exact ⟨max C 0, le_max_right _ _, fun x t ht ↦
    (hC x t ht).trans' norm_iteratedFDerivWithin_zero.ge |>.trans (le_max_left _ _)⟩

theorem continuous_space_symbol {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (a · t) :=
  ha.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    (fun x ↦ show (x,t) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)

theorem continuous_time_symbol {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a)
    (x : ℝ³) : Continuous (fun t : Icc 0 T ↦ a x t) :=
  ha.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
    (fun t ↦ show (x,(t:ℝ)) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T from ⟨mem_univ _,t.2⟩)

theorem continuous_slab_mul {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a) :
    Continuous (fun p : Icc 0 T × L² ↦ mulL2 (a · p.1) p.2) := by
  obtain ⟨C,hC,hb⟩ := symbol_bound ha
  have hm (t : Icc 0 T) := (continuous_space_symbol ha t.2).aestronglyMeasurable
    (μ := (volume : Measure ℝ³))
  have hb' (t : Icc 0 T) := ae_of_all (volume : Measure ℝ³) fun x ↦ hb x t t.2
  let L (t : Icc 0 T) := mulL2CLM (hm t) hC (hb' t)
  change Continuous (fun p : Icc 0 T × L² ↦ L p.1 p.2)
  apply continuous_family_apply (C := C) (fun t ↦ norm_mulL2_le (hm t) hC (hb' t))
  intro u
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  change Tendsto (fun s : Icc 0 T ↦ mulL2 (a · s) u) (𝓝 t) (𝓝 (mulL2 (a · t) u))
  exact tendsto_mulL2 hC hm (hm t) (fun s x ↦ hb x s s.2) (fun x ↦ hb x t t.2)
    (fun x ↦ (continuous_time_symbol ha x).continuousAt) u

theorem continuousOn_mul_slab {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a) {u : ℝ → L²}
    (hu : ContinuousOn u (Icc 0 T)) : ContinuousOn (fun s ↦ mulL2 (a · s) (u s)) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict] at hu ⊢
  exact (continuous_slab_mul ha).comp (continuous_id.prodMk hu)

theorem integrable_flow_comp {μ : Measure ℝ} {H : ℝ → L²}
    (hi : Integrable H μ) (c t : ℝ) :
    Integrable (fun s ↦ schrodingerFlow c (t-s) (H s)) μ := by
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ t-s) μ :=
    (continuous_const.sub continuous_id).aestronglyMeasurable
  have hp : AEStronglyMeasurable (fun s : ℝ ↦ (t-s,H s)) μ :=
    hm.prodMk hi.aestronglyMeasurable
  have hflow := (continuous_flow_apply c).comp_aestronglyMeasurable hp
  exact hi.norm.mono' hflow (ae_of_all _ fun s ↦ (norm_flow c (t-s) (H s)).le)

theorem intervalIntegrable_L2_expr {c : ℝ} {a b : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a)
    (hb : IsSlabBounded T b) {F Φ : ℝ → H^{1}(ℝ³)}
    (hF : IntervalIntegrable F volume 0 T) (hΦ : ContinuousOn Φ (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ schrodingerFlow c (t - s) ((Complex.I / c : ℂ) •
    (mulL2 (a · s) (sobolevToL2 (Φ s)) + mulL2 (b · s) (star (sobolevToL2 (Φ s))) - sobolevToL2 (F s)))) volume 0 t := by
  let U (s : ℝ) := mulL2 (a · s) (sobolevToL2 (Φ s)) + mulL2 (b · s) (star (sobolevToL2 (Φ s)))
  have hU : ContinuousOn U (Icc 0 T) := by
    have hV : ContinuousOn (sobolevToL2 ∘ Φ) (Icc 0 T) := by
      have he : sobolevToL2 ∘ Φ = sobolevIncl ∘ Φ := funext fun s ↦ (sobolevIncl_apply (Φ s)).symm
      rw [he]
      exact sobolevIncl.continuous.comp_continuousOn hΦ
    exact (continuousOn_mul_slab ha hV).add (continuousOn_mul_slab hb
      (continuous_star_L2.comp_continuousOn hV))
  have hUt : IntervalIntegrable U volume 0 t := (hU.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hFt : IntervalIntegrable F volume 0 t := hF.mono_set (by
    simp only [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2)
  have hGF : IntervalIntegrable (fun s ↦ sobolevToL2 (F s)) volume 0 t := by
    constructor
    · simpa only [IntegrableOn,Function.comp_apply,sobolevIncl_apply] using sobolevIncl.integrable_comp hFt.1
    · simpa only [IntegrableOn,Function.comp_apply,sobolevIncl_apply] using sobolevIncl.integrable_comp hFt.2
  have hG := (hUt.sub hGF).fun_smul (Complex.I / c)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hG ⊢
  unfold IntegrableOn at hG ⊢
  exact integrable_flow_comp (H := fun s ↦ (Complex.I / c : ℂ) • (U s - sobolevToL2 (F s))) hG c t

theorem mild_unique {c : ℝ} (hT : 0 < T) {a b : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) {F Φ Ψ : ℝ → H^{1}(ℝ³)}
    (hF : IntervalIntegrable F volume 0 T)
    (hΦ : ContinuousOn Φ (Icc 0 T)) (hΨ : ContinuousOn Ψ (Icc 0 T))
    (hsolΦ : IsMildSolution c T a b F Φ) (hsolΨ : IsMildSolution c T a b F Ψ) :
    EqOn Ψ Φ (Icc 0 T) := by
  obtain ⟨A,hA,hAB⟩ := symbol_bound ha
  obtain ⟨B,hB,hBB⟩ := symbol_bound hb
  let U (s : ℝ) := sobolevToL2 (Ψ s) - sobolevToL2 (Φ s)
  let G (t s : ℝ) := schrodingerFlow c (t-s) ((Complex.I / c : ℂ) •
    (mulL2 (a · s) (U s) + mulL2 (b · s) (star (U s))))
  let C := ‖(Complex.I / c : ℂ)‖ * (A+B)
  have hc : Continuous sobolevToL2 := by
    have he : sobolevToL2 = sobolevIncl := funext fun f ↦ (sobolevIncl_apply f).symm
    rw [he]
    exact sobolevIncl.continuous
  have hU : ContinuousOn U (Icc 0 T) :=
    (hc.comp_continuousOn hΨ).sub (hc.comp_continuousOn hΦ)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : U t = ∫ s in 0..t, G t s := by
    dsimp only [U] at ⊢
    rw [hsolΨ t ht, hsolΦ t ht, ← intervalIntegral.integral_sub
      (intervalIntegrable_L2_expr ha hb hF hΨ ht) (intervalIntegrable_L2_expr ha hb hF hΦ ht)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have hma := (continuous_space_symbol ha hs').aestronglyMeasurable (μ := (volume : Measure ℝ³))
    have hmb := (continuous_space_symbol hb hs').aestronglyMeasurable (μ := (volume : Measure ℝ³))
    let P := mulL2CLM hma hA (ae_of_all _ fun x ↦ hAB x s hs')
    let Q := mulL2CLM hmb hB (ae_of_all _ fun x ↦ hBB x s hs')
    simp only [← flowCLM_apply, G, ← map_sub, ← smul_sub, U, star_sub_L2]
    congr 2
    change P _ + Q _ - _ - (P _ + Q _ - _) = P (_ - _) + Q (_ - _)
    rw [map_sub,map_sub]
    abel
  have hbound (t s : ℝ) (hs : s ∈ Icc 0 T) : ‖G t s‖ ≤ C * ‖U s‖ := by
    have hma := (continuous_space_symbol ha hs).aestronglyMeasurable (μ := (volume : Measure ℝ³))
    have hmb := (continuous_space_symbol hb hs).aestronglyMeasurable (μ := (volume : Measure ℝ³))
    dsimp only [G,C]
    rw [norm_flow,norm_smul, mul_assoc, add_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add
      (norm_mulL2_le hma hA (ae_of_all _ fun x ↦ hAB x s hs) _) ?_)
    rw [← norm_star_L2 (U s)]
    exact norm_mulL2_le hmb hB (ae_of_all _ fun x ↦ hBB x s hs) _
  have hz : ∀ t ∈ Icc 0 T, ‖U t‖ = 0 := by
    apply energy_volterra_zero hT hU.norm (fun _ _ ↦ norm_nonneg _)
    intro t ht
    rw [he t ht, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1
      (ae_of_all _ fun s hs ↦ hbound t s ⟨hs.1.le,hs.2.trans ht.2⟩)
      (((hU.norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1).const_mul C)
  intro t ht
  apply sobolevToL2_injective
  exact sub_eq_zero.mp (norm_eq_zero.mp (hz t ht))

end Rough

end GPFilament

end
