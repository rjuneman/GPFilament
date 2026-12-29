/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.LiftStaticExteriorTime
import GPFilament.Linear.LiftStaticCoreTime
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalTransition
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.LiftTube

/-! # Normal-disc estimates for the time derivative of the lift -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.LiftTime

open LiftSize LiftStatic Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def basisRate (B : FilamentData) (t : ℝ) (i : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  materialLift B (fun _ ↦ en i) t (B.point t s y)

theorem materialLift_sum {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    materialLift B a t (B.point t s y) = ∑ j, (a s j : ℂ) * basisRate B t j s y := by
  let S := Icc 0 B.T
  let f (a : ℝ → ℝ²) (τ : ℝ) := B.lift τ a (B.point τ s y)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hB (i : Fin 2) : Periodic (fun _ : ℝ ↦ en i) B.L := fun _ ↦ rfl
  have hr {b : ℝ → ℝ²} (hb : ContDiff ℝ ∞ b) (hper : Periodic b B.L) :=
    (lift_smooth H.toIsMovingTube
      (show ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ b s) (univ ×ˢ Icc 0 B.T) from
        (hb.comp contDiff_fst).contDiffOn) (fun _ _ ↦ hper)).2.1.1
  have hb (τ : ℝ) (hτ : τ ∈ S) (i : Fin 2) :
      f (fun _ ↦ en i) τ = B.translation τ i s y := by
    rw [show f (fun _ ↦ en i) τ = B.lift τ (fun _ ↦ en i) (B.point τ s y) from rfl,
      ((lift_tube H.toIsMovingTube hτ (hB i)).1 s y hy).2,Fin.sum_univ_two]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hsum (τ : ℝ) (hτ : τ ∈ S) :
      f a τ = (a s 0 : ℂ) * f (fun _ ↦ en 0) τ + (a s 1 : ℂ) * f (fun _ ↦ en 1) τ := by
    rw [hb τ hτ 0,hb τ hτ 1]
    exact (((lift_tube H.toIsMovingTube hτ hp).1 s y hy).2.trans (Fin.sum_univ_two _))
  have hd (i : Fin 2) : DifferentiableWithinAt ℝ (f (fun _ ↦ en i)) S t := by
    let g (τ : ℝ) := (B.point τ s y,τ)
    have hg : HasDerivWithinAt g (B.Y (B.point t s y) t,1) S t :=
      (H.material t ht s y hy).1.prodMk (hasDerivWithinAt_id t S)
    exact ((hr contDiff_const (hB i) (g t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).comp
      t hg.differentiableWithinAt (fun _ hτ ↦ ⟨mem_univ _,hτ⟩)
  have htD : derivWithin (f a) S t =
      (a s 0 : ℂ) * derivWithin (f (fun _ ↦ en 0)) S t +
        (a s 1 : ℂ) * derivWithin (f (fun _ ↦ en 1)) S t := by
    rw [derivWithin_congr hsum (hsum t ht)]
    exact (((hd 0).hasDerivWithinAt.const_mul _).add ((hd 1).hasDerivWithinAt.const_mul _)).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  simp only [basisRate,materialLift]
  rw [Fin.sum_univ_two,movingDeriv_tube H (hr ha hp) s hy,
    movingDeriv_tube H (hr contDiff_const (hB 0)) s hy,
    movingDeriv_tube H (hr contDiff_const (hB 1)) s hy]
  change derivWithin (f a) S t + _ * f a t - _ * f a t =
    (a s 0 : ℂ) * (derivWithin (f (fun _ ↦ en 0)) S t + _ * f (fun _ ↦ en 0) t - _ * f (fun _ ↦ en 0) t) +
    (a s 1 : ℂ) * (derivWithin (f (fun _ ↦ en 1)) S t + _ * f (fun _ ↦ en 1) t - _ * f (fun _ ↦ en 1) t)
  rw [htD,hsum t ht]
  ring

theorem basisRate_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t →
      B.d ≤ 1 → B.ε ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ s i y, y ∈ ball (0 : ℝ²) B.R →
        ‖basisRate B t i s y‖ ≤ C * (max 1 ‖y‖)⁻¹ ∧
        (2 * B.r₁ ≤ ‖y‖ →
          let V := B.V (B.point t s y) t
          let G := Complex.I * (B.c : ℂ) * basisRate B t i s y
          |⟪Complex.I * V,G⟫_ℝ| ≤ C * B.c * ‖y‖⁻¹ ^ 2 ∧
            |⟪V,G⟫_ℝ| ≤ C * B.c * ‖y‖⁻¹) := by
  obtain ⟨A,hA,hcore⟩ := core_material_bound hw K
  obtain ⟨D,hD,hext⟩ := exterior_material_components hw K P
  let C := A * max 1 (2 * K) + D + 4 * D / w 1
  have hw₁ := hw.pos one_pos
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he hm hs s i y hy
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hr := H.scales.2.2.2.2.2.1
  have hk := H.scales.2.2.2.2.2.2.1
  have he₀ := H.scales.2.2.2.1
  have hL : 0 < |Real.log B.ε| := by
    have hh : B.ε < 1 := lt_of_le_of_ne he (by
      intro h; rw [h,Real.one_rpow] at hm; norm_num at hm)
    exact abs_pos.mpr (Real.log_neg he₀ hh).ne
  have hc : 0 < B.c := mul_pos (sq_pos_of_pos he₀) hL
  have hAC : A * max 1 (2 * K) ≤ C := by
    dsimp only [C]
    exact le_trans (le_add_of_nonneg_right hD) (le_add_of_nonneg_right (by positivity))
  have hDC : D ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hA (zero_le_one.trans (le_max_left 1 (2*K))),
      div_nonneg (by positivity : 0 ≤ 4 * D) hw₁.le]
  have hb (hr' : B.r₁ ≤ ‖y‖) := hext H hd he s i y hr' hy
  constructor
  · by_cases h : ‖y‖ ≤ 2 * B.r₁
    · have hp : 0 < max (1 : ℝ) ‖y‖ := zero_lt_one.trans_le (le_max_left _ _)
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hp).mpr
      exact (mul_le_mul (hcore H hs s i y h) (max_le_max le_rfl (by linarith))
        hp.le hA).trans hAC
    · have hr' : B.r₁ ≤ ‖y‖ := by linarith [le_of_not_ge h]
      have hOne := hr.trans hr'
      have hpos := zero_lt_one.trans_le hOne
      let x := B.point t s y
      let V := B.V x t
      let Z := Complex.I * (B.c : ℂ) * basisRate B t i s y
      have hy' := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
      have hV : w 1 / 2 ≤ ‖V‖ := by
        rw [show ‖V‖ = ‖B.v s y t‖ from Regional.norm_V_point Hs s hy']
        exact (div_le_div_of_nonneg_right
          (hw.toGL.strictMonoOn.monotoneOn (show (1 : ℝ) ∈ Ici 0 from zero_le_one) hpos.le hOne) (by norm_num)).trans
            (Regional.modulus_bounds Hs hw hm s hy' hr').1
      have hrot (V Z : ℂ) : ‖V‖ * ‖Z‖ ≤ |⟪V,Z⟫_ℝ| + |⟪Complex.I * V,Z⟫_ℝ| := by
        rw [← Complex.norm_conj V, ← norm_mul]
        simpa [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,mul_comm,add_comm,sub_eq_add_neg] using
          Complex.norm_le_abs_re_add_abs_im (star V * Z)
      obtain ⟨hP,hQ⟩ := hb hr'
      have hZ : ‖Z‖ = B.c * ‖basisRate B t i s y‖ := by
        simp [Z,Real.norm_eq_abs,abs_of_pos hc]
      have hpair := (hrot V Z).trans (add_le_add hQ hP)
      rw [hZ] at hpair
      have hsum : D * B.c / ‖y‖ + D * B.c / ‖y‖ ^ 2 ≤ (2 * D * B.c) / ‖y‖ := by
        rw [show 2 * D * B.c  = D * B.c + D * B.c by ring, add_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hpos (by nlinarith))
      have hlow := (mul_le_mul_of_nonneg_right hV (show 0 ≤ B.c * ‖basisRate B t i s y‖ by positivity)).trans
        (hpair.trans hsum)
      rw [max_eq_right hOne,← div_eq_mul_inv]
      apply (le_div_iff₀ hpos).mpr
      have hlow' := (le_div_iff₀ hpos).mp hlow
      have hb₁ : ‖basisRate B t i s y‖ * ‖y‖ ≤ 4 * D / w 1 := by
        apply (le_div_iff₀ hw₁).mpr
        apply le_of_mul_le_mul_left _ hc
        nlinarith only [hlow']
      exact hb₁.trans (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg hA (zero_le_one.trans (le_max_left 1 (2 * K)))) hD))
  · intro hy₀
    obtain ⟨hP,hQ⟩ := hb (by linarith)
    change |⟪Complex.I * _,_⟫_ℝ| ≤ _ ∧ |⟪_,_⟫_ℝ| ≤ _
    simp only [inv_pow,← div_eq_mul_inv]
    exact ⟨hP.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hc.le) (sq_nonneg _)),
      hQ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hc.le) (norm_nonneg _))⟩

end GPFilament.LiftTime

end
