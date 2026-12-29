/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyTransversePointwise
public import GPFilament.Linear.LiftEnergyDisc
import GPFilament.Linear.LiftGramIntegral
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftTube

/-! # The transverse energy of the lifts -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem lift_transverse_density_integral {w : ℝ → ℝ} {R C A : ℝ}
    (hR : 1 ≤ R) (_hC : 0 ≤ C) (_hA : 0 ≤ A) {z : ℝ² → ℂ}
    (h : ∀ y ∈ ball (0 : ℝ²) R,
      ‖z y‖ ≤ C * A * energyRadiusWeight y ∧
      ‖fderiv ℝ z y‖ ≤ C * A * energyRadiusWeight y ^ 2 ∧
      |⟪GLSolvability.vortex w y,z y⟫_ℝ| ≤ C * A * energyRadiusWeight y ^ 2) :
    (∫ y in ball 0 R, planarGradSq z y + 2 * ⟪vortex w y,z y⟫_ℝ ^ 2) ≤
      (3 * Real.pi) * (4 * C ^ 2 * A ^ 2) := by
  refine (le_abs_self _).trans (gram_integral_le_envelope hR (by positivity) ?_)
  intro y hy
  obtain ⟨_,hgrad,hamp⟩ := h y hy
  have hW (j : Fin 2) : ‖fderiv ℝ z y (EuclideanSpace.single j 1)‖ ≤ C * A * energyRadiusWeight y ^ 2 := by
    have hu : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ²)‖ = 1 := by simp
    simpa only [hu,mul_one] using ((fderiv ℝ z y).le_opNorm (EuclideanSpace.single j 1)).trans
      (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))
  have happ (j : Fin 2) : ‖fderiv ℝ z y (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (C * A * energyRadiusWeight y ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW j) _
  have hamp' : ⟪vortex w y,z y⟫_ℝ ^ 2 ≤ (C * A * energyRadiusWeight y ^ 2) ^ 2 := by
    rw [← sq_abs, vortex_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) hamp _
  simp only [planarGradSq,Fin.sum_univ_two]
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (C * A * energyRadiusWeight y ^ 2) ^ 2 + (C * A * energyRadiusWeight y ^ 2) ^ 2 +
        2 * (C * A * energyRadiusWeight y ^ 2) ^ 2 :=
      add_le_add (add_le_add (happ 0) (happ 1)) (mul_le_mul_of_nonneg_left hamp' (by norm_num))
    _ = (4 * C ^ 2 * A ^ 2) * (energyRadiusWeight y ^ 3 * energyRadiusWeight y) := by ring
    _ ≤ _ := by
      change _ ≤ (4 * C ^ 2 * A ^ 2) * energyRadiusWeight y ^ 3
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg (energy_weight_nonneg y) _) (energy_weight_le_one y))
        (by positivity)

theorem lift_core_moment_integral {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {R A : ℝ}, 1 ≤ R → 0 ≤ A → ∀ {z : ℝ² → ℂ},
      (∀ y ∈ ball (0 : ℝ²) R, ‖z y‖ ≤ A * energyRadiusWeight y) →
      ∀ j, |cutoffMoment w (fun r ↦ max 0 (1 - r)) R z j| ≤ C * A := by
  obtain ⟨B,hB,hBw⟩ := lift_vortex_fderiv_le hw
  refine ⟨(3 * Real.pi) * B,by positivity,?_⟩
  intro R A hR hA z hz j
  unfold cutoffMoment
  refine (gram_integral_le_envelope hR (mul_nonneg hB hA) (fun y hy ↦ ?_)).trans_eq (by ring)
  dsimp only
  by_cases hr : 1 ≤ ‖y‖
  · rw [max_eq_left (sub_nonpos.mpr hr),zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg hB hA) (by change 0 ≤ energyRadiusWeight y ^ 3; positivity [energy_weight_nonneg y])
  · have hr' := le_of_not_ge hr
    have hω : energyRadiusWeight y = 1 := by rw [energyRadiusWeight,max_eq_left hr',inv_one]
    have hχ : |max 0 (1 - ‖y‖)| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (norm_nonneg _))
    let u := EuclideanSpace.single j (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    have hD : ‖fderiv ℝ (vortex w) y u‖ ≤ B := by
      rw [vortex_eq]
      simpa only [hu,mul_one,max_eq_left hr',inv_one] using
        ((fderiv ℝ (GLSolvability.vortex w) y).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hBw y) (norm_nonneg _))
    rw [abs_mul]
    change _ ≤ (B * A) * energyRadiusWeight y ^ 3
    rw [hω,one_pow,mul_one]
    have hza : ‖z y‖ ≤ A := by simpa only [hω,mul_one] using hz y hy
    exact (mul_le_mul hχ ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hD hza (norm_nonneg _) hB)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

set_option maxHeartbeats 850000 in
theorem lift_transverse_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∃ R₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → R₀ ≤ B.R →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        B.transverseEnergy t w (B.lift t a) ≤ C * B.coeffSq a := by
  obtain ⟨A,hA,hpt⟩ := lift_transverse_pointwise hw K P
  obtain ⟨B,hB,hm⟩ := lift_core_moment_integral hw
  obtain ⟨κ,hκ,D,R₁,hR₁,hD⟩ := splitEnergy_le_lift_density hw
  obtain ⟨R₂,hR₂,hI⟩ := Regional.splitEnergy_integrable hw
  let C := (3 * Real.pi * (4 * A ^ 2) + max D 0 * (2 * (B * A) ^ 2)) / κ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,max 1 (max R₁ R₂),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro F μ t H hd he hs he' hR a ha hp
  have hR₀ : 1 ≤ F.R := (le_max_left _ _).trans hR
  have hR₁' : R₁ ≤ F.R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR₂' : R₂ ≤ F.R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRpos := zero_lt_one.trans_le hR₀
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have hl := lift_contDiff_slice H.toIsMovingTube ht ha hp
  obtain ⟨Z,hZ,hZe⟩ := Regional.extend_reduced hstat hw he' hl
  have hpoint (s : ℝ) : splitEnergy w F.R (F.reduced t w (F.lift t a) s) ≤ C * ‖a s‖ ^ 2 := by
    let z := F.reduced t w (F.lift t a) s
    have hz : ContDiffOn ℝ 1 z (ball (0 : ℝ²) (2 * F.R)) := by
      let S : ℝ² → ℝ × ℝ² := fun y ↦ (s,y)
      have hS : ContDiff ℝ ∞ S := contDiff_const.prodMk contDiff_id
      have hmS : MapsTo S (ball (0 : ℝ²) (2 * F.R)) (Regional.U F) :=
        fun y hy ↦ ⟨mem_univ _,by simpa only [Regional.radius,LiftGeometry.radius_eq] using hy⟩
      change ContDiffOn ℝ 1 ((fun p : ℝ × ℝ² ↦ F.reduced t w (F.lift t a) p.1 p.2) ∘ S) _
      exact ((Regional.reduced_smooth hstat hw he' hl).comp hS.contDiffOn hmS).of_le (by simp)
    have hball : closedBall (0 : ℝ²) F.R ⊆ ball 0 (2 * F.R) := closedBall_subset_ball (by linarith)
    have hp' := hpt H hd he hs ha hp s
    have hden := lift_transverse_density_integral hR₀ hA (norm_nonneg (a s)) hp'
    have hmom (j : Fin 2) := hm hR₀ (mul_nonneg hA (norm_nonneg (a s)))
      (z := z) (fun y hy ↦ (hp' y hy).1) j
    have hmoms : (∑ j, cutoffMoment w (fun r ↦ max 0 (1 - r)) F.R z j ^ 2) ≤
        2 * (B * A) ^ 2 * ‖a s‖ ^ 2 := by
      rw [Fin.sum_univ_two,← sq_abs (cutoffMoment _ _ _ _ 0),← sq_abs (cutoffMoment _ _ _ _ 1)]
      exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hmom 0) 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hmom 1) 2)).trans_eq (by ring)
    unfold C
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hκ).2
    rw [mul_comm _ κ]
    refine (hD F.R hR₁' isOpen_ball hball hz).trans ?_
    calc
      _ ≤ (3 * Real.pi) * (4 * A ^ 2 * ‖a s‖ ^ 2) +
          max D 0 * (2 * (B * A) ^ 2 * ‖a s‖ ^ 2) := by
        refine add_le_add hden ?_
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hmoms (le_max_right _ _))
      _ = _ := by ring
  have hint : IntervalIntegrable (fun s ↦ splitEnergy w F.R (F.reduced t w (F.lift t a) s)) volume 0 F.L := by
    have hh := hI hR₂' hZ F.L H.scales.1.le
    have hg : (fun s ↦ splitEnergy w F.R (fun y ↦ Z (s,y))) =
        fun s ↦ splitEnergy w F.R (F.reduced t w (F.lift t a) s) :=
      funext fun s ↦ DiscPhase.splitEnergy_agree hRpos (hZe s)
    rwa [hg] at hh
  rw [lift_transverseEnergy_eq_disc H.toIsMovingTube ht hp]
  unfold FilamentData.coeffSq
  calc
    _ ≤ F.ε⁻¹ * ∫ s in (0 : ℝ)..F.L, C * ‖a s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on H.scales.1.le hint
        (((ha.continuous.norm.pow 2).const_mul C).intervalIntegrable 0 F.L) (fun s _ ↦ hpoint s))
        (inv_nonneg.mpr H.toIsMovingTube.positive.2.2.1.le)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

end GPFilament.LiftSize

end
