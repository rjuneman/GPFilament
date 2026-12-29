/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.ExteriorIntegral

/-! # Translation lifts in the moving tube -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament

open LiftGeometry Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "J" => ℝ × ℝ

/-- L8: the lift in the tube and outside, for periodic coefficients. -/
theorem lift_tube {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²} (ha : Periodic a B.L) :
    (∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) B.R, B.normalField t a (B.point t s y) = matchingCutoff (B.R / 4) y • B.normalVector t (a s) s ∧
      B.lift t a (B.point t s y) = ∑ j, (a s j : ℂ) * B.translation t j s y) ∧
      ∀ x, 15 / 64 * B.R ≤ B.dist t x → B.normalField t a x = 0 ∧ B.lift t a x = 0 :=
  lift_tube_aux H ht ha

/-- L8: the lift is smooth in space and time and has compact support. -/
theorem lift_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {a : ℝ → ℝ → ℝ²} (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 B.T)) (hp : ∀ t ∈ Icc 0 B.T, Periodic (a · t) B.L) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ B.normalField t (a · t) x) (univ ×ˢ Icc 0 B.T) ∧ IsSlabSobolev B.T (fun x t ↦ B.lift t (a · t) x) ∧
      ∃ r, ∀ t ∈ Icc 0 B.T, ∀ x, r ≤ ‖x‖ → B.normalField t (a · t) x = 0 :=
  lift_regular H ha hp

set_option maxHeartbeats 850000 in
/-- L8: the measurements are smooth and periodic along the filament, also in time, and give the symplectic pairing with a lift. -/
theorem symplectic_pairing {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev B.T h) :
    ContDiffOn ℝ ∞ (uncurry fun s t ↦ B.symplecticMoment t (h · t) s) (univ ×ˢ Icc 0 B.T) ∧ (∀ i j, ContDiffOn ℝ ∞ (uncurry fun s t ↦ B.liftGram t s i j) (univ ×ˢ Icc 0 B.T)) ∧
      ∀ t ∈ Icc 0 B.T, Periodic (B.symplecticMoment t (h · t)) B.L ∧ Periodic (B.liftGram t) B.L ∧ ∀ a : ℝ → ℝ², ContDiff ℝ ∞ a → Periodic a B.L →
        ∫ x, ⟪Complex.I * B.lift t a x, h x t⟫_ℝ = B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ⟪a s, B.symplecticMoment t (h · t) s⟫_ℝ := by
  let S := (univ : Set ℝ) ×ˢ Icc 0 B.T
  let D := closedBall (0:ℝ²) B.R
  let A (p : J × ℝ²) : Q × ℝ := ((p.1.1,p.2),p.1.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  have hm : MapsTo A (S ×ˢ D) (univ ×ˢ Icc 0 B.T) := fun _ h ↦ ⟨mem_univ _,h.1.2⟩
  have harea := (area_smooth H).comp hA.contDiffOn hm
  have htr (j : Fin 2) := (translation_smooth H j).comp hA.contDiffOn hm
  let V (p : J × ℝ²) := (pt B (A p),p.1.2)
  have hV : ContDiffOn ℝ ∞ V (S ×ˢ D) :=
    ((point_smooth H).comp hA.contDiffOn hm).prodMk contDiffOn_fst.snd
  have hH := hh.1.comp hV (show MapsTo V (S ×ˢ D) (univ ×ˢ Icc 0 B.T) from
    fun _ h ↦ ⟨mem_univ _,h.1.2⟩)
  let F (i : Fin 2) (p : J) (y : ℝ²) :=
    B.area p.2 p.1 y * ⟪Complex.I * B.translation p.2 i p.1 y,h (B.point p.2 p.1 y) p.2⟫_ℝ
  have hF (i : Fin 2) : ContDiffOn ℝ ∞ (uncurry (F i)) (S ×ˢ D) :=
    harea.mul ((contDiffOn_const.mul (htr i)).inner ℝ hH)
  have hR := radius_pos H
  have hT := H.positive.2.1
  refine ⟨?_,?_,?_⟩
  · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    exact contDiffOn_pi.mpr fun i ↦ integrate_disc hT hR (hF i)
  · intro i j
    exact integrate_disc hT hR (harea.mul ((contDiffOn_const.mul (htr i)).inner ℝ (htr j)))
  intro t ht
  have hρ := large_tube H ht
  have hpp (s : ℝ) (y : ℝ²) : B.point t (s+B.L) y = B.point t s y := tubePoint_periodic hρ y s
  refine ⟨?_,?_,?_⟩
  · intro s
    ext i
    change (∫ y in ball 0 B.R, F i (s+B.L,t) y) = ∫ y in ball 0 B.R, F i (s,t) y
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [F,area_periodic H ht y s,translation_periodic H ht i y s,hpp s y]
  · intro s
    ext i j
    unfold FilamentData.liftGram
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [area_periodic H ht y s,translation_periodic H ht i y s,translation_periodic H ht j y s]
  · intro a ha hpa
    let l (x : ℝ³) := ⟪Complex.I * B.lift t a x,h x t⟫_ℝ
    have hl : Continuous l := by
      have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
        (ha.comp contDiff_fst).contDiffOn
      have Hs := (lift_regular H ha' (fun _ _ ↦ hpa)).2.1.1
      have hls : Continuous (B.lift t a) :=
        Hs.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun x ↦ ⟨mem_univ _,ht⟩)
      have hhs : Continuous (h · t) :=
        hh.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun x ↦ ⟨mem_univ _,ht⟩)
      exact (continuous_const.mul hls).inner hhs
    have hz (x : ℝ³) (hx : x ∉ {x | axisDist (B.curve t) x < B.R}) : l x = 0 := by
      have hx' : B.R ≤ B.dist t x := le_of_not_gt hx
      simp [l,((lift_tube_aux H ht hpa).2 x (by linarith)).2]
    let lam := speed B.γ t / B.ε
    let jac (p : Q) := tubeJacobian lam (B.curve t) (B.e₁ · t) (B.e₂ · t) p
    have hi : IntegrableOn (fun p ↦ jac p * l (B.point t p.1 p.2)) (Ico 0 B.L ×ˢ ball 0 B.R) :=
      (((tubeJacobian_continuous hρ.framed).mul
          (hl.comp (tubePoint_smooth hρ.framed).continuous)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
    calc
      _ = ∫ x in {x | axisDist (B.curve t) x < B.R}, l x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ = ∫ s in Ico 0 B.L, ∫ y in ball 0 B.R, jac (s,y) * l (B.point t s y) :=
        integral_tube_nested hρ hR (by linarith) hi
      _ = _ := by
        rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le H.positive.1.le,
          ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s hs
        have hj (y : ℝ²) : jac (s,y) = B.ε⁻¹ * B.area t s y := by
          unfold jac tubeJacobian FilamentData.area lam
          ring
        simp_rw [hj,mul_assoc]
        rw [integral_const_mul]
        congr 1
        have hpoint (y : ℝ²) (hy : y ∈ ball 0 B.R) :
            B.area t s y * l (B.point t s y) = ∑ i, a s i * F i (s,t) y := by
          unfold l F
          rw [((lift_tube_aux H ht hpa).1 s y hy).2,Fin.sum_univ_two,Fin.sum_univ_two,mul_add,inner_add_left]
          have hm (r : ℝ) (z : ℂ) : Complex.I * ((r : ℂ) * z) = r • (Complex.I*z) := by
            rw [Algebra.smul_def]
            change Complex.I * ((r : ℂ) * z) = (r : ℂ) * (Complex.I*z)
            ring
          simp only [hm,real_inner_smul_left]
          ring
        rw [setIntegral_congr_fun measurableSet_ball hpoint]
        have hFi (i : Fin 2) : IntegrableOn (fun y ↦ a s i * F i (s,t) y) (ball 0 B.R) := by
          have hm : MapsTo (fun y : ℝ² ↦ ((s,t),y)) D (S ×ˢ D) :=
            fun y hy ↦ ⟨⟨mem_univ _,ht⟩,hy⟩
          exact ((((hF i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm).const_mul
            (a s i)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
        simp_rw [Fin.sum_univ_two]
        rw [integral_add (hFi 0) (hFi 1),integral_const_mul,integral_const_mul]
        simp only [FilamentData.symplecticMoment,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,F]

end GPFilament

end
