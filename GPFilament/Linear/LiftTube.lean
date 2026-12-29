/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
public import GPFilament.Linear.ExteriorGeometry

/-! # Evaluation and support of the lift in tube coordinates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace BigOperators

namespace GPFilament

open Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace LiftGeometry

theorem radius_pos {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) : 0 < B.R :=
  div_pos (mul_pos (by norm_num) H.positive.2.2.2) H.positive.2.2.1

theorem radius_eq (B : FilamentData) : 8*B.d/B.ε = 2*B.R := by
  unfold FilamentData.R
  ring

theorem large_tube {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ}
    (ht : t ∈ Icc 0 B.T) :
    IsControlledTube K B.L (2*B.R) (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) :=
  radius_eq B ▸ H.tubes t ht

theorem normal_periodic {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ}
    (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²} (ha : Periodic a B.L) :
    Periodic (fun s ↦ B.normalVector t (a s) s) B.L := by
  intro s
  change a (s+B.L) 0 • B.e₁ (s+B.L) t + a (s+B.L) 1 • B.e₂ (s+B.L) t = _
  rw [ha s]
  rw [show B.e₁ (s+B.L) t = B.e₁ s t from (H.tubes t ht).periodic.2.1 s,
    show B.e₂ (s+B.L) t = B.e₂ s t from (H.tubes t ht).periodic.2.2 s]
  rfl

end LiftGeometry

open LiftGeometry

/-- L8: the lift in the tube and outside, for periodic coefficients. -/
theorem lift_tube_aux {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²} (ha : Periodic a B.L) :
    (∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) B.R, B.normalField t a (B.point t s y) = matchingCutoff (B.R / 4) y • B.normalVector t (a s) s ∧
      B.lift t a (B.point t s y) = ∑ j, (a s j : ℂ) * B.translation t j s y) ∧
      ∀ x, 15 / 64 * B.R ≤ B.dist t x → B.normalField t a x = 0 ∧ B.lift t a x = 0 := by
  classical
  have hR := radius_pos H
  have hρ := large_tube H ht
  have hdist (s : ℝ) (y : ℝ²) (hy : ‖y‖ < 2*B.R) : B.dist t (B.point t s y) = ‖y‖ :=
    axisDist_tubePoint hρ s hy
  have hout (x : ℝ³) (hx : 15/64*B.R ≤ B.dist t x) : B.normalField t a x = 0 := by
    unfold FilamentData.normalField
    split
    · rename_i h
      have hy := mem_ball_zero_iff.mp h.choose_spec.1
      have HH := hdist h.choose.1 h.choose.2 (by linarith)
      rw [h.choose_spec.2] at HH
      rw [Matching.cutoff_zero (by positivity : 0 < B.R/4) (by linarith),zero_smul]
    · rfl
  refine ⟨?_,fun x hx ↦ ⟨hout x hx,by simp [FilamentData.lift,hout x hx]⟩⟩
  intro s y hy
  have hyr := mem_ball_zero_iff.mp hy
  have hvalue : B.normalField t a (B.point t s y) =
      matchingCutoff (B.R/4) y • B.normalVector t (a s) s := by
    by_cases h : ‖y‖ < B.R/4
    · unfold FilamentData.normalField
      rw [dite_eq_left (show ∃ p : ℝ × ℝ², p.2 ∈ ball 0 (B.R/4) ∧ B.point t p.1 p.2 = B.point t s y from
        ⟨(s,y),mem_ball_zero_iff.mpr h,rfl⟩)]
      let h₀ : ∃ p : ℝ × ℝ², p.2 ∈ ball 0 (B.R/4) ∧ B.point t p.1 p.2 = B.point t s y :=
        ⟨(s,y),mem_ball_zero_iff.mpr h,rfl⟩
      change matchingCutoff (B.R/4) h₀.choose.2 • B.normalVector t (a h₀.choose.1) h₀.choose.1 = _
      let F (z : ℝ²) (s : ℝ) := (B.point t s z,B.normalVector t (a s) s)
      have hF (z : ℝ²) : Periodic (F z) B.L := fun u ↦
        Prod.ext (tubePoint_periodic hρ z u) (normal_periodic H ht ha u)
      obtain ⟨u,hu,heu⟩ := (hF y).exists_mem_Ico₀ H.positive.1 s
      obtain ⟨v,hv,hev⟩ := (hF h₀.choose.2).exists_mem_Ico₀ H.positive.1 h₀.choose.1
      have hvy := mem_ball_zero_iff.mp h₀.choose_spec.1
      have hby := (tubePoint_bijOn hρ.framed hρ.period hρ.periodic.1 hρ.radius).injOn
      have eq : (v,h₀.choose.2) = (u,y) := hby
        ⟨hv,mem_ball_zero_iff.mpr (by linarith)⟩ ⟨hu,mem_ball_zero_iff.mpr (by linarith)⟩
        ((congrArg Prod.fst hev).symm.trans (h₀.choose_spec.2.trans (congrArg Prod.fst heu)))
      have hey : h₀.choose.2 = y := congrArg Prod.snd eq
      have hes : v = u := congrArg Prod.fst eq
      have hnv : B.normalVector t (a h₀.choose.1) h₀.choose.1 = B.normalVector t (a v) v :=
        congrArg Prod.snd hev
      have hnu : B.normalVector t (a s) s = B.normalVector t (a u) u := congrArg Prod.snd heu
      rw [hey,hnv,hes,hnu]
    · rw [hout _ (by rw [hdist s y (by linarith)]; linarith [le_of_not_gt h]),
        Matching.cutoff_zero (by positivity : 0 < B.R/4) (by linarith [le_of_not_gt h]),zero_smul]
  refine ⟨hvalue,?_⟩
  unfold FilamentData.lift FilamentData.translation
  rw [hvalue,map_smul,Fin.sum_univ_two]
  simp [FilamentData.normalVector,Algebra.smul_def]
  ring


end GPFilament

end
