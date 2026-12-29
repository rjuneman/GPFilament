/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCore
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # Uniform bounds of the dephased time jets on the fixed core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem coreTranslation_time_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ A ≥ 0, ∀ {K P B μ t}, IsLiftBackground w K P B μ t →
      B.ε ≤ 1 → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ s i (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        ‖translationCore B t s i y‖ ≤ A ∧ ‖coreRate B s i y t‖ ≤ A ∧ ‖coreRate₂ B s i y t‖ ≤ A ∧
          ‖coreRate B s i y t‖ ≤ 4*K*B.ε*|Real.log B.ε| := by
  obtain ⟨A,hA,hAB⟩ := lift_core_jet_bounds hw
  refine ⟨A+8,by positivity,?_⟩
  intro K P B μ t H he₁ hsmall s i y hy
  let T := B.T
  let S := Icc 0 T
  let D := ball (0 : ℝ²) (8*B.d/B.ε)
  let W := GLSolvability.vortex w
  let v (q : ℕ) := valueTimeJet T B.v s y q t
  let n (q : ℕ) := normalTimeJet T B.v s y (e i) q t
  let p (q : ℕ) := normalTimeJet T B.Θ s y (e i) q t
  let χ : ℂ := matchingCutoff (B.R/4) y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.scales.2.2.2.1
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr hy
  have hyD : y ∈ D := by
    change y ∈ ball (0 : ℝ²) (8*B.d/B.ε)
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith only [hy,H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1])
  have hχ : ‖χ‖ ≤ 1 := by simpa [χ,Complex.norm_real,Real.norm_eq_abs] using gram_cutoff_abs_le B y
  have hsmall' (q : ℕ) :
      (if q ≤ 1 then K * B.ε * |Real.log B.ε| else B.ε^(1/8:ℝ)) ≤ 1 := by
    split_ifs
    · exact hsmall
    · exact Real.rpow_le_one he.le he₁ (by norm_num)
  have hθ (q : ℕ) (hq : q ≤ 2) : ‖p q‖ ≤ 1 := by
    have H' := H.coreJets 1 0 q (by decide) hq s y hyc
    simp only [Nat.one_ne_zero,ite_false] at H'
    exact (gram_jet_eval_le (fun _ ↦ e i) (fun _ ↦ by simp) 0 q s y t).trans
      ((le_max_right _ _).trans (H'.trans (hsmall' q)))
  have heq (j q : ℕ) (hq : 0 < q) :
      tubeJet T B.v j 0 q s y t = tubeJet T (fun s y t ↦ B.v s y t - W y) j 0 q s y t := by
    simp only [tubeJet,iteratedDeriv_zero]
    have heq₀ : EqOn (fun τ ↦ iteratedFDeriv ℝ j (fun z ↦ B.v s z τ) y)
        (fun τ ↦ iteratedFDeriv ℝ j W y +
          iteratedFDeriv ℝ j (fun z ↦ B.v s z τ - W z) y) S := by
      intro τ hτ
      have hh := tube_slice_contDiffAt hτ s isOpen_ball hyD H.tubeSmooth.2.1
      change _ = _ + iteratedFDeriv ℝ j ((fun z ↦ B.v s z τ) - W) y
      rw [iteratedFDeriv_sub_apply (f := fun z ↦ B.v s z τ) (g := W)
        (hh.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        ((hw.toGL.contDiff_vortex.contDiffAt (x := y)).of_le (by simp : (j : ℕ∞ω) ≤ ∞))]
      abel
    rw [iteratedDerivWithin_congr heq₀ ht,iteratedDerivWithin_const_add hq]
  have hvjet (j q : ℕ) (hj : j ≤ 3) (hq : 0 < q) (hq₂ : q ≤ 2) :
      ‖tubeJet T B.v j 0 q s y t‖ ≤ 1 := by
    rw [heq j q hq]
    have hh := H.coreJets j 0 q (by omega) hq₂ s y hyc
    exact (le_max_left _ _).trans (hh.trans (hsmall' q))
  have hv (q : ℕ) (hq : 0 < q) (hq₂ : q ≤ 2) : ‖v q‖ ≤ 1 :=
    (gram_jet_eval_le (fun _ ↦ 0) (fun _ ↦ by simp) 0 q s y t).trans
      (hvjet 0 q (by decide) hq hq₂)
  have hn (q : ℕ) (hq : 0 < q) (hq₂ : q ≤ 2) : ‖n q‖ ≤ 1 :=
    (gram_jet_eval_le (fun _ ↦ e i) (fun _ ↦ by simp) 0 q s y t).trans
      (hvjet 1 q (by decide) hq hq₂)
  have h₀ := hAB H hsmall i s y hy
  have hv₀ : ‖v 0‖ ≤ 2 := by
    simpa only [v,valueTimeJet,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_zero_apply]
      using h₀.1.normal.value
  have hn₀ : ‖n 0‖ ≤ A := by
    simpa only [n,normalTimeJet,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_one_apply]
      using h₀.2.1.normal.value
  have hpv (q q' : ℕ) (hq : q ≤ 2) {M : ℝ} (hM : ‖v q'‖ ≤ M) :
      ‖(p q : ℂ) * v q'‖ ≤ M := by
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul (hθ q hq) hM (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hχ' (z : ℂ) : ‖χ*z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hχ
  constructor
  · have H' := hχ' (n 0 + Complex.I * ((p 0 : ℂ) * v 0))
    have hb₀ : ‖Complex.I * ((p 0 : ℂ) * v 0)‖ ≤ 2 := by
      rw [norm_mul,Complex.norm_I,one_mul]
      exact hpv 0 0 (by decide) hv₀
    have hb := (norm_add_le (n 0) (Complex.I * ((p 0 : ℂ) * v 0))).trans (add_le_add hn₀ hb₀)
    have heq₀ : translationCore B t s i y = χ * (n 0 + Complex.I * ((p 0 : ℂ) * v 0)) := by
      simp [translationCore,χ,n,p,v,normalTimeJet,valueTimeJet,tubeJet,
        iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_one_apply,mul_assoc]
    rw [heq₀]
    exact (H'.trans hb).trans (by linarith)
  · have hrate : ‖coreRate B s i y t‖ ≤ 4*K*B.ε*|Real.log B.ε| := by
      let L := K*B.ε*|Real.log B.ε|
      have hL : 0 ≤ L := by
        unfold L
        positivity [(zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans H.scales.2.2.2.2.2.2.1)).le]
      have hsmallV (j : ℕ) (hj : j ≤ 3) : ‖tubeJet T B.v j 0 1 s y t‖ ≤ L := by
        rw [heq j 1 (by decide)]
        have hh := H.coreJets j 0 1 (by omega) (by decide) s y hyc
        exact (le_max_left _ _).trans hh
      have hv₁ : ‖v 1‖ ≤ L :=
        (gram_jet_eval_le (fun _ ↦ 0) (fun _ ↦ by simp) 0 1 s y t).trans (hsmallV 0 (by decide))
      have hn₁ : ‖n 1‖ ≤ L :=
        (gram_jet_eval_le (fun _ ↦ e i) (fun _ ↦ by simp) 0 1 s y t).trans (hsmallV 1 (by decide))
      have hp₁ : ‖p 1‖ ≤ L := by
        have hh := H.coreJets 1 0 1 (by decide) (by decide) s y hyc
        simp only [Nat.one_ne_zero,ite_false,le_rfl,ite_true] at hh
        exact (gram_jet_eval_le (fun _ ↦ e i) (fun _ ↦ by simp) 0 1 s y t).trans ((le_max_right _ _).trans hh)
      have hU₀ : ‖(p 1 : ℂ)*v 0‖ ≤ L*2 := by
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul hp₁ hv₀ (norm_nonneg _) hL
      have hU₁ := hpv 0 1 (by decide) hv₁
      change ‖χ * (n 1 + Complex.I * ((p 1 : ℂ) * v 0 + (p 0 : ℂ) * v 1))‖ ≤ _
      refine (hχ' _).trans ((norm_add_le ..).trans ?_)
      rw [norm_mul,Complex.norm_I,one_mul]
      have hh := (norm_add_le ..).trans (add_le_add hU₀ hU₁)
      dsimp only [L] at *
      linarith only [hh,hn₁]
    refine ⟨hrate.trans ?_,?_,hrate⟩
    · nlinarith only [hsmall,hA]
    · change ‖χ * (n 2 + Complex.I * ((p 2 : ℂ) * v 0 + 2 * (p 1 : ℂ) * v 1 + (p 0 : ℂ) * v 2))‖ ≤ _
      refine (hχ' _).trans ((norm_add_le ..).trans ?_)
      rw [norm_mul,Complex.norm_I,one_mul]
      have hM : ‖2 * (p 1 : ℂ) * v 1‖ ≤ 2 := by
        rw [mul_assoc,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
        exact (mul_le_mul_of_nonneg_left (hpv 1 1 (by decide) (hv 1 (by decide) (by decide)))
          (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)
      have h := (norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add (hpv 2 0 (by decide) hv₀) hM))
        (hpv 0 2 (by decide) (hv 2 (by decide) (by decide))))
      linarith only [h,hn 2 (by decide) (by decide),hA]

end GPFilament.LiftRate

end
