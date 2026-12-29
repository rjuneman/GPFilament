/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticMaterial
public import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftGramParameter
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.Lift

/-! # The material derivative of a constant lift in the core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem core_material_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      K * B.ε * |Real.log B.ε| ≤ 1 → ∀ s i (y : ℝ²), ‖y‖ ≤ 2 * B.r₁ →
        let x := B.point t s y
        let a : ℝ → ℝ² := fun _ ↦ EuclideanSpace.single i 1
        ‖movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t‖ ≤ C := by
  obtain ⟨A,hA,hAB⟩ := lift_core_jet_bounds hw
  let C := 4 + max 0 (3 * K / 2) * (A + 2)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro P B μ t H hsmall s i y hy x a
  let S := Icc 0 B.T
  let D := ball (0 : ℝ²) (8 * B.d / B.ε)
  let W := GLSolvability.vortex w
  let E (s : ℝ) (y : ℝ²) (t : ℝ) := B.v s y t - W y
  let u := EuclideanSpace.single i (1 : ℝ)
  let χ := matchingCutoff (B.R / 4) y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hyB : y ∈ ball (0 : ℝ²) B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hyD : y ∈ D := by
    change y ∈ ball (0 : ℝ²) (8 * B.d / B.ε)
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hyB])
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr hy
  have hE : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ E p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 B.T) :=
    H.tubeSmooth.2.1.sub ((hw.toGL.contDiff_vortex.comp contDiff_fst.snd).contDiffOn)
  have he (n k q : ℕ) (hk : n+k ≤ 3) (hq : q ≤ 1) : ‖tubeJet B.T E n k q s y t‖ ≤ 1 := by
    have hh := H.coreJets n k q hk (hq.trans (by decide)) s y hyc
    rw [ite_eq_left hq] at hh
    exact ((le_max_left _ _).trans hh).trans hsmall
  have hθ (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet B.T B.Θ 1 k q s y t‖ ≤ 1 := by
    have hh := H.coreJets 1 k q (by omega) (hq.trans (by decide)) s y hyc
    rw [ite_eq_left hq] at hh
    simpa only [Nat.one_ne_zero,ite_false] using ((le_max_right _ _).trans hh).trans hsmall
  have hu : ‖u‖ ≤ 1 := by simp [u]
  obtain ⟨_,j,hj,hjB⟩ := GramParameter.time.normal_hasDeriv_le hT isOpen_ball hyD hE ht s u hu
    (fun k hk q hq ↦ he 1 k q (by omega) hq)
  obtain ⟨_,jθ,hjθ,hjθB⟩ := GramParameter.time.normal_hasDeriv_le hT isOpen_ball hyD
    H.tubeSmooth.1 ht s u hu (fun k hk q hq ↦ hθ k q hk hq)
  obtain ⟨_,jv,hjv,hjvB⟩ := GramParameter.time.value_hasDeriv_le hT isOpen_ball hyD hE ht s
    (fun k hk q hq ↦ he 0 k q (by omega) hq)
  have hnormal (τ : ℝ) (hτ : τ ∈ S) :
      fderiv ℝ (fun z ↦ E s z τ) y u + fderiv ℝ W y u = fderiv ℝ (fun z ↦ B.v s z τ) y u := by
    have hV := (tube_slice_contDiffAt hτ s isOpen_ball hyD H.tubeSmooth.2.1).differentiableAt (by simp)
    change fderiv ℝ ((fun z ↦ B.v s z τ) - W) y u + _ = _
    rw [fderiv_sub hV (hw.toGL.contDiff_vortex.differentiable (by simp) y),IsSubApply.sub_apply,
      sub_add_cancel]
  have hD₁ : HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun z ↦ B.v s z τ) y u) j S t := by
    have hh : HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun z ↦ E s z τ) y u + fderiv ℝ W y u) j S t :=
      hj.add_const _
    exact hh.congr (fun τ hτ ↦ (hnormal τ hτ).symm) (hnormal t ht).symm
  have hDv : HasDerivWithinAt (B.v s y) jv S t := by
    have hh : HasDerivWithinAt (fun τ ↦ E s y τ + W y) jv S t := hjv.add_const _
    simpa only [E,sub_add_cancel] using hh
  have hDθ : HasDerivWithinAt (fun τ ↦ ((fderiv ℝ (fun z ↦ B.Θ s z τ) y u : ℝ) : ℂ))
      (jθ : ℂ) S t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hjθ
  let v := B.v s y t
  let v₁ := fderiv ℝ (fun z ↦ B.v s z t) y u
  let θ₁ := fderiv ℝ (fun z ↦ B.Θ s z t) y u
  let f (τ : ℝ) := translationCore B τ s i y
  let j' := (χ : ℂ) * (j + Complex.I * (jθ : ℂ) * v + Complex.I * (θ₁ : ℂ) * jv)
  have hf : HasDerivWithinAt f j' S t := by
    have hh := (hD₁.add ((hDθ.const_mul Complex.I).mul hDv)).const_mul (χ : ℂ)
    have h' : (χ : ℂ) * (j + (Complex.I * (θ₁ : ℂ) * jv + Complex.I * (jθ : ℂ) * v)) = j' := by
      unfold j'
      ring
    rw [← h']
    simpa only [f,translationCore,Pi.add_apply,Pi.mul_def,u,add_comm,v,θ₁] using hh
  obtain ⟨hv,hv₁,hθ₁⟩ := hAB H hsmall i s y hy
  have hχ := gram_cutoff_abs_le B y
  have hvB : ‖v‖ ≤ 2 := hv.normal.value
  have hv₁B : ‖v₁‖ ≤ A := hv₁.normal.value
  have hθ₁B : |θ₁| ≤ 1 := by simpa only [Real.norm_eq_abs] using hθ₁.normal.value
  have hθ' : |jθ| ≤ 1 := by simpa only [Real.norm_eq_abs] using hjθB
  have hb' : |fieldDivergence (B.Y · t) x / 2| ≤ max 0 (3 * K / 2) := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right (lift_divergence_le H x) (by norm_num)).trans (le_max_right _ _)
  have hfB : ‖f t‖ ≤ A + 2 := by
    change ‖(χ : ℂ) * (v₁ + Complex.I * (θ₁ : ℂ) * v)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ).trans ((norm_add_le ..).trans ?_)
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add hv₁B ((mul_le_mul hθ₁B hvB (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hjB' : ‖j'‖ ≤ 4 := by
    unfold j'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ).trans ((norm_add_le ..).trans ?_)
    have hb₁ : ‖Complex.I * (jθ : ℂ) * v‖ ≤ 2 := by
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul hθ' hvB (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hb₂ : ‖Complex.I * (θ₁ : ℂ) * jv‖ ≤ 1 := by
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul hθ₁B hjvB (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (add_le_add ((norm_add_le ..).trans (add_le_add hjB hb₁)) hb₂).trans_eq (by norm_num)
  have ha : Periodic a B.L := fun _ ↦ rfl
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    contDiff_const.contDiffOn
  have hreg := (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ ha)).2.1.1
  have htube (τ : ℝ) (hτ : τ ∈ S) :
      B.lift τ a (B.point τ s y) = Complex.exp (Complex.I * B.Θ s y τ) * f τ := by
    rw [((lift_tube H.toIsMovingTube hτ ha).1 s y hyB).2,Fin.sum_univ_two]
    have htr := translation_eq_core_at H hτ s i hyB
    fin_cases i <;> simp [a,EuclideanSpace.single] <;> exact htr
  rw [movingDeriv_tube_rotated H hreg s hyB hf.differentiableWithinAt htube,
    hf.derivWithin (uniqueDiffOn_Icc hT t ht),norm_mul,Complex.norm_exp]
  have hphase : (Complex.I * (B.Θ s y t : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [hphase,Real.exp_zero,one_mul]
  refine (norm_add_le ..).trans (add_le_add hjB' ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hb' hfB (norm_nonneg _) (le_max_left _ _)

end GPFilament.LiftStatic

end
