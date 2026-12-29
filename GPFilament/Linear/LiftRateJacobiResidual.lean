/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticResidual
public import GPFilament.Linear.LiftRateJacobiGauge
import GPFilament.Approximation.CutSourceCalculus
import GPFilament.Linear.LiftRateCurveJets
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftSmooth

/-! # The differentiated residual term in the Jacobi identity -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The residual contribution to the Jacobi identity for the normal lift. -/
def residualSource (B : FilamentData) (a : ℝ → ℝ²) (x : ℝ³) (t : ℝ) : ℂ :=
  -fderiv ℝ ((rescaledResidual B.c B.T B.V) · t) x (B.normalField t a x)

theorem residualSource_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    ContDiffOn ℝ ∞ (uncurry (residualSource B a)) (univ ×ˢ Icc 0 B.T) := by
  let S := (univ : Set ℝ³) ×ˢ Icc 0 B.T
  let R := uncurry (rescaledResidual B.c B.T B.V)
  have hT := H.toIsMovingTube.positive.2.1
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hR : ContDiffOn ℝ ∞ R S := LiftStatic.rescaledResidual_smooth hT H.toIsMovingTube.fieldSmooth
  have hb : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ B.normalField p.2 a p.1) S :=
    LiftGeometry.normal_smooth H.toIsMovingTube (a := fun s _ ↦ a s)
      (ha.comp contDiff_fst).contDiffOn (fun _ _ ↦ hp)
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ (B.normalField p.2 a p.1,(0:ℝ))) S :=
    hb.prodMk contDiffOn_const
  refine ((hR.fderivWithin (m := ∞) hu (by simp)).clm_apply hV).neg.congr ?_
  intro p hp'
  change -fderiv ℝ ((rescaledResidual B.c B.T B.V) · p.2) p.1 (B.normalField p.2 a p.1) = _
  exact congrArg Neg.neg (CutSource.partial_space hR p.1 (B.normalField p.2 a p.1) hp'.2).symm

theorem residual_derivative_along {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {X v : ℝ → ℝ³} {x' v' : ℝ³}
    (hX : HasDerivWithinAt X x' (Icc 0 B.T) t)
    (hv : HasDerivWithinAt v v' (Icc 0 B.T) t) :
    let R := rescaledResidual B.c B.T B.V
    ∃ d, HasDerivWithinAt (fun r ↦ fderiv ℝ (R · r) (X r) (v r)) d (Icc 0 B.T) t ∧
      ‖d‖ ≤ B.ε^10 * (max ‖x'‖ 1 * ‖v t‖ + ‖v'‖) := by
  intro R
  let S := Icc 0 B.T
  let D := (univ : Set ℝ³) ×ˢ S
  let F := uncurry R
  let X₀ (r : ℝ) := (X r,r)
  let v₀ (r : ℝ) := (v r,(0:ℝ))
  let J := fderivWithin ℝ F D
  let J' := fderivWithin ℝ J D (X₀ t)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hmem : X₀ t ∈ D := ⟨mem_univ _,ht⟩
  have hR : ContDiffOn ℝ ∞ (F : ℝ³ × ℝ → ℂ) D :=
    LiftStatic.rescaledResidual_smooth hT H.toIsMovingTube.fieldSmooth
  have hJs := hR.fderivWithin (m := ∞) hD (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hX₀ : HasDerivWithinAt X₀ (x',1) S t :=
    hX.prodMk (hasDerivWithinAt_id t S)
  have hv₀ : HasDerivWithinAt v₀ (v',0) S t :=
    hv.prodMk (hasDerivWithinAt_const t S 0)
  have hJ : HasFDerivWithinAt J J' D (X₀ t) :=
    ((hJs (X₀ t) hmem).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp := hJ.comp_hasDerivWithinAt t hX₀ (fun r hr ↦ ⟨mem_univ _,hr⟩)
  have hd := hcomp.clm_apply hv₀
  let d := J' (x',1) (v t,0) + J (X₀ t) (v',0)
  refine ⟨d, ?_, ?_⟩
  · have hh (r : ℝ) (hr : r ∈ S) :
        fderiv ℝ (R · r) (X r) (v r) = J (X₀ r) (v₀ r) :=
      (CutSource.partial_space hR (X r) (v r) hr).symm
    exact hd.congr (fun r hr ↦ hh r hr) (hh t ht)
  · have hJnorm : ‖J (X₀ t)‖ ≤ B.ε^10 := by
      have hh := H.residual 1 (by decide) (X t)
      rwa [norm_iteratedFDerivWithin_one _ (hD _ hmem)] at hh
    have h₁ := (J (X₀ t)).le_opNorm (v',0)
    have h₂ : ‖J' (x',1) (v t,0)‖ ≤ B.ε^10 * (max ‖x'‖ 1 * ‖v t‖) := by
      have h := (iteratedFDerivWithin ℝ 2 F D (X₀ t)).le_opNorm ![(x',1), (v t,0)]
      rw [iteratedFDerivWithin_two_apply' F hD hmem] at h
      have hn := H.residual 2 (by decide) (X t)
      have hN :
          (∏ i : Fin 2, ‖![(x',(1:ℝ)),(v t,(0:ℝ))] i‖) = max ‖x'‖ 1 * ‖v t‖ := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.norm_def, norm_zero, norm_one, max_eq_left (norm_nonneg (v t))]
      change ‖J' (x',1) (v t,0)‖ ≤ ‖iteratedFDerivWithin ℝ 2 F D (X₀ t)‖ *
        (∏ i : Fin 2, ‖![(x',(1:ℝ)),(v t,(0:ℝ))] i‖) at h
      rw [hN] at h
      exact h.trans (mul_le_mul_of_nonneg_right hn (by positivity))
    have h₁' : ‖J (X₀ t) (v',0)‖ ≤ B.ε^10 * ‖v'‖ := by
      exact h₁.trans ((mul_le_mul_of_nonneg_right hJnorm (norm_nonneg _)).trans_eq (by
        rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg v')]))
    exact ((norm_add_le ..).trans (add_le_add h₂ h₁')).trans_eq (by ring)

theorem residual_tube_derivative {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (hp : Periodic a B.L) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let X (r : ℝ) := B.point r s y
    let v (r : ℝ) := B.normalField r a (X r)
    let R := rescaledResidual B.c B.T B.V
    ∃ z, HasDerivWithinAt (fun r ↦ fderiv ℝ (R · r) (X r) (v r)) z (Icc 0 B.T) t ∧
      ‖z‖ ≤ 11*K*B.ε^9*‖a s‖ := by
  intro X v R
  let S := Icc 0 B.T
  let χ := matchingCutoff (B.R/4) y
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have hX : HasDerivWithinAt X (B.Y (X t) t) S t := (Ht.material t ht s y hy).1
  have hV (r : ℝ) (hr : r ∈ S) : v r = χ • B.normalVector r (a s) s :=
    ((lift_tube (H r hr).toIsMovingTube hr hp).1 s y hy).1
  have hY := LiftStatic.material_velocity_bound Ht hd s hy
  have hM : 1 ≤ 9*K/B.ε := (le_div_iff₀ he).mpr (by linarith only [he₁,gram_background_K Ht])
  have hV₀ : ‖v t‖ ≤ ‖a s‖ := by
    rw [hV t ht,norm_smul,Real.norm_eq_abs,
      show ‖B.normalVector t (a s) s‖ = ‖a s‖ from Ht.tube.framed.normal_norm s (a s)]
    exact mul_le_of_le_one_left (norm_nonneg _) (gram_cutoff_abs_le B y)
  have hE {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ∃ v, HasDerivWithinAt (f s) v S t ∧ ‖v‖ ≤ K := by
    obtain ⟨z,h,hb⟩ := gram_curve_section Ht hf .time s (k := 0) (by decide)
    exact ⟨z,by simpa only [GramParameter.sectionFn,GramParameter.domain,
      GramParameter.point,iteratedDeriv_zero] using h,hb⟩
  obtain ⟨z₀,hz₀,hz₀B⟩ := hE (f := B.e₁) (by simp)
  obtain ⟨z₁,hz₁,hz₁B⟩ := hE (f := B.e₂) (by simp)
  let z := χ • ((a s 0) • z₀+(a s 1) • z₁)
  have hf (r : ℝ) (hr : r ∈ S) : v r = χ • ((a s 0) • B.e₁ s r+(a s 1) • B.e₂ s r) := hV r hr
  have hv : HasDerivWithinAt v z S t :=
    ((((hz₀.const_smul (a s 0)).add (hz₁.const_smul (a s 1))).const_smul χ).congr
      (fun r hr ↦ hf r hr) (hf t ht))
  have hz : ‖z‖ ≤ 2*K*‖a s‖ := by
    have h₀ (i : Fin 2) {z : ℝ³} (hb : ‖z‖ ≤ K) : ‖a s i • z‖ ≤ ‖a s‖*K := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm (a s) i) hb (norm_nonneg _) (norm_nonneg _)
    dsimp only [z]
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (gram_cutoff_abs_le B y)
      ((norm_add_le ..).trans (add_le_add (h₀ 0 hz₀B) (h₀ 1 hz₁B))) (norm_nonneg _) zero_le_one).trans_eq (by ring)
  obtain ⟨q,hq,hqB⟩ := residual_derivative_along Ht hX hv
  refine ⟨q,hq,hqB.trans ?_⟩
  have h₁ := mul_le_mul (max_le hY hM) hV₀ (norm_nonneg _) (le_trans zero_le_one hM)
  have h₂ : 2*K ≤ 2*K/B.ε := (le_div_iff₀ he).mpr
    (mul_le_of_le_one_right (by positivity) he₁)
  have h₃ := hz.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg (a s)))
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (pow_nonneg he.le 10)).trans_eq (by
    field_simp [he.ne']
    ring)

theorem residual_source_rate_le {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1)
    (hlog : 1 ≤ |Real.log B.ε|) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    ‖movingDeriv B.T B.Y B.θ (residualSource B a) (B.point t s y) t‖ ≤ (5+77*K)*B.ε^8*‖a s‖ := by
  let x := B.point t s y
  let R := residualSource B a
  let b := fieldDivergence (B.Y · t) x / 2
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hT := Ht.toIsMovingTube.positive.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hh := residualSource_smooth Ht ha hp
  obtain ⟨z,hz,hzB⟩ := residual_tube_derivative H ht hp hd he₁ s hy
  have hz' : HasDerivWithinAt (fun r ↦ R (B.point r s y) r) (-z) (Icc 0 B.T) t := hz.neg
  have hR : ‖R x t‖ ≤ B.ε^10*‖a s‖ := by
    have h₀ : ‖B.normalField t a x‖ ≤ ‖a s‖ := by
      have hv := ((lift_tube Ht.toIsMovingTube ht hp).1 s y hy).1
      change B.normalField t a x = _ at hv
      rw [hv,norm_smul,Real.norm_eq_abs,
        show ‖B.normalVector t (a s) s‖ = ‖a s‖ from Ht.tube.framed.normal_norm s (a s)]
      exact mul_le_of_le_one_left (norm_nonneg _) (gram_cutoff_abs_le B y)
    unfold R residualSource
    rw [norm_neg]
    exact (LiftStatic.residual_spatial_bound Ht x _).trans
      (mul_le_mul_of_nonneg_left h₀ (pow_nonneg he.le _))
  have hb : |b| ≤ 3*K/2 := by
    unfold b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (LiftStatic.lift_divergence_le Ht _) (by norm_num)
  have hθ := tube_gauge_le Ht hd he₁ hlog hsmall s hy
  rw [LiftStatic.movingDeriv_tube Ht hh s hy,hz'.derivWithin (uniqueDiffOn_Icc hT t ht)]
  change ‖-z + (b : ℂ)*R x t-Complex.I * (B.θ x t : ℂ)*R x t‖ ≤ _
  have hB : ‖(b : ℂ)*R x t‖ ≤ (3*K/2)*(B.ε^10*‖a s‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hb hR (norm_nonneg _) (by positivity)
  have hΘ : ‖Complex.I*(B.θ x t : ℂ)*R x t‖ ≤ (5+64*K)*B.ε^8*‖a s‖ := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hθ hR (norm_nonneg _) (by positivity)).trans_eq (by field_simp [he.ne'])
  have he₉ := pow_le_pow_of_le_one he.le he₁ (show 8 ≤ (9:ℕ) by decide)
  have he₁₀ := pow_le_pow_of_le_one he.le he₁ (show 8 ≤ (10:ℕ) by decide)
  have hB' := hB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he₁₀ (norm_nonneg (a s)))
    (show 0 ≤ 3*K/2 by positivity))
  have hz'' := hzB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₉
    (show 0 ≤ 11*K by positivity)) (norm_nonneg (a s)))
  have hzNeg : ‖-z‖ ≤ 11*K*B.ε^8*‖a s‖ := by simpa only [norm_neg] using hz''
  exact ((norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hzNeg hB')) hΘ)).trans
    (by nlinarith only [show 0 ≤ K*B.ε^8*‖a s‖ by positivity])

end GPFilament.LiftRate

end
