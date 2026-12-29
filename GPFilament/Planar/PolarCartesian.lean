/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.PolarScale
import GPFilament.Planar.RadialWeights
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PlaneRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Returning from mixed polar derivatives to Cartesian derivatives -/

@[expose] public section

open Set Function Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem bounded_polar_angle (x : ℝ²) : ∃ t : ℝ, |t| ≤ Real.pi ∧ EuclideanSpace.polar ‖x‖ t = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hz : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨Complex.arg z, abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  ext i
  fin_cases i
  · change ‖x‖ * Real.cos (Complex.arg z) = x 0
    rw [← hz, Complex.norm_mul_cos_arg]
    simp [z]
  · change ‖x‖ * Real.sin (Complex.arg z) = x 1
    rw [← hz, Complex.norm_mul_sin_arg]
    simp [z]

private def rightHalfPlane : Set ℝ² := {x | 0 < x 0}

private theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous

private def localPolarChart (t : ℝ) (x : ℝ²) : ℝ × ℝ := (‖x‖, Real.arctan (x 1 / x 0) + t)

private theorem localPolarChart_smooth (t : ℝ) : ContDiffOn ℝ ∞ (localPolarChart t) rightHalfPlane := by
  have hnorm : ContDiffOn ℝ ∞ (fun x : ℝ² => ‖x‖) rightHalfPlane := by
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      exact (show 0 < x 0 from hx).ne' (by simp [he])
    exact (contDiffAt_norm ℝ hn).contDiffWithinAt
  have hcoord (i : Fin 2) : ContDiffOn ℝ ∞ (fun x : ℝ² => x i) rightHalfPlane := by
    let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have h : ContDiff ℝ ∞ L := L.contDiff
    exact h.contDiffOn
  have hq : ContDiffOn ℝ ∞ (fun x : ℝ² => x 1 / x 0) rightHalfPlane :=
    (hcoord 1).div (hcoord 0) (fun x hx => (show 0 < x 0 from hx).ne')
  exact hnorm.prodMk ((Real.contDiff_arctan.comp_contDiffOn hq).add contDiffOn_const)

private theorem polar_localPolarChart (t : ℝ) {x : ℝ²} (hx : x ∈ rightHalfPlane) :
    EuclideanSpace.polar (localPolarChart t x).1 (localPolarChart t x).2 = EuclideanSpace.planeRotation t x := by
  have hx₀ : 0 < x 0 := hx
  have he : Real.sqrt (1 + (x 1 / x 0) ^ 2) = ‖x‖ / x 0 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) hx₀.le)).mp
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq]
    simp only [div_pow, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hx₀.ne']
  have hn : ‖x‖ ≠ 0 := by
    intro h
    have hz := norm_eq_zero.mp h
    exact hx₀.ne' (by simp [hz])
  have hpolar : EuclideanSpace.polar ‖x‖ (Real.arctan (x 1 / x 0)) = x := by
    ext i
    fin_cases i
    · change ‖x‖ * Real.cos (Real.arctan (x 1 / x 0)) = x 0
      rw [Real.cos_arctan, he]
      field_simp
    · change ‖x‖ * Real.sin (Real.arctan (x 1 / x 0)) = x 1
      rw [Real.sin_arctan, he]
      field_simp
  change EuclideanSpace.polar ‖x‖ (Real.arctan (x 1 / x 0) + t) = _
  rw [← EuclideanSpace.planeRotation_polar t, hpolar]

/-- Mixed polar bounds with a sufficiently large angular budget give the Cartesian jets of the same order. -/
theorem exists_cartesian_jet_bound_of_polar (m : ℕ) (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {g : ℝ² → ℝ} {A : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ g {0}ᶜ →
      (∀ t, |t| ≤ Real.pi → HasRadialAngularBounds m (4 * m) A s
        (polarRayJet (fun x : ℝ × ℝ => g (EuclideanSpace.polar x.1 x.2)) t)) →
      ∀ j ≤ m, ∀ x : ℝ², 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ j g x‖ ≤ C * A * radialLogWeight (s - j) ‖x‖ := by
  let e := EuclideanSpace.polar 1 0
  have he₀ : e ∈ rightHalfPlane := by change 0 < 1 * Real.cos 0; simp
  have he₁ : ‖e‖ = 1 := EuclideanSpace.norm_polar_of_pos one_pos 0
  have he₂ : e 1 = 0 := by change 1 * Real.sin 0 = 0; simp
  let B : ℝ := max 1 (∑ i : Fin (m + 1), ‖iteratedFDeriv ℝ (i : ℕ) (localPolarChart 0) e‖)
  have hB : 1 ≤ B := le_max_left ..
  have hB₀ := zero_le_one.trans hB
  let C := (m.factorial : ℝ) * (2 : ℝ) ^ m * B ^ m
  refine ⟨C, by unfold C; positivity, fun {g A} hA hg hb j hj x hx => ?_⟩
  let r := ‖x‖
  have ht₀ := zero_lt_one.trans_le hx
  obtain ⟨t, ht, htx⟩ := bounded_polar_angle x
  let rot := EuclideanSpace.planeRotation t
  let L : ℝ² →L[ℝ] ℝ² := r • rot.toContinuousLinearEquiv.toContinuousLinearMap
  let S : ℝ² →L[ℝ] ℝ² := r⁻¹ • rot.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := g ∘ L
  let Q := localPolarChart t
  let X := fun y : ℝ × ℝ => g (EuclideanSpace.polar y.1 y.2)
  let U := X ∘ polarRadialScale r
  have hL y : L y = r • rot y := rfl
  have hS y : S y = r⁻¹ • rot.symm y := rfl
  have hLS y : L (S y) = y := by
    rw [hL, hS, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul]
  have hLx : L e = x := by
    rw [hL, EuclideanSpace.planeRotation_polar, zero_add]
    have h := htx
    change EuclideanSpace.polar r t = x at h
    rw [← h]
    ext i
    fin_cases i <;> simp [EuclideanSpace.polar]
  have hSx : S x = e := by
    rw [← hLx, hS, hL, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ ht₀.ne', one_smul]
  have hSn : ‖S‖ ≤ r⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ht₀.le) (fun y => by
    rw [hS, norm_smul, rot.symm.norm_map, Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le)])
  have hD₀ : IsOpen ({0}ᶜ : Set ℝ²) := isClosed_singleton.isOpen_compl
  have hf : ContDiffOn ℝ ∞ f {0}ᶜ := (hg.comp_continuousLinearMap L).mono (fun y hy => by
    refine mem_compl_singleton_iff.mpr (norm_pos_iff.mp ?_)
    rw [hL, norm_smul, rot.norm_map, Real.norm_of_nonneg ht₀.le]
    exact mul_pos ht₀ (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hy)))
  have hrecover : g = f ∘ S := funext (fun y => congrArg g (hLS y).symm)
  rw [hrecover]
  have hfCn : ContDiffOn ℝ j f {0}ᶜ := hf.of_le (by simp)
  have hlin := norm_iteratedFDeriv_comp_linear_le hD₀ hfCn S
    (show S x ∈ ({0}ᶜ : Set ℝ²) from mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rw [hSx, he₁]; exact one_pos)))
  rw [hSx] at hlin
  refine hlin.trans ?_
  have hX : ContDiffOn ℝ ∞ X polarDomain := contDiffOn_polarPullback hg
  have hU := contDiffOn_polarRadialScale_comp ht₀ hX
  have hQ : ContDiffOn ℝ ∞ Q rightHalfPlane := localPolarChart_smooth t
  have hQe : Q e = (1, t) := by simp [Q, localPolarChart, he₁, he₂]
  have hQmap : MapsTo Q rightHalfPlane polarDomain := by
    intro y hy
    change 0 < ‖y‖
    exact norm_pos_iff.mpr fun he => (show 0 < y 0 from hy).ne' (by simp [he])
  have heq : f =ᶠ[𝓝 e] U ∘ Q := by
    filter_upwards [isOpen_rightHalfPlane.mem_nhds he₀] with y hy
    change g (L y) = g (EuclideanSpace.polar (r * (Q y).1) (Q y).2)
    congr 1
    rw [hL, ← polar_localPolarChart t hy]
    ext i
    fin_cases i <;> simp [Q, EuclideanSpace.polar, mul_assoc]
  have houter i (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i U polarDomain (Q e)‖ ≤ (2 : ℝ) ^ m * (A * radialLogWeight s r) := by
    have hqe := hQmap he₀
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_polarDomain hqe]
    refine (norm_iteratedFDeriv_le_of_mixedPolar hU i hqe (mul_nonneg hA (radialLogWeight_nonneg s ht₀.le)) (fun l k hlk => ?_)).trans ?_
    · have hpoint : (1, t) ∈ polarDomain := show (0 : ℝ) < 1 from one_pos
      rw [hQe, mixedPolar_scale ht₀ hX l k hpoint]
      have hxt : polarRadialScale r (1, t) = (r, t) := by simp
      rw [hxt, iterate_polarPartial_radial (contDiffOn_iterate_polarPartial hX 1 k) l ht₀ t,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht₀.le l)]
      have hlm : l ≤ m := by omega
      have hkm : k + 4 * l ≤ 4 * m := by omega
      refine (mul_le_mul_of_nonneg_left (hb t ht l hlm k hkm r hx) (pow_nonneg ht₀.le l)).trans_eq ?_
      unfold radialLogWeight
      rw [show r ^ l * (A * (r ^ (s - l) * (1 + Real.log (1 + r)) ^ 2)) =
        A * ((r ^ (s - l) * r ^ l) * (1 + Real.log (1 + r)) ^ 2) by ring,
        ← Real.rpow_natCast, ← Real.rpow_add ht₀, sub_add_cancel]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hi.trans hj))
        (mul_nonneg hA (radialLogWeight_nonneg _ ht₀.le))
  have hinner i (hi : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDerivWithin ℝ i Q rightHalfPlane e‖ ≤ B ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_rightHalfPlane he₀]
    have hQ' : Q = fun x => localPolarChart 0 x + (0, t) := by funext y; simp [Q, localPolarChart]
    rw [hQ', iteratedFDeriv_add_const_apply hi]
    let l : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩
    have hb' : ‖iteratedFDeriv ℝ i (localPolarChart 0) e‖ ≤ B :=
      (Finset.single_le_sum (fun (l : Fin (m + 1)) _ => norm_nonneg (iteratedFDeriv ℝ (l : ℕ) (localPolarChart 0) e))
        (Finset.mem_univ l)).trans (le_max_right ..)
    exact hb'.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi)
  have hcomp := norm_iteratedFDerivWithin_comp_le hU hQ (by simp : (j : ℕ∞ω) ≤ ∞)
    isOpen_polarDomain.uniqueDiffOn isOpen_rightHalfPlane.uniqueDiffOn hQmap he₀ houter hinner
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_rightHalfPlane he₀, ← (heq.iteratedFDeriv ℝ j).eq_of_nhds] at hcomp
  have hbound : ‖iteratedFDeriv ℝ j f e‖ ≤ C * A * radialLogWeight s r := by
    have hfac : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
    have h₀ := mul_nonneg hA (radialLogWeight_nonneg s ht₀.le)
    have hpow : (2 : ℝ) ^ m * B ^ j ≤ (2 : ℝ) ^ m * B ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) (by positivity)
    exact hcomp.trans ((show _ = (j.factorial : ℝ) * ((2 : ℝ) ^ m * B ^ j) * (A * radialLogWeight s r) by ring).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (by positivity)) h₀).trans_eq (by unfold C; ring)))
  have hpow := pow_le_pow_left₀ (norm_nonneg S) hSn j
  refine (mul_le_mul hbound hpow (by positivity)
    (mul_nonneg (mul_nonneg (by unfold C; positivity) hA) (radialLogWeight_nonneg _ ht₀.le))).trans_eq ?_
  have hr₀ : 0 < r := ht₀
  have hinv : (r⁻¹) ^ j = r ^ (-(j : ℝ)) := by rw [Real.rpow_neg hr₀.le, Real.rpow_natCast, inv_pow]
  change C * A * radialLogWeight s r * (r⁻¹) ^ j = C * A * radialLogWeight (s - j) r
  rw [hinv]
  unfold radialLogWeight
  rw [show C * A * (r ^ s * (1 + Real.log (1 + r)) ^ 2) * r ^ (-(j : ℝ)) =
    C * A * ((r ^ s * r ^ (-(j : ℝ))) * (1 + Real.log (1 + r)) ^ 2) by ring, ← Real.rpow_add hr₀]
  rfl

end GPFilament
