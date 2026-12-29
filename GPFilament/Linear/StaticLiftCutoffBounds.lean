/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftSpatialIdentity
import GPFilament.Linear.StaticLiftChartJets
import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftTube
import GPFilament.Inner.LeadingProfileCommutator

/-! # The spatial cutoff commutator on the transition annulus -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.StaticLift

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem liftCutoffError_bound (K d C : ℝ) (hd : 0 < d) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ {w P B μ t}, IsLiftBackground w K P B μ t → B.d = d →
      ∀ (s : ℝ) (y : ℝ²), y ∈ ball 0 B.R →
        ∀ {f : Q → ℂ}, DifferentiableAt ℝ f (s,y) →
          ‖f (s,y)‖ ≤ C/(1+‖y‖) →
          ‖fderiv ℝ (fun z ↦ f (s,z)) y‖ ≤ C/(1+‖y‖)^2 →
          ‖liftCutoffError B t f (s,y)‖ ≤ M*B.ε^2/(1+‖y‖) := by
  obtain ⟨A,hA,hAB⟩ := LeadingProfile.cutoff_jets_complex 2
  let k := max 0 K
  let M := 2*(A*C/d^2+2*A*C*(8/(7*d))/d) + 2*k*A*C/d
  refine ⟨M,by dsimp only [M,k]; positivity,?_⟩
  intro w P B μ t H hBd s y hy f hf hF hDF
  let D := 1+‖y‖
  let p : Q := (s,y)
  let χ (z : ℝ²) := (matchingCutoff (B.R/4) z : ℂ)
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hk : k = K := max_eq_right hK
  have hε := H.scales.2.2.2.1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hR : 0 < B.R := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : ‖y‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact (mem_ball_zero_iff.mp hy).trans (by linarith only [hR])
  have hR₄ : B.R/4 = d/B.ε := by rw [FilamentData.R,hBd]; ring
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth _)
  have hχQ : ContDiff ℝ ∞ (χ ∘ Prod.snd : Q → ℂ) := hχ.comp contDiff_snd
  have hχ₁ (z u : ℝ²) : along (vertical u) (χ ∘ Prod.snd) (s,z) = (fderiv ℝ χ z) u :=
    along_vertical_eq (g := fun _ z ↦ χ z) (p := (s,z)) u (hχQ.differentiable (by simp) _)
  have hχ₂ (u : ℝ²) : along (vertical u) (along (vertical u) (χ ∘ Prod.snd)) p =
      iteratedFDeriv ℝ 2 χ y (fun _ ↦ u) := by
    have hh := along_vertical_eq (g := fun s z ↦ along (vertical u) (χ ∘ Prod.snd) (s,z))
      (p := p) u ((along_smooth contDiffAt_const hχQ.contDiffAt).differentiableAt (by simp))
    change _ = _ at hh
    change along (vertical u) (along (vertical u) (χ ∘ Prod.snd)) p =
      fderiv ℝ (fun z ↦ along (vertical u) (χ ∘ Prod.snd) (s,z)) y u at hh
    rw [hh]
    simp_rw [hχ₁]
    have h := SymbolCalculus.normalOp_iterated_apply isOpen_univ hχ.contDiffOn
      (mem_univ y) (Fin.init (fun _ : Fin 2 ↦ u)) u
    rw [iteratedFDeriv_one_apply,Fin.snoc_init_self] at h
    exact h
  let κ := tubeCurvature B t s
  let g := -(tubeMetric B t p)⁻¹ • κ
  have hg : curvatureDirection B t p = (0,g) := rfl
  have hχg : along (curvatureDirection B t) (χ ∘ Prod.snd) p = fderiv ℝ χ y g := by
    change _root_.fderiv ℝ (χ ∘ Prod.snd) p (curvatureDirection B t p) = _
    rw [hg]
    exact hχ₁ y g
  by_cases hnear : ‖y‖ < 7/8*(B.R/4)
  · have hh : χ =ᶠ[𝓝 y] fun _ ↦ (1:ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hnear] with z hz
      change ((matchingCutoff (B.R/4) z : ℝ) : ℂ) = _
      rw [Matching.cutoff_one (by positivity) hz.le,Complex.ofReal_one]
    have h₁ : fderiv ℝ χ y = 0 := by rw [hh.fderiv_eq]; simp
    have h₂ : iteratedFDeriv ℝ 2 χ y = 0 := by
      rw [(hh.iteratedFDeriv ℝ 2).eq_of_nhds]
      exact congrFun (iteratedFDeriv_succ_const (𝕜 := ℝ) (E := ℝ²) 1 (1:ℂ)) _
    change ‖(∑ i : Fin 2, (along (vertical (en i)) (along (vertical (en i)) (χ ∘ Prod.snd)) p * f p +
      2 * along (vertical (en i)) (χ ∘ Prod.snd) p * along (vertical (en i)) f p)) +
      along (curvatureDirection B t) (χ ∘ Prod.snd) p * f p‖ ≤ _
    have hV₁ (i : Fin 2) : along (vertical (en i)) (χ ∘ Prod.snd) p = 0 := by
      change along (vertical (en i)) (χ ∘ Prod.snd) (s,y) = 0
      rw [hχ₁,h₁]
      simp
    have hV₂ (i : Fin 2) : along (vertical (en i)) (along (vertical (en i)) (χ ∘ Prod.snd)) p = 0 := by
      rw [hχ₂,h₂]
      simp
    have hVg : along (curvatureDirection B t) (χ ∘ Prod.snd) p = 0 := by rw [hχg,h₁]; simp
    simp only [hV₁,hV₂,hVg,zero_mul,mul_zero,add_zero,Finset.sum_const_zero,norm_zero]
    positivity
  · have hscale : D⁻¹ ≤ (8/(7*d))*B.ε := by
      have hh : 7/8*(d/B.ε) ≤ D := by rw [← hR₄]; dsimp only [D]; linarith [le_of_not_gt hnear]
      refine (inv_anti₀ (by positivity) hh).trans_eq ?_
      field_simp [hd.ne',hε.ne']
    have hD₁ : C/D^2 ≤ (C/D)*((8/(7*d))*B.ε) := by
      rw [div_eq_mul_inv,← inv_pow,pow_two,← mul_assoc,← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hscale (by positivity)
    have hχD₁ : ‖fderiv ℝ χ y‖ ≤ (A/d)*B.ε := by
      have h := hAB (by positivity : 0 < B.R/4) 1 (by decide) y
      change ‖iteratedFDeriv ℝ 1 χ y‖ ≤ A*(B.R/4)⁻¹^1 at h
      rw [norm_iteratedFDeriv_one,hR₄,inv_div,pow_one] at h
      exact h.trans_eq (by ring)
    have hχD₂ : ‖iteratedFDeriv ℝ 2 χ y‖ ≤ (A/d^2)*B.ε^2 := by
      have h := hAB (by positivity : 0 < B.R/4) 2 (by decide) y
      change ‖iteratedFDeriv ℝ 2 χ y‖ ≤ A*(B.R/4)⁻¹^2 at h
      rw [hR₄,inv_div] at h
      exact h.trans_eq (by ring)
    have hunit (i : Fin 2) : ‖en i‖ = 1 := by simp
    have hfirst (i : Fin 2) : ‖along (vertical (en i)) (χ ∘ Prod.snd) p‖ ≤ (A/d)*B.ε := by
      change ‖along (vertical (en i)) (χ ∘ Prod.snd) (s,y)‖ ≤ _
      rw [hχ₁]
      exact (((fderiv ℝ χ y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hχD₁ (norm_nonneg _))).trans_eq
        (by rw [hunit,mul_one])
    have hsecond (i : Fin 2) : ‖along (vertical (en i)) (along (vertical (en i)) (χ ∘ Prod.snd)) p‖ ≤
        (A/d^2)*B.ε^2 := by
      rw [hχ₂]
      exact (((iteratedFDeriv ℝ 2 χ y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hχD₂ (by positivity))).trans_eq (by simp only [hunit,Finset.prod_const_one,mul_one])
    have hdf (i : Fin 2) : ‖along (vertical (en i)) f p‖ ≤ (C/D)*((8/(7*d))*B.ε) := by
      have hh := along_vertical_eq (g := fun s z ↦ f (s,z)) (p := p) (en i) hf
      change along (vertical (en i)) f p = _ at hh
      rw [hh]
      exact ((((fderiv ℝ (fun z ↦ f (s,z)) y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hDF (norm_nonneg _))).trans_eq (by rw [hunit,mul_one])).trans hD₁
    have hmetric : (1:ℝ)/2 ≤ tubeMetric B t p := (Exterior.tubeFactor_bounds H.tube s hR'.le).1
    have hmetric₀ := (by norm_num : (0:ℝ) < 1/2).trans_le hmetric
    have hginv : (tubeMetric B t p)⁻¹ ≤ 2 :=
      (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hmetric).trans_eq (by norm_num)
    have hg₀ : ‖g‖ ≤ 2*K*B.ε := by
      rw [show g = -(tubeMetric B t p)⁻¹ • κ from rfl,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hmetric₀)]
      exact (mul_le_mul hginv (H.curvature s) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hc : ‖along (curvatureDirection B t) (χ ∘ Prod.snd) p‖ ≤ (A/d)*B.ε*(2*K*B.ε) := by
      rw [hχg]
      exact ((fderiv ℝ χ y).le_opNorm g).trans (mul_le_mul hχD₁ hg₀ (norm_nonneg _) (by positivity))
    have hterm (i : Fin 2) : ‖along (vertical (en i)) (along (vertical (en i)) (χ ∘ Prod.snd)) p * f p +
        2 * along (vertical (en i)) (χ ∘ Prod.snd) p * along (vertical (en i)) f p‖ ≤
          (A*C/d^2+2*A*C*(8/(7*d))/d)*B.ε^2/D := by
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
      exact (add_le_add (mul_le_mul (hsecond i) hF (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hfirst i) (by norm_num)) (hdf i) (norm_nonneg _)
          (by positivity))).trans_eq (by ring)
    let htermFun (i : Fin 2) := along (vertical (en i)) (along (vertical (en i)) (χ ∘ Prod.snd)) p * f p +
        2 * along (vertical (en i)) (χ ∘ Prod.snd) p * along (vertical (en i)) f p
    have hsum : ‖∑ i : Fin 2, htermFun i‖ ≤ 2*((A*C/d^2+2*A*C*(8/(7*d))/d)*B.ε^2/D) := by
      rw [Fin.sum_univ_two]
      exact ((norm_add_le ..).trans (add_le_add (hterm 0) (hterm 1))).trans_eq (by ring)
    change ‖(∑ i : Fin 2, htermFun i) + along (curvatureDirection B t) (χ ∘ Prod.snd) p * f p‖ ≤ _
    have hprod : ‖along (curvatureDirection B t) (χ ∘ Prod.snd) p * f p‖ ≤
        (A/d)*B.ε*(2*K*B.ε)*(C/D) := by
      rw [norm_mul]
      exact mul_le_mul hc hF (norm_nonneg _) (by positivity)
    refine ((norm_add_le ..).trans (add_le_add hsum hprod)).trans_eq ?_
    dsimp only [M]
    rw [hk]
    ring

end GPFilament.StaticLift

end
