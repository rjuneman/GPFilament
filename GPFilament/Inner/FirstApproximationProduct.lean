/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationScaled
public import GPFilament.Basic.Equation
import GPFilament.Approximation.StageRegularExterior
import GPFilament.Approximation.MotionTaylorRemainder
import GPFilament.Approximation.SlowSourceTime

/-! # The global residual estimate across the vortex zero -/

@[expose] public noncomputable section

open Set Function ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian

namespace GPFilament.FirstApproximation

open PhaseKernel StageRegular MotionTaylor

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

private theorem jet_scale {S : Set P} {f : P → ℂ} {n : ℕ} {B : ℝ} (h : JetBound n S f B)
    (hu : UniqueDiffOn ℝ S) (a : ℂ) : JetBound n S (fun p ↦ a*f p) (‖a‖*B) := by
  refine ⟨by positivity [h.nonneg],h.smooth.const_smul a,?_⟩
  intro k hk p hp
  change ‖iteratedFDerivWithin ℝ k (a • f) S p‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((h.smooth p hp).of_le (by simp)) hu hp,norm_smul]
  exact mul_le_mul_of_nonneg_left (h.bound k hk p hp) (norm_nonneg _)

private theorem jet_product {S : Set P} {f g : P → ℂ} {n : ℕ} {A B : ℝ}
    (hu : UniqueDiffOn ℝ S) (hf : JetBound n S f A) (hg : JetBound n S g B) :
    JetBound n S (f*g) ((2:ℝ)^n*A*B) := by
  have H := hf.bilinear (ContinuousLinearMap.mul ℝ ℂ) hg hu
  refine H.mono ?_
  have h : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]
      exact opNorm_le_bound _ (norm_nonneg _) (fun w ↦ le_of_eq (norm_mul z w))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hf.nonneg) hg.nonneg

private theorem jet_conj {S : Set P} {f : P → ℂ} {n : ℕ} {B : ℝ}
    (hu : UniqueDiffOn ℝ S) (h : JetBound n S f B) :
    JetBound n S (fun p ↦ conj (f p)) B := by
  exact ((h.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hu).mono
    (by rw [Complex.conjCLE_norm,one_mul])).congr (fun _ _ ↦ rfl)

def differential (ε T : ℝ) (u : ℝ³ → ℝ → ℂ) (p : P) : ℂ :=
  (ε ^ 2 * |Real.log ε|) • (Complex.I * derivWithin (u p.1) (Icc 0 T) p.2) +
    ε ^ 2 • (Δ (u · p.2)) p.1

theorem differential_jet {ε T G B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T)
    (_hG : 1 ≤ G) (hlog : |Real.log ε| ≤ G) {n : ℕ} {u : ℝ³ → ℝ → ℂ}
    (hu : ScaledJet ε T (n+2) (uncurry u) B) :
    ScaledJet ε T n (differential ε T u) ((G+3)*B) := by
  let S := domain univ (T/ε)
  let f := uncurry u
  let D (v : P) (g : P → ℂ) := ε • direction univ T v g
  let X (j : Fin 3) := D (spaceDir j) (D (spaceDir j) f)
  have hS := unique isOpen_univ (div_pos hT hε)
  have hU := unique isOpen_univ hT
  have htime := (hu.of_le_order (by omega : n+1 ≤ n+2))
  have hdt : JetBound n S (fun p ↦ D timeDir f (ε • p)) B :=
    ScaledJet.dir hε hT htime timeDir (by simp [Prod.norm_def])
  have hx (j : Fin 3) : ‖spaceDir j‖ ≤ 1 := by
    simp [Prod.norm_def,EuclideanSpace.orthonormal_single.1]
  have hdx (j : Fin 3) : ScaledJet ε T (n+1) (D (spaceDir j) f) B :=
    ScaledJet.dir hε hT hu _ (hx j)
  have hdxx (j : Fin 3) : JetBound n S (fun p ↦ X j (ε • p)) B :=
    ScaledJet.dir hε hT (hdx j) _ (hx j)
  have hsum : JetBound n S (fun p ↦ ∑ j : Fin 3, X j (ε • p)) (3*B) := by
    simpa only [Fin.sum_univ_three,show B+B+B=3*B by ring] using
      ((hdxx 0).add (hdxx 1) hS).add (hdxx 2) hS
  have hv : ‖((ε * |Real.log ε| : ℝ) : ℂ) * Complex.I‖ ≤ G := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ε * |Real.log ε|)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε₁).trans hlog
  have hB : 0 ≤ B := hu.nonneg
  have hScale := (jet_scale hdt hS (((ε * |Real.log ε| : ℝ) : ℂ) * Complex.I)).mono
    (mul_le_mul_of_nonneg_right hv hB)
  refine ((hScale.add hsum hS).mono (by linarith)).congr (fun p hp ↦ ?_)
  let q : P := ε • p
  have hq : q ∈ domain univ T := ⟨mem_univ _,SlowExterior.physical_mem hε hp.2⟩
  have hs : ContDiffOn ℝ ∞ f (domain univ T) := ScaledJet.smooth hε hT hu
  have hD (j : Fin 3) : X j q = ε^2 • direction univ T (spaceDir j)
      (direction univ T (spaceDir j) f) q := by
    let g := direction univ T (spaceDir j) f
    have hg : ContDiffOn ℝ ∞ g (domain univ T) :=
      (ContinuousLinearMap.apply ℝ ℂ (spaceDir j)).contDiff.comp_contDiffOn
        (hs.fderivWithin hU (by simp))
    have hd := (((hg q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.const_smul ε)
      |>.fderivWithin (hU q hq)
    change ε • fderivWithin ℝ (ε • g) (domain univ T) q (spaceDir j) = _
    rw [hd]
    change ε • (ε • fderivWithin ℝ g (domain univ T) q (spaceDir j)) = _
    rw [smul_smul,pow_two]
    rfl
  change differential ε T u q =
    ((ε * |Real.log ε| : ℝ) : ℂ)*Complex.I * D timeDir f q + ∑ j, X j q
  rw [show (∑ j, X j q) = ε^2 • (Δ (u · q.2)) q.1 by
    simpa only [Finset.smul_sum, hD, f, uncurry_def] using congrArg (fun x : ℂ ↦ ε^2 • x)
      (spatial_laplacian isOpen_univ hT hs hq).symm]
  have hdtq := time_direction hT hq hs
  change direction univ T timeDir f q = derivWithin (u q.1) (Icc 0 T) q.2 at hdtq
  unfold differential
  change _ = _ * (ε • direction univ T timeDir f q) + _
  rw [hdtq]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

private theorem residual_add_difference {ε T : ℝ} (_hT : 0 < T)
    {u q : ℝ³ → ℝ → ℂ} (hu : ContDiffOn ℝ ∞ (uncurry u) (domain univ T))
    (hq : ContDiffOn ℝ ∞ (uncurry q) (domain univ T)) (p : P) (hp : p ∈ domain univ T) :
    gpResidual ε T (u+q) p.1 p.2 = gpResidual ε T u p.1 p.2 + differential ε T q p +
      (q p.1 p.2 - (q p.1 p.2 * (u+q) p.1 p.2 * conj ((u+q) p.1 p.2) +
        u p.1 p.2 * q p.1 p.2 * conj ((u+q) p.1 p.2) +
        u p.1 p.2 * u p.1 p.2 * conj (q p.1 p.2))) := by
  have hs {f : ℝ³ → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ T)) :
      ContDiff ℝ ∞ (f · p.2) := contDiffOn_univ.mp
    (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,hp.2⟩))
  have ht {f : ℝ³ → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (domain univ T)) :
      DifferentiableWithinAt ℝ (f p.1) (Icc 0 T) p.2 :=
    (((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx⟩)) p.2 hp.2).differentiableWithinAt (by simp))
  unfold gpResidual differential
  rw [show (u+q) p.1 = u p.1+q p.1 from rfl,derivWithin_add (ht hu) (ht hq),
    show (fun x ↦ (u+q) x p.2) = (u · p.2)+(q · p.2) from rfl,
    (((hs hu).contDiffAt.of_le (by simp)) : ContDiffAt ℝ 2 (u · p.2) p.1).laplacian_add
      ((hs hq).contDiffAt.of_le (by simp))]
  simp only [Pi.add_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.mul_conj, Complex.sq_norm, map_add]
  ring

set_option maxHeartbeats 1200000 in
theorem perturbed_residual_jet (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε T G B A J : ℝ} {u q : ℝ³ → ℝ → ℂ}, 0 < ε → ε ≤ 1 → 0 < T →
      1 ≤ G → |Real.log ε| ≤ G → 1 ≤ B → J ≤ 1 →
      ScaledJet ε T (n+2) (uncurry u) B → ScaledJet ε T (n+2) (uncurry q) J →
      ScaledJet ε T n (uncurry (gpResidual ε T u)) A →
      ScaledJet ε T n (uncurry (gpResidual ε T (u+q))) (C*G*B^2*(A+J)) := by
  let D := (2:ℝ)^n
  let C := 5+7*D^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro ε T G B A J u q hε hε₁ hT hG hlog hB hJ hu hq hA
  let S := domain univ (T/ε)
  let f (p : P) := uncurry u (ε • p)
  let g (p : P) := uncurry q (ε • p)
  let v := f+g
  have hS := unique isOpen_univ (div_pos hT hε)
  have hf : JetBound n S f B := hu.of_le_order (by omega)
  have hg : JetBound n S g J := hq.of_le_order (by omega)
  have hv : JetBound n S v (2*B) := (hf.add hg hS).mono (by linarith)
  have hV := jet_conj hS hv
  have hQ := jet_conj hS hg
  have h₁ := jet_product hS (jet_product hS hg hv) hV
  have h₂ := jet_product hS (jet_product hS hf hg) hV
  have h₃ := jet_product hS (jet_product hS hf hf) hQ
  have hsum := (h₁.add h₂ hS).add h₃ hS
  have hneg := jet_scale hsum hS (-1)
  have hnon := hg.add hneg hS
  have hDiff := differential_jet hε hε₁ hT hG hlog hq
  have raw := (hA.add hDiff hS).add hnon hS
  have hBound : A + (G+3)*J +
      (J + ‖(-1:ℂ)‖ * (D*(D*J*(2*B))*(2*B) + D*(D*B*J)*(2*B) + D*(D*B*B)*J)) ≤
      C*G*B^2*(A+J) := by
    have hG₀ : 0 ≤ G := by linarith
    have hB₀ : 0 ≤ B := by linarith
    have hJB : 0 ≤ J := hg.nonneg
    have hA₀ : 0 ≤ A := hA.nonneg
    have hGB : 1 ≤ G*B^2 := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hB)
    have hGj : G+4 ≤ 5*(G*B^2) := by
      have hh := le_mul_of_one_le_right hG₀ (one_le_pow₀ hB (n := 2))
      linarith
    have hDj : 7*D^2*B^2 ≤ 7*D^2*(G*B^2) := by
      gcongr
      exact le_mul_of_one_le_left (sq_nonneg B) hG
    rw [norm_neg,norm_one]
    dsimp [C]
    have hbase := mul_le_mul_of_nonneg_right hGB hA₀
    have htime := mul_le_mul_of_nonneg_right hGj hJB
    have hspace := mul_le_mul_of_nonneg_right hDj hJB
    have hrest : G*B^2*A ≤ (5+7*D^2)*(G*B^2*A) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg D])
    nlinarith only [hbase,htime,hspace,hrest]
  refine (raw.mono hBound).congr (fun p hp ↦ ?_)
  have hp' : ε • p ∈ domain univ T := ⟨mem_univ _,SlowExterior.physical_mem hε hp.2⟩
  have h := residual_add_difference (ε := ε) hT (hu.smooth hε hT) (hq.smooth hε hT) _ hp'
  simpa only [f,g,v,Pi.add_apply,neg_one_mul,sub_eq_add_neg,uncurry_def,Pi.mul_apply] using h

end GPFilament.FirstApproximation
