/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleWork
import all GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.DipoleJets
import all GPFilament.Wave.DipoleBalance
import all GPFilament.Wave.DipoleSignal
import all GPFilament.Wave.DipoleWork
import all GPFilament.Wave.Energy

/-! # The uniform first-order energy of dipole waves -/

@[expose] public section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology

noncomputable section

namespace GPFilament.Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)
local notation "e" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)

private theorem potential_divergence {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (x : ℝ³) :
    (∑ i : Fin 3, fderiv ℝ (newtonPotential (densityDir η i)) x (e i)) = -η x := by
  let V := newtonPotential η
  have hV := (potential_smooth_deriv hη hs).1
  have he (i : Fin 3) : newtonPotential (densityDir η i) = fun y ↦ fderiv ℝ V y (e i) :=
    funext fun y ↦ ((potential_smooth_deriv hη hs).2 y _).symm
  simp_rw [he]
  have hD := congrFun (potential_laplacian hη hs) x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)] at hD
  simp_rw [EuclideanSpace.basisFun_apply] at hD
  refine Eq.trans ?_ hD
  apply Finset.sum_congr rfl
  intro i _
  rw [jet_step hV]
  simp only [iteratedFDeriv_one_apply]
  rfl

private theorem potentialWave_initial {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (x : ℝ³) :
    energyDensity (potentialWave η c) (x,0) = 0 := by
  let F (x : ℝ³) (t : ℝ) := c t*newtonPotential η x
  let W := potentialWave η c
  have hF : ContDiff ℝ ∞ (uncurry F) := potentialSource_smooth hη hs hc
  have hW := potentialWave_smooth hη hs hc
  have htime : dir temporal W (x,0) = 0 :=
    (dir_time hW x 0).deriv.symm.trans (kirchhoff_global_solves hF x).2.1
  have he : (fun y ↦ W (y,0)) = 0 := funext fun y ↦ (kirchhoff_global_solves hF y).1
  have hs' (i : Fin 3) : dir (spatial i) W (x,0) = 0 := by
    rw [← dir_space hW,he,fderiv_zero]
    rfl
  change energyDensity W (x,0) = _
  simp [energyDensity,htime,hs']

private theorem potentialWave_dir_energy {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∃ C ≥ 0, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T → ContDiff ℝ ∞ c →
      (∀ s ∈ Icc 0 T, |c s| ≤ A) → ∀ i t, t ∈ Icc 0 T →
        Integrable (fun x ↦ energyDensity (potentialWave (densityDir η i) c) (x,t)) ∧
        ∫ x, energyDensity (potentialWave (densityDir η i) c) (x,t) ≤ (C*√(1+T)*A)^2 := by
  obtain ⟨R₀,hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ³)).mp hs.isCompact.isBounded
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hsR := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨D,hD,hDb⟩ := potentialWave_temporal_le hη hs hR hsR
  let I := ∫ x, ‖η x‖
  have hI : 0 ≤ I := integral_nonneg (fun _ ↦ norm_nonneg _)
  let C := √(2*D*I)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C,hC,fun {T A c} hT hc hAc i t ht ↦ ?_⟩
  let Ψ := potentialWave η c
  let W (j : Fin 3) := potentialWave (densityDir η j) c
  let f (j : Fin 3) := newtonPotential (densityDir η j)
  let g (j : Fin 3) (p : P) := c p.2*f j p.1
  have hA := (abs_nonneg _).trans (hAc 0 ⟨le_rfl,hT.le⟩)
  have hs' (j : Fin 3) := densityDir_compact hs j
  have hη' (j : Fin 3) := densityDir_smooth hη j
  have hcharge (j : Fin 3) : (∫ x, densityDir η j x) = 0 := integral_direction_zero hη hs _
  have hΨ := potentialWave_smooth hη hs hc
  have hW (j : Fin 3) := potentialWave_smooth (hη' j) (hs' j) hc
  have hf (j : Fin 3) := (potential_smooth_deriv (hη' j) (hs' j)).1
  have hW0 (j : Fin 3) (x : ℝ³) : energyDensity (W j) (x,0) = 0 :=
    potentialWave_initial (hη' j) (hs' j) hc x
  have hdec (j : Fin 3) := potentialWave_decay (hη' j) (hs' j) hc hT 2 2 (Or.inr ⟨rfl,hcharge j⟩)
  choose B hB hBw using hdec
  have hBd (j : Fin 3) {v : P} (hv : ‖v‖ ≤ 1) : JetBound (slab T) 1
      (fun p ↦ B j * decayWeight 2 p.1) (dir v (W j)) :=
    (hBw j).dir (hW j) hv
  have h0 {w : P → ℝ} {L : P → ℝ} (h : JetBound (slab T) 0 L w) (p : P) (hp : p ∈ slab T) :
      ‖w p‖ ≤ L p := by simpa only [norm_iteratedFDeriv_zero] using h 0 le_rfl p hp
  have hbal (j : Fin 3) := quadratic_energy_balance (w := W j) (g := g j) (T := T) (hW j) (hB j)
    (fun p hp v hv ↦ h0 (fun k hk ↦ hBd j hv k (by omega)) p hp)
    (fun p hp u v hu hv ↦ h0 ((hBd j hv).dir (dir_smooth (hW j) v) hu) p hp)
    (fun p hp ↦ kirchhoff_waveOp (G := fun x s ↦ c s*f j x)
      (potentialSource_smooth (hη' j) (hs' j) hc) p hp.le) ht
  have hSumWork (r : ℝ) (hr : r ∈ Ioc 0 t) :
      (∑ j, ∫ x, g j (x,r)*dir temporal (W j) (x,r)) =
        c r * ∫ x, η x*dir temporal Ψ (x,r) := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans ht.2⟩
    let u (x : ℝ³) := dir temporal Ψ (x,r)
    have hu : ContDiff ℝ ∞ u := (dir_smooth hΨ temporal).comp (contDiff_id.prodMk contDiff_const)
    have hd (j : Fin 3) (x : ℝ³) : fderiv ℝ u x (e j) = dir temporal (W j) (x,r) := by
      have hh : (fun s ↦ dir (spatial j) Ψ (x,s)) =ᶠ[𝓝 r] (fun s ↦ W j (x,s)) := by
        filter_upwards [Ioi_mem_nhds hr.1] with s hss
        exact potentialWave_space hη hs hc j hss.le
      rw [dir_space (dir_smooth hΨ temporal),dir_comm hΨ (spatial j) temporal,
        ← (dir_time (dir_smooth hΨ (spatial j)) x r).deriv,hh.deriv_eq,
        (dir_time (hW j) x r).deriv]
    obtain ⟨K,hK,hKb⟩ := potentialWave_decay hη hs hc hT 1 1 (Or.inl rfl)
    have huB (x : ℝ³) : ‖u x‖ ≤ K*decayWeight 1 x :=
      h0 (hKb.dir hΨ norm_temporal.le) (x,r) ⟨mem_univ _,hrT⟩
    have hfB (j : Fin 3) := potential_decay (hη' j) (hs' j) 2 (Or.inr ⟨rfl,hcharge j⟩)
    choose J hJ hJ' using hfB
    let J₀ := ∑ j, J j
    let B₀ := ∑ j, B j
    have hJ₀ : 0 ≤ J₀ := Finset.sum_nonneg fun j _ ↦ hJ j
    have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun j _ ↦ hB j
    have hJle (j : Fin 3) : J j ≤ J₀ := Finset.single_le_sum (f := J) (fun j _ ↦ hJ j) (Finset.mem_univ _)
    have hBle (j : Fin 3) : B j ≤ B₀ := Finset.single_le_sum (f := B) (fun j _ ↦ hB j) (Finset.mem_univ _)
    have hdu (j : Fin 3) (x : ℝ³) : ‖fderiv ℝ u x (e j)‖ ≤ B j*decayWeight 2 x := by
      rw [hd j x]
      exact h0 (fun k hk ↦ hBd j norm_temporal.le k (by omega)) (x,r) ⟨mem_univ _,hrT⟩
    have hdiv : (fun x ↦ ∑ i, fderiv ℝ (f i) x (e i)) = -η := funext (potential_divergence hη hs)
    have hwork := divergence_work hf hu hJ₀ hK hB₀
      (fun j x ↦ (hJ' j x).trans (mul_le_mul_of_nonneg_right (hJle j) (decayWeight_pos _ _).le))
      huB (fun j x ↦ (hdu j x).trans (mul_le_mul_of_nonneg_right (hBle j) (decayWeight_pos _ _).le))
      (by rw [hdiv]; exact hs.neg)
    have hi (j : Fin 3) : Integrable (fun x ↦ f j x * fderiv ℝ u x (e j)) :=
      integrable_quadratic_mul (hf j).continuous (smooth_direction hu _).continuous
        (fun x ↦ (hJ' j x).trans (mul_le_mul_of_nonneg_right (hJle j) (decayWeight_pos _ _).le))
        (fun x ↦ (hdu j x).trans (mul_le_mul_of_nonneg_right (hBle j) (decayWeight_pos _ _).le)) hJ₀
    change (∫ x, ∑ i, f i x * fderiv ℝ u x (e i)) =
      -(∫ x, (fun y ↦ ∑ i, fderiv ℝ (f i) y (e i)) x * u x) at hwork
    rw [hdiv] at hwork
    simp only [Pi.neg_apply,neg_mul,integral_neg,neg_neg] at hwork
    simp only [g,mul_assoc,← hd]
    simp_rw [integral_const_mul]
    rw [← Finset.mul_sum,← integral_finsetSum Finset.univ (fun j _ ↦ hi j),hwork]
  have hηI : Integrable (fun x ↦ ‖η x‖) := hη.continuous.norm.integrable_of_hasCompactSupport (μ := volume) hs.norm
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 t) :
      -2 * ∑ j, ∫ x, g j (x,r)*dir temporal (W j) (x,r) ≤ 2*D*I*A^2 := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans ht.2⟩
    rw [hSumWork r hr]
    have hwork : ‖∫ x, η x*dir temporal Ψ (x,r)‖ ≤ D*A*I := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hηI.const_mul _)
      refine .of_forall fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : ℝ³) R
      · rw [norm_mul,mul_comm (D*A)]
        exact mul_le_mul_of_nonneg_left (hDb hT hc hAc x hx r hrT) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsR h)),zero_mul,norm_zero,mul_zero]
    calc
      _ ≤ ‖(-2:ℝ)*(c r * ∫ x, η x*dir temporal Ψ (x,r))‖ := le_abs_self _
      _ ≤ _ := by
        rw [norm_mul,norm_mul,show ‖(-2:ℝ)‖ = 2 by norm_num]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (hAc r hrT) hwork (norm_nonneg _) hA)
          (by norm_num)).trans_eq (by ring)
  have hsum : (∑ j, ∫ x, energyDensity (W j) (x,t)) ≤ t*(2*D*I*A^2) := by
    have hh (j : Fin 3) := (hbal j).2.2
    simp_rw [hW0,integral_zero,sub_zero] at hh
    simp_rw [hh,← Finset.mul_sum,← intervalIntegral.integral_finsetSum (fun j _ ↦ (hbal j).2.1)]
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht.1]
    have hI' := (integrable_finsetSum Finset.univ
      (fun j _ ↦ ((hbal j).2.1).1)).const_mul (-2)
    exact (setIntegral_mono_on hI' (integrable_const _) measurableSet_Ioc hbound).trans_eq (by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.1,sub_zero,smul_eq_mul])
  refine ⟨(hbal i).1 t ht,?_⟩
  have hle := Finset.single_le_sum (f := fun j ↦ ∫ x, energyDensity (W j) (x,t))
    (fun j _ ↦ integral_nonneg (fun _ ↦ by unfold energyDensity; positivity)) (Finset.mem_univ i)
  refine hle.trans (hsum.trans ?_)
  dsimp [C]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*D*I),Real.sq_sqrt (by positivity : 0 ≤ 1+T)]
  nlinarith only [mul_le_mul_of_nonneg_right (show t ≤ 1+T by linarith [ht.2])
    (show 0 ≤ 2*D*I*A^2 by positivity)]

end GPFilament.Wave

end
