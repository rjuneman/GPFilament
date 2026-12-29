/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Core
import GLSolvability.Proof.Elliptic.InteriorGradientScaled
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Interior derivative estimates for the planar inverse -/

@[expose] public section

open Set Metric Function InnerProductSpace
open scoped ContDiff Laplacian Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℝ²) (u : ℝ² → F) (x : ℝ²) : F := fderiv ℝ u x d

private theorem directional_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ² → F} (hu : ContDiff ℝ ∞ u) (d : ℝ²) :
    ContDiff ℝ ∞ (directional d u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem directional_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ² → F} (hu : ContDiff ℝ ∞ u) (d e : ℝ²) :
    directional d (directional e u) = directional e (directional d u) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const e), fderiv_clm_apply hd (differentiableAt_const d)]
  simpa using (hu.contDiffAt (x := x).isSymmSndFDerivAt (by simp)) d e

private theorem laplacian_eq_directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ² → F} (hu : ContDiff ℝ ∞ u) :
    Δ u = fun x => ∑ i, directional ((stdOrthonormalBasis ℝ ℝ²) i)
      (directional ((stdOrthonormalBasis ℝ ℝ²) i) u) x := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := (hu.contDiffAt (x := x).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply]
  change _ = fderiv ℝ (fun y => fderiv ℝ u y _) x _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

private theorem laplacian_directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ² → F} (hu : ContDiff ℝ ∞ u) (d : ℝ²) :
    Δ (directional d u) = directional d (Δ u) := by
  let e := stdOrthonormalBasis ℝ ℝ²
  rw [laplacian_eq_directional (directional_smooth hu d), laplacian_eq_directional hu]
  funext x
  have he (i : _) : ContDiff ℝ ∞ (directional (e i) (directional (e i) u)) :=
    directional_smooth (directional_smooth hu (e i)) (e i)
  conv_rhs =>
    change (fderiv ℝ (fun y => ∑ i, directional (e i) (directional (e i) u) y) x) d
    rw [fderiv_fun_sum (fun i _ => (he i).differentiable (by simp) x)]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change directional (e i) (directional (e i) (directional d u)) x =
    directional d (directional (e i) (directional (e i) u)) x
  rw [directional_comm hu (e i) d, directional_comm (directional_smooth hu (e i)) (e i) d]

private theorem laplacian_iterated_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ² → F} (hu : ContDiff ℝ ∞ u) {n : ℕ} (v : Fin n → ℝ²) :
    Δ (fun x => iteratedFDeriv ℝ n u x v) = fun x => iteratedFDeriv ℝ n (Δ u) x v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiff : ContDiff ℝ ∞ (Δ u) := by
      rw [laplacian_eq_directional hu]
      exact ContDiff.sum fun _ _ => directional_smooth (directional_smooth hu _) _
    have hv (f : ℝ² → F) (hf : ContDiff ℝ ∞ f) :
        (fun x => iteratedFDeriv ℝ (n + 1) f x v) =
          directional (v 0) (fun x => iteratedFDeriv ℝ n f x (Fin.tail v)) := by
      funext x
      exact (hf.differentiable_iteratedFDeriv (by simp) x).iteratedFDeriv_succ_apply_left'
    rw [hv u hu, hv (Δ u) hdiff, laplacian_directional, ih (Fin.tail v)]
    exact (ContinuousMultilinearMap.apply ℝ _ _ (Fin.tail v)).contDiff.comp
      (hu.iteratedFDeriv_right (m := ∞) (by simp))

/-- An interior Poisson estimate for one further derivative, with the same constant in each order. -/
theorem exists_interior_iteratedFDeriv_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ² → ℂ), ContDiff ℝ ∞ u → ∀ (x : ℝ²) (r U G : ℝ) (n : ℕ),
      0 < r →
      (∀ y ∈ ball x r, ‖iteratedFDeriv ℝ n u y‖ ≤ U) →
      (∀ y ∈ ball x r, ‖iteratedFDeriv ℝ n (Δ u) y‖ ≤ G) →
      ‖iteratedFDeriv ℝ (n + 1) u x‖ ≤ K * (U / r + r * G) := by
  obtain ⟨K, hK⟩ := GLSolvability.interior_gradient_estimate_scaled ℂ 0
  refine ⟨max K 0, le_max_right .., fun u hu x r U G n hr hU hG => ?_⟩
  have hU₀ := (norm_nonneg _).trans (hU x (mem_ball_self hr))
  have hG₀ := (norm_nonneg _).trans (hG x (mem_ball_self hr))
  have hKUG : 0 ≤ max K 0 * (U / r + r * G) := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hKUG fun v => ?_
  let V := fun y => iteratedFDeriv ℝ n u y (Fin.tail v)
  let P := ∏ i, ‖Fin.tail v i‖
  have hP : 0 ≤ P := by unfold P; positivity
  have hV : ContDiff ℝ ∞ V := (ContinuousMultilinearMap.apply ℝ _ _ (Fin.tail v)).contDiff.comp
    (hu.iteratedFDeriv_right (by simp))
  have he := laplacian_iterated_apply hu (Fin.tail v)
  have hU' y (hy : y ∈ ball x r) : ‖V y‖ ≤ U * P :=
    ((iteratedFDeriv ℝ n u y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hU y hy) hP)
  have hG' y (hy : y ∈ ball x r) : ‖Δ V y‖ ≤ G * P := by
    change ‖Δ (fun y => iteratedFDeriv ℝ n u y (Fin.tail v)) y‖ ≤ _
    rw [he]
    exact ((iteratedFDeriv ℝ n (Δ u) y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hG y hy) hP)
  have hest := hK V (Δ V) 0 0 x r (U * P) (G * P) hr (fun y _ => hV.contDiffAt.of_le (by simp))
    (by simp) (by simp) (by simp) hU' hG'
  have hest' := hest.trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
    (show 0 ≤ U * P / r + r * (G * P) by positivity))
  rw [(hu.differentiable_iteratedFDeriv (by simp) x).iteratedFDeriv_succ_apply_left']
  change ‖fderiv ℝ V x (v 0)‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ V x‖ * ‖v 0‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max K 0 * (U * P / r + r * (G * P)) * ‖v 0‖ :=
      mul_le_mul_of_nonneg_right hest' (norm_nonneg _)
    _ = _ := by rw [Fin.prod_univ_succ]; unfold P; simp only [Fin.tail]; ring

/-- Interior bounds through order `m` on a closed ball, using zeroth order control on a larger ball. -/
theorem exists_core_derivative_bound {Q : ℝ² → ℂ →L[ℝ] ℂ} (hQ : ContDiff ℝ ∞ Q)
    (m : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : ℝ² → ℂ} {A : ℝ}, 0 ≤ A →
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ f → (∀ x, Δ u x + Q x (u x) = f x) →
      (∀ x, ‖x‖ ≤ R + m → ‖u x‖ ≤ A) →
      (∀ n ≤ m, ∀ x, ‖x‖ ≤ R + m → ‖iteratedFDeriv ℝ n f x‖ ≤ A) →
      ∀ n ≤ m, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ n u x‖ ≤ C * A := by
  induction m generalizing R with
  | zero =>
    refine ⟨1, zero_le_one, fun {_ _ _} _ _ _ _ hb _ n hn x hx => ?_⟩
    rw [Nat.le_zero.mp hn, norm_iteratedFDeriv_zero, one_mul]
    exact hb x (by simpa using hx)
  | succ m ih =>
    obtain ⟨D, hD, hrec⟩ := ih (R + 1)
    obtain ⟨K, hK, hgrad⟩ := exists_interior_iteratedFDeriv_bound
    have hQbound (n : Fin (m + 1)) : ∃ c : ℝ, 0 ≤ c ∧
        ∀ x, ‖x‖ ≤ R + 1 → ‖iteratedFDeriv ℝ (n : ℕ) Q x‖ ≤ c := by
      obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : ℝ²) (R + 1)).exists_bound_of_continuousOn
        (hQ.continuous_iteratedFDeriv (by simp : (n : ℕ) ≤ ∞)).continuousOn
      exact ⟨max c 0, le_max_right .., fun x hx => (hc x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..)⟩
    choose c hc hbound using hQbound
    let M' := ∑ i : Fin (m + 1), (m.choose i : ℝ) * c i
    have hM : 0 ≤ M' := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hc i)
    refine ⟨max D (K * (D + 1 + M' * D)), (hD.trans (le_max_left ..)), ?_⟩
    intro u f A hA hu hf he hu₀ hf₀ n hn x hx
    have hR : R + 1 + (m : ℝ) = R + (m + 1 : ℕ) := by push_cast; ring
    have hrecur := hrec hA hu hf he (fun y hy => hu₀ y (hR ▸ hy))
      (fun j hj y hy => hf₀ j (hj.trans (Nat.le_succ _)) y (hR ▸ hy))
    by_cases hnm : n ≤ m
    · exact (hrecur n hnm x (hx.trans (le_add_of_nonneg_right zero_le_one))).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hA)
    have heq : n = m + 1 := by omega
    subst n
    have hΔ : Δ u = f - fun y => Q y (u y) := funext fun y => eq_sub_of_add_eq (he y)
    have hΔb y (hy : ‖y‖ ≤ R + 1) : ‖iteratedFDeriv ℝ m (Δ u) y‖ ≤ (1 + M' * D) * A := by
      rw [hΔ, iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp))
        ((hQ.clm_apply hu).contDiffAt.of_le (by simp))]
      refine (norm_sub_le _ _).trans ((add_le_add (d := M' * D * A) (hf₀ m (Nat.le_succ _) y (by
        push_cast
        linarith [show (0 : ℝ) ≤ m by positivity])) ?_).trans_eq (by ring))
      refine (norm_iteratedFDeriv_clm_apply hQ hu y (by simp)).trans ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine (Finset.sum_le_sum
        (g := fun i : Fin (m + 1) => (m.choose i : ℝ) * c i * (D * A)) fun i _ => ?_).trans_eq ?_
      · exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hbound i y hy) (by positivity))
          (hrecur (m - (i : ℕ)) (Nat.sub_le ..) y hy)
          (norm_nonneg _) (by positivity [hc i])
      · unfold M'
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    have hball y (hy : y ∈ ball x 1) : ‖y‖ ≤ R + 1 := by
      have h := dist_triangle y x (0 : ℝ²)
      rw [dist_zero_right, dist_zero_right] at h
      linarith [mem_ball.mp hy]
    have hg := hgrad u hu x 1 (D * A) ((1 + M' * D) * A) m one_pos
      (fun y hy => hrecur m le_rfl y (hball y hy)) (fun y hy => hΔb y (hball y hy))
    refine hg.trans ?_
    calc
      _ = (K * (D + 1 + M' * D)) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hA

/-- Away from the origin, the phase-amplitude quotient of a smooth field is smooth. -/
theorem contDiffOn_psi_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : ContDiff ℝ ∞ h) : ContDiffOn ℝ ∞ (GLSolvability.psi w h) {0}ᶜ := by
  unfold GLSolvability.psi
  have hW : ContDiffOn ℝ ∞ (fun x => Complex.I * GLSolvability.vortex w x) {0}ᶜ :=
    (contDiffOn_const (c := Complex.I)).mul hw.toGL.contDiff_vortex.contDiffOn
  simp only [div_eq_mul_inv]
  exact hh.contDiffOn.mul (hW.inv fun x hx =>
    mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hx)))

private theorem norm_iteratedFDeriv_complex_le {g : ℝ² → ℂ} {n : ℕ} {x : ℝ²}
    (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n g x‖ ≤ ‖iteratedFDeriv ℝ n (fun y => (g y).re) x‖ +
      ‖iteratedFDeriv ℝ n (fun y => (g y).im) x‖ := by
  let L : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp Complex.ofRealCLM
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    simp [L, Complex.norm_real]
  have hR : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
  have h₁ : ContDiffAt ℝ n (Complex.reCLM ∘ g) x := Complex.reCLM.contDiff.contDiffAt.comp x hg
  have h₂ : ContDiffAt ℝ n (Complex.imCLM ∘ g) x := Complex.imCLM.contDiff.contDiffAt.comp x hg
  have he : g = (Complex.ofRealCLM ∘ (Complex.reCLM ∘ g)) + L ∘ (Complex.imCLM ∘ g) := by
    funext y
    simp [L, mul_comm Complex.I]
  calc
    _ = ‖iteratedFDeriv ℝ n
        ((Complex.ofRealCLM ∘ (Complex.reCLM ∘ g)) + L ∘ (Complex.imCLM ∘ g)) x‖ :=
      congrArg (fun f => ‖iteratedFDeriv ℝ n f x‖) he
    _ ≤ _ := by
      rw [iteratedFDeriv_add_apply (Complex.ofRealCLM.contDiff.contDiffAt.comp x h₁)
        (L.contDiff.contDiffAt.comp x h₂)]
      exact (norm_add_le ..).trans
        (add_le_add ((Complex.ofRealCLM.norm_iteratedFDeriv_comp_left h₁ le_rfl).trans
          (mul_le_of_le_one_left (norm_nonneg _) hR))
          ((L.norm_iteratedFDeriv_comp_left h₂ le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _) hL)))

/-- The source bounds in `HasOrder` control the Cartesian jets on any fixed ball. -/
theorem exists_hasOrder_core_extension {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b : ℝ)
    (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : ℝ} {h : ℝ² → ℂ}, ContDiff ℝ ∞ h → HasOrder w n A a b 0 h →
      ∀ j ≤ n, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ j h x‖ ≤ C * A := by
  let R' := max R 1
  let E := max 1 (R' ^ a) + max 1 (R' ^ b)
  let W := fun x => Complex.I * GLSolvability.vortex w x
  have hW : ContDiff ℝ ∞ W := contDiff_const.mul hw.toGL.contDiff_vortex
  have hbound (j : Fin (n + 1)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ (j : ℕ) W x‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ²) R).exists_bound_of_continuousOn
      (hW.continuous_iteratedFDeriv (by simp : (j : ℕ) ≤ ∞)).continuousOn
    exact ⟨max K 0, le_max_right .., fun x hx => (hK x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..)⟩
  choose K hK hbound using hbound
  let D := ∑ j : Fin (n + 1), K j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hK j
  have hE : 0 ≤ E := by unfold E; positivity
  let C := max 1 ((2 : ℝ) ^ n * D * E)
  refine ⟨C, le_max_left .., fun {A h} hh ho j hj x hx => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le n) 0 (by norm_num))
  by_cases hx₅ : ‖x‖ ≤ 5
  · exact (ho.core j hj x hx₅).trans (le_mul_of_one_le_left hA (le_max_left ..))
  let g := GLSolvability.psi w h
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hψ := contDiffOn_psi_smooth hw hh
  have hx₁ : 1 ≤ ‖x‖ := by linarith
  have hxn : x ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hx₁))
  have hrpow (d : ℝ) (i : ℕ) : ‖x‖ ^ (d - i) ≤ max 1 (R' ^ d) := by
    refine (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : d - i ≤ d)).trans ?_
    by_cases hd : 0 ≤ d
    · exact (Real.rpow_le_rpow (norm_nonneg _) (hx.trans (le_max_left ..)) hd).trans (le_max_right ..)
    · exact (Real.rpow_le_rpow_of_nonpos one_pos hx₁ (le_of_not_ge hd)).trans (by
        rw [Real.one_rpow]
        exact le_max_left ..)
  have hjet i (hi : i ≤ n) : ‖iteratedFDeriv ℝ i g x‖ ≤ E * A := by
    refine (norm_iteratedFDeriv_complex_le ((hψ.contDiffAt (hU.mem_nhds hxn)).of_le (by simp))).trans ?_
    have h₁ := ho.phase i hi x hx₁
    have h₂ := ho.amplitude i hi x hx₁
    simp only [pow_zero, mul_one] at h₁ h₂
    refine (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left (hrpow a i) hA))
      (h₂.trans (mul_le_mul_of_nonneg_left (hrpow b i) hA))).trans_eq (by unfold E; ring)
  have hWh i (hi : i ≤ n) : ‖iteratedFDeriv ℝ i W x‖ ≤ D := by
    let l : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact (hbound l x hx).trans (Finset.single_le_sum (fun m _ => hK m) (Finset.mem_univ l))
  have he : h =ᶠ[𝓝 x] W * g := by
    filter_upwards [hU.mem_nhds hxn] with y hy
    change h y = W y * GLSolvability.psi w h y
    rw [GLSolvability.psi, mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero
      (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hy)))]
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  have hg : ContDiffOn ℝ ∞ g U := hψ
  have hm := norm_iteratedFDerivWithin_mul_le (hW.contDiffOn : ContDiffOn ℝ ∞ W U) hg hU.uniqueDiffOn hxn
    (by simp : (j : ℕ∞ω) ≤ ∞)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hxn] at hm
  refine hm.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (D * (E * A)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hWh i (hi'.trans hj)) (hjet (j - i) ((Nat.sub_le ..).trans hj))
          (norm_nonneg _) hD) (by positivity)
    _ = 2 ^ j * (D * (E * A)) := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
      (by positivity : 0 ≤ D * (E * A))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) hA)

/-- Source jets and order-zero bounds for a solution control all the interior jets. -/
theorem exists_core_bound_of_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ)
    (a b c d : ℝ) (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h u : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ u →
      (∀ y, GLSolvability.linearizedOp w u y = h y) → HasOrder w m A a b 0 h → HasOrder w 0 A c d L u →
      ∀ j ≤ m, ∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ j u y‖ ≤ C * A := by
  obtain ⟨K, hK, hcore⟩ := exists_core_derivative_bound (contDiff_linearizedPotential hw) m 5
  let R : ℝ := 5 + m
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨P, hP, hsource⟩ := exists_hasOrder_core_extension hw a b m R
  let S := (max 1 (R ^ c) + max 1 (R ^ d)) * (1 + Real.log R) ^ L
  let C := K * max P S
  have hM : 0 ≤ max P S := (zero_le_one.trans hP).trans (le_max_left ..)
  refine ⟨C, mul_nonneg hK hM, fun {h u A} hh hu he hhO huO => ?_⟩
  have hA := (norm_nonneg _).trans (huO.core 0 le_rfl 0 (by norm_num))
  have huR x (hx : ‖x‖ ≤ R) : ‖u x‖ ≤ max P S * A := by
    by_cases h5 : ‖x‖ ≤ 5
    · have h := huO.core 0 le_rfl x h5
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (le_mul_of_one_le_left hA (hP.trans (le_max_left ..)))
    · have hx₁ : 1 ≤ ‖x‖ := by linarith
      have hx₀ := zero_lt_one.trans_le hx₁
      have hW := hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx₀)
      have hψ : u x = (Complex.I * GLSolvability.vortex w x) * GLSolvability.psi w u x := by
        rw [GLSolvability.psi, mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero
          (hw.toGL.vortex_ne_zero (norm_pos_iff.mp hx₀)))]
      have hpow (s : ℝ) : ‖x‖ ^ s ≤ max 1 (R ^ s) := by
        by_cases hs : 0 ≤ s
        · exact (Real.rpow_le_rpow hx₀.le hx hs).trans (le_max_right ..)
        · have h := Real.rpow_le_rpow_of_nonpos one_pos hx₁ (le_of_not_ge hs)
          rw [Real.one_rpow] at h
          exact h.trans (le_max_left ..)
      have hlog : (1 + Real.log ‖x‖) ^ L ≤ (1 + Real.log R) ^ L :=
        pow_le_pow_left₀ (by have := Real.log_nonneg hx₁; linarith)
          (by have := Real.log_le_log hx₀ hx; linarith) _
      have h₁ := huO.phase 0 le_rfl x hx₁
      have h₂ := huO.amplitude 0 le_rfl x hx₁
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h₁ h₂
      have hnorm := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h₁ h₂)
      rw [hψ, norm_mul, norm_mul, Complex.norm_I, one_mul, hW]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hw.lt_one hx₀).le).trans (hnorm.trans ?_)
      have hcw := mul_le_mul (hpow c) hlog (by have := Real.log_nonneg hx₁; positivity)
        (zero_le_one.trans (le_max_left ..))
      have hdw := mul_le_mul (hpow d) hlog (by have := Real.log_nonneg hx₁; positivity)
        (zero_le_one.trans (le_max_left ..))
      have hs := mul_le_mul_of_nonneg_left (add_le_add hcw hdw) hA
      refine (show _ = A * (‖x‖ ^ c * (1 + Real.log ‖x‖) ^ L + ‖x‖ ^ d * (1 + Real.log ‖x‖) ^ L) by ring).trans_le ?_
      exact hs.trans ((show _ = S * A by unfold S; ring).trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) hA))
  have hcall := hcore (mul_nonneg hM hA) hu hh (fun y => (linearizedOp_eq u y).symm.trans (he y))
    huR (fun j hj y hy => (hsource hh hhO j hj y hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hA))
  exact fun j hj y hy => (hcall j hj y hy).trans_eq (by unfold C; ring)

end GPFilament
