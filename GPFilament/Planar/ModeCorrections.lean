/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.ModeProjection
public import GPFilament.Planar.ModeEstimates
import GLSolvability.Proof.Setup.PartialVortex
import GLSolvability.Proof.HigherModes.ModeTwo
import GLSolvability.Proof.ModeRemainder.FiniteDirichlet
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation

/-! # The angular blocks of the finite-dimensional corrections -/

@[expose] public section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem continuous_psi_polar_of_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : ContDiff ℝ ∞ h) {r : ℝ} (hr : 0 < r) :
    Continuous fun t => psi w h (EuclideanSpace.polar r t) :=
  ContinuousOn.continuous_comp_polar hr ((contDiffOn_psi_smooth hw hh).continuousOn.mono (by
    intro x hx
    exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hx]))))

private theorem psi_add {w : ℝ → ℝ} (f g : ℝ² → ℂ) (x : ℝ²) :
    psi w (f + g) x = psi w f x + psi w g x := by simp [psi, add_div]

private theorem psi_smul {w : ℝ → ℝ} (c : ℝ) (f : ℝ² → ℂ) (x : ℝ²) :
    psi w (c • f) x = c • psi w f x := by simp [psi, Complex.real_smul, mul_div_assoc]

theorem planarModeCoeff_psi_sub {w : ℝ → ℝ} (hw : IsVortexProfile w) {f g : ℝ² → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 < r) (k : ℕ) (l : ModeType) :
    planarModeCoeff (psi w (f - g)) k l r = planarModeCoeff (psi w f) k l r - planarModeCoeff (psi w g) k l r := by
  refine eq_sub_of_add_eq ?_
  refine (planarModeCoeff_eq_add_of_slice (continuous_psi_polar_of_smooth hw (hf.sub hg) hr)
    (continuous_psi_polar_of_smooth hw hg hr) (q := psi w f) (fun t => ?_) k l).symm
  rw [← psi_add]
  change psi w f (EuclideanSpace.polar r t) = psi w ((f - g) + g) (EuclideanSpace.polar r t)
  rw [sub_add_cancel]

theorem planarModeCoeff_psi_growth_sum {ι : Type*} [Fintype ι] {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {Z : ι → ℝ² → ℂ} {j : ι → ℕ} {l : ι → ModeType} {v : ι → ℝ → ℝ²}
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (hj : ∀ i, 1 ≤ j i)
    (hv : ∀ i x, x ≠ 0 → psi w (Z i) x = modeLift (j i) (l i) (v i) x)
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) (σ : ModeType) :
    planarModeCoeff (psi w (fun x => ∑ i, c i • Z i x)) k σ r =
      ∑ i, if k = j i ∧ σ = l i then c i • v i r else 0 := by
  classical
  have he : psi w (fun x => ∑ i, c i • Z i x) = fun x => ∑ i, c i • psi w (Z i) x := by
    funext x
    simp [psi, Finset.sum_div, Complex.real_smul, mul_div_assoc]
  rw [he, planarModeCoeff_finsetSum _ (fun i _ =>
    (continuous_psi_polar_of_smooth hw (hZ i) hr).const_smul (c i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp (t : ℝ) : psi w (Z i) (EuclideanSpace.polar r t) = modeProfile (j i) (l i) (v i r) t := by
    rw [hv i (EuclideanSpace.polar r t) (norm_pos_iff.mp (by rwa [EuclideanSpace.norm_polar_of_pos hr])),
      modeLift_polar _ _ _ hr]
  rw [planarModeCoeff_eq_smul_of_slice (u := psi w (Z i)) (fun _ => rfl),
    planarModeCoeff_modeProfile (hj i) hp]
  by_cases hk : k = j i ∧ σ = l i <;> simp [hk]

private theorem planarModeCoeff_phase {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (l : ModeType) :
    planarModeCoeff (psi w (fun x => a * (Complex.I * GLSolvability.vortex w x))) k l r =
      if k = 0 then !₂[a, (0 : ℝ)] else 0 := by
  refine (planarModeCoeff_const (c := (a : ℂ)) (fun t => ?_) k l).trans (by simp)
  have hx : EuclideanSpace.polar r t ≠ 0 := norm_pos_iff.mp (by rwa [EuclideanSpace.norm_polar_of_pos hr])
  simp [psi, mul_div_cancel_right₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx))]

private theorem translation_one_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    psi w (fun x => fderiv ℝ (GLSolvability.vortex w) x (EuclideanSpace.single 1 1)) (EuclideanSpace.polar r t) =
      modeProfile 1 .one (translationSol w r) t := by
  rw [hw.toGL.psi_fderiv_vortex_single_one hr]
  simp [modeProfile, translationSol_apply_zero, translationSol_apply_one]
  ring

private theorem translation_two_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    psi w (fun x => fderiv ℝ (GLSolvability.vortex w) x (-(EuclideanSpace.single 0 1))) (EuclideanSpace.polar r t) =
      modeProfile 1 .two (modeOrientation .two (translationSol w r)) t := by
  have h := hw.toGL.psi_fderiv_vortex_single_zero hr t
  calc
    _ = -psi w (fun x => fderiv ℝ (GLSolvability.vortex w) x (EuclideanSpace.single 0 1)) (EuclideanSpace.polar r t) := by
      simp [psi, neg_div]
    _ = _ := by
      rw [h]
      simp [modeProfile, modeOrientation, signFlip_apply, translationSol_apply_zero, translationSol_apply_one]
      ring

/-- Normalization of the phase and the two translation coefficients by an element of the kernel. -/
theorem planarModeCoeff_kernelField {w : ℝ → ℝ} (hw : IsVortexProfile w) (a c d : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (l : ModeType) :
    planarModeCoeff (psi w (kernelField w a (c • EuclideanSpace.single 1 1 - d • EuclideanSpace.single 0 1))) k l r =
      (if k = 0 then !₂[a, (0 : ℝ)] else 0) +
      (if k = 1 ∧ l = .one then c • translationSol w r else 0) +
      (if k = 1 ∧ l = .two then d • modeOrientation .two (translationSol w r) else 0) := by
  let F : ℝ² → ℂ := fun x => a * (Complex.I * GLSolvability.vortex w x)
  let G : ℝ² → ℂ := fun x => fderiv ℝ (GLSolvability.vortex w) x (EuclideanSpace.single 1 1)
  let H : ℝ² → ℂ := fun x => fderiv ℝ (GLSolvability.vortex w) x (-(EuclideanSpace.single 0 1))
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_const.mul hw.toGL.contDiff_vortex)
  have hG : ContDiff ℝ ∞ G := (hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const
  have hH : ContDiff ℝ ∞ H := (hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const
  have hEq : kernelField w a (c • EuclideanSpace.single 1 1 - d • EuclideanSpace.single 0 1) =
      (F + c • G) + d • H := by
    funext x
    simp only [kernelField, map_sub, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, F, G, H, smul_neg]
    abel
  have hlaw (P Q : ℝ² → ℂ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) :
      planarModeCoeff (psi w (P + Q)) k l r = planarModeCoeff (psi w P) k l r + planarModeCoeff (psi w Q) k l r :=
    planarModeCoeff_eq_add_of_slice (continuous_psi_polar_of_smooth hw hP hr)
      (continuous_psi_polar_of_smooth hw hQ hr) (fun t => psi_add P Q _) k l
  rw [hEq, hlaw (F + c • G) (d • H) (hF.add (hG.const_smul c)) (hH.const_smul d),
    hlaw F (c • G) hF (hG.const_smul c),
    planarModeCoeff_eq_smul_of_slice (fun t => psi_smul c G _),
    planarModeCoeff_eq_smul_of_slice (fun t => psi_smul d H _),
    planarModeCoeff_modeProfile (by norm_num) (translation_one_profile hw hr),
    planarModeCoeff_modeProfile (by norm_num) (translation_two_profile hw hr)]
  rw [show planarModeCoeff (psi w F) k l r = _ from planarModeCoeff_phase hw a hr k l]
  by_cases h₁ : k = 1 ∧ l = .one <;> by_cases h₂ : k = 1 ∧ l = .two <;> simp [h₁, h₂]

private theorem linearizedOp_congr_nhds {w : ℝ → ℝ} {u v : ℝ² → ℂ} {x : ℝ²}
    (h : u =ᶠ[𝓝 x] v) : linearizedOp w u x = linearizedOp w v x := by
  rw [linearizedOp_eq, linearizedOp_eq, (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds, h.eq_of_nhds]

private theorem linearizedOp_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) : Continuous (linearizedOp w u) := by
  change Continuous (fun x => linearizedOp w u x)
  simp_rw [linearizedOp_eq]
  have hu' : ContDiff ℝ 2 u := hu.of_le (by simp)
  exact hu'.continuous_laplacian.add ((contDiff_linearizedPotential hw).continuous.clm_apply hu.continuous)

private theorem linearizedOp_eq_zero_of_ne_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) (he : ∀ x : ℝ², x ≠ 0 → linearizedOp w u x = 0) :
    ∀ x, linearizedOp w u x = 0 := by
  intro x
  have hd : x ∈ closure (({0} : Set ℝ²)ᶜ) := by rw [closure_compl_singleton]; exact mem_univ x
  have h : EqOn (linearizedOp w u) (fun _ => 0) ({0}ᶜ : Set ℝ²) := fun x hx => he x (mem_compl_singleton_iff.mp hx)
  exact h.closure (linearizedOp_continuous hw hu) continuous_const hd

private theorem linearizedOp_phase {w : ℝ → ℝ} (hw : IsVortexProfile w) (x : ℝ²) :
    linearizedOp w (fun x => Complex.I * GLSolvability.vortex w x) x = 0 := by
  refine linearizedOp_eq_zero_of_ne_zero hw (contDiff_const.mul hw.toGL.contDiff_vortex) (fun y hy => ?_) x
  have hψ : ContDiffAt ℝ 2 (fun _ : ℝ² => (1 : ℂ)) y := contDiffAt_const
  have h := linearizedOp_iW_mul hw.toGL hy hψ
  simpa [reducedOp, radialDeriv, angularDeriv] using h

private theorem linearizedOp_translation_lift {w : ℝ → ℝ} (hw : IsVortexProfile w) {l : ModeType}
    {u : ℝ² → ℂ} (hu : ContDiff ℝ ∞ u)
    (he : ∀ {r : ℝ}, 0 < r → ∀ t, psi w u (EuclideanSpace.polar r t) =
      modeProfile 1 l (modeOrientation l (translationSol w r)) t) :
    ∀ x, linearizedOp w u x = 0 := by
  refine linearizedOp_eq_zero_of_ne_zero hw hu ?_
  intro x hx
  let v := fun y => Complex.I * GLSolvability.vortex w y * modeLift 1 l (modeOrientation l ∘ translationSol w) y
  have hv : u =ᶠ[𝓝 x] v := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (mem_compl_singleton_iff.mpr hx)] with y hy
    obtain ⟨r, t, hr, rfl⟩ := EuclideanSpace.exists_polar_of_ne_zero (mem_compl_singleton_iff.mp hy)
    have h := he hr t
    rw [psi] at h
    have hn := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hy))
    rw [div_eq_iff hn] at h
    change _ = _ * modeLift 1 l (modeOrientation l ∘ translationSol w) (EuclideanSpace.polar r t)
    rw [modeLift_polar _ _ _ hr, mul_comm, h]
    rfl
  rw [linearizedOp_congr_nhds hv]
  have heq := modeOrientation_solution hw.toGL.isModeSolution_translationSol l
  have hz : modeOrientation l ∘ (0 : ℝ → ℝ²) = 0 := by ext r i; simp
  rw [hz] at heq
  have h := linearizedOp_iW_modeLift hw.toGL 1 l isOpen_Ioi subset_rfl continuousOn_const heq
    (show ‖x‖ ∈ Ioi (0 : ℝ) from norm_pos_iff.mpr hx)
  cases l <;> simpa [v, modeLift] using h.2

theorem linearizedOp_sub_of_smooth {w : ℝ → ℝ} {u v : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ²) :
    linearizedOp w (u - v) x = linearizedOp w u x - linearizedOp w v x := by
  have hu' : ContDiffAt ℝ 2 u x := hu.contDiffAt.of_le (by simp)
  have hv' : ContDiffAt ℝ 2 v x := hv.contDiffAt.of_le (by simp)
  simp only [linearizedOp_eq, hu'.laplacian_sub hv', Pi.sub_apply, map_sub]
  abel

theorem linearizedOp_kernelField_eq_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (a c d : ℝ) (x : ℝ²) :
    linearizedOp w (kernelField w a (c • EuclideanSpace.single 1 1 - d • EuclideanSpace.single 0 1)) x = 0 := by
  let U : ℝ² → ℂ := fun y => Complex.I * GLSolvability.vortex w y
  let V : ℝ² → ℂ := fun y => fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 1 1)
  let W : ℝ² → ℂ := fun y => fderiv ℝ (GLSolvability.vortex w) y (-(EuclideanSpace.single 0 1))
  have hU : ContDiff ℝ ∞ U := contDiff_const.mul hw.toGL.contDiff_vortex
  have hV : ContDiff ℝ ∞ V := (hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const
  have hW : ContDiff ℝ ∞ W := (hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const
  have hv := linearizedOp_translation_lift hw (l := .one) hV (fun hr t => translation_one_profile hw hr t) x
  have hw' := linearizedOp_translation_lift hw (l := .two) hW (fun hr t => translation_two_profile hw hr t) x
  have hlin {f g : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      linearizedOp w (f + g) x = linearizedOp w f x + linearizedOp w g x := by
    have hf' : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
    have hg' : ContDiffAt ℝ 2 g x := hg.contDiffAt.of_le (by simp)
    simp only [linearizedOp_eq, hf'.laplacian_add hg', Pi.add_apply, map_add]
    abel
  have hEq : kernelField w a (c • EuclideanSpace.single 1 1 - d • EuclideanSpace.single 0 1) =
      (a • U + c • V) + d • W := by
    funext y
    simp only [kernelField, map_sub, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, Complex.real_smul, U, V, W, mul_neg]
    abel
  rw [hEq, hlin (f := a • U + c • V) (g := d • W) ((hU.const_smul a).add (hV.const_smul c)) (hW.const_smul d),
    hlin (f := a • U) (g := c • V) (hU.const_smul a) (hV.const_smul c)]
  rw [linearizedOp_smul (hU.contDiffAt.of_le (by simp)), linearizedOp_smul (hV.contDiffAt.of_le (by simp)),
    linearizedOp_smul (hW.contDiffAt.of_le (by simp)), show linearizedOp w U x = 0 from linearizedOp_phase hw x, hv, hw']
  simp

theorem linearizedOp_homogeneous_sum_eq_zero {ι : Type*} [Fintype ι] {w : ℝ → ℝ} {Z : ι → ℝ² → ℂ}
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (hL : ∀ i x, linearizedOp w (Z i) x = 0) (c : ι → ℝ) (x : ℝ²) :
    linearizedOp w (fun x => ∑ i, c i • Z i x) x = 0 := by
  have hc i : ContDiffAt ℝ 2 (c i • Z i) x := (hZ i |>.const_smul (c i)).contDiffAt.of_le (by simp)
  have he (i : ι) : linearizedOp w (fun x => c i • Z i x) x = 0 := by
    change linearizedOp w (c i • Z i) x = 0
    rw [linearizedOp_smul ((hZ i).contDiffAt.of_le (by simp)), hL i x, smul_zero]
  rw [linearizedOp_finset_sum (g := fun i y => c i • Z i y) Finset.univ (fun i _ => hc i)]
  simp_rw [he]
  simp

end GPFilament
