/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileCommutator
import all GPFilament.Planar.CoreEstimate

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem inverse_vortex_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ j (fun z ↦ (Complex.I * GLSolvability.vortex w z)⁻¹) y‖ ≤
        B * ‖y‖^(0-j:ℝ) := by
  obtain ⟨A,hA,hA'⟩ := exists_radialPhase_order n
  obtain ⟨D,hD,hD'⟩ := profile_inv_order hw n |>.2
  let f (z : ℝ²) := (Complex.I * GLSolvability.vortex w z)⁻¹
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hF : ContDiffOn ℝ ∞ f U :=
    ((contDiff_const.mul hw.toGL.contDiff_vortex).contDiffOn).inv
      (fun z hz ↦ mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hz)))
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  have he (i : Fin 2) : ‖e i‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
  have hpolar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
      f (EuclideanSpace.polar r θ) = -(w r)⁻¹ * (Real.sin θ : ℂ) -
        Complex.I * ((w r)⁻¹ * Real.cos θ : ℝ) := by
    unfold f
    rw [GLSolvability.vortex_polar w hr,Complex.exp_mul_I]
    have hcs : (Real.cos θ : ℂ)^2 + (Real.sin θ : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    simp only [Complex.ofReal_cos,Complex.ofReal_sin,Complex.ofReal_mul,Complex.ofReal_inv]
    apply inv_eq_of_mul_eq_one_right
    ring_nf
    rw [Complex.I_sq, show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp [show (w r : ℂ) ≠ 0 by exact_mod_cast (hw.pos hr).ne']
    linear_combination hcs
  have heq (z : ℝ²) (hz : z ∈ U) :
      (f z).re = -radialPhase (fun r ↦ (w r)⁻¹) (e 1) z ∧
      (f z).im = -radialPhase (fun r ↦ (w r)⁻¹) (e 0) z := by
    obtain ⟨r,θ,hr,rfl⟩ := EuclideanSpace.exists_polar_of_ne_zero (mem_compl_singleton_iff.mp hz)
    rw [hpolar hr θ,radialPhase_polar _ _ hr,radialPhase_polar _ _ hr]
    simp [e, angularMode, Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.cos_ofReal_re]
  refine ⟨2*A*D,by positivity,fun j hj y hy ↦ ?_⟩
  have hyU : y ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy))
  have h₁ : (fun z ↦ (f z).re) =ᶠ[𝓝 y] -radialPhase (fun r ↦ (w r)⁻¹) (e 1) :=
    (show ∀ᶠ z in 𝓝 y, z ∈ U from hU.mem_nhds hyU).mono (fun z hz ↦ (heq z hz).1)
  have h₂ : (fun z ↦ (f z).im) =ᶠ[𝓝 y] -radialPhase (fun r ↦ (w r)⁻¹) (e 0) :=
    (show ∀ᶠ z in 𝓝 y, z ∈ U from hU.mem_nhds hyU).mono (fun z hz ↦ (heq z hz).2)
  change ‖iteratedFDeriv ℝ j f y‖ ≤ _
  refine (norm_iteratedFDeriv_complex_le ((hF.contDiffAt (hU.mem_nhds hyU)).of_le
    (by simp : (j:ℕ∞ω) ≤ ∞))).trans ?_
  rw [(h₁.iteratedFDeriv ℝ j).eq_of_nhds,(h₂.iteratedFDeriv ℝ j).eq_of_nhds]
  simp only [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  have H (i : Fin 2) := hA' hD (profile_inv_order hw n).1 hD' (e i) j hj y hy
  simp only [he,mul_one] at H
  exact (add_le_add (H 1) (H 0)).trans_eq (by ring)

theorem commutator_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ C ≥ 0, ∀ R ≥ 8, HasOrder w n (C*(R⁻¹*(1+Real.log R)^4)) (-2) (-1) 0
      (commutator w R (tailField w k)) := by
  obtain ⟨A,hA,hA'⟩ := inverse_vortex_jets hw n
  obtain ⟨B,hB,hB'⟩ := commutator_cartesian_order hw n k
  let C := 2*(2:ℝ)^n*B*A
  refine ⟨C,by positivity,fun R hR ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  let f := commutator w R (tailField w k)
  let V (y : ℝ²) := (Complex.I * GLSolvability.vortex w y)⁻¹
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : ContDiffOn ℝ ∞ V U :=
    ((contDiff_const.mul hw.toGL.contDiff_vortex).contDiffOn).inv
      (fun y hy ↦ mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hy)))
  have hf : ContDiff ℝ ∞ f := commutator_smooth hw R (tailField_smooth hw k)
  let l := (1+Real.log R)^4
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hcomp (p : ℂ →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) (s : ℝ) (hs : -2 ≤ s) :
      ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ j (fun z ↦ p (GLSolvability.psi w f z)) y‖ ≤
          C*(R⁻¹*l)*‖y‖^(s-j)*(1+Real.log ‖y‖)^0 := by
    intro j hj y hy
    rw [pow_zero,mul_one]
    let r := ‖y‖
    have hr : 0 < r := zero_lt_one.trans_le hy
    have hY : y ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp hr)
    by_cases hz : 7/8*R ≤ r
    · have he : (fun z ↦ p (GLSolvability.psi w f z)) = p ∘ fun z ↦ f z*V z := by
        funext z
        simp only [GLSolvability.psi,V,div_eq_mul_inv,Function.comp_apply]
      rw [he]
      have hfv : ContDiffAt ℝ j (fun z ↦ f z*V z) y :=
        ((hf.contDiffOn.mul hV).contDiffAt (hU.mem_nhds hY)).of_le (by simp)
      refine (p.norm_iteratedFDeriv_comp_left hfv le_rfl).trans
        ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (one_mul _).le) |>.trans ?_
      have hJ (i : ℕ) (hi : i ≤ j) :
          ‖iteratedFDeriv ℝ i f y‖ ≤ (B*l)*r^(-3-i:ℝ) :=
        (hB' R hR i (hi.trans hj) y hy).trans_eq (by change B*r^(-3-i:ℝ)*l = _; ring)
      refine (Matching.product_jet (n := j) hU hf.contDiffOn hV hY hr (mul_nonneg hB hl) hA hJ
        (fun i hi ↦ hA' i (hi.trans hj) y hy)).trans ?_
      rw [add_zero]
      have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
      have hinv : r⁻¹ ≤ 2*R⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div]
        exact (div_le_div_iff₀ hr hR₀).mpr (by linarith)
      have hrpow : r^(-3-j:ℝ) = r⁻¹*r^(-2-j:ℝ) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
        congr 1; ring
      calc
        _ ≤ (2:ℝ)^n*(B*l)*A*r^(-3-j:ℝ) := by gcongr
        _ = (2:ℝ)^n*B*A*l*(r⁻¹*r^(-2-j:ℝ)) := by rw [hrpow]; ring
        _ ≤ (2:ℝ)^n*B*A*l*((2*R⁻¹)*r^(s-j)) := by
          gcongr
        _ = _ := by change _ = C*(R⁻¹*l)*r^(s-j); dsimp [C]; ring
    · have he0 := commutator_zero_near (w := w) hR₀ (tailField w k) (y := y) (Or.inl (lt_of_not_ge hz))
      have he : (fun z ↦ p (GLSolvability.psi w f z)) =ᶠ[𝓝 y] (0 : ℝ² → ℝ) := by
        filter_upwards [he0] with z hz'
        change f z = 0 at hz'
        simp [GLSolvability.psi,hz']
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      positivity
  have hRe : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa using Complex.abs_re_le_norm z
  have hIm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa using Complex.abs_im_le_norm z
  refine ⟨?_,hcomp Complex.reCLM hRe (-2) le_rfl,hcomp Complex.imCLM hIm (-1) (by norm_num)⟩
  intro j hj y hy
  have he := commutator_zero_near (w := w) hR₀ (tailField w k) (y := y) (Or.inl (by linarith))
  change f =ᶠ[𝓝 y] 0 at he
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
  positivity

end LeadingProfile
end GPFilament
