/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialPhase
import GPFilament.Linear.LiftRateJacobiResidual
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftRateRemainderDecay
import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.StaticLiftLogSlope
import GPFilament.Approximation.CutSourceCalculus
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.StaticLiftFrameSource
import GPFilament.Linear.LiftGramExterior

/-! # The differentiated residual equation for the axial phase estimate -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The residual divided by the background where the modulus is positive. -/
def normalizedResidual (B : FilamentData) (x : ℝ³) (r : ℝ) : ℂ :=
  rescaledResidual B.c B.T B.V x r / B.V x r

theorem laplacian_log_imag_eq (B : FilamentData) (x : ℝ³) (r : ℝ) (hV : B.V x r ≠ 0) :
    ((Δ (B.V · r)) x / B.V x r).im =
      (normalizedResidual B x r).im - B.c*(derivWithin (B.V x) (Icc 0 B.T) r / B.V x r).re := by
  let v := B.V x r
  let d := derivWithin (B.V x) (Icc 0 B.T) r
  let l := (Δ (B.V · r)) x
  have he : normalizedResidual B x r = Complex.I*(B.c:ℂ)*(d/v)+l/v+(1-‖v‖^2:ℝ) := by
    unfold normalizedResidual rescaledResidual
    change (Complex.I*(B.c:ℂ)*d+l+(1-‖v‖^2) • v)/v = _
    rw [Complex.real_smul]
    field_simp [show v ≠ 0 from hV]
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,add_zero,zero_add] at hi
  change (l/v).im = _
  linarith only [hi]

theorem normalizedResidual_along_le {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R)
    {m : ℝ} (hm : 0 < m) (hV : m ≤ ‖B.V (B.point t s y) t‖) :
    let x := fun r ↦ B.point r s y
    ∀ {Vt : ℂ}, HasDerivWithinAt (fun r ↦ B.V (x r) r) Vt (Icc 0 B.T) t →
      ∃ q, HasDerivWithinAt (fun r ↦ normalizedResidual B (x r) r) q (Icc 0 B.T) t ∧
        ‖q‖ ≤ (9*K/m)*B.ε^9 + (‖Vt‖/m^2)*B.ε^10 := by
  intro x Vt hVt
  let S := Icc 0 B.T
  let R := rescaledResidual B.c B.T B.V
  let F := uncurry R
  let U := (univ : Set ℝ³) ×ˢ S
  let X (r : ℝ) := (x r,r)
  let h := B.V (x t) t
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hK := gram_background_K Ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hN : h ≠ 0 := norm_ne_zero_iff.mp (hm.trans_le hV).ne'
  have hX : HasDerivWithinAt X (B.Y (x t) t,1) S t :=
    ((Ht.material t ht s y hy).1).prodMk (hasDerivWithinAt_id t S)
  have hf : ContDiffOn ℝ ∞ F U := rescaledResidual_smooth hT Ht.toIsMovingTube.fieldSmooth
  have hu : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hx : X t ∈ U := ⟨mem_univ _,ht⟩
  let d := fderivWithin ℝ F U (X t) (B.Y (x t) t,1)
  have hdR : HasDerivWithinAt (fun r ↦ R (x r) r) d S t :=
    (((hf _ hx).differentiableWithinAt (by simp)).hasFDerivWithinAt).comp_hasDerivWithinAt t hX
      (fun r hr ↦ ⟨mem_univ _,hr⟩)
  have hF : ‖fderivWithin ℝ F U (X t)‖ ≤ B.ε^10 := by
    have h' := Ht.residual 1 (by decide) (x t)
    rwa [norm_iteratedFDerivWithin_one _ (hu _ hx)] at h'
  have hY := material_velocity_bound Ht hd s hy
  have h₁ : 1 ≤ 9*K/B.ε := (le_div_iff₀ he).mpr (by linarith only [he₁,hK])
  have hdB : ‖d‖ ≤ 9*K*B.ε^9 := by
    refine ((fderivWithin ℝ F U (X t)).le_opNorm _).trans ?_
    rw [Prod.norm_def,norm_one]
    refine (mul_le_mul hF (max_le hY h₁) (by positivity) (pow_nonneg he.le 10)).trans_eq ?_
    field_simp [he.ne']
  let q := d*h⁻¹ + R (x t) t*(-h⁻¹^2*Vt)
  have hQ : HasDerivWithinAt (fun r ↦ normalizedResidual B (x r) r) q S t := by
    let F₀ (r : ℝ) := B.V (x r) r
    have hVt' : HasDerivWithinAt F₀ Vt S t := hVt
    have hInv := ((hasFDerivAt_inv (show F₀ t ≠ 0 from hN)).restrictScalars ℝ).comp_hasDerivWithinAt t hVt'
    have hl := hdR.mul hInv
    change HasDerivWithinAt (fun r ↦ R (x r) r*(F₀ r)⁻¹)
      (d*(F₀ t)⁻¹+R (x t) t*(Vt*(-((F₀ t)^2)⁻¹))) S t at hl
    simpa only [normalizedResidual,div_eq_mul_inv,q,h,F₀,R,inv_pow,mul_comm Vt] using hl
  refine ⟨q,hQ,?_⟩
  have hV₀ := hm.trans_le hV
  have hi : ‖h‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm hV
  have hq₀ : ‖d*h⁻¹‖ ≤ (9*K/m)*B.ε^9 := by
    rw [norm_mul,norm_inv]
    exact (mul_le_mul hdB hi (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hq₁ : ‖R (x t) t*(-h⁻¹^2*Vt)‖ ≤ (‖Vt‖/m^2)*B.ε^10 := by
    rw [norm_mul,norm_mul,norm_neg,norm_pow,norm_inv]
    have hb := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg h)) hi 2
    exact (mul_le_mul (residual_value_le Ht _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (by positivity)
      (pow_nonneg he.le 10)).trans_eq (by rw [inv_pow]; ring)
  exact (norm_add_le ..).trans (add_le_add hq₀ hq₁)

theorem exterior_field_time_log {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let m := derivWithin (μ s y) (Icc 0 B.T) t
    let q := chartPhaseRate B s y t
    let z := B.V (B.point t s y) t
    HasDerivWithinAt (fun r ↦ B.V (B.point r s y) r) (z*(m+Complex.I*(q:ℂ))) (Icc 0 B.T) t := by
  intro m q z
  let S := Icc 0 B.T
  let D := {v : ℝ² | B.r₁/2 < ‖v‖ ∧ ‖v‖ < 8*B.d/B.ε}
  have hr' : B.r₁/2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hR := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hyD : y ∈ D := ⟨hr',hR⟩
  have hD : IsOpen D :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hm : DifferentiableWithinAt ℝ (μ s y) S t := by
    simpa only [gramJetValue_zero] using
      (gram_hasDeriv_jet_t hT hD hyD H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)).differentiableWithinAt
  have hΘ : DifferentiableWithinAt ℝ (B.Θ s y) S t := by
    simpa only [gramJetValue_zero] using
      (gram_hasDeriv_jet_t hT isOpen_ball (mem_ball_zero_iff.mpr hR)
        H.tubeSmooth.1 ht s 0 (fun _ ↦ 0)).differentiableWithinAt
  let F (r : ℝ) := μ s y r+Complex.I*(B.Θ s y r:ℂ)
  have hF : HasDerivWithinAt F (m+Complex.I*(q:ℂ)) S t := by
    exact hm.hasDerivWithinAt.add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ.hasDerivWithinAt).const_mul Complex.I)
  have hV (r : ℝ) (hr'₀ : r ∈ S) : B.V (B.point r s y) r = GLSolvability.vortex w y*Complex.exp (F r) := by
    have h := H.tubeField r hr'₀ s y (mem_ball_zero_iff.mpr hR)
    rw [h.1,h.2 hr',Complex.exp_add]
    ring
  have h := (hF.cexp.const_mul (GLSolvability.vortex w y)).congr hV (hV t ht)
  dsimp only [z]
  rw [hV t ht]
  exact h.congr_deriv (by rw [mul_assoc])

/-- The derivative of the normalized residual is small even with the core gauge estimate. -/
theorem exterior_normalizedResidual_rate_le {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (hlog : 1 ≤ |Real.log B.ε|)
    (hsmall : K*B.ε*|Real.log B.ε| ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let M := K*(4*(P.factorial:ℝ)*Real.exp 1)+6
    let b := w 1 / 2
    ∃ q, HasDerivWithinAt (fun r ↦ (normalizedResidual B (B.point r s y) r).im) q (Icc 0 B.T) t ∧
      |q| ≤ (9*K/b + 2*(M+5+64*K)/b^2)*B.ε^8 := by
  intro M b
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he := Ht.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  let V := B.V (B.point t s y) t
  have hV := (remainder_outer_V hw Ht hd hm s hr hy).2
  have hb : 0 < b := half_pos (hw.pos one_pos)
  have hbV : b ≤ ‖V‖ := by
    have hyr := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).2
    rw [show ‖V‖ = ‖B.v s y t‖ from Regional.norm_V_point Hs s hyr]
    have hr₁ := Ht.scales.2.2.2.2.2.1.trans hr
    exact (div_le_div_of_nonneg_right
      (hw.toGL.strictMonoOn.monotoneOn (by norm_num) (show ‖y‖ ∈ Ici 0 from norm_nonneg y) hr₁)
      (by norm_num)).trans
      (Regional.modulus_bounds Hs hw hm s hyr hr).1
  have hμ : ‖derivWithin (μ s y) (Icc 0 B.T) t‖ ≤ M*B.ε := by
    have h := exterior_modulus_rate_jet Ht hd he₁ (i := 0) (k := 0) (by decide) s hr (mem_ball_zero_iff.mp hy).le
    let D := {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
    have hD : IsOpen D :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hyD : y ∈ D := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],
      (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).2⟩
    rw [← valueTimeJet_first Ht.toIsMovingTube.positive.2.1 ht hD hyD Ht.tubeSmooth.2.2 (s := s)]
    exact ((gram_jet_eval_le (fun _ : Fin 0 ↦ (0:ℝ²)) (fun _ ↦ by simp) 0 1 s y t (F := μ)).trans h)
      |>.trans_eq (by simp only [pow_zero,mul_one,M])
  have hΘ : |chartPhaseRate B s y t| ≤ (5+64*K)/B.ε^2 := by
    have h := tube_gauge_le Ht hd he₁ hlog hsmall s hy
    rwa [(Ht.material t ht s y hy).2] at h
  have hVt := exterior_field_time_log Ht hd s hr hy
  obtain ⟨q,hq,hqB⟩ := normalizedResidual_along_le H ht hd he₁ s hy hb hbV hVt
  have hM : 0 ≤ M := by unfold M; positivity
  have hθ : ‖Complex.I*((chartPhaseRate B s y t : ℝ):ℂ)‖ ≤ (5+64*K)/B.ε^2 := by
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hΘ
  have hf : ‖V*(derivWithin (μ s y) (Icc 0 B.T) t+Complex.I*((chartPhaseRate B s y t : ℝ):ℂ))‖ ≤
      2*(M+5+64*K)/B.ε^2 := by
    rw [norm_mul]
    refine (mul_le_mul hV ((norm_add_le ..).trans (add_le_add hμ hθ)) (norm_nonneg _) (by norm_num)).trans ?_
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    have hε := pow_le_one₀ he.le he₁ (n := 3)
    have h := mul_le_mul_of_nonneg_left hε hM
    have H' : (2*(M*B.ε+(5+64*K)/B.ε^2))*B.ε^2 = 2*(M*B.ε^3+5+64*K) := by
      field_simp [he.ne']
      ring
    rw [H']
    linarith only [h]
  have hF := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (sq_nonneg b)) (pow_nonneg he.le 10)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he₁ (show 8 ≤ (9:ℕ) by decide))
    (show 0 ≤ 9*K/b by positivity)
  refine ⟨q.im,Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hq,?_⟩
  refine (Complex.abs_im_le_norm _).trans (hqB.trans ((add_le_add hh hF).trans_eq ?_))
  field_simp [he.ne',hb.ne']

/-- Differentiate the imaginary part of the normalized equation at fixed tube coordinates. -/
theorem laplacian_log_imag_material_deriv {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (hr : B.r₁ ≤ ‖y‖)
    {q v : ℝ} (hq : HasDerivWithinAt (fun r ↦ (normalizedResidual B (B.point r s y) r).im) q (Icc 0 B.T) t)
    (hv : HasDerivWithinAt (fun r ↦ (derivWithin (B.V (B.point r s y)) (Icc 0 B.T) r /
      B.V (B.point r s y) r).re) v (Icc 0 B.T) t) :
    HasDerivWithinAt (fun r ↦ (((Δ (B.V · r)) (B.point r s y)) / B.V (B.point r s y) r).im)
      (q-B.c*v) (Icc 0 B.T) t := by
  have he (r : ℝ) (hr' : r ∈ Icc 0 B.T) := laplacian_log_imag_eq B (B.point r s y) r
    (remainder_outer_V hw (H r hr') hd hm s hr hy).1
  exact (hq.sub (hv.const_mul B.c)).congr he (he t ht)

end GPFilament.LiftRate

end
