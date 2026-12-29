/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalAdmissible
public import GPFilament.Linear.RegionalLongitudinal
public import GPFilament.Linear.RegionalDiscEnergyAlgebra

/-! # Quadratic estimates in the auxiliary energy -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.Regional

open DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem auxEnergy_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) :
    0 ≤ B.auxEnergy t w h :=
  add_nonneg (add_nonneg (transverseEnergy_nonneg H h) (longForm_nonneg H h))
    (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ ↦ sq_nonneg _)))

theorem inEnergy_smul (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (c : ℝ) :
    inEnergy B t w (c • h) = c^2*inEnergy B t w h := by
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh
  have hR := (scales H).2.2.2.1
  unfold inEnergy
  rw [mul_left_comm (c^2) (B.ε⁻¹)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  have hs : ContDiff ℝ 1 (fun y : ℝ² ↦ Z (s,y)) :=
    (hZ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) by fun_prop)).of_le (by simp)
  have he' : EqOn (fun y ↦ c • Z (s,y)) (B.reduced t w (c • h) s) (closedBall 0 B.R) := by
    intro y hy
    rw [reduced_smul]
    exact congrArg (c • ·) (hZZ s hy)
  dsimp only
  rw [← splitEnergy_agree hR he',← splitEnergy_agree hR (hZZ s)]
  exact splitEnergy_smul c hw hs hR

theorem inEnergy_add_sub (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) (hR₀ : ∃ R₀ > 0, R₀ ≤ B.R ∧
      ∀ {Z : ℝ × ℝ² → ℂ}, ContDiff ℝ ∞ Z →
        IntervalIntegrable (fun s ↦ splitEnergy w B.R (fun y ↦ Z (s,y))) volume 0 B.L)
    {h k : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) :
    inEnergy B t w (h+k) + inEnergy B t w (h-k) =
      2*inEnergy B t w h + 2*inEnergy B t w k := by
  obtain ⟨_,_,_,hI⟩ := hR₀
  let E (f : ℝ³ → ℂ) (s : ℝ) := splitEnergy w B.R (B.reduced t w f s)
  have hR := (scales H).2.2.2.1
  have hEi (f : ℝ³ → ℂ) (hf : ContDiff ℝ ∞ f) : IntervalIntegrable (E f) volume 0 B.L := by
    obtain ⟨Z,hZ,hZ'⟩ := extend_reduced H hw he hf
    have H := hI hZ
    simpa only [splitEnergy_agree hR (hZ' _)] using H
  have hEq (s : ℝ) : E (h+k) s + E (h-k) s = 2*E h s + 2*E k s := by
    obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh
    obtain ⟨Q,hQ,hQQ⟩ := extend_reduced H hw he hk
    have hZc : ContDiff ℝ 1 (fun y : ℝ² ↦ Z (s,y)) :=
      (hZ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) by fun_prop)).of_le (by simp)
    have hQc : ContDiff ℝ 1 (fun y : ℝ² ↦ Q (s,y)) :=
      (hQ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) by fun_prop)).of_le (by simp)
    have ha : EqOn ((fun y ↦ Z (s,y)) + fun y ↦ Q (s,y)) (B.reduced t w (h+k) s) (closedBall 0 B.R) := by
      intro y hy
      rw [reduced_add]
      exact congrArg₂ (·+·) (hZZ s hy) (hQQ s hy)
    have hd : EqOn ((fun y ↦ Z (s,y)) - fun y ↦ Q (s,y)) (B.reduced t w (h-k) s) (closedBall 0 B.R) := by
      intro y hy
      rw [reduced_sub]
      exact congrArg₂ (·-·) (hZZ s hy) (hQQ s hy)
    unfold E
    rw [← splitEnergy_agree hR ha,← splitEnergy_agree hR hd,
      ← splitEnergy_agree hR (hZZ s),← splitEnergy_agree hR (hQQ s)]
    exact splitEnergy_pair hw hZc hQc hR
  have hPair := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := B.L) (fun s _ ↦ hEq s)
  rw [intervalIntegral.integral_add (hEi (h+k) (hh.add hk)) (hEi (h-k) (hh.sub hk)),
    intervalIntegral.integral_add ((hEi _ hh).const_mul _) ((hEi _ hk).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hPair
  change B.ε⁻¹*(∫ s in (0:ℝ)..B.L, E (h+k) s) + B.ε⁻¹*(∫ s in (0:ℝ)..B.L, E (h-k) s) = _
  have he := congrArg (B.ε⁻¹ * ·) hPair
  unfold inEnergy
  change _ = 2*(B.ε⁻¹*∫ s in (0:ℝ)..B.L, E h s)+2*(B.ε⁻¹*∫ s in (0:ℝ)..B.L, E k s)
  linear_combination he

private theorem ψ_add (h k : ℝ³ → ℂ) : ψ B t (h+k) = ψ B t h+ψ B t k := quotient_add _ _ _
private theorem ψ_sub (h k : ℝ³ → ℂ) : ψ B t (h-k) = ψ B t h-ψ B t k := quotient_sub _ _ _
private theorem ψ_smul (h : ℝ³ → ℂ) (c : ℝ) : ψ B t (c • h) = c • ψ B t h := quotient_smul _ _ _

theorem quotient_fderiv_add (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h k : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) {x : ℝ³} (hx : B.r₁ ≤ B.dist t x) :
    fderiv ℝ (ψ B t (h+k)) x = fderiv ℝ (ψ B t h) x + fderiv ℝ (ψ B t k) x ∧
      fderiv ℝ (ψ B t (h-k)) x = fderiv ℝ (ψ B t h) x - fderiv ℝ (ψ B t k) x := by
  have hh' := (quotient_contDiffAt H hh ha hV hx).differentiableAt (by simp)
  have hk' := (quotient_contDiffAt H hk ha hV hx).differentiableAt (by simp)
  exact ⟨by rw [ψ_add]; exact (hh'.hasFDerivAt.add hk'.hasFDerivAt).fderiv,
    by rw [ψ_sub]; exact (hh'.hasFDerivAt.sub hk'.hasFDerivAt).fderiv⟩

theorem quotient_fderiv_smul (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) {x : ℝ³} (hx : B.r₁ ≤ B.dist t x) (c : ℝ) :
    fderiv ℝ (ψ B t (c • h)) x = c • fderiv ℝ (ψ B t h) x := by
  rw [ψ_smul]
  exact (((quotient_contDiffAt H hh ha hV hx).differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv

theorem auxiliary_out_smul (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (c : ℝ) :
    outEnergy B t (c • h) = c^2*outEnergy B t h := by
  unfold outEnergy
  rw [← integral_const_mul]
  apply setIntegral_congr_fun ((isClosed_le continuous_const (Exterior.continuous_axisDist (B.curve t))).measurableSet)
  intro x hx
  have hx' : B.r₁ ≤ B.dist t x :=
    (by linarith [(scales H).2.2.1,(scales H).2.2.2.2.2] : B.r₁ ≤ B.R).trans hx
  unfold outDensity
  rw [quotient_fderiv_smul H ha hV hh hx',ψ_smul,norm_smul,Real.norm_eq_abs]
  simp only [Pi.smul_apply,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [mul_pow,sq_abs]
  ring

theorem auxiliary_out_add_sub (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h k : ℝ³ → ℂ}
    (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    outEnergy B t (h+k) + outEnergy B t (h-k) ≤ 4*outEnergy B t h+4*outEnergy B t k := by
  let S := {x | B.R ≤ B.dist t x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (Exterior.continuous_axisDist (B.curve t))).measurableSet
  have hI {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) : IntegrableOn (outDensity B t h) S :=
    (outside_energy H ha hV hh).1
  unfold outEnergy
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hI (sobolevSmooth_add hh hk)) (hI (sobolevSmooth_sub hh hk)),
    ← integral_add ((hI hh).const_mul _) ((hI hk).const_mul _)]
  refine setIntegral_mono_on ((hI (sobolevSmooth_add hh hk)).add (hI (sobolevSmooth_sub hh hk)))
    (((hI hh).const_mul _).add ((hI hk).const_mul _)) hS fun x hx ↦ ?_
  have hx' : B.r₁ ≤ B.dist t x :=
    (by linarith [(scales H).2.2.1,(scales H).2.2.2.2.2] : B.r₁ ≤ B.R).trans hx
  obtain ⟨h₁,h₂⟩ := quotient_fderiv_add H ha hV hh.1 hk.1 hx'
  let A := fderiv ℝ (ψ B t h) x
  let B' := fderiv ℝ (ψ B t k) x
  let u := (ψ B t h x).im
  let v := (ψ B t k x).im
  let ρ := ‖V B t x‖
  change outDensity B t (h+k) x + outDensity B t (h-k) x ≤ _
  unfold outDensity
  rw [h₁,h₂,ψ_add,ψ_sub]
  simp only [Pi.add_apply,Pi.sub_apply,Complex.add_im,Complex.sub_im]
  change ρ^2*(‖A+B'‖^2+ρ^2*(u+v)^2)+ρ^2*(‖A-B'‖^2+ρ^2*(u-v)^2) ≤ _
  have h₃ := mul_le_mul_of_nonneg_left (norm_add_sq_le A B') (sq_nonneg ρ)
  have h₄ := mul_le_mul_of_nonneg_left (norm_sub_sq_le A B') (sq_nonneg ρ)
  change _ ≤ 4*(ρ^2*(‖A‖^2+ρ^2*u^2))+4*(ρ^2*(‖B'‖^2+ρ^2*v^2))
  nlinarith only [h₃,h₄,mul_nonneg (pow_nonneg (norm_nonneg (V B t x)) 4) (sq_nonneg u),
    mul_nonneg (pow_nonneg (norm_nonneg (V B t x)) 4) (sq_nonneg v)]

theorem longDensity_smul (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (c : ℝ) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) :
    longDensity B t (c • h) (s,y) = c^2*longDensity B t h (s,y) := by
  let x := B.point t s y
  have hh' := (hh.differentiable (by simp) x).hasFDerivAt.const_smul c
  have hDeriv : fderiv ℝ (c • h) x = c • fderiv ℝ h x := hh'.fderiv
  unfold longDensity longGrad
  dsimp only
  rw [hDeriv]
  by_cases hr : B.r₁ ≤ ‖y‖
  · have hx : B.r₁ ≤ B.dist t x := by change _ ≤ B.dist t (B.point t s y); rwa [dist_point H s hy]
    rw [quotient_fderiv_smul H ha hV hh hx]
    simp only [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  · simp only [cut_zero H (norm_nonneg y) (le_of_lt (lt_of_not_ge hr)),zero_mul,add_zero,sub_zero,
      smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem longForm_smul (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (c : ℝ) :
    B.longForm t (c • h) = c^2*B.longForm t h := by
  rw [FilamentData.longForm,FilamentData.longForm,longFormOn_eq,longFormOn_eq,← intervalIntegral.integral_const_mul]
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
    longDensity_smul H ha hV hh c s ((mem_ball_zero_iff.mp hy).trans hRR)

theorem longDensity_pair (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h k : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) :
    longDensity B t (h+k) (s,y)+longDensity B t (h-k) (s,y) ≤
      4*longDensity B t h (s,y)+4*longDensity B t k (s,y) := by
  let x := B.point t s y
  let v := B.tangent t s
  let c := B.cut ‖y‖
  let J := jac B t (s,y)
  let A := fderiv ℝ h x v
  let D := fderiv ℝ k x v
  have hc := cut_mem B ‖y‖
  have hj : 0 ≤ J := (by positivity [(scales H).1,(scales H).2.1] : 0 ≤ (1/(2*K))*B.ε⁻¹).trans
    (jac_bounds H (s,y) hy.le).1
  have h₁ := ((hh.differentiable (by simp) x).hasFDerivAt.add (hk.differentiable (by simp) x).hasFDerivAt).fderiv
  have h₂ := ((hh.differentiable (by simp) x).hasFDerivAt.sub (hk.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold longDensity longGrad
  dsimp only
  rw [h₁,h₂,add_apply,sub_apply]
  have hA := add_le_add (norm_add_sq_le A D) (norm_sub_sq_le A D)
  have hA' := mul_le_mul_of_nonneg_left hA (mul_nonneg hj (sub_nonneg.mpr hc.2))
  by_cases hr : B.r₁ ≤ ‖y‖
  · have hx : B.r₁ ≤ B.dist t x := by change _ ≤ B.dist t (B.point t s y); rwa [dist_point H s hy]
    obtain ⟨hp,hm⟩ := quotient_fderiv_add H ha hV hh hk hx
    rw [hp,hm,add_apply,sub_apply]
    let P := fderiv ℝ (ψ B t h) x v
    let Q := fderiv ℝ (ψ B t k) x v
    let ρ := ‖V B t x‖
    have H := mul_le_mul_of_nonneg_left (add_le_add (norm_add_sq_le P Q) (norm_sub_sq_le P Q))
      (show 0 ≤ J*c*ρ^2 by positivity [hc.1])
    change J*((1-c)*‖A+D‖^2+c*(ρ^2*‖P+Q‖^2)) + J*((1-c)*‖A-D‖^2+c*(ρ^2*‖P-Q‖^2)) ≤
      4*(J*((1-c)*‖A‖^2+c*(ρ^2*‖P‖^2))) + 4*(J*((1-c)*‖D‖^2+c*(ρ^2*‖Q‖^2)))
    nlinarith only [hA',H]
  · have hcut : c = 0 := cut_zero H (norm_nonneg _) (le_of_lt (lt_of_not_ge hr))
    rw [show B.cut ‖y‖ = 0 from hcut] at hA'
    rw [show B.cut ‖y‖ = 0 from hcut]
    simp only [sub_zero,one_mul,zero_mul,add_zero] at hA' ⊢
    change J*‖A+D‖^2+J*‖A-D‖^2 ≤ 4*(J*‖A‖^2)+4*(J*‖D‖^2)
    nlinarith only [hA']

theorem longForm_add_sub (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h k : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) :
    B.longForm t (h+k)+B.longForm t (h-k) ≤ 4*B.longForm t h+4*B.longForm t k := by
  let S := ball (0:ℝ²) B.R
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  have hL := H.scales.1.le
  have hsub : uIoc 0 B.L ⊆ Icc 0 B.L := by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self
  have hI {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
      IntervalIntegrable (fun s ↦ ∫ y in S, longDensity B t h (s,y)) volume 0 B.L := by
    have hC := (longDensity_continuousOn H ha hV hh).mono (show Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R ⊆ _ from
      fun _ hp ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hRR)⟩)
    exact intervalIntegrable_nested measurableSet_ball
      ((hC.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (prod_mono hsub ball_subset_closedBall))
  unfold FilamentData.longForm
  simp only [longFormOn_eq]
  have hPlus : ContDiff ℝ ∞ (h+k) := hh.add hk
  have hMinus : ContDiff ℝ ∞ (h-k) := hh.sub hk
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hI hPlus) (hI hMinus),
    ← intervalIntegral.integral_add ((hI hh).const_mul _) ((hI hk).const_mul _)]
  refine intervalIntegral.integral_mono_on hL ((hI hPlus).add (hI hMinus))
    (((hI hh).const_mul _).add ((hI hk).const_mul _)) (fun s hs ↦ ?_)
  have hin {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) : IntegrableOn (fun y ↦ longDensity B t f (s,y)) S := by
    have hc : ContinuousOn (fun y ↦ longDensity B t f (s,y)) (closedBall 0 B.R) :=
      (longDensity_continuousOn H ha hV hf).comp (continuous_const.prodMk continuous_id).continuousOn
        (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun _ hy ↦
          ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hRR)⟩)
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hin hPlus) (hin hMinus),
    ← integral_add ((hin hh).const_mul _) ((hin hk).const_mul _)]
  exact setIntegral_mono_on ((hin hPlus).add (hin hMinus))
    (((hin hh).const_mul _).add ((hin hk).const_mul _)) measurableSet_ball
      fun y hy ↦ longDensity_pair H ha hV hh hk s ((mem_ball_zero_iff.mp hy).trans hRR)

theorem auxEnergy_smul (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (c : ℝ) :
    B.auxEnergy t w (c • h) = c^2*B.auxEnergy t w h := by
  unfold FilamentData.auxEnergy
  simp only [transverseEnergy_eq,inEnergy_smul H hw he hh,auxiliary_out_smul H ha hV hh,longForm_smul H ha hV hh,
    Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  ring

theorem auxEnergy_pair (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖)
    (hR₀ : ∃ R₀ > 0, R₀ ≤ B.R ∧ ∀ {Z : ℝ × ℝ² → ℂ}, ContDiff ℝ ∞ Z →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (fun y ↦ Z (s,y))) volume 0 B.L)
    {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    B.auxEnergy t w (h+k)+B.auxEnergy t w (h-k) ≤ 4*B.auxEnergy t w h+4*B.auxEnergy t w k := by
  have hIn := inEnergy_add_sub H hw he hR₀ hh.1 hk.1
  have hOut := auxiliary_out_add_sub H ha hV hh hk
  have hLong := longForm_add_sub H ha hV hh.1 hk.1
  have hM {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) : Integrable (fun x ↦ ‖h x‖^2) := by
    simpa only [norm_iteratedFDeriv_zero] using hh.2 0
  have hMass : (∫ x, ‖(h+k) x‖^2)+(∫ x, ‖(h-k) x‖^2) ≤ 4*(∫ x, ‖h x‖^2)+4*(∫ x, ‖k x‖^2) := by
    rw [← integral_add (hM (sobolevSmooth_add hh hk)) (hM (sobolevSmooth_sub hh hk)),
      ← integral_const_mul,← integral_const_mul,← integral_add ((hM hh).const_mul _) ((hM hk).const_mul _)]
    refine integral_mono ((hM (sobolevSmooth_add hh hk)).add (hM (sobolevSmooth_sub hh hk)))
      (((hM hh).const_mul _).add ((hM hk).const_mul _)) (fun x ↦ ?_)
    change ‖h x+k x‖^2+‖h x-k x‖^2 ≤ _
    have H := add_le_add (norm_add_sq_le (h x) (k x)) (norm_sub_sq_le (h x) (k x))
    exact H.trans_eq (by ring)
  unfold FilamentData.auxEnergy
  simp only [transverseEnergy_eq]
  nlinarith only [hIn,hOut,hLong,mul_le_mul_of_nonneg_left hMass (sq_nonneg B.c),
    inEnergy_nonneg H h,inEnergy_nonneg H k]

end GPFilament.Regional

end
