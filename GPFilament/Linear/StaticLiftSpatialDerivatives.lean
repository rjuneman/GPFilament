/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftScaledDirections
public import GPFilament.Linear.StaticLiftFieldJets
import GPFilament.Linear.LiftTube

/-! # Bounds for the spatial derivatives in the static source -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.StaticLift

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem along_scaled_eventuallyEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : d ≠ 0) {s : ℝ} {y : ℝ²} {X : Q → Q} {f : Q → E}
    (hf : ContDiffAt ℝ ∞ f (s,y)) :
    along (scaledDirection d y X) (f ∘ dilatedChart d y) =ᶠ[𝓝 (s,0)]
      along X f ∘ dilatedChart d y := by
  have h := (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have hc : ContinuousAt (dilatedChart d y) (s,0) := (dilatedChart_smooth _ _).continuous.continuousAt
  have hs : dilatedChart d y (s,0) = (s,y) := by simp [dilatedChart]
  have h' := hc.tendsto.eventually (p := fun p ↦ ContDiffAt ℝ 1 f p) (hs.symm ▸ h)
  filter_upwards [h'] with p hp
  exact along_scaledDirection hd (hp.differentiableAt (by simp))

theorem along_jet_bound {m : ℕ} {d A B s : ℝ} {y : ℝ²} {X : Q → Q} {f : Q → ℂ}
    (hd : d ≠ 0) (hf : ContDiffAt ℝ ∞ f (s,y))
    (hF : JetAt (m+1) (f ∘ dilatedChart d y) (s,0) A)
    (hX : JetAt m (scaledDirection d y X) (s,0) B) :
    JetAt m (along X f ∘ dilatedChart d y) (s,0) ((2:ℝ)^m*A*B) :=
  (hF.along hX).congr_nhds (along_scaled_eventuallyEq hd hf).symm

theorem along_jet_value {d A B s : ℝ} {y : ℝ²} {X : Q → Q} {f : Q → ℂ}
    (hd : d ≠ 0) (hf : ContDiffAt ℝ ∞ f (s,y))
    (hF : JetAt 1 (f ∘ dilatedChart d y) (s,0) A)
    (hX : ‖scaledDirection d y X (s,0)‖ ≤ B) :
    ‖along X f (s,y)‖ ≤ A*B := by
  have h := along_scaledDirection (p := (s,0)) (X := X) (y := y) hd
    (by simpa only [show dilatedChart d y (s,0) = (s,y) by simp [dilatedChart]] using hf.differentiableAt (by simp))
  rw [show dilatedChart d y (s,0) = (s,y) by simp [dilatedChart]] at h
  rw [← h]
  refine ((fderiv ℝ (f ∘ dilatedChart d y) (s,0)).le_opNorm _).trans ?_
  have h₁ := hF.bound 1 le_rfl
  rw [norm_iteratedFDeriv_one] at h₁
  exact mul_le_mul h₁ hX (norm_nonneg _) hF.nonneg

set_option maxHeartbeats 950000 in
theorem spatial_differential_bounds (K A : ℝ) (hA : 0 ≤ A) : ∃ C ≥ 0,
    ∀ {w P B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1/4 → B.ε ≤ 1 →
    ∀ (s : ℝ) (y a : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 →
    let V := (B.V · t) ∘ uncurry (B.point t)
    let T := tangentDirection B t
    let N := vertical a
    let G := curvatureDirection B t
    let p : Q := (s,y)
    let d := 1+‖y‖
    FieldJet V s y a A →
      ‖along N V p‖ ≤ C/d ∧
      ‖fderiv ℝ (fun z ↦ along N V (s,z)) y‖ ≤ C/d^2 ∧
      ‖along T V p‖ ≤ C*B.ε ∧
      ‖along T (along T V) p‖ ≤ C*B.ε^2 ∧
      ‖along T (along N V) p‖ ≤ C*B.ε/d ∧
      ‖along N (along T (along T V)) p‖ ≤ C*B.ε^2/d ∧
      ‖along (directionBracket N G) V p‖ ≤ C*B.ε^2/d := by
  let k := max 0 K
  let G₀ := 2+4*(1+4*(k+4*k^4))
  let S := (k*G₀)*(1+2*(k+2*k^2))
  let J := 4*(k+4*k^4)*G₀*S + 2*k*G₀*(k+2*k^2)
  let L := 2*S
  let M := 8*J+1
  let C := A+A*L+2*A*L^2+(2*A*L^2+4*A*L*M)+4*A*k^2
  have hk₀ : 0 ≤ k := le_max_left _ _
  have hL : 0 ≤ L := by dsimp only [L,S,G₀]; positivity
  have hM : 0 ≤ M := by dsimp only [M,J,G₀,S]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro w P B μ t H hd₀ he s y a hy ha V T N G p d hF
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hk : k = K := max_eq_right hK
  have hd : 0 < d := by dsimp only [d]; positivity
  have hp : ‖y‖ < Regional.radius B := by
    have hh := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact (mem_ball_zero_iff.mp hy).trans (by linarith only [hh])
  have hv : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)
  have hVp : ContDiffAt ℝ ∞ V p := hv.contDiffAt
  have ht : ContDiffAt ℝ ∞ T p :=
    (smoothTangentDirection_smooth Hs).contDiffAt.congr_of_eventuallyEq (tangentDirection_eq_nhds Hs (p := p) hp).symm
  have hn : ContDiffAt ℝ ∞ N p := contDiffAt_const
  let R := directionBracket N T
  have hr : ContDiffAt ℝ ∞ R p :=
    (along_smooth hn ht).sub (along_smooth ht hn)
  have hN (q : Q) : along N V q = normalComponent a V q :=
    along_vertical_eq (g := fun s y ↦ V (s,y)) a (hv.differentiable (by simp) q)
  have hVₙ : JetAt 2 (along N V ∘ dilatedChart d y) (s,0) (A/d) := by
    rw [show along N V = normalComponent a V from funext hN]
    exact hF.normal
  have hT : JetAt 1 (scaledDirection d y T) (s,0) (L*B.ε) := by
    simpa only [L,S,G₀,k] using (scaled_tangent_bracket H (s := s) hy a ha hd₀ he).1
  have hR : JetAt 1 (scaledDirection d y R) (s,0) (M*B.ε/d) := by
    simpa only [M,J,S,G₀,k] using (scaled_tangent_bracket H (s := s) hy a ha hd₀ he).2
  have hTV := along_jet_bound hd.ne' hVp hF.field hT
  have hRV := along_jet_bound hd.ne' hVp hF.field hR
  have hNTV := along_jet_bound hd.ne' (along_smooth hn hVp) hVₙ hT
  have hvN : ‖along N V p‖ ≤ A/d := by
    simpa only [Function.comp_apply,dilatedChart,smul_zero,add_zero] using hVₙ.value
  have hvND : ‖fderiv ℝ (fun z ↦ along N V (s,z)) y‖ ≤ A/d^2 := by
    -- Restrict the dilated jet to its normal slice and undo the normal scale.
    let f (z : ℝ²) := along N V (s,z)
    let D (z : ℝ²) := y+d • z
    have hD : HasFDerivAt D (d • ContinuousLinearMap.id ℝ ℝ²) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt.const_smul d).const_add y
    have hf : DifferentiableAt ℝ f y :=
      ((along_smooth hn (hVp)).differentiableAt (by simp)).comp y
        (normal_slice_differentiable p)
    have hh : fderiv ℝ (f ∘ D) 0 = d • fderiv ℝ f y := by
      have hf' : HasFDerivAt f (fderiv ℝ f y) (D 0) := by simpa only [D,smul_zero,add_zero] using hf.hasFDerivAt
      exact (hf'.comp 0 hD).fderiv.trans (by ext z; simp)
    let I : ℝ² →L[ℝ] Q := ContinuousLinearMap.inr ℝ ℝ ℝ²
    have hh' : fderiv ℝ (f ∘ D) 0 =
        (fderiv ℝ (along N V ∘ dilatedChart d y) (s,0)).comp I := by
      let J (z : ℝ²) : Q := (s,0) + I z
      have hJ : HasFDerivAt J I 0 := (I.hasFDerivAt (x := 0)).const_add (s,(0:ℝ²))
      have hD' : HasFDerivAt (along N V ∘ dilatedChart d y)
          (fderiv ℝ (along N V ∘ dilatedChart d y) (s,0)) (J 0) := by
        simpa only [J,map_zero,add_zero] using (hVₙ.smooth.differentiableAt (by simp)).hasFDerivAt
      have hEq : f ∘ D = (along N V ∘ dilatedChart d y) ∘ J := by
        funext z
        simp [I,J,f,D,dilatedChart,Prod.add_def]
      rw [hEq,(hD'.comp 0 hJ).fderiv]
    have hb := hVₙ.bound 1 (by decide)
    rw [norm_iteratedFDeriv_one] at hb
    have hNorm : d*‖fderiv ℝ f y‖ ≤ A/d := by
      calc
        _ = ‖d • fderiv ℝ f y‖ := by rw [norm_smul,Real.norm_of_nonneg hd.le]
        _ = ‖(fderiv ℝ (along N V ∘ dilatedChart d y) (s,0)).comp I‖ := by rw [← hh,hh']
        _ ≤ _ := (ContinuousLinearMap.opNorm_comp_le ..).trans
          ((mul_le_mul hb (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ²) (norm_nonneg _) hVₙ.nonneg).trans_eq (mul_one _))
    apply (le_div_iff₀ (sq_pos_of_pos hd)).2
    have hh'' := mul_le_mul_of_nonneg_right hNorm hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at hh''
    convert hh'' using 1; ring
  have hTT : ‖along T (along T V) p‖ ≤ 2*A*L^2*B.ε^2 := by
    have h := along_jet_value hd.ne' (along_smooth ht hVp) hTV hT.value
    exact h.trans_eq (by norm_num; ring)
  have hRT : ‖along R (along T V) p‖ ≤ 2*A*L*M*B.ε^2/d := by
    have h := along_jet_value hd.ne' (along_smooth ht hVp) hTV hR.value
    exact h.trans_eq (by norm_num; ring)
  have hTR : ‖along T (along R V) p‖ ≤ 2*A*L*M*B.ε^2/d := by
    have h := along_jet_value hd.ne' (along_smooth hr hVp) hRV hT.value
    exact h.trans_eq (by norm_num; ring)
  have hTTN : ‖along T (along T (along N V)) p‖ ≤ 2*A*L^2*B.ε^2/d := by
    have h := along_jet_value hd.ne' (along_smooth ht (along_smooth hn hVp)) hNTV hT.value
    exact h.trans_eq (by norm_num; ring)
  have hNTT : ‖along N (along T (along T V)) p‖ ≤ (2*A*L^2+4*A*L*M)*B.ε^2/d := by
    have heq := eq_add_of_sub_eq (along_square_comm hn ht hVp)
    rw [heq]
    exact ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hRT hTR)) hTTN)).trans_eq (by ring)
  have hCbr : ‖scaledDirection d y (directionBracket N G) (s,0)‖ ≤ 4*K^2*B.ε^2/d := by
    let κ := tubeCurvature B t s
    let m := tubeMetric B t p
    have hmetric : (1:ℝ)/2 ≤ m := (Exterior.tubeFactor_bounds H.tube s hp.le).1
    have hm : 0 < m := (by norm_num : (0:ℝ) < 1/2).trans_le hmetric
    have hi : m⁻¹ ≤ 2 := (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hmetric).trans_eq (by norm_num)
    have hκ : ‖κ‖ ≤ K*B.ε := H.curvature s
    have haκ : |⟪κ,a⟫_ℝ| ≤ K*B.ε :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hκ ha (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    have hpoint : dilatedChart d y (s,0) = p := by simp [p,dilatedChart]
    unfold scaledDirection
    rw [hpoint,normal_curvature_bracket Hs (p := p) hp.le a]
    simp only [curvatureDirection,Prod.smul_def,smul_zero]
    change ‖((0,d⁻¹ • ((⟪κ,a⟫_ℝ/m) • (-(m⁻¹) • κ))) : Q)‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,norm_smul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le),Real.norm_eq_abs,abs_div,abs_of_pos hm,
      Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hm),div_eq_mul_inv]
    calc
      _ ≤ d⁻¹ * ((K*B.ε*2)*(2*(K*B.ε))) := by gcongr
      _ = _ := by ring
  have hCV := along_jet_value hd.ne' hVp (hF.field.mono (by decide : 1 ≤ 2) le_rfl) hCbr
  have hTV0 : ‖along T V p‖ ≤ A*L*B.ε := by
    have h := along_jet_value hd.ne' hVp (hF.field.mono (by decide : 1 ≤ 2) le_rfl) hT.value
    exact h.trans_eq (by ring)
  have hTNV : ‖along T (along N V) p‖ ≤ A*L*B.ε/d := by
    have h := along_jet_value hd.ne' (along_smooth hn hVp) (hVₙ.mono (by decide : 1 ≤ 2) le_rfl) hT.value
    exact h.trans_eq (by ring)
  have hpos : 0 ≤ 2*A*L^2 ∧ 0 ≤ 2*A*L^2+4*A*L*M ∧ 0 ≤ 4*A*k^2 ∧ 0 ≤ A*L := ⟨by positivity,by positivity,by positivity,by positivity⟩
  refine ⟨hvN.trans (by gcongr; dsimp only [C]; linarith only [hpos.1,hpos.2.1,hpos.2.2.1,hpos.2.2.2]),
    hvND.trans (by gcongr; dsimp only [C]; linarith only [hpos.1,hpos.2.1,hpos.2.2.1,hpos.2.2.2]),
    hTV0.trans (by gcongr; dsimp only [C]; linarith only [hpos.1,hpos.2.1,hpos.2.2.1,hA]),
    hTT.trans (by gcongr; dsimp only [C]; linarith only [hpos.2.1,hpos.2.2.1,hpos.2.2.2,hA]),
    hTNV.trans (by gcongr; dsimp only [C]; linarith only [hpos.1,hpos.2.1,hpos.2.2.1,hA]),
    hNTT.trans (by gcongr; dsimp only [C]; linarith only [hpos.1,hpos.2.2.1,hpos.2.2.2,hA]),?_⟩
  refine hCV.trans ?_
  rw [← hk]
  calc
    _ = (4*A*k^2)*B.ε^2/d := by ring
    _ ≤ _ := by gcongr; dsimp only [C]; linarith only [hpos.1,hpos.2.1,hpos.2.2.2,hA]

end GPFilament.StaticLift

end
