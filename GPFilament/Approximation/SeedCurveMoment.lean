/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveGram
public import GPFilament.Approximation.WaveResidualVortex
import GPFilament.Phase.ProjectionIntegral
import GPFilament.Inner.LeadingProfileProjectionOrder
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Uniform bounds for the cutoff moments of the inner residual -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.SeedCurve

open PhaseKernel SymbolCalculus WaveResidual ProjectionIntegral

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "W" => GLSolvability.vortex

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem symbol_slice {S : Set Q} {D : Set ℝ²} {m : ℕ} {B p : ℝ} {f : Q → ℝ² → E}
    (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (hB : 0 ≤ B)
    (hf : IsSymbol m B p S D f) {y : ℝ²} (hy : y ∈ D) :
    JetBound m S (fun v ↦ f v y) (B * scale y ^ p) := by
  let L : Q →L[ℝ] Q × ℝ² := inl ℝ Q ℝ²
  let A := L.toContinuousAffineMap
  have hmap : MapsTo A S (domain S D y) := fun _ hv ↦ center_mem hv hy
  have hA : ‖A.contLinear‖ ≤ 1 := norm_inl_le_one ..
  refine ⟨mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le _), hf.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hv ↦ ⟨hv,hy⟩), fun n hn v hv ↦ ?_⟩
  have H := affine_iterated_bound A (domain_uniqueDiff hS hD y) hS hmap hv
    ((smooth_rescale hf.smooth y).of_le (show (n : ℕ∞ω) ≤ ∞ by simp))
  have hEq : (uncurry f ∘ rescale y) ∘ A = fun v ↦ f v y := by
    funext x
    change f x (y + scale y • (0 : ℝ²)) = f x y
    rw [smul_zero,add_zero]
  rw [← hEq]
  exact H.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hA)).trans (symbol_bound hf hv hy hn))

private theorem pairing_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²}
    (hy : y ≠ 0) (j : Fin 2) (z : ℂ) :
    ⟪z, fderiv ℝ (W w) y (EuclideanSpace.single j 1)⟫_ℝ =
      w ‖y‖ ^ 2 * ((vortexLogDerivative w j y).im * (GLSolvability.psi w (fun _ ↦ z) y).re -
        (vortexLogDerivative w j y).re * (GLSolvability.psi w (fun _ ↦ z) y).im) := by
  let U := W w y
  let a := GLSolvability.psi w (fun _ ↦ z) y
  let b := vortexLogDerivative w j y
  have hU : U ≠ 0 := hw.toGL.vortex_ne_zero hy
  have hza : z = U * (Complex.I * a) := by
    change z = U * (Complex.I * (z / (Complex.I * U)))
    rw [← mul_assoc, mul_comm U Complex.I, mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hU)]
  have hDb : fderiv ℝ (W w) y (EuclideanSpace.single j 1) = U * b := by
    dsimp [b,vortexLogDerivative,U]
    rw [mul_div_cancel₀ _ hU]
  change ⟪z, fderiv ℝ (W w) y (EuclideanSpace.single j 1)⟫_ℝ =
    w ‖y‖ ^ 2 * (b.im * a.re - b.re * a.im)
  rw [hza,hDb,Moving.real_inner_complex,← hw.toGL.norm_vortex_eq hy]
  change _ = ‖U‖ ^ 2 * _
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

private theorem jet_scale_real {S : Set Q} {m : ℕ} {f : Q → ℝ} {B : ℝ} (a : ℝ)
    (hS : UniqueDiffOn ℝ S) (hf : JetBound m S f B) :
    JetBound m S (fun x ↦ a * f x) (|a| * B) := by
  let A := a • ContinuousLinearMap.id ℝ ℝ
  have h := hf.clm A hS
  have he : A ∘ f = fun x ↦ a * f x := rfl
  rw [he] at h
  simpa only [A,norm_smul,Real.norm_eq_abs, ContinuousLinearMap.norm_id,mul_one] using h

set_option maxHeartbeats 1500000 in
private theorem moment_integrand_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {S : Set Q} {m : ℕ} {B R : ℝ} {f : Q → ℝ² → ℂ},
      UniqueDiffOn ℝ S → 20 ≤ R → 0 ≤ B →
      IsFieldSymbol w m B (-2) 0 S R f → ∀ j (y : ℝ²), y ∈ ball 0 R →
      JetBound m S (fun v ↦ matchingCutoff R y * ⟪f v y, LeadingProfile.translation w j y⟫_ℝ)
        ((C*B) * scale y ^ (-3 : ℝ)) := by
  obtain ⟨A,hA,hTranslation⟩ := LeadingProfile.translation_global_bound hw
  obtain ⟨D,hD,hLog⟩ := vortex_log_jets (Q := ℝ) hw 0
  let C := 125*A + 2*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S m B R f hS hR hB hf j y hy
  have hχ : |matchingCutoff R y| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  have hyR := mem_ball_zero_iff.mp hy
  apply (jet_scale_real (matchingCutoff R y) hS ?_).mono
    (mul_le_of_le_one_left (by positivity [scale_pos y]) hχ)
  by_cases hy₀ : ‖y‖ < 4
  · have hy₀' : y ∈ ball (0 : ℝ²) 5 := mem_ball_zero_iff.mpr (by linarith)
    have H := symbol_slice hS isOpen_ball hB hf.core hy₀'
    rw [Real.rpow_zero,mul_one] at H
    let N := innerSL ℝ (LeadingProfile.translation w j y)
    have hN : ‖N‖ ≤ A := by simpa only [N,innerSL_apply_norm] using hTranslation j y
    have H₁ : JetBound m S (fun v ↦ ⟪f v y, LeadingProfile.translation w j y⟫_ℝ) (A*B) := by
      exact ((H.clm N hS).congr (fun v _ ↦ real_inner_comm _ _)).mono
        (mul_le_mul_of_nonneg_right hN hB)
    refine H₁.mono ?_
    have hscale : scale y ≤ 5 := by dsimp [scale]; linarith
    have hpow : scale y ^ (3 : ℝ) ≤ 125 := by
      rw [Real.rpow_ofNat,show (125:ℝ) = (5:ℝ)^3 by norm_num]
      exact pow_le_pow_left₀ (scale_pos y).le hscale 3
    rw [Real.rpow_neg (scale_pos y).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (scale_pos y) _)]
    calc
      _ ≤ (A*B)*125 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hB)
      _ ≤ C*B := by
        dsimp [C]
        linarith [mul_nonneg hD hB]
  · have hy₁ : y ∈ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} := ⟨by linarith,hyR⟩
    have hOpen : IsOpen {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hp := symbol_slice hS hOpen hB hf.phase hy₁
    have hq := symbol_slice hS hOpen hB hf.amplitude hy₁
    rw [Real.rpow_zero,mul_one] at hq
    have hy₃ : y ∈ {y : ℝ² | 3 < ‖y‖} := by change 3 < ‖y‖; linarith
    obtain ⟨h₁,h₃⟩ := hLog (K := univ) (D := {y : ℝ² | 3 < ‖y‖}) uniqueDiffOn_univ
      (isOpen_lt continuous_const continuous_norm) (fun _ h ↦ h) j
    have hI := (Complex.abs_im_le_norm (vortexLogDerivative w j y)).trans
      ((Envelope.ofSymbol h₁).value (v := 0) (mem_univ _) hy₃)
    have hP := (Envelope.ofSymbol h₃).value (v := 0) (mem_univ _) hy₃
    rw [Complex.norm_real,Real.norm_eq_abs] at hP
    have hw₁ : |w ‖y‖ ^ 2| ≤ 1 := by
      have hw₁ := hw.toGL.lt_one (show 0 < ‖y‖ by linarith [hy₁.1])
      have hw₀ := hw.pos (show 0 < ‖y‖ by linarith [hy₁.1])
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    let a := (vortexLogDerivative w j y).im
    let b := (vortexLogDerivative w j y).re
    have hq' := jet_scale_real (-b) hS hq
    rw [abs_neg] at hq'
    have hSum := (jet_scale_real a hS hp).add hq' hS
    have H := jet_scale_real (w ‖y‖ ^ 2) hS hSum
    refine (H.congr (fun v _ ↦ ?_)).mono ?_
    · change ⟪f v y, fderiv ℝ (W w) y (EuclideanSpace.single j 1)⟫_ℝ = _
      rw [pairing_eq hw (norm_ne_zero_iff.mp (by linarith [hy₁.1])) j (f v y)]
      change _ = w ‖y‖ ^ 2 * (a * (GLSolvability.psi w (f v) y).re +
        -b * (GLSolvability.psi w (f v) y).im)
      dsimp only [a,b,GLSolvability.psi]
      ring
    calc
      _ ≤ |a| * (B * scale y ^ (-2 : ℝ)) + |b| * B :=
        mul_le_of_le_one_left (by positivity [scale_pos y]) hw₁
      _ ≤ (D * scale y ^ (-1 : ℝ)) * (B * scale y ^ (-2 : ℝ)) +
          (D * scale y ^ (-3 : ℝ)) * B := add_le_add
            (mul_le_mul_of_nonneg_right hI (mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le _)))
            (mul_le_mul_of_nonneg_right hP hB)
      _ = (2 * D * B) * scale y ^ (-3 : ℝ) := by
        rw [show (-3:ℝ) = -1 + -2 by norm_num,Real.rpow_add (scale_pos y)]
        ring
      _ ≤ (C*B) * scale y ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hA hB]) (by positivity [scale_pos y])

private theorem jet_slice_measurable {S : Set Q} {R : ℝ} {f : Q → ℝ² → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ ball 0 R))
    (n : ℕ) {x : Q} (hx : x ∈ S) :
    AEStronglyMeasurable (fun y ↦ iteratedFDerivWithin ℝ n (f · y) S x)
      (volume.restrict (ball (0 : ℝ²) R)) := by
  let L : Q →L[ℝ] Q × ℝ² := inl ℝ Q ℝ²
  let A (y : ℝ²) : Q →ᴬ[ℝ] Q × ℝ² :=
    { toFun := fun x ↦ (x,y)
      linear := L.toLinearMap
      map_vadd' := fun _ _ ↦ by simp [L,Prod.add_def]
      cont := continuous_id.prodMk continuous_const }
  let B : ((Q × ℝ²) [×n]→L[ℝ] ℝ) →L[ℝ] (Q [×n]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ L)
  let V := ball (0 : ℝ²) R
  have hU := hS.prod (isOpen_ball.uniqueDiffOn : UniqueDiffOn ℝ V)
  have hc : ContinuousOn (fun y ↦ B (iteratedFDerivWithin ℝ n (uncurry f) (S ×ˢ V) (x,y))) V :=
    B.continuous.comp_continuousOn ((hf.continuousOn_iteratedFDerivWithin (by simp) hU).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy ↦ ⟨hx,hy⟩))
  apply (hc.aestronglyMeasurable measurableSet_ball).congr
  filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet V)] with y hy
  exact (affine_iterated (A y) hU hS (fun _ hu ↦ ⟨hu,hy⟩) hx
    (hf.of_le (show (n : ℕ∞ω) ≤ ∞ by simp))).symm

/-- Each translation moment is bounded at the same parameter order, uniformly in the cutoff radius. -/
theorem cutoff_moment_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {S : Set Q} {m : ℕ} {B R : ℝ} {f : Q → ℝ² → ℂ},
      Convex ℝ S → UniqueDiffOn ℝ S → 20 ≤ R → 0 ≤ B →
      ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ ball 0 R) →
      IsFieldSymbol w m B (-2) 0 S R f → ∀ j,
      JetBound m S (fun v ↦ cutoffMoment w R (f v) j) (C * B) := by
  obtain ⟨A,hA,hJet⟩ := moment_integrand_bound (Q := Q) hw
  let weight (y : ℝ²) := scale y ^ (-3 : ℝ)
  let C := A * ∫ y, weight y
  have hweight (y : ℝ²) : 0 ≤ weight y := Real.rpow_nonneg (scale_pos y).le _
  have hI : Integrable weight := integrable_one_add_norm (μ := volume) (r := 3) (by norm_num)
  have hC : 0 ≤ C := mul_nonneg hA (integral_nonneg hweight)
  refine ⟨C,hC,?_⟩
  intro S m B R f hc hu hR hB hs hf j
  let V := ball (0 : ℝ²) R
  let F (v : Q) (y : ℝ²) := matchingCutoff R y * ⟪f v y, LeadingProfile.translation w j y⟫_ℝ
  have hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ V) :=
    ((Matching.cutoff_smooth _).comp contDiff_snd).contDiffOn.mul
      (hs.inner ℝ (((LeadingProfile.translation_smooth hw j).comp contDiff_snd).contDiffOn))
  have hM := contDiffOn_integral_dominated hc hu ((hI.const_mul (A*B)).integrableOn) (N := m)
    (F := F)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet V)] with y hy
      have h := hJet hu hR hB hf j y hy
      exact ⟨h.smooth.of_le (by simp),fun k hk v hv ↦ h.bound k hk v hv⟩)
    (fun k _ x hx ↦ jet_slice_measurable hu hF k hx)
  let D := closedBall (0 : ℝ²) (15/16 * R)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDV : D ⊆ V := fun y hy ↦ mem_ball_zero_iff.mpr (by
    linarith [mem_closedBall_zero_iff.mp hy])
  have hFD := hF.mono (prod_mono_right hDV)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hDr : 0 < 15/16 * R := by linarith
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self hDr)⟩
  have hCurry := contDiffOn_compactCurry hc hu hD hDu hFD
  let μ : Measure D := volume.comap Subtype.val
  have hμ : μ univ ≠ ⊤ := by
    have he : μ univ = volume D := by
      change volume.comap (Subtype.val : D → ℝ²) univ = volume D
      rw [(MeasurableEmbedding.subtypeVal (measurableSet_closedBall : MeasurableSet D)).comap_apply]
      congr
      ext y
      simp only [mem_image,mem_univ,true_and,Subtype.exists,exists_prop,exists_eq_right,D]
    rw [he]
    exact hD.measure_lt_top.ne
  let : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  let I : C(D,ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂μ
      map_add' := fun g h ↦ integral_add
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun a g ↦ integral_smul a (fun x ↦ g x) } (μ.real univ) (by
    intro g
    calc
      _ ≤ ∫ _ : D, ‖g‖ ∂μ := norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ g.norm_coe_le_norm)
      _ = _ := by simp [mul_comm])
  have hSmooth : ContDiffOn ℝ ∞ (fun v ↦ ∫ y in V, F v y) S := by
    refine (I.contDiff.comp_contDiffOn hCurry).congr ?_
    intro v hv
    change (∫ y in V, F v y) = ∫ y : D, compactCurry hFD.continuousOn v y ∂μ
    simp_rw [compactCurry_apply hFD.continuousOn hv]
    change (∫ y in V, F v y) = ∫ y : D, F v y ∂(volume.comap Subtype.val)
    rw [integral_subtype_comap (measurableSet_closedBall : MeasurableSet D)]
    rw [← integral_indicator (measurableSet_ball : MeasurableSet V),
      ← integral_indicator (measurableSet_closedBall : MeasurableSet D)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy,indicator_of_mem (hDV hy)]
    · rw [indicator_of_notMem hy]
      by_cases hy' : y ∈ V
      · rw [indicator_of_mem hy']
        have hyD : 15/16 * R ≤ ‖y‖ := le_of_lt (lt_of_not_ge
          (fun h ↦ hy (mem_closedBall_zero_iff.mpr h)))
        simp [F,Matching.cutoff_zero (by linarith : 0 < R) hyD]
      · rw [indicator_of_notMem hy']
  have he (v : Q) : cutoffMoment w R (f v) j = ∫ y in V, F v y := by
    rw [← integral_indicator (measurableSet_ball : MeasurableSet V)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy]
      rfl
    · have hRy : R ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy (mem_ball_zero_iff.mpr h))
      rw [indicator_of_notMem hy]
      change F v y = 0
      simp [F, Matching.cutoff_zero (by linarith : 0 < R) (by linarith : 15/16 * R ≤ ‖y‖)]
  have he' : (fun v ↦ cutoffMoment w R (f v) j) = fun v ↦ ∫ y in V, F v y := funext he
  rw [he']
  refine ⟨mul_nonneg hC hB,hSmooth,?_⟩
  intro k hk v hv
  rw [hM.2 k hk v hv]
  calc
    _ ≤ ∫ y in V, (A*B) * weight y := by
      apply norm_integral_le_of_norm_le ((hI.const_mul (A*B)).integrableOn)
      filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet V)] with y hy
      exact (hJet hu hR hB hf j y hy).bound k hk v hv
    _ ≤ ∫ y, (A*B) * weight y :=
      setIntegral_le_integral (hI.const_mul _) (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg hA hB) (hweight y))
    _ = C * B := by rw [integral_const_mul]; dsimp [C]; ring

end GPFilament.SeedCurve
