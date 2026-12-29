/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveMoment
public import GPFilament.Approximation.SeedCurveDrift
import GPFilament.Approximation.TubeComparisonBackground
import GPFilament.Approximation.DefectIncrementBounds

/-! # Cancellation of the first translation moments -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.SeedCurve

open PhaseKernel SymbolCalculus WaveResidual InnerField DefectIncrement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "W" => GLSolvability.vortex

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem cutoffMoment_congr {w : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    {f g : ℝ² → ℂ} (h : EqOn f g (ball 0 R)) (j : Fin 2) :
    cutoffMoment w R f j = cutoffMoment w R g j := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ ball (0 : ℝ²) R
  · rw [h hy]
  · have H := not_lt.mp (fun h ↦ hy (mem_ball_zero_iff.mpr h))
    rw [Matching.cutoff_zero hR (by linarith),zero_mul,zero_mul]

theorem cutoffMoment_add {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {f g : ℝ² → ℂ} (hf : ContinuousOn f (ball 0 R)) (hg : ContinuousOn g (ball 0 R)) (j : Fin 2) :
    cutoffMoment w R (f+g) j = cutoffMoment w R f j + cutoffMoment w R g j := by
  unfold cutoffMoment
  simp_rw [Pi.add_apply,inner_add_left,mul_add]
  exact integral_add (cutoff_pair_integrable hw hR hf j) (cutoff_pair_integrable hw hR hg j)

theorem cutoffMoment_slow_drift {w : ℝ → ℝ} (hw : IsVortexProfile w) {R ε : ℝ} (hR : 0 < R)
    (a : ℝ²) (j : Fin 2) :
    cutoffMoment w R (drift w ε a) j = (ε * cutoffMass w R) * rotPlane a j := by
  have he (y : ℝ²) : drift w ε a y = ε • (Complex.I * fderiv ℝ (W w) y a) := by
    simp only [drift,Complex.real_smul]
    ring
  unfold cutoffMoment
  simp_rw [he,real_inner_smul_left,mul_left_comm (matchingCutoff R _) ε]
  rw [integral_const_mul]
  change ε * cutoffMoment w R (fun y ↦ Complex.I * fderiv ℝ (W w) y a) j = _
  rw [cutoffMoment_drift hw hR]
  ring

/-- Solve the skew two-by-two system for the first normal forcing. -/
def cancelDrift (w : ℝ → ℝ) (ε R : ℝ) (f : ℝ² → ℂ) : ℝ² :=
  (ε * cutoffMass w R)⁻¹ • rotPlane !₂[cutoffMoment w R f 0,cutoffMoment w R f 1]

theorem cancelDrift_identity {w : ℝ → ℝ} (hw : IsVortexProfile w) {R ε : ℝ} (hR : 20 ≤ R)
    (hε : 0 < ε) (f : ℝ² → ℂ) (j : Fin 2) :
    cutoffMoment w R (drift w ε (cancelDrift w ε R f)) j = -cutoffMoment w R f j := by
  have hmass := (by positivity [hw.pos one_pos,Real.pi_pos] :
    0 < Real.pi * w 1 ^ 2).trans_le (cutoffMass_lower hw hR)
  rw [cutoffMoment_slow_drift hw (by linarith),cancelDrift,projection_rot_smul,projection_rot_rot]
  rw [PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (mul_ne_zero hε.ne' hmass.ne'),
    one_mul]
  fin_cases j <;> rfl

theorem cancelDrift_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {S : Set Q} {m : ℕ} {B R ε : ℝ} {f : Q → ℝ² → ℂ},
      Convex ℝ S → UniqueDiffOn ℝ S → 20 ≤ R → 0 < ε → 0 ≤ B →
      ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ ball 0 R) →
      IsFieldSymbol w m B (-2) 0 S R f →
      JetBound m S (fun v ↦ cancelDrift w ε R (f v)) (C*B/ε) := by
  obtain ⟨A,hA,hMom⟩ := cutoff_moment_jet (Q := Q) hw
  let L : ℝ × ℝ →L[ℝ] ℝ² :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
      (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap
  let m₀ := Real.pi * w 1 ^ 2
  have hm : 0 < m₀ := by dsimp [m₀]; positivity [hw.pos one_pos,Real.pi_pos]
  let C := (m₀⁻¹ * ‖InnerField.rotation‖ * ‖L‖) * A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro S m B R ε f hS hu hR hε hB hs hf
  let A₀ := (ε * cutoffMass w R)⁻¹ • InnerField.rotation
  have hm' : m₀ ≤ cutoffMass w R := cutoffMass_lower hw hR
  have hbound := ((hMom hS hu hR hB hs hf 0).pair (hMom hS hu hR hB hs hf 1) hu).clm L hu
  have H := (hbound.clm A₀ hu).congr (g := fun v ↦ cancelDrift w ε R (f v)) (fun _ _ ↦ rfl)
  refine H.mono ?_
  rw [max_self]
  have hpos : 0 < ε * cutoffMass w R := mul_pos hε (hm.trans_le hm')
  rw [show A₀ = (ε * cutoffMass w R)⁻¹ • InnerField.rotation from rfl,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  calc
    _ ≤ (ε*m₀)⁻¹ * ‖InnerField.rotation‖ * (‖L‖*(A*B)) := by
      gcongr
    _ = _ := by dsimp [C]; field_simp [hε.ne',hm.ne']

theorem corrected_moment_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {R ε : ℝ}
    (hR : 20 ≤ R) (hε : 0 < ε) {E₀ E₁ F : ℝ² → ℂ}
    (h₀ : ContinuousOn E₀ (ball 0 R)) (h₁ : ContinuousOn E₁ (ball 0 R))
    (a : ℝ²) (hF : EqOn F (E₁+drift w ε a) (ball 0 R)) (j : Fin 2) :
    cutoffMoment w R F j = cutoffMoment w R (E₁-E₀) j +
      (ε * cutoffMass w R) * rotPlane (a-cancelDrift w ε R E₀) j := by
  have hR₀ : 0 < R := by linarith
  have hd (b : ℝ²) : Continuous (drift w ε b) := continuous_const.mul
    ((hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hAdd := cutoffMoment_add hw hR₀ (h₁.sub h₀) h₀ j
  rw [sub_add_cancel] at hAdd
  have hDr := cutoffMoment_slow_drift hw (ε := ε) hR₀ (cancelDrift w ε R E₀) j
  rw [cancelDrift_identity hw hR hε] at hDr
  have hRot : rotPlane (a-cancelDrift w ε R E₀) =
      rotPlane a - rotPlane (cancelDrift w ε R E₀) := map_sub InnerField.rotation _ _
  rw [cutoffMoment_congr hR₀ hF,cutoffMoment_add hw hR₀ h₁ (hd a).continuousOn,
    hAdd,cutoffMoment_slow_drift hw hR₀,hRot,PiLp.sub_apply]
  linarith

set_option maxHeartbeats 1500000 in
theorem prepare_batch_source {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set P} {ε R E U B A : ℝ} {e₀ e₁ f : ProfileUpdate.Family P}
      {a : ℝ × P → ℝ²},
      Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε → 20 ≤ R → 0 ≤ U →
      (∀ v ∈ ProfileUpdate.uSet K, ContinuousOn (e₀ v) (ball 0 R)) →
      (∀ v ∈ ProfileUpdate.uSet K, ContinuousOn (e₁ v) (ball 0 R)) →
      ContDiffOn ℝ ∞ (uncurry (e₁-e₀)) (ProfileUpdate.uSet K ×ˢ ball 0 R) →
      IsFieldSymbol w m E (-2) 0 (ProfileUpdate.uSet K) R e₁ →
      IsFieldSymbol w m U (-2) 0 (ProfileUpdate.uSet K) R (e₁-e₀) →
      JetBound m (ProfileUpdate.uSet K) a B →
      JetBound m (ProfileUpdate.uSet K) (fun v ↦ a v-cancelDrift w ε R (e₀ v)) A →
      (∀ v ∈ ProfileUpdate.uSet K, ∀ y ∈ ball 0 R, f v y = e₁ v y + drift w ε (a v) y) →
      IsFieldSymbol w m (E+ε*C*B) (-2) 0 (ProfileUpdate.uSet K) R f ∧
        ∀ j, IsSymbol m (C*(U+ε*A)) 0 (ProfileUpdate.uSet K) univ
          (fun v (_ : ℝ²) ↦ cutoffMoment w R (f v) j) := by
  obtain ⟨C₀,hC₀,hDr⟩ := drift_symbol (P := P) hw m
  obtain ⟨C₁,hC₁,hMom⟩ := cutoff_moment_jet (Q := ℝ × P) hw
  let C := C₀ + C₁ + Real.pi * ‖InnerField.rotation‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro K ε R E U B A e₀ e₁ f a hKc hK hε hR hU h₀ h₁ hS' hE hU' hA hAd hf
  let S := ProfileUpdate.uSet K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hSc : Convex ℝ S := convex_univ.prod hKc
  have hC₀' : C₀ ≤ C := by dsimp [C]; linarith [mul_nonneg Real.pi_pos.le (norm_nonneg InnerField.rotation)]
  have hC₁' : C₁ ≤ C := by dsimp [C]; linarith [mul_nonneg Real.pi_pos.le (norm_nonneg InnerField.rotation)]
  have hC₂ : Real.pi * ‖InnerField.rotation‖ ≤ C := by dsimp [C]; linarith
  have hD := hDr (R := R) hK hε.le hA
  have hB := hA.nonneg
  have hD' := TubeComparison.field_mono hD le_rfl (show ε*C₀*B ≤ ε*C*B from by gcongr)
  refine ⟨TubeComparison.field_congr (TubeComparison.field_add hS hE hD') (by linarith)
    (fun v hv y hy ↦ (hf v hv y hy).symm),?_⟩
  intro j
  have hm := hMom hSc hS hR hU hS' hU' j
  let N := (EuclideanSpace.proj (𝕜 := ℝ) j).comp InnerField.rotation
  have hN : ‖N‖ ≤ ‖InnerField.rotation‖ := by
    refine N.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    exact (PiLp.norm_apply_le (InnerField.rotation x) j).trans (InnerField.rotation.le_opNorm x)
  have hc : 0 ≤ cutoffMass w R := (by positivity [hw.pos one_pos,Real.pi_pos] :
    0 ≤ Real.pi * w 1 ^ 2).trans (cutoffMass_lower hw hR)
  have hM : cutoffMass w R ≤ Real.pi := cutoffMass_upper hw (by linarith)
  have hB' := (scale_jet hS (hAd.clm N hS) (ε*cutoffMass w R)).mono (show
      |ε*cutoffMass w R| * (‖N‖*A) ≤ ε*C*A from by
    rw [abs_of_nonneg (mul_nonneg hε.le hc)]
    have hA₀ := hAd.nonneg
    calc
      _ ≤ (ε*Real.pi)*(‖InnerField.rotation‖*A) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM hε.le)
          (mul_le_mul_of_nonneg_right hN hA₀) (mul_nonneg (norm_nonneg _) hA₀) (by positivity)
      _ = ε*(Real.pi*‖InnerField.rotation‖)*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₂ hε.le) hA₀)
  have hr : JetBound m S (fun v ↦ cutoffMoment w R (f v) j) (C₁*U + ε*C*A) := by
    refine (hm.add hB' hS).congr ?_
    intro v hv
    change cutoffMoment w R (f v) j = _
    rw [corrected_moment_eq hw hR hε (h₀ v hv) (h₁ v hv) (a v) (fun y hy ↦ hf v hv y hy)]
    rfl
  have H := hr.mono (show C₁*U + ε*C*A ≤ C*(U+ε*A) from by
    calc
      _ ≤ C*U+ε*C*A := add_le_add (mul_le_mul_of_nonneg_right hC₁' hU) le_rfl
      _ = _ := by ring)
  exact Envelope.toSymbol ((parameter_envelope hS isOpen_univ H).mono (by simp))

end GPFilament.SeedCurve
