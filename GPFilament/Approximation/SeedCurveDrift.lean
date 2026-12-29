/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualDefect
public import GPFilament.Approximation.WaveResidualVortex
import GPFilament.Approximation.TubeComparisonBackground

/-! # The orders of the translation drift in the slow residual -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.SeedCurve

open InnerField WaveResidual PhaseKernel SymbolCalculus LeadingProfile ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "W" => GLSolvability.vortex

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The drift produced by the two translational directions. -/
def drift (w : ℝ → ℝ) (ε : ℝ) (a : ℝ²) (y : ℝ²) : ℂ :=
  Complex.I * ε * fderiv ℝ (W w) y a

theorem drift_sub (w : ℝ → ℝ) (ε : ℝ) (a b : ℝ²) (y : ℝ²) :
    drift w ε (a-b) y = drift w ε a y - drift w ε b y := by
  simp only [drift,map_sub,mul_sub]

private theorem compact_log_symbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (n : ℕ) (p : ℝ) {f : ℝ² → ℂ}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set ℝ²)) :
    ∃ B ≥ 0, ∀ {S : Set Q}, UniqueDiffOn ℝ S →
      IsSymbol n B p S {y | 1 < ‖y‖ ∧ ‖y‖ < 4} (fun _ y ↦ f y) := by
  let V : Set ℝ² := {y | 1 < ‖y‖ ∧ ‖y‖ < 4}
  let K := closedBall (0 : ℝ²) 4 ∩ {y : ℝ² | 1 ≤ ‖y‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hU : IsOpen ({0}ᶜ : Set ℝ²) := isClosed_singleton.isOpen_compl
  have hKU : K ⊆ ({0}ᶜ : Set ℝ²) := fun y hy ↦ norm_ne_zero_iff.mp
    (ne_of_gt (zero_lt_one.trans_le hy.2))
  have hVK : V ⊆ K := fun y hy ↦ ⟨mem_closedBall_zero_iff.mpr hy.2.le,hy.1.le⟩
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨A,hA,hJet⟩ := compact_model_bound hU hK hKU hf n
  let C := (5:ℝ)^(n + max (-p) 0 : ℝ)
  refine ⟨A*C,by positivity,?_⟩
  intro S hS
  refine Envelope.toSymbol (normal_envelope hS hV (hf.mono (hVK.trans hKU)) ?_)
  intro i hi y hy
  have H := hJet i hi y (hVK hy)
  have h := iteratedFDerivWithin_congr_set (𝕜 := ℝ) (n := i) (f := f)
    (show ({0}ᶜ : Set ℝ²) =ᶠ[𝓝 y] univ from by
      filter_upwards [hU.mem_nhds (hKU (hVK hy))] with x hx
      simp only [hx,mem_univ])
  rw [h,iteratedFDerivWithin_univ] at H
  have hscale : scale y ≤ 5 := by dsimp [scale]; linarith [hy.2]
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hPow : scale y^((i:ℝ)-p) ≤ C := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) ?_).trans
      (Real.rpow_le_rpow (scale_pos y).le hscale (by positivity))
    linarith [le_max_left (-p) 0]
  have hPow' : scale y^i ≤ C*scale y^p := by
    calc
      _ = scale y^((i:ℝ)-p)*scale y^p := by
        rw [← Real.rpow_add (scale_pos y),sub_add_cancel,Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg (scale_pos y).le _)
  exact (mul_le_mul H hPow' (pow_nonneg (scale_pos y).le _) hA).trans_eq (by ring)

private theorem full_log_symbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set Q} {R : ℝ}, UniqueDiffOn ℝ S → ∀ i : Fin 2,
      IsSymbol n B (-1) S (TubeComparison.annulus R) (fun _ y ↦ vortexLogDerivative w i y) ∧
      IsSymbol n B (-3) S (TubeComparison.annulus R) (fun _ y ↦ ((vortexLogDerivative w i y).re : ℂ)) := by
  obtain ⟨A,hA,hOuter⟩ := vortex_log_jets (Q := Q) hw n
  have hs (i : Fin 2) : ContDiffOn ℝ ∞ (vortexLogDerivative w i) ({0}ᶜ : Set ℝ²) := by
    unfold vortexLogDerivative
    have H : ContDiff ℝ ∞ (fun y : ℝ² ↦ fderiv ℝ (W w) y (EuclideanSpace.single i 1)) :=
      (hw.toGL.contDiff_vortex.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    simp_rw [div_eq_mul_inv]
    exact H.contDiffOn.mul (hw.toGL.contDiff_vortex.contDiffOn.inv
      (fun y (hy : y ∈ ({0}ᶜ : Set ℝ²)) ↦ hw.toGL.vortex_ne_zero hy))
  have hs' (i : Fin 2) : ContDiffOn ℝ ∞ (fun y ↦ ((vortexLogDerivative w i y).re : ℂ))
      ({0}ᶜ : Set ℝ²) := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Complex.reCLM.contDiff.comp_contDiffOn (hs i))
  choose B hB hCore using fun i ↦ compact_log_symbol (Q := Q) n (-1) (hs i)
  choose D hD hCore' using fun i ↦ compact_log_symbol (Q := Q) n (-3) (hs' i)
  let C := A+B 0+B 1+D 0+D 1
  have hC : A ≤ C := by dsimp [C]; linarith [hB 0,hB 1,hD 0,hD 1]
  refine ⟨C,hA.trans hC,?_⟩
  intro S R hS i
  have hBi : B i ≤ C := by
    fin_cases i <;> dsimp [C] <;> linarith [hB 0,hB 1,hD 0,hD 1]
  have hDi : D i ≤ C := by
    fin_cases i <;> dsimp [C] <;> linarith [hB 0,hB 1,hD 0,hD 1]
  have hV := (isOpen_lt continuous_const continuous_norm : IsOpen {y : ℝ² | 1 < ‖y‖}).inter
    (isOpen_lt continuous_norm continuous_const : IsOpen {y : ℝ² | ‖y‖ < 4})
  have hW : IsOpen {y : ℝ² | 3 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨hO,hO'⟩ := hOuter hS hW (fun _ h ↦ h) i
  have hSub : TubeComparison.annulus R ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < 4} ∪ {y : ℝ² | 3 < ‖y‖} := by
    intro y hy
    by_cases h : ‖y‖ < 4
    · exact Or.inl ⟨hy.1,h⟩
    · exact Or.inr (by change 3 < ‖y‖; linarith [le_of_not_gt h])
  exact ⟨restrict_normal (union_normal ((hCore i hS).mono le_rfl hBi) (hO.mono le_rfl hC) hV hW)
      (TubeComparison.annulus_open R) hSub,
    restrict_normal (union_normal ((hCore' i hS).mono le_rfl hDi) (hO'.mono le_rfl hC) hV hW)
      (TubeComparison.annulus_open R) hSub⟩

set_option maxHeartbeats 1500000 in
theorem drift_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set P} {R A ε : ℝ} {a : ℝ × P → ℝ²},
      UniqueDiffOn ℝ K → 0 ≤ ε → JetBound n (univ ×ˢ K) a A →
      IsFieldSymbol w n (ε*C*A) (-2) 0 (univ ×ˢ K) R (fun v ↦ drift w ε (a v)) := by
  obtain ⟨B,hB,hDeriv⟩ := vortex_direction_family (P := P) hw n
  obtain ⟨D,hD,hLog⟩ := full_log_symbol (Q := ℝ × P) hw n
  let L₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let C := B+2*‖L₀‖*(2:ℝ)^n*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB' : B ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hD' : 2*‖L₀‖*(2:ℝ)^n*D ≤ C := le_add_of_nonneg_left hB
  refine ⟨C,hC,?_⟩
  intro K R A ε a hK hε ha
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := TubeComparison.annulus R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := TubeComparison.annulus_open R
  have hA := ha.nonneg
  have hCore := (Envelope.ofSymbol (hDeriv (R := 5) hK ha)).scalar hS isOpen_ball (Complex.I*ε)
  have hCore' : IsSymbol n (ε*C*A) 0 S (ball 0 5) (fun v ↦ drift w ε (a v)) := by
    refine Envelope.toSymbol (hCore.mono (fun y _ ↦ ?_))
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hε,
      Real.rpow_zero,mul_one]
    calc
      _ ≤ ε * (B*A) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (mul_nonneg hB hA)
          (by simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (show (-1:ℝ) ≤ 0 by norm_num))) hε
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have he (v : ℝ × P) (y : ℝ²) (hy : y ∈ V) :
      GLSolvability.psi w (drift w ε (a v)) y =
        ∑ j : Fin 2, ((ε*a v j : ℝ) : ℂ) * vortexLogDerivative w j y := by
    have H := hw.toGL.vortex_ne_zero (norm_ne_zero_iff.mp (zero_lt_one.trans hy.1).ne')
    unfold GLSolvability.psi drift vortexLogDerivative
    rw [TubeOperator.fderiv_coordinates]
    simp only [Complex.real_smul,Finset.mul_sum,Finset.sum_div,mul_comm (Complex.I : ℂ),← mul_assoc,
]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [H,Complex.I_ne_zero]
    push_cast
    ring
  let J (j : Fin 2) := (ε : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j
  have hJ (j : Fin 2) : ‖J j‖ ≤ ε := by
    rw [show J j = ε • EuclideanSpace.proj (𝕜 := ℝ) j from rfl,norm_smul,Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_right hε ((EuclideanSpace.proj (𝕜 := ℝ) j).opNorm_le_bound
      zero_le_one fun x ↦ by
      change ‖x j‖ ≤ 1*‖x‖
      rw [one_mul]
      exact PiLp.norm_apply_le x j)
  have hCoeff (j : Fin 2) : JetBound n S (fun v ↦ ε*a v j) (ε*A) :=
    ((ha.clm (J j) hS).mono (mul_le_mul_of_nonneg_right (hJ j) hA))
  have bound {l p : ℝ} (hp : l ≤ p) {Cj : Fin 2 → (ℝ × P) → ℝ² → ℝ}
      (h : ∀ j, IsSymbol n D l S V (Cj j)) :
      IsSymbol n (ε*C*A) p S V (fun v y ↦ ∑ j, (ε*a v j)*Cj j v y) := by
    have H := Envelope.sum Finset.univ hS hV (fun (j : Fin 2) _ ↦
      Envelope.bilinear hS hV L₀ (parameter_envelope hS hV (hCoeff j)) (Envelope.ofSymbol (h j)))
    refine Envelope.toSymbol (H.mono ?_)
    intro y _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = ε*(2*‖L₀‖*(2:ℝ)^n*D)*A*scale y^l := by ring
      _ ≤ ε*C*A*scale y^p := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD' hε) hA)
          (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp)
          (Real.rpow_nonneg (scale_pos y).le _) (by positivity)
  have hRe (j : Fin 2) : IsSymbol n D (-3) S V (fun _ y ↦ (vortexLogDerivative w j y).re) := by
    exact Envelope.toSymbol (by simpa only [Complex.ofReal_re] using
      (Envelope.ofSymbol (hLog hS j).2).re hS hV)
  have hIm (j : Fin 2) : IsSymbol n D (-1) S V (fun _ y ↦ (vortexLogDerivative w j y).im) :=
    Envelope.toSymbol ((Envelope.ofSymbol (hLog hS j).1).im hS hV)
  refine ⟨hCore',symbol_congr (bound (by norm_num : (-3:ℝ) ≤ -2) hRe) ?_,
    symbol_congr (bound (by norm_num : (-1:ℝ) ≤ 0) hIm) ?_⟩ <;>
    intro z hz
  · change (∑ j, (ε*a z.1 j)*(vortexLogDerivative w j z.2).re) =
      (GLSolvability.psi w (drift w ε (a z.1)) z.2).re
    rw [he z.1 z.2 hz.2]
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · change (∑ j, (ε*a z.1 j)*(vortexLogDerivative w j z.2).im) =
      (GLSolvability.psi w (drift w ε (a z.1)) z.2).im
    rw [he z.1 z.2 hz.2]
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

end GPFilament.SeedCurve
