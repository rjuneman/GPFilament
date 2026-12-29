/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateOperator

/-! # Exact formulas for the residual and its increment -/

@[expose] public noncomputable section

open Set Function Filter Metric Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open SymbolCalculus

def vortexFamily (w : ℝ → ℝ) : Family P := fun _ y ↦ GLSolvability.vortex w y
def cutPart (f : Family P) : Family P := fun v y ↦ coreCut y * f v y
def logFamily (w : ℝ → ℝ) (f : Family P) : Family P := fun v y ↦ logPart w (f v) y
def psiFamily (w : ℝ → ℝ) (f : Family P) : Family P := fun v y ↦ GLSolvability.psi w (f v) y

theorem coreCut_one {y : ℝ²} (hy : ‖y‖ ≤ 1) : coreCut y = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg y])

theorem coreCut_zero {y : ℝ²} (hy : 2 ≤ ‖y‖) : coreCut y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem coreCut_smooth : ContDiff ℝ ∞ coreCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem cutPart_smooth {K : Set P} {V : Set ℝ²} {f : Family P}
    (hf : Smooth K V f) : Smooth K V (cutPart f) :=
  ((Complex.ofRealCLM.contDiff.comp (coreCut_smooth.comp contDiff_snd)).contDiffOn.mul hf)

theorem logFamily_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : Set P} {V : Set ℝ²} {f : Family P}
    (hV : IsOpen V) (hf : Smooth K V f) : Smooth K V (logFamily w f) := by
  have hc : ContDiff ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ ((1-coreCut z.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (coreCut_smooth.comp contDiff_snd))
  let U := V ∩ ({0}ᶜ : Set ℝ²)
  have hU : IsOpen U := hV.inter isClosed_singleton.isOpen_compl
  have hW : ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ GLSolvability.vortex w z.2) (uSet K ×ˢ U) :=
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hWi := hW.inv (fun z hz ↦ hw.toGL.vortex_ne_zero hz.2.2)
  have h₀ : Smooth K U (logFamily w f) := by
    change ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦
      ((1-coreCut z.2 : ℝ) : ℂ) * (f z.1 z.2 / GLSolvability.vortex w z.2)) (uSet K ×ˢ U)
    simpa only [uncurry,div_eq_mul_inv,Pi.inv_apply] using
      hc.contDiffOn.mul ((hf.mono (prod_mono_right inter_subset_left)).mul hWi)
  intro z hz
  by_cases h : z.2 = 0
  · let J := V ∩ ball 0 1
    have hJ : IsOpen J := hV.inter isOpen_ball
    have hzJ : z.2 ∈ J := ⟨hz.2,by rw [h]; exact mem_ball_self zero_lt_one⟩
    have h₁ : Smooth K J (logFamily w f) := contDiffOn_const.congr (fun z hz ↦ by
      change logPart w (f z.1) z.2 = 0
      rw [logPart,coreCut_one (mem_ball_zero_iff.mp hz.2.2).le]
      simp)
    exact (h₁ z ⟨hz.1,hzJ⟩).congr_set (prod_eventuallyEq hJ inter_subset_left z.1 hzJ)
  · exact (h₀ z ⟨hz.1,⟨hz.2,h⟩⟩).congr_set (prod_eventuallyEq hU inter_subset_left z.1 ⟨hz.2,h⟩)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem split_correction {w : ℝ → ℝ} (hw : IsVortexProfile w) (f : Family P) :
    cutPart f + vortexFamily w * logFamily w f = f := by
  funext v y
  by_cases hy : y = 0
  · subst y
    have h : coreCut (0:ℝ²) = 1 := coreCut_one (by simp)
    simp [cutPart,vortexFamily,logFamily,logPart,h]
  · have hW := hw.toGL.vortex_ne_zero hy
    change (coreCut y : ℂ) * f v y + GLSolvability.vortex w y *
      (((1-coreCut y : ℝ) : ℂ) * (f v y / GLSolvability.vortex w y)) = _
    push_cast
    field_simp [hW]
    ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem cutPart_add (f g : Family P) : cutPart (f+g) = cutPart f + cutPart g := by
  funext v y
  exact mul_add _ _ _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem logFamily_add (w : ℝ → ℝ) (f g : Family P) :
    logFamily w (f+g) = logFamily w f + logFamily w g := by
  funext v y
  simp only [logFamily,logPart,Pi.add_apply,add_div,mul_add]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem cutPart_outer {V : Set ℝ²} (hV : ∀ y ∈ V, 2 ≤ ‖y‖) (K : Set P) (f : Family P) :
    EqOn (uncurry (cutPart f)) (fun _ ↦ 0) (uSet K ×ˢ V) :=
  fun z hz ↦ by simp [uncurry,cutPart,coreCut_zero (hV z.2 hz.2)]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem logFamily_outer {V : Set ℝ²} (hV : ∀ y ∈ V, 2 ≤ ‖y‖) (K : Set P)
    (w : ℝ → ℝ) (f : Family P) :
    EqOn (uncurry (logFamily w f)) (uncurry (fun v y ↦ Complex.I * psiFamily w f v y)) (uSet K ×ˢ V) := by
  intro z hz
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have H (a b : ℂ) : Complex.I * (a / (Complex.I*b)) = a / b := by
    rw [div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hi]
  change ((1-coreCut z.2 : ℝ) : ℂ) * (f z.1 z.2 / GLSolvability.vortex w z.2) =
    Complex.I * (f z.1 z.2 / (Complex.I * GLSolvability.vortex w z.2))
  rw [H,coreCut_zero (hV z.2 hz.2)]
  simp

def potential (h μ : ℂ) : ℂ := ((1 - Real.exp (2*μ.re) * ‖h‖^2 : ℝ) : ℂ) * h

def residualForm (T : TubeCoefficients P) (K : Set P) (μ h : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  op T K h v y + symGamma T K μ h v y
    + (op T K μ v y + gamma T K μ μ v y) * h v y + potential (h v y) (μ v y)

theorem stageResidual_eq {w : ℝ → ℝ} {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {κ f : Family P} (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hκ : Smooth K V κ) (hf : Smooth K V f) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) :
    stageResidual w T K κ f v y = residualForm T K (κ + logFamily w f) (vortexFamily w + cutPart f) v y := by
  let μ := κ + logFamily w f
  let h := vortexFamily w + cutPart f
  let e (v : ℝ × P) (y : ℝ²) := Complex.exp (μ v y)
  have hμ : Smooth K V μ := hκ.add (logFamily_smooth hw hV hf)
  have hh : Smooth K V h :=
    ((hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn).add (cutPart_smooth hf)
  have he : Smooth K V e := Complex.contDiff_exp.comp_contDiffOn hμ
  have hg : (fun v y ↦ Complex.exp (κ v y) * innerFactor w (f v) y) = e*h := by
    funext v y
    unfold innerFactor
    change _ = Complex.exp (κ v y + logPart w (f v) y) * _
    rw [Complex.exp_add]
    change _ = _ * (GLSolvability.vortex w y + coreCut y * f v y)
    ring
  have hE (i : Direction) := D_exp hK hV hμ hv hy T.τ i
  have hΓ : symGamma T K e h v y = e v y * symGamma T K μ h v y := by
    unfold symGamma gamma
    have h₁ : (fun i j ↦ D K T.τ i e v y * D K T.τ j h v y) =
        (fun i j ↦ e v y * (D K T.τ i μ v y * D K T.τ j h v y)) := by
      funext i j
      rw [show D K T.τ i e v y = _ from hE i]
      ring
    have h₂ : (fun i j ↦ D K T.τ i h v y * D K T.τ j e v y) =
        (fun i j ↦ e v y * (D K T.τ i h v y * D K T.τ j μ v y)) := by
      funext i j
      rw [show D K T.τ j e v y = _ from hE j]
      ring
    rw [h₁,h₂,secondSum_mul,secondSum_mul]
    ring
  unfold stageResidual
  dsimp only
  rw [hg,apply_eq_op hV (he.mul hh) hv hy,op_mul hK hV he hh hv hy, hΓ]
  rw [show op T K e v y = _ from op_exp (T := T) hK hV hμ hv hy]
  have hnorm : ‖(e*h) v y‖^2 = Real.exp (2*(μ v y).re)*‖h v y‖^2 := by
    change ‖Complex.exp (μ v y) * h v y‖^2 = _
    rw [norm_mul,mul_pow,Complex.norm_exp,pow_two,← Real.exp_add,two_mul]
  have hp := congrArg (fun F : Family P ↦ F v y) hg
  change Complex.exp (κ v y) * innerFactor w (f v) y = (e*h) v y at hp
  rw [hp,hnorm]
  change (_ + ((1-Real.exp (2*(μ v y).re)*‖h v y‖^2 : ℝ) : ℂ) * (e v y*h v y)) / e v y = _
  unfold residualForm potential
  have hn : e v y ≠ 0 := Complex.exp_ne_zero _
  field_simp [hn]
  ring

def linearPotential (h k l : ℂ) : ℂ :=
  ((1-‖h‖^2 : ℝ) : ℂ) * k - 2 * (⟪h,k⟫_ℝ : ℂ) * h - 2 * (‖h‖^2 : ℝ) * (l.re : ℂ) * h

def opError (T : TubeCoefficients P) (K : Set P) (f : Family P) : Family P :=
  op T K f - op flat K f

def gammaError (T : TubeCoefficients P) (K : Set P) (f g : Family P) : Family P :=
  gamma T K f g - gamma flat K f g

def symGammaError (T : TubeCoefficients P) (K : Set P) (f g : Family P) : Family P :=
  gammaError T K f g + gammaError T K g f

theorem symGammaError_eq (T : TubeCoefficients P) (K : Set P) (f g : Family P)
    (v : ℝ × P) (y : ℝ²) :
    symGammaError T K f g v y = symGamma T K f g v y - symGamma flat K f g v y := by
  change gamma T K f g v y - gamma flat K f g v y +
    (gamma T K g f v y - gamma flat K g f v y) = _
  unfold symGamma
  ring

end GPFilament.ProfileUpdate
