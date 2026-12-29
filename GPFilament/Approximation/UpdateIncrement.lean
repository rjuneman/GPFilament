/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateResidual

/-! # Cancellation of the planar linearization -/

@[expose] public noncomputable section

open Set Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem inner_complex (z w : ℂ) : ⟪z,w⟫_ℝ = z.re*w.re + z.im*w.im := by
  change (w * star z).re = _
  simp [Complex.mul_re,mul_comm]

theorem inner_mul_self (z l : ℂ) : ⟪z,z*l⟫_ℝ = ‖z‖^2*l.re := by
  rw [inner_complex,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im]
  ring

theorem planar_split {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : Set P} {V : Set ℝ²}
    {f : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hf : Smooth K V f)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    GLSolvability.linearizedOp w (f v) y =
      op flat K (cutPart f) v y + symGamma flat K (logFamily w f) (vortexFamily w) v y
      + op flat K (logFamily w f) v y * vortexFamily w v y
      + linearPotential (vortexFamily w v y) (cutPart f v y) (logFamily w f v y) := by
  let W : Family P := vortexFamily w
  let k := cutPart f
  let l := logFamily w f
  have hW : Smooth K V W := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hk := cutPart_smooth hf
  have hl := logFamily_smooth hw hV hf
  have hOp : op flat K f v y = op flat K k v y +
      (W v y * op flat K l v y + l v y * op flat K W v y + symGamma flat K W l v y) := by
    conv_lhs => rw [← split_correction hw f]
    exact (op_add (T := flat) (g := W*l) hK hV hk (hW.mul hl) hv hy).trans
      (congrArg (fun z ↦ op flat K k v y + z) (op_mul hK hV hW hl hv hy))
  have hValue : f v y = k v y + W v y * l v y :=
    congrArg (fun F : Family P ↦ F v y) (split_correction hw f).symm
  have hPDE : op flat K W v y = -((1 - ‖W v y‖^2 : ℝ) : ℂ) * W v y := by
    have H := hw.toGL.laplacian_vortex y
    rw [op_flat hV hW hv hy]
    exact eq_neg_of_add_eq_zero_left H |>.trans (neg_mul _ _).symm
  unfold GLSolvability.linearizedOp
  change Δ (f v) y + ((1-‖W v y‖^2 : ℝ) : ℂ) * f v y -
    2 * (⟪W v y, f v y⟫_ℝ : ℂ) * W v y = _
  rw [← op_flat hV hf hv hy,hOp,hPDE,hValue,inner_add_right,inner_mul_self]
  unfold linearPotential symGamma
  push_cast
  ring

def remainder (w : ℝ → ℝ) (T : TubeCoefficients P) (K : Set P)
    (κ Ξ φ : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  stageResidual w T K κ (Ξ+φ) v y - stageResidual w T K κ Ξ v y -
    GLSolvability.linearizedOp w (φ v) y

def analyticalRemainder (W k₀ k μ l : ℂ) : ℂ :=
  potential (W+(k₀+k)) (μ+l) - potential (W+k₀) μ - linearPotential W k l

theorem remainder_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {T : TubeCoefficients P}
    {K : Set P} {V : Set ℝ²} {κ Ξ φ : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hκ : Smooth K V κ) (hΞ : Smooth K V Ξ) (hφ : Smooth K V φ)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    let W : Family P := vortexFamily w
    let k₀ := cutPart Ξ
    let k := cutPart φ
    let h := W+k₀
    let μ := κ+logFamily w Ξ
    let l := logFamily w φ
    remainder w T K κ Ξ φ v y =
      opError T K k v y + symGamma T K μ k v y + symGammaError T K l W v y
      + symGamma T K l (k₀+k) v y + (op T K μ v y + gamma T K μ μ v y) * k v y
      + opError T K l v y * W v y + op T K l v y * (k₀+k) v y
      + (symGamma T K μ l v y + gamma T K l l v y) * (h+k) v y
      + analyticalRemainder (W v y) (k₀ v y) (k v y) (μ v y) (l v y) := by
  dsimp only
  let W : Family P := vortexFamily w
  let k₀ := cutPart Ξ
  let k := cutPart φ
  let h := W+k₀
  let μ := κ+logFamily w Ξ
  let l := logFamily w φ
  have hW : Smooth K V W := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hk₀ := cutPart_smooth hΞ
  have hk := cutPart_smooth hφ
  have hh : Smooth K V h := hW.add hk₀
  have hμ : Smooth K V μ := hκ.add (logFamily_smooth hw hV hΞ)
  have hl := logFamily_smooth hw hV hφ
  unfold remainder
  rw [stageResidual_eq (f := Ξ+φ) hw hK hV hκ (hΞ.add hφ) hv hy,stageResidual_eq hw hK hV hκ hΞ hv hy,
    planar_split hw hK hV hφ hv hy,cutPart_add,logFamily_add]
  change residualForm T K (κ + (logFamily w Ξ + l)) (W + (k₀+k)) v y -
    residualForm T K μ h v y -
    (op flat K k v y + symGamma flat K l W v y + op flat K l v y * W v y +
      linearPotential (W v y) (k v y) (l v y)) = _
  have hme : κ + (logFamily w Ξ + l) = μ+l := (add_assoc _ _ _).symm
  have hhe : W+(k₀+k) = h+k := (add_assoc _ _ _).symm
  rw [hme,hhe]
  have hOp₁ := op_add (T := T) hK hV hh hk hv hy
  have hOp₂ := op_add (T := T) hK hV hμ hl hv hy
  have hΓ₁ (f g H : Family P) (hf : Smooth K V f) (hg : Smooth K V g) :
      gamma T K (f+g) H v y = gamma T K f H v y + gamma T K g H v y :=
    gamma_add_left hK hV hf hg hv hy
  have hΓ₂ (F g h : Family P) (hg : Smooth K V g) (hh : Smooth K V h) :
      gamma T K F (g+h) v y = gamma T K F g v y + gamma T K F h v y :=
    gamma_add_right hK hV hg hh hv hy
  unfold residualForm opError symGammaError gammaError symGamma analyticalRemainder
  rw [hOp₁,hOp₂,hΓ₁ μ l (h+k) hμ hl,hΓ₂ μ h k hh hk,hΓ₂ l h k hh hk,
    hΓ₁ h k (μ+l) hh hk,hΓ₂ h μ l hμ hl,hΓ₂ k μ l hμ hl,
    hΓ₁ μ l (μ+l) hμ hl,hΓ₂ μ μ l hμ hl,hΓ₂ l μ l hμ hl,
    hΓ₂ l k₀ k hk₀ hk,hΓ₁ k₀ k l hk₀ hk]
  simp only [Pi.add_apply,Pi.sub_apply,h]
  rw [hΓ₂ l W k₀ hW hk₀,hΓ₁ W k₀ l hW hk₀]
  simp only [W,k₀,k,μ,l,Pi.add_apply,← add_assoc]
  ring

def cubic (h : ℂ) : ℂ := (‖h‖^2 : ℝ) * h

def cubicChange (h k : ℂ) : ℂ :=
  (2*(⟪h,k⟫_ℝ : ℂ) + (‖k‖^2 : ℝ)) * (h+k) + (‖h‖^2 : ℝ) * k

theorem cubic_change (h k : ℂ) : cubic (h+k) - cubic h = cubicChange h k := by
  unfold cubic cubicChange
  rw [norm_add_sq_real]
  push_cast
  ring

def cubicError (W k₀ k : ℂ) : ℂ :=
  (2*(⟪W,k₀⟫_ℝ : ℂ)+(‖k₀‖^2 : ℝ))*k
  + 2*(⟪k₀,k⟫_ℝ : ℂ)*W + 2*(⟪W+k₀,k⟫_ℝ : ℂ)*(k₀+k)
  + (‖k‖^2 : ℝ)*(W+k₀+k)

theorem analyticalRemainder_eq (W k₀ k μ l : ℂ) :
    analyticalRemainder W k₀ k μ l =
      - ((Real.exp (2*μ.re)-1 : ℝ) : ℂ) * cubicChange (W+k₀) k
      - cubicError W k₀ k
      - ((Real.exp (2*μ.re)*(Real.exp (2*l.re)-1) - 2*l.re : ℝ) : ℂ) * cubic (W+k₀+k)
      - 2*(l.re : ℂ)*cubicChange W (k₀+k) := by
  have h₁ := cubic_change (W+k₀) k
  have h₂ := cubic_change W (k₀+k)
  unfold analyticalRemainder linearPotential potential cubic at *
  rw [Complex.add_re, show 2*(μ.re+l.re) = 2*μ.re+2*l.re by ring,Real.exp_add]
  have H : cubicChange (W+k₀) k =
      cubicError W k₀ k + (‖W‖^2 : ℝ)*k+2*(⟪W,k⟫_ℝ : ℂ)*W := by
    unfold cubicChange cubicError
    rw [norm_add_sq_real,inner_add_left]
    push_cast
    ring
  rw [H]
  push_cast at *
  simp only [← add_assoc W k₀ k] at *
  set e : ℂ := Complex.exp (2*(μ.re:ℂ))
  linear_combination (-e) * (h₁ + H) - (2*(l.re : ℂ)) * h₂

end GPFilament.ProfileUpdate
