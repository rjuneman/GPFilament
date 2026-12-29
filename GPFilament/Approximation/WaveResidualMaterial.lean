/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualOperator
public import GPFilament.Approximation.WaveResidualIdentity
public import GPFilament.Approximation.UpdateResidual

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology Laplacian

namespace GPFilament.WaveResidual

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem symGamma_mul_left {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {f g h : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hf : Smooth K V f) (hg : Smooth K V g) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) :
    symGamma T K (f*g) h v y = f v y * symGamma T K g h v y + g v y * symGamma T K f h v y := by
  have H := D_mul hK hV hf hg hv hy T.τ
  unfold symGamma gamma
  simp_rw [H,mul_add,add_mul,← mul_assoc]
  have h₁ (i j : Direction) :
      f v y * D K T.τ i g v y * D K T.τ j h v y +
        g v y * D K T.τ i f v y * D K T.τ j h v y =
      f v y * (D K T.τ i g v y * D K T.τ j h v y) +
        g v y * (D K T.τ i f v y * D K T.τ j h v y) := by ring
  have h₂ (i j : Direction) :
      D K T.τ i h v y * f v y * D K T.τ j g v y +
        D K T.τ i h v y * g v y * D K T.τ j f v y =
      f v y * (D K T.τ i h v y * D K T.τ j g v y) +
        g v y * (D K T.τ i h v y * D K T.τ j f v y) := by ring
  simp_rw [h₁,h₂,secondSum_add,secondSum_mul]
  ring

theorem symGamma_exp_left {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {f h : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hf : Smooth K V f) {v : ℝ × P} (hv : v ∈ uSet K)
    {y : ℝ²} (hy : y ∈ V) :
    symGamma T K (fun v y ↦ Complex.exp (f v y)) h v y =
      Complex.exp (f v y) * symGamma T K f h v y := by
  unfold symGamma gamma
  simp_rw [D_exp hK hV hf hv hy T.τ]
  have h₁ (a b : ℂ) : a * (Complex.exp (f v y) * b) = Complex.exp (f v y) * (a*b) := by ring
  simp_rw [h₁,mul_assoc,secondSum_mul]
  ring

theorem symGamma_factor {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {μ h g l : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hμ : Smooth K V μ) (hh : Smooth K V h)
    (he : EqOn (uncurry g) (uncurry (fun v y ↦ Complex.exp (μ v y)*h v y)) (uSet K ×ˢ V))
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    symGamma T K g l v y / Complex.exp (μ v y) =
      symGamma T K h l v y + h v y * symGamma T K μ l v y := by
  let F : Family P := fun v y ↦ Complex.exp (μ v y)
  have he' : EqOn (uncurry g) (uncurry (F*h)) (uSet K ×ˢ V) := he
  have hF : Smooth K V F := hμ.cexp
  have hG₁ := gamma_congr (T := T) (g := l) (g' := l) hV he' (fun _ _ ↦ rfl) (x := (v,y)) ⟨hv,hy⟩
  have hG₂ := gamma_congr (T := T) (f := l) (f' := l) hV (fun _ _ ↦ rfl) he' (x := (v,y)) ⟨hv,hy⟩
  have hG : symGamma T K g l v y = symGamma T K (F*h) l v y := by
    unfold symGamma
    exact congrArg₂ (· + ·) hG₁ hG₂
  rw [hG,symGamma_mul_left hK hV hF hh hv hy]
  have heF : symGamma T K F l v y = F v y * symGamma T K μ l v y := symGamma_exp_left hK hV hμ hv hy
  rw [heF]
  change (_ + _) / Complex.exp (μ v y) = _
  dsimp [F]
  field_simp [Complex.exp_ne_zero]

def coreModel (T : TubeCoefficients P) (K : Set P) (μ h l : Family P) (r₁ r₂ : ℝ × P → ℝ² → ℝ) :
    Family P := fun v y ↦
  symGamma T K h l v y + h v y * symGamma T K μ l v y +
    Complex.I * h v y * ((r₁ v y : ℂ) + Complex.I * (r₂ v y : ℂ))

def outerQuotient (T : TubeCoefficients P) (K : Set P) (μ W f : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  symGamma T K W f v y / W v y + symGamma T K μ f v y

theorem outer_quotient_eq {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {μ W U l : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hμ : Smooth K V μ) (hW : Smooth K V W)
    (he : EqOn (uncurry U) (uncurry (fun v y ↦ Complex.exp (μ v y)*W v y)) (uSet K ×ˢ V))
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) (hn : W v y ≠ 0) :
    symGamma T K U l v y / U v y = outerQuotient T K μ W l v y := by
  have H := symGamma_factor (T := T) (l := l) hK hV hμ hW he hv hy
  have hu : U v y = Complex.exp (μ v y)*W v y := he (x := (v,y)) ⟨hv,hy⟩
  rw [hu,← div_div,H]
  unfold outerQuotient
  field_simp

theorem symGamma_zero_right {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {f g : Family P} (hV : IsOpen V)
    (hg : EqOn (uncurry g) (uncurry (0 : Family P)) (uSet K ×ˢ V))
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    symGamma T K f g v y = 0 := by
  unfold symGamma
  have H₁ : gamma T K f g v y = gamma T K f 0 v y :=
    gamma_congr (T := T) (f := f) (f' := f) hV (fun _ _ ↦ rfl) hg (x := (v,y)) ⟨hv,hy⟩
  have H₂ : gamma T K g f v y = gamma T K 0 f v y :=
    gamma_congr (T := T) (g := f) (g' := f) hV hg (fun _ _ ↦ rfl) (x := (v,y)) ⟨hv,hy⟩
  rw [H₁,H₂]
  exact (congrArg₂ (· + ·) (gamma_zero_right T K f v y) (gamma_zero_left T K f v y)).trans (zero_add _)

theorem material_transport_zero {ε T : ℝ} (hε : 0 < ε) {U : ℝ³ → ℝ → ℂ}
    {H : ℝ³ → ℝ → ℝ} (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³)
    (hbracket : 2*(ε:ℂ)^2*spatialBracket U (ofRealField H) x t = 0) :
    ⟪phaseGradient (U · t) x,gradient (H · t) x⟫_ℝ = 0 := by
  by_cases hu : U x t = 0
  · have H0 : phaseGradient (U · t) x = 0 := by
      ext i
      change ((starRingEnd ℂ) (U x t) * fderiv ℝ (U · t) x (EuclideanSpace.single i 1)).im /
        ‖U x t‖^2 = (0:ℝ)
      simp [hu]
    rw [H0,inner_zero_left]
  · have hε' : (ε:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hz : spatialBracket U (ofRealField H) x t = 0 :=
      (mul_eq_zero.mp hbracket).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hε'))
    have H0 := spatialBracket_background hH ht hu
    rw [hz,zero_div] at H0
    have H1 := congrArg Complex.im H0
    simpa [Complex.mul_im] using H1.symm

def nonlinearity (Q b : ℝ) : ℝ := -Q*(1-Real.exp (-2*b)-2*b)

theorem core_model_eq {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 0 < T₀)
    {U : ℝ³ → ℝ → ℂ} {a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T₀))
    (hH : ContDiffOn ℝ ∞ (uncurry H₂) (univ ×ˢ Icc 0 T₀))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T₀))
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T₀)
    (hwave : -fastDeriv ε T₀ (fastDeriv ε T₀ a) x t + (Δ (a · t)) x =
      fastDeriv ε T₀ H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ
        - H₁ x t / ε^2)
    {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {μ h G l A B : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hμ : Smooth K V μ) (hh : Smooth K V h)
    (he : EqOn (uncurry G) (uncurry (fun v y ↦ Complex.exp (μ v y)*h v y)) (uSet K ×ˢ V))
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V)
    (hfactor : U x t = Complex.exp (μ v y) * h v y)
    (hzero : 2*(ε:ℂ)^2*spatialBracket U (ofRealField H₂) x t = 0)
    (hl : symGamma T K G l v y = 2*(ε:ℂ)^2 * ∑ j : Fin 3,
      fderiv ℝ (U · t) x (EuclideanSpace.single j 1) *
        (Complex.I * (gradient (a · t) x j : ℂ) -
          (gradient (outerAmplitude ε T₀ H₂ a · t) x j : ℂ)))
    (hlap : (op T K B v y).re = ε^2 * (Δ (outerAmplitude ε T₀ H₂ a · t)) x)
    (hab : (symGamma T K A B v y).re =
      2*ε^2*⟪gradient (a · t) x,gradient (outerAmplitude ε T₀ H₂ a · t) x⟫_ℝ)
    (haa : (symGamma T K A A v y).re = 2*ε^2*‖gradient (a · t) x‖^2)
    (hbb : (symGamma T K B B v y).re = 2*ε^2*‖gradient (outerAmplitude ε T₀ H₂ a · t) x‖^2) :
    let b := outerAmplitude ε T₀ H₂ a x t
    let q := ‖U x t‖^2
    let p₁ := -(symGamma T K A B v y).re
    let p₂ := -2*(q-1)*b + (op T K B v y).re +
      ((symGamma T K A A v y).re-(symGamma T K B B v y).re)/2 + nonlinearity q b
    difference ε T₀ U a H₁ H₂ x t (μ v y) =
      symGamma T K h l v y + h v y * symGamma T K μ l v y +
        Complex.I * h v y * ((p₁ : ℂ) + Complex.I * (p₂ : ℂ)) := by
  have H := normalized_identity hε hT₀ hU hH ha ht hwave hfactor
  dsimp only at H ⊢
  rw [material_transport_zero hε hH ht x hzero,mul_zero,zero_sub,← hl,
    symGamma_factor hK hV hμ hh he hv hy] at H
  rw [H,hab,hlap,haa,hbb,nonlinearity]
  push_cast
  ring

theorem outer_model_eq {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 0 < T₀)
    {U : ℝ³ → ℝ → ℂ} {a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T₀))
    (hH : ContDiffOn ℝ ∞ (uncurry H₂) (univ ×ˢ Icc 0 T₀))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T₀))
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T₀)
    (hwave : -fastDeriv ε T₀ (fastDeriv ε T₀ a) x t + (Δ (a · t)) x =
      fastDeriv ε T₀ H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ
        - H₁ x t / ε^2)
    {T : TubeCoefficients P} {K : Set P} {V : Set ℝ²}
    {μ W G A B J : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hμ : Smooth K V μ) (hW : Smooth K V W)
    (he : EqOn (uncurry G) (uncurry (fun v y ↦ Complex.exp (μ v y)*W v y)) (uSet K ×ˢ V))
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V)
    (hfactor : U x t = Complex.exp (μ v y) * W v y) (hn : W v y ≠ 0)
    (hJ : ContDiffOn ℝ ∞ (uncurry (fastDeriv ε T₀ a)) (univ ×ˢ Icc 0 T₀))
    (hB : ContDiffOn ℝ ∞ (uncurry (outerAmplitude ε T₀ H₂ a)) (univ ×ˢ Icc 0 T₀))
    (hga : symGamma T K G A v y = 2*(ε:ℂ)^2*spatialBracket U (ofRealField a) x t)
    (hgb : symGamma T K G B v y = 2*(ε:ℂ)^2*spatialBracket U (ofRealField (outerAmplitude ε T₀ H₂ a)) x t)
    (hgj : symGamma T K G J v y = 2*(ε:ℂ)^2*spatialBracket U (ofRealField (fastDeriv ε T₀ a)) x t)
    (hlap : (op T K B v y).re = ε^2 * (Δ (outerAmplitude ε T₀ H₂ a · t)) x)
    (hab : (symGamma T K A B v y).re =
      2*ε^2*⟪gradient (a · t) x,gradient (outerAmplitude ε T₀ H₂ a · t) x⟫_ℝ)
    (haa : (symGamma T K A A v y).re = 2*ε^2*‖gradient (a · t) x‖^2)
    (hbb : (symGamma T K B B v y).re = 2*ε^2*‖gradient (outerAmplitude ε T₀ H₂ a · t) x‖^2) :
    let b := outerAmplitude ε T₀ H₂ a x t
    let q := ‖U x t‖^2
    let o (f : Family P) := outerQuotient T K μ W f v y
    let p₁ := (o A).re - (√2*ε/2)*(o J).im -(symGamma T K A B v y).re
    let p₂ := -2*(q-1)*b + (op T K B v y).re + (o B).re + (o A).im +
      ((symGamma T K A A v y).re-(symGamma T K B B v y).re)/2 + nonlinearity q b
    difference ε T₀ U a H₁ H₂ x t (μ v y) =
      Complex.I * W v y * ((p₁ : ℂ) + Complex.I * (p₂ : ℂ)) := by
  have H := normalized_identity_outer hε hT₀ hU hH ha ht hwave hn hfactor
  dsimp only at H ⊢
  have hU₀ : U x t ≠ 0 := hfactor ▸ mul_ne_zero (Complex.exp_ne_zero _) hn
  have hG₁ : G v y = Complex.exp (μ v y)*W v y := he (x := (v,y)) ⟨hv,hy⟩
  have hG₀ := hG₁.trans hfactor.symm
  have hp (f : ℝ³ → ℝ → ℝ) (F : Family P)
      (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T₀))
      (hG : symGamma T K G F v y = 2*(ε:ℂ)^2*spatialBracket U (ofRealField f) x t) :
      outerQuotient T K μ W F v y =
        2*(ε:ℂ)^2*((⟪amplitudeGradient (U · t) x,gradient (f · t) x⟫_ℝ : ℂ) +
          Complex.I*(⟪phaseGradient (U · t) x,gradient (f · t) x⟫_ℝ : ℂ)) := by
    rw [← outer_quotient_eq hK hV hμ hW he hv hy hn,hG,hG₀,mul_div_assoc,spatialBracket_background hf ht hU₀]
  have hAp := congrArg Complex.re (hp a A ha hga)
  have hAv := congrArg Complex.im (hp a A ha hga)
  have hBp := congrArg Complex.re (hp _ B hB hgb)
  have hJv := congrArg Complex.im (hp _ J hJ hgj)
  simp only [← Complex.ofReal_pow,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,one_mul,sub_zero,zero_add,add_zero] at hAp hAv hBp hJv
  rw [H,hAp,hAv,hBp,hJv,hab,hlap,haa,hbb,nonlinearity]
  push_cast
  ring

end GPFilament.WaveResidual
