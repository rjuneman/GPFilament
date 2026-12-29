/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualBackground

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem material_background {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {k : ℕ} {G ε c R T : ℝ} {K : Set P} {κ Ξ : Family (ℝ × P)}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {U : P → ℝ³ → ℝ → ℂ}
    (hbg : IsSmallBackground w k G ε (Icc 0 T ×ˢ K) R κ Ξ)
    (hu : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
      materialFamily ε c γ e₁ e₂ U v y = Complex.exp (κ v y)*innerFactor w (Ξ v) y) :
    let S := Icc 0 T ×ˢ K
    let V := ball (0:ℝ²) R
    let μ := κ+logFamily w Ξ
    let h := vortexFamily w+cutPart Ξ
    Smooth S V μ ∧ Smooth S V h ∧ Smooth S V (materialFamily ε c γ e₁ e₂ U) ∧
      EqOn (uncurry (materialFamily ε c γ e₁ e₂ U))
        (uncurry fun v y ↦ Complex.exp (μ v y)*h v y) (uSet S ×ˢ V) := by
  dsimp only
  have hΞ := background_smooth hw hbg
  have hμ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (κ+logFamily w Ξ) :=
    hbg.smooth.add (logFamily_smooth hw isOpen_ball hΞ)
  have hW : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (vortexFamily w) :=
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  let h : Family (ℝ × P) := vortexFamily w+cutPart Ξ
  have hh : Smooth (Icc 0 T ×ˢ K) (ball 0 R) h := hW.add (cutPart_smooth hΞ)
  have he : EqOn (uncurry (materialFamily ε c γ e₁ e₂ U))
      (uncurry fun v y ↦ Complex.exp ((κ+logFamily w Ξ) v y)*h v y)
      (uSet (Icc 0 T ×ˢ K) ×ˢ ball 0 R) := by
    intro z hz
    change materialFamily ε c γ e₁ e₂ U z.1 z.2 = _
    rw [hu z.1 hz.1 z.2 hz.2]
    change Complex.exp (κ z.1 z.2)*innerFactor w (Ξ z.1) z.2 =
      Complex.exp (κ z.1 z.2+logPart w (Ξ z.1) z.2)*
        (GLSolvability.vortex w z.2+coreCut z.2*Ξ z.1 z.2)
    rw [innerFactor,Complex.exp_add]
    ring
  exact ⟨hμ,hh,(hμ.cexp.mul hh).congr he,he⟩

theorem material_mass_eq {w : ℝ → ℝ} (d : Input) {v : ℝ × d.P} {y : ℝ²} {U : ℂ}
    (hu : U = Complex.exp (exponent w d v y)*(vortexFamily w v y+cutPart d.Ξ v y)) :
    ‖U‖^2 = mass w d v y := by
  rw [hu,norm_mul,Complex.norm_exp,mass,mul_pow,← Real.exp_natCast_mul]
  norm_num

theorem amplitude_smooth {ε c T : ℝ} {a H : ℝ³ → ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry (fastDeriv ε (c*T) a)) (univ ×ˢ Icc 0 (c*T)))
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 (c*T))) :
    ContDiffOn ℝ ∞ (uncurry (outerAmplitude ε (c*T) H a)) (univ ×ˢ Icc 0 (c*T)) :=
  (hH.add (contDiffOn_const.mul ha)).div_const 2

theorem spatialBracket_correction {T : ℝ} {U : ℝ³ → ℝ → ℂ} {a b : ℝ³ → ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T))
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialBracket U (fun x t ↦ Complex.I*(a x t : ℂ)-(b x t : ℂ)) x t =
      ∑ j : Fin 3, fderiv ℝ (U · t) x (EuclideanSpace.single j 1) *
        (Complex.I*(gradient (a · t) x j : ℂ)-(gradient (b · t) x j : ℂ)) := by
  have ha' := ((spatial_slice ha ht).differentiable (by simp) x).hasFDerivAt
  have hb' := ((spatial_slice hb ht).differentiable (by simp) x).hasFDerivAt
  have H := ((Complex.ofRealCLM.hasFDerivAt.comp x ha').const_smul Complex.I).sub
    (Complex.ofRealCLM.hasFDerivAt.comp x hb')
  change HasFDerivAt (fun z ↦ Complex.I*(a z t : ℂ)-(b z t : ℂ)) _ x at H
  unfold spatialBracket
  rw [H.fderiv]
  simp [gradient_coord,smul_eq_mul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem amplitude_material_eq (ε c T : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³)
    (a H : P → ℝ³ → ℝ → ℝ) :
    materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (outerAmplitude ε (c*T) (H q) (a q))) =
      combine ((√2*ε/2 : ℝ) : ℂ) (1/2)
        (complexCast (realMaterial ε c γ e₁ e₂ (fun q ↦ fastDeriv ε (c*T) (a q))))
        (complexCast (realMaterial ε c γ e₁ e₂ H)) := by
  funext v y
  simp only [materialFamily,ofRealField,outerAmplitude,combine,complexCast,realMaterial]
  push_cast
  ring

theorem material_outer_model {ε c R T : ℝ} (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T)
    {K : Set P} (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K))
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {D : TubeCoefficients (ℝ × P)}
    {U : P → ℝ³ → ℝ → ℂ} {a H₁ H₂ : P → ℝ³ → ℝ → ℝ}
    (hu : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (U q)) (univ ×ˢ Icc 0 (c*T)))
    (ha : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (a q)) (univ ×ˢ Icc 0 (c*T)))
    (hJ : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (fastDeriv ε (c*T) (a q))) (univ ×ˢ Icc 0 (c*T)))
    (hH : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (H₂ q)) (univ ×ˢ Icc 0 (c*T)))
    {V : Set ℝ²} (hV : IsOpen V) {μ W : Family (ℝ × P)}
    (hμ : Smooth (Icc 0 T ×ˢ K) V μ) (hW : Smooth (Icc 0 T ×ˢ K) V W)
    (he : EqOn (uncurry (materialFamily ε c γ e₁ e₂ U))
      (uncurry fun v y ↦ Complex.exp (μ v y)*W v y) (uSet (Icc 0 T ×ˢ K) ×ˢ V))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ V)
    (hn : W v y ≠ 0) (htube : TransportAt ε c T γ e₁ e₂ D K (ball 0 R) v y) :
    let S := Icc 0 T ×ˢ K
    let x := materialPoint ε γ e₁ e₂ v y
    let t := c*v.2.1
    let p := v.2.2
    let b (q : P) := outerAmplitude ε (c*T) (H₂ q) (a q)
    let F (f : P → ℝ³ → ℝ → ℝ) := materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (f q))
    let J (q : P) := fastDeriv ε (c*T) (a q)
    Smooth S (ball 0 R) (materialFamily ε c γ e₁ e₂ U) →
    Smooth S (ball 0 R) (F a) → Smooth S (ball 0 R) (F J) → Smooth S (ball 0 R) (F b) →
    -fastDeriv ε (c*T) (J p) x t + (Δ (a p · t)) x =
      fastDeriv ε (c*T) (H₂ p) x t / (√2*ε) +
        ⟪phaseGradient (U p · t) x,gradient (H₂ p · t) x⟫_ℝ - H₁ p x t / ε^2 →
    let q := ‖U p x t‖^2
    let o (f : Family (ℝ × P)) := outerQuotient D S μ W f v y
    let r₁ := (o (F a)).re - (√2*ε/2)*(o (F J)).im-(symGamma D S (F a) (F b) v y).re
    let r₂ := -2*(q-1)*b p x t+(op D S (F b) v y).re+(o (F b)).re+(o (F a)).im+
      ((symGamma D S (F a) (F a) v y).re-(symGamma D S (F b) (F b) v y).re)/2+
      nonlinearity q (b p x t)
    difference ε (c*T) (U p) (a p) (H₁ p) (H₂ p) x t (μ v y) =
      Complex.I*W v y*(r₁+Complex.I*(r₂ : ℂ)) := by
  intro S x t p b F J hU hA hFJ hB hwave
  have hp := hv.2.2
  have ht : t ∈ Icc 0 (c*T) :=
    ⟨mul_nonneg hc.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc.le⟩
  have hb (q : P) (hq : q ∈ K) : ContDiffOn ℝ ∞ (uncurry (b q)) (univ ×ˢ Icc 0 (c*T)) :=
    amplitude_smooth (hJ q hq) (hH q hq)
  have H (f : P → ℝ³ → ℝ → ℝ)
      (hf : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T)))
      (hF : Smooth S (ball 0 R) (F f)) :
      symGamma D S (materialFamily ε c γ e₁ e₂ U) (F f) v y =
        2*(ε:ℂ)^2*spatialBracket (U p) (ofRealField (f p)) x t :=
    htube.bracket hu (fun q hq ↦ ofRealField_smooth (hf q hq)) hU hF
  exact outer_model_eq hε (mul_pos hc hT) (hu p hp) (hH p hp) (ha p hp) ht hwave hK hV hμ hW he hv hy
    (he (x := (v,y)) ⟨hv,hy⟩) hn (hJ p hp) (hb p hp) (H a ha hA) (H b hb hB) (H J hJ hFJ)
    (htube.laplacian hb hB) (htube.real_bracket hc hv ha hb hA hB)
    (by simpa only [real_inner_self_eq_norm_sq] using htube.real_bracket hc hv ha ha hA hA)
    (by simpa only [real_inner_self_eq_norm_sq] using htube.real_bracket hc hv hb hb hB hB)

theorem material_core_model {ε c R T : ℝ} (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T)
    {K : Set P} (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K))
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {D : TubeCoefficients (ℝ × P)}
    {U : P → ℝ³ → ℝ → ℂ} {a H₁ H₂ : P → ℝ³ → ℝ → ℝ}
    (hu : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (U q)) (univ ×ˢ Icc 0 (c*T)))
    (ha : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (a q)) (univ ×ˢ Icc 0 (c*T)))
    (hJ : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (fastDeriv ε (c*T) (a q))) (univ ×ˢ Icc 0 (c*T)))
    (hH : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (H₂ q)) (univ ×ˢ Icc 0 (c*T)))
    {V : Set ℝ²} (hV : IsOpen V) {μ h : Family (ℝ × P)}
    (hμ : Smooth (Icc 0 T ×ˢ K) V μ) (hh : Smooth (Icc 0 T ×ˢ K) V h)
    (he : EqOn (uncurry (materialFamily ε c γ e₁ e₂ U))
      (uncurry fun v y ↦ Complex.exp (μ v y)*h v y) (uSet (Icc 0 T ×ˢ K) ×ˢ V))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ V)
    (htube : TransportAt ε c T γ e₁ e₂ D K (ball 0 R) v y) :
    let S := Icc 0 T ×ˢ K
    let x := materialPoint ε γ e₁ e₂ v y
    let t := c*v.2.1
    let p := v.2.2
    let b (q : P) := outerAmplitude ε (c*T) (H₂ q) (a q)
    let F (f : P → ℝ³ → ℝ → ℝ) := materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (f q))
    let l : Family (ℝ × P) := fun v y ↦ Complex.I*F a v y-F b v y
    Smooth S (ball 0 R) (materialFamily ε c γ e₁ e₂ U) →
    Smooth S (ball 0 R) (F a) → Smooth S (ball 0 R) (F H₂) → Smooth S (ball 0 R) (F b) →
    EqOn (uncurry (F H₂)) (uncurry (0 : Family (ℝ × P))) (uSet S ×ˢ V) →
    -fastDeriv ε (c*T) (fastDeriv ε (c*T) (a p)) x t + (Δ (a p · t)) x =
      fastDeriv ε (c*T) (H₂ p) x t / (√2*ε) +
        ⟪phaseGradient (U p · t) x,gradient (H₂ p · t) x⟫_ℝ - H₁ p x t / ε^2 →
    let q := ‖U p x t‖^2
    let r₁ := -(symGamma D S (F a) (F b) v y).re
    let r₂ := -2*(q-1)*b p x t+(op D S (F b) v y).re+
      ((symGamma D S (F a) (F a) v y).re-(symGamma D S (F b) (F b) v y).re)/2+
      nonlinearity q (b p x t)
    difference ε (c*T) (U p) (a p) (H₁ p) (H₂ p) x t (μ v y) =
      coreModel D S μ h l (fun _ _ ↦ r₁) (fun _ _ ↦ r₂) v y := by
  intro S x t p b F l hU hA hH₂ hB hZero hwave
  have hp := hv.2.2
  have ht : t ∈ Icc 0 (c*T) :=
    ⟨mul_nonneg hc.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc.le⟩
  have hb (q : P) (hq : q ∈ K) : ContDiffOn ℝ ∞ (uncurry (b q)) (univ ×ˢ Icc 0 (c*T)) :=
    amplitude_smooth (hJ q hq) (hH q hq)
  have he₀ := htube.bracket hu (fun q hq ↦ ofRealField_smooth (hH q hq)) hU hH₂
  rw [symGamma_zero_right hV hZero hv hy] at he₀
  let L (q : P) (x : ℝ³) (t : ℝ) : ℂ := Complex.I*(a q x t : ℂ)-(b q x t : ℂ)
  have hl (q : P) (hq : q ∈ K) : ContDiffOn ℝ ∞ (uncurry (L q)) (univ ×ˢ Icc 0 (c*T)) :=
    ((ofRealField_smooth (ha q hq)).const_smul Complex.I).sub (ofRealField_smooth (hb q hq))
  have hl' : Smooth S (ball 0 R) (materialFamily ε c γ e₁ e₂ L) :=
    (hA.const_smul Complex.I).sub hB
  have Hl := htube.bracket hu hl hU hl'
  change symGamma D S (materialFamily ε c γ e₁ e₂ U) l v y =
    2*(ε:ℂ)^2*spatialBracket (U p) (L p) x t at Hl
  rw [show L p = (fun x t ↦ Complex.I*(a p x t : ℂ)-(b p x t : ℂ)) from rfl,
    spatialBracket_correction (ha p hp) (hb p hp) x ht] at Hl
  exact core_model_eq hε (mul_pos hc hT) (hu p hp) (hH p hp) (ha p hp) ht hwave hK hV hμ hh he hv hy
    (he (x := (v,y)) ⟨hv,hy⟩) he₀.symm Hl
    (htube.laplacian hb hB) (htube.real_bracket hc hv ha hb hA hB)
    (by simpa only [real_inner_self_eq_norm_sq] using htube.real_bracket hc hv ha ha hA hA)
    (by simpa only [real_inner_self_eq_norm_sq] using htube.real_bracket hc hv hb hb hB hB)

end GPFilament.WaveResidual
