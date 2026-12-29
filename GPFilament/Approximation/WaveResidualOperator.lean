/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualChart
public import GPFilament.Phase.ResidualProduct

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology Laplacian

namespace GPFilament.WaveResidual

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def linearResidual (ε T : ℝ) (f : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  (ε^2*|Real.log ε|) • (Complex.I * derivWithin (f x) (Icc 0 T) t) +
    ε^2 • (Δ (f · t)) x

def spatialBracket (f g : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  ∑ j : Fin 3, fderiv ℝ (f · t) x (EuclideanSpace.single j 1) *
    fderiv ℝ (g · t) x (EuclideanSpace.single j 1)

theorem spatial_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ³ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f · t) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ⟨mem_univ _,ht⟩)

theorem time_slice {T : ℝ} {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (f x) (Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)

theorem linearResidual_mul {ε T : ℝ} {f g : ℝ³ → ℝ → ℂ} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T))
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    linearResidual ε T (fun x t ↦ f x t*g x t) x t =
      f x t * linearResidual ε T g x t + g x t * linearResidual ε T f x t +
      2*(ε:ℂ)^2*spatialBracket f g x t := by
  have H := residual_laplacian_mul (x := x) ((spatial_slice hf ht).contDiffAt.of_le (by simp))
    ((spatial_slice hg ht).contDiffAt.of_le (by simp)) (EuclideanSpace.basisFun (Fin 3) ℝ)
  simp only [EuclideanSpace.basisFun_apply] at H
  have H' := (((time_slice hf x).differentiableOn (by simp) t ht).hasDerivWithinAt.mul
    ((time_slice hg x).differentiableOn (by simp) t ht).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  unfold linearResidual spatialBracket
  have HT : derivWithin (fun t ↦ f x t*g x t) (Icc 0 T) t = _ := H'
  rw [H,HT]
  simp [Complex.real_smul]
  ring

def materialPoint (ε : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ³ :=
  tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)

def material (ε c : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (f : ℝ³ → ℝ → ℂ) :
    Family (ℝ × P) := fun v y ↦ f (materialPoint ε γ e₁ e₂ v y) (c*v.2.1)

def materialFamily (ε c : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (f : P → ℝ³ → ℝ → ℂ) :
    Family (ℝ × P) := fun v y ↦ f v.2.2 (materialPoint ε γ e₁ e₂ v y) (c*v.2.1)

theorem material_operator {L m ε c R T : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hc : 0 < c) (hε : 0 < ε) (hT : 0 < T)
    {K : Set P} {M : ℕ → ℝ} {k : ℕ} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hK : UniqueDiffOn ℝ K)
    (hf : IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    (hd : ε*R ≤ m^2/(4*(m^2+|M 2|))) {D : TubeCoefficients (ℝ × P)}
    (hop : ∀ {g : Family (ℝ × P)}, Smooth (Icc 0 T ×ˢ K) (ball 0 R) g →
      ∀ s τ, τ ∈ Icc 0 T → ∀ q ∈ K, ∀ y ∈ ball 0 R,
        tubeResidual ε (c*T) (fun s t ↦ γ s (t/c,q)) (fun s t ↦ e₁ s (t/c,q))
          (fun s t ↦ e₂ s (t/c,q)) (fun s y t ↦ g (s,(t/c,q)) y) s y (c*τ) =
            D.apply (Icc 0 T ×ˢ K) g (s,(τ,q)) y + (1-‖g (s,(τ,q)) y‖^2 : ℝ)*g (s,(τ,q)) y)
    {f : P → ℝ³ → ℝ → ℂ}
    (hs : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T)))
    (hs' : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (materialFamily ε c γ e₁ e₂ f))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ ball 0 R) :
    linearResidual ε (c*T) (f v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) =
      op D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ f) v y := by
  let G := materialFamily ε c γ e₁ e₂ f
  have hp := physical_residual hL hm hc hT hε hK hf hv.2.2 hv.2.1 v.1 y
    ((show ‖ε • y‖ ≤ ε*R by
      rw [norm_smul,Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hε.le).trans hd) (hs _ hv.2.2)
  have he : gpResidual ε (c*T) (f v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) =
      tubeResidual ε (c*T) (fun s t ↦ γ s (t/c,v.2.2)) (fun s t ↦ e₁ s (t/c,v.2.2))
        (fun s t ↦ e₂ s (t/c,v.2.2)) (fun s y t ↦ G (s,(t/c,v.2.2)) y) v.1 y (c*v.2.1) := hp
  have hr := hop hs' v.1 v.2.1 hv.2.1 v.2.2 hv.2.2 y hy
  have H := he.trans hr
  rw [apply_eq_op isOpen_ball hs' hv hy] at H
  unfold gpResidual at H
  change linearResidual ε (c*T) (f v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) +
    (1-‖G v y‖^2) • G v y =
      op D (Icc 0 T ×ˢ K) G v y +
        ((1-‖G v y‖^2 : ℝ) : ℂ)*G v y at H
  exact add_right_cancel (by simpa only [Complex.real_smul] using H)

theorem material_bracket {ε c R T : ℝ} (hT : 0 < T) (hc : 0 < c)
    {K : Set P} (hK : UniqueDiffOn ℝ K) {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {D : TubeCoefficients (ℝ × P)}
    (hop : ∀ {f : P → ℝ³ → ℝ → ℂ},
      (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T))) →
      Smooth (Icc 0 T ×ˢ K) (ball 0 R) (materialFamily ε c γ e₁ e₂ f) →
      ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
        linearResidual ε (c*T) (f v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) =
          op D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ f) v y)
    {f g : P → ℝ³ → ℝ → ℂ}
    (hf : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T)))
    (hg : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (g q)) (univ ×ˢ Icc 0 (c*T)))
    (hF : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (materialFamily ε c γ e₁ e₂ f))
    (hG : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (materialFamily ε c γ e₁ e₂ g))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ ball 0 R) :
    2*(ε:ℂ)^2*spatialBracket (f v.2.2) (g v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) =
      symGamma D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ f) (materialFamily ε c γ e₁ e₂ g) v y := by
  let x := materialPoint ε γ e₁ e₂ v y
  let t := c*v.2.1
  let q := v.2.2
  have ht : t ∈ Icc 0 (c*T) := ⟨mul_nonneg hc.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc.le⟩
  have hfg := linearResidual_mul (ε := ε) (mul_pos hc hT) (hf q hv.2.2) (hg q hv.2.2) x ht
  have hFG : Smooth (Icc 0 T ×ˢ K) (ball 0 R)
      (materialFamily ε c γ e₁ e₂ (fun q x t ↦ f q x t*g q x t)) := hF.mul hG
  have ho := hop (f := fun q x t ↦ f q x t*g q x t) (fun q hq ↦ (hf q hq).mul (hg q hq)) hFG v hv y hy
  have Ho := op_mul (T := D) ((uniqueDiffOn_Icc hT).prod hK) isOpen_ball hF hG hv hy
  rw [hop hf hF v hv y hy,hop hg hG v hv y hy] at hfg
  change linearResidual ε (c*T) (fun x t ↦ f q x t*g q x t) x t = _ at ho
  rw [hfg] at ho
  have Ho' : op D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ (fun q x t ↦ f q x t*g q x t)) v y = _ := Ho
  rw [Ho'] at ho
  change f q x t * _ + g q x t * _ + _ = f q x t * _ + g q x t * _ + _ at ho
  exact add_left_cancel ho

theorem gradient_coord (f : ℝ³ → ℝ) (x : ℝ³) (j : Fin 3) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left,real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem inner_coords (u v : ℝ³) : ⟪u,v⟫_ℝ = ∑ j : Fin 3, u j * v j := by
  simp [PiLp.inner_apply,mul_comm]

def ofRealField (f : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℂ := f x t

theorem ofRealField_smooth {T : ℝ} {f : ℝ³ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (ofRealField f)) (univ ×ˢ Icc 0 T) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

theorem spatialBracket_real {f g : ℝ³ → ℝ → ℝ} {T : ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T))
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialBracket (ofRealField f) (ofRealField g) x t = ⟪gradient (f · t) x,gradient (g · t) x⟫_ℝ := by
  have H (a : ℝ³ → ℝ → ℝ) (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T)) (j : Fin 3) :
      fderiv ℝ (ofRealField a · t) x (EuclideanSpace.single j 1) = ((gradient (a · t) x j : ℝ) : ℂ) := by
    rw [gradient_coord]
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1))
      (Complex.ofRealCLM.hasFDerivAt.comp x ((spatial_slice ha ht).differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [spatialBracket,H f hf,H g hg,inner_coords,Complex.ofReal_sum,Complex.ofReal_mul]

theorem derivative_amplitude_phase {u : ℝ³ → ℂ} {x : ℝ³} (h0 : u x ≠ 0) (j : Fin 3) :
    fderiv ℝ u x (EuclideanSpace.single j 1) =
      u x * ((amplitudeGradient u x j : ℂ) + Complex.I * (phaseGradient u x j : ℂ)) := by
  let w := (starRingEnd ℂ) (u x) * fderiv ℝ u x (EuclideanSpace.single j 1)
  change _ = u x * (Complex.ofReal (w.re / ‖u x‖ ^ 2) +
    Complex.I * Complex.ofReal (w.im / ‖u x‖ ^ 2))
  have hs : ((‖u x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))
  push_cast
  have hw : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
    simpa [mul_comm] using Complex.re_add_im w
  rw [show (w.re : ℂ) / (‖u x‖ : ℂ)^2 + Complex.I * ((w.im : ℂ) / (‖u x‖ : ℂ)^2) =
    w / (‖u x‖ : ℂ)^2 by rw [← mul_div_assoc,← add_div,hw]]
  dsimp only [w]
  rw [← mul_div_assoc,← mul_assoc,Complex.mul_conj',mul_div_cancel_left₀]
  exact_mod_cast hs

theorem spatialBracket_background {T : ℝ} {U : ℝ³ → ℝ → ℂ} {a : ℝ³ → ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hU : U x t ≠ 0) :
    spatialBracket U (ofRealField a) x t / U x t =
      (⟪amplitudeGradient (U · t) x,gradient (a · t) x⟫_ℝ : ℂ) +
        Complex.I*(⟪phaseGradient (U · t) x,gradient (a · t) x⟫_ℝ : ℂ) := by
  have H (j : Fin 3) : fderiv ℝ (ofRealField a · t) x (EuclideanSpace.single j 1) =
      ((gradient (a · t) x j : ℝ) : ℂ) := by
    rw [gradient_coord]
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1))
      (Complex.ofRealCLM.hasFDerivAt.comp x ((spatial_slice ha ht).differentiable (by simp) x).hasFDerivAt).fderiv
  apply (div_eq_iff hU).mpr
  simp only [spatialBracket,H,inner_coords,Complex.ofReal_sum,Complex.ofReal_mul]
  have hU' : (U · t) x ≠ 0 := hU
  simp_rw [derivative_amplitude_phase (u := (U · t)) (x := x) hU']
  simp only [Fin.sum_univ_three]
  ring

theorem linearResidual_real {ε T : ℝ} {a : ℝ³ → ℝ → ℝ} (hT : 0 < T)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) :
    (linearResidual ε T (ofRealField a) x t).re = ε^2 * (Δ (a · t)) x := by
  have H := ((spatial_slice ha ht).contDiffAt (x := x)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have ht' : DifferentiableWithinAt ℝ (a x) (Icc 0 T) t := by
    have H := ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun t ↦ (x,t)) (Icc 0 T) (univ ×ˢ Icc 0 T) from fun _ ht ↦ ⟨mem_univ _,ht⟩)
    exact H.differentiableOn (by simp) t ht
  have hdt : derivWithin (ofRealField a x) (Icc 0 T) t = ((derivWithin (a x) (Icc 0 T) t : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ht'.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  unfold linearResidual
  change ((ε^2*|Real.log ε|) • (Complex.I * derivWithin (ofRealField a x) (Icc 0 T) t) +
    ε^2 • (Δ (Complex.ofRealCLM ∘ (a · t))) x).re = _
  rw [hdt,H.laplacian_CLM_comp_left]
  simp only [Complex.add_re,Complex.smul_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Function.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul,
    zero_mul,mul_zero,sub_zero,zero_add]

/-- Physical section data transported by the tube operator at one point. -/
structure TransportAt (ε c T : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³)
    (D : TubeCoefficients (ℝ × P)) (K : Set P) (V : Set ℝ²)
    (v : ℝ × (ℝ × P)) (y : ℝ²) : Prop where
  laplacian : ∀ {f : P → ℝ³ → ℝ → ℝ},
    (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T))) →
    Smooth (Icc 0 T ×ˢ K) V (materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (f q))) →
    (op D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (f q))) v y).re =
      ε^2 * (Δ (f v.2.2 · (c*v.2.1))) (materialPoint ε γ e₁ e₂ v y)
  bracket : ∀ {f g : P → ℝ³ → ℝ → ℂ},
    (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T))) →
    (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (g q)) (univ ×ˢ Icc 0 (c*T))) →
    Smooth (Icc 0 T ×ˢ K) V (materialFamily ε c γ e₁ e₂ f) →
    Smooth (Icc 0 T ×ˢ K) V (materialFamily ε c γ e₁ e₂ g) →
    symGamma D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ f) (materialFamily ε c γ e₁ e₂ g) v y =
      2*(ε:ℂ)^2*spatialBracket (f v.2.2) (g v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1)

theorem transportAt {ε c R T : ℝ} (hT : 0 < T) (hc : 0 < c)
    {K : Set P} (hK : UniqueDiffOn ℝ K) {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {D : TubeCoefficients (ℝ × P)}
    (hop : ∀ {f : P → ℝ³ → ℝ → ℂ},
      (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T))) →
      Smooth (Icc 0 T ×ˢ K) (ball 0 R) (materialFamily ε c γ e₁ e₂ f) →
      ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
        linearResidual ε (c*T) (f v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) =
          op D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ f) v y)
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ ball 0 R) :
    TransportAt ε c T γ e₁ e₂ D K (ball 0 R) v y := by
  refine ⟨?_,fun hf hg hF hG ↦ (material_bracket hT hc hK hop hf hg hF hG hv hy).symm⟩
  intro f hf hF
  have H := hop (fun q hq ↦ ofRealField_smooth (hf q hq)) hF v hv y hy
  rw [← H]
  exact linearResidual_real (mul_pos hc hT) (hf _ hv.2.2)
    ⟨mul_nonneg hc.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc.le⟩

theorem TransportAt.real_bracket {ε c T : ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {D : TubeCoefficients (ℝ × P)} {K : Set P} {V : Set ℝ²} {v : ℝ × (ℝ × P)} {y : ℝ²}
    (h : TransportAt ε c T γ e₁ e₂ D K V v y) (hc : 0 < c)
    (hv : v ∈ uSet (Icc 0 T ×ˢ K))
    {f g : P → ℝ³ → ℝ → ℝ}
    (hf : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T)))
    (hg : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (g q)) (univ ×ˢ Icc 0 (c*T)))
    (hF : Smooth (Icc 0 T ×ˢ K) V (materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (f q))))
    (hG : Smooth (Icc 0 T ×ˢ K) V (materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (g q)))) :
    let x := materialPoint ε γ e₁ e₂ v y
    let t := c*v.2.1
    let q := v.2.2
    (symGamma D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (f q)))
      (materialFamily ε c γ e₁ e₂ (fun q ↦ ofRealField (g q))) v y).re =
        2*ε^2*⟪gradient (f q · t) x,gradient (g q · t) x⟫_ℝ := by
  dsimp only
  rw [h.bracket (fun q hq ↦ ofRealField_smooth (hf q hq)) (fun q hq ↦ ofRealField_smooth (hg q hq)) hF hG]
  rw [spatialBracket_real (hf _ hv.2.2) (hg _ hv.2.2) _
    ⟨mul_nonneg hc.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc.le⟩]
  norm_cast

theorem wave_tube_operator (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, d ≤ 1 ∧ ∀ k : ℕ, ∃ C ≥ 1,
      ∀ {ε c R T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³},
        c = ε*|Real.log ε|/√2 → 0 < T → ε ≤ 1/2 → ε*R ≤ d → |Real.log ε| ≤ G →
        IsStageScale G ε R (Icc 0 T ×ˢ K) →
        IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
        (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k M (Icc 0 T ×ˢ K)
          (fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1,0))) →
        ∃ D : TubeCoefficients (ℝ × P), IsSmallOperator k (C*G) ε (Icc 0 T ×ˢ K) R D ∧
        ∀ {f : P → ℝ³ → ℝ → ℂ},
          (∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (f q)) (univ ×ˢ Icc 0 (c*T))) →
          Smooth (Icc 0 T ×ˢ K) (ball 0 R) (materialFamily ε c γ e₁ e₂ f) →
          ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
            linearResidual ε (c*T) (f v.2.2) (materialPoint ε γ e₁ e₂ v y) (c*v.2.1) =
              op D (Icc 0 T ×ˢ K) (materialFamily ε c γ e₁ e₂ f) v y := by
  obtain ⟨d₀,hd₀,hTube⟩ := tube_operator (P := P) hL hm M
  let d₁ := m^2/(4*(m^2+|M 2|))
  have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
  let d := min 1 (min d₀ d₁)
  refine ⟨d,lt_min zero_lt_one (lt_min hd₀ hd₁),min_le_left _ _,fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := hTube k
  let C := max A 1
  refine ⟨C,le_max_right _ _,?_⟩
  intro ε c R T G K lam γ e₁ e₂ hc hT hε' hdR hG hScale hf hVel
  have hε := hScale.scales.2.1
  have hc' := TubeOperator.time_scale_pos hε hε' (Or.inr hc)
  have hK := parameter_unique hT.le hScale.unique
  have hKc := parameter_convex hT.le hScale.convex
  obtain ⟨D,hD,_,_,_,_,hop⟩ := hA hKc hK hT hε hε'
    ((by norm_num : (1:ℝ) ≤ 20).trans hScale.scales.2.2.2.1)
    (hdR.trans ((min_le_right _ _).trans (min_le_left _ _))) hG (Or.inr hc) hf hVel
  have hCG : A*G ≤ C*G :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hScale.scales.1)
  have hEn (j : ℕ) : ε^j*(A*G) ≤ ε^j*(C*G) := mul_le_mul_of_nonneg_left hCG (pow_nonneg hε.le _)
  have hEn' : ε*(A*G) ≤ ε*(C*G) := mul_le_mul_of_nonneg_left hCG hε.le
  refine ⟨D,⟨hD.time,hD.along.mono le_rfl (hEn 2),fun j ↦ (hD.mixed j).mono le_rfl (hEn 2),
    fun j k ↦ (hD.normal j k).mono le_rfl (hEn 2),fun i ↦ (hD.params i).mono le_rfl (hEn 2),
    fun j ↦ (hD.drift j).mono le_rfl hEn'⟩,?_⟩
  intro f hs hs' v hv y hy
  exact material_operator hL hm hc' hε hT hK hf
    (hdR.trans ((min_le_right _ _).trans (min_le_right _ _))) hop hs hs' hv hy

end GPFilament.WaveResidual
