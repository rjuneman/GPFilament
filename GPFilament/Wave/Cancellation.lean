/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Equation

@[expose] public section

open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

/-- The amplitude gradient `Re(∇f / f)`, with components `Re(f̄ ∂_{x_j} f) / |f|²`. -/
def amplitudeGradient (f : ℝ³ → ℂ) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun j ↦ (conj (f x) * fderiv ℝ f x (EuclideanSpace.single j 1)).re / ‖f x‖ ^ 2

/-- The derivative in the fast time `τ = √2 t / (ε |log ε|)`, taken within `[0, T]`. -/
def fastDeriv (ε T : ℝ) (f : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  ε * |Real.log ε| / √2 * derivWithin (f x) (Icc 0 T) t

/-- The amplitude correction `b = ½ (H₂ + √2 ε a_τ)`. -/
def outerAmplitude (ε T : ℝ) (H₂ a : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  (H₂ x t + √2 * ε * fastDeriv ε T a x t) / 2

/-- The corrected field `U⁺ = U e^{ia - b}`. -/
def outerCorrection (U : ℝ³ → ℝ → ℂ) (a b : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℂ :=
  U x t * Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ))

private theorem space_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → ℝ → F} {T t : ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f · t) := by
  rw [← contDiffOn_univ]
  exact hf.comp (show ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ (x, t)) univ by fun_prop)
    (fun _ _ ↦ ⟨mem_univ _, ht⟩)

private theorem time_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → ℝ → F} {T : ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (f x) (Icc 0 T) :=
  hf.comp (show ContDiffOn ℝ ∞ (fun t : ℝ ↦ (x, t)) (Icc 0 T) by fun_prop)
    (fun _ ht ↦ ⟨mem_univ _, ht⟩)

private theorem fast_smooth {f : ℝ³ → ℝ → ℝ} {ε T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (fastDeriv ε T f)) (univ ×ˢ Icc 0 T) := by
  let S : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 T
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have he (p : ℝ³ × ℝ) (hp : p ∈ S) :
      derivWithin (f p.1) (Icc 0 T) p.2 = fderivWithin ℝ (uncurry f) S p (0, 1) := by
    have hd := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hl := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hm : MapsTo (fun t : ℝ ↦ (p.1, t)) (Icc 0 T) S := fun _ ht ↦ ⟨mem_univ _, ht⟩
    exact (hd.comp_hasDerivWithinAt p.2 hl.hasDerivWithinAt hm).derivWithin
      (uniqueDiffOn_Icc hT _ hp.2)
  have hD : ContDiffOn ℝ ∞ (fun p ↦ fderivWithin ℝ (uncurry f) S p (0, 1)) S :=
    (hf.fderivWithin hs (by simp)).clm_apply contDiffOn_const
  exact ((contDiffOn_const (c := ε * |Real.log ε| / √2)).mul hD).congr (fun p hp ↦ by
    change ε * |Real.log ε| / √2 * derivWithin (f p.1) (Icc 0 T) p.2 = _
    rw [he p hp])

private theorem amplitude_smooth {ε T : ℝ} {H a : ℝ³ → ℝ → ℝ} (hT : 0 < T)
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (outerAmplitude ε T H a)) (univ ×ˢ Icc 0 T) :=
  (hH.add (contDiffOn_const.mul (fast_smooth hT ha))).div_const 2

private theorem gradient_coord (f : ℝ³ → ℝ) (x : ℝ³) (j : Fin 3) :
    gradient f x j = fderiv ℝ f x (e j) := by
  rw [← inner_gradient_left, real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem inner_coords (u v : ℝ³) : ⟪u, v⟫_ℝ = ∑ j : Fin 3, u j * v j := by
  simp [PiLp.inner_apply, mul_comm]

private theorem norm_sq_coords (u : ℝ³) : ‖u‖ ^ 2 = ∑ j : Fin 3, u j ^ 2 :=
  EuclideanSpace.real_norm_sq_eq u

private def coordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : ℝ³ → F) (x : ℝ³) : F := fderiv ℝ f x (e j)

private theorem laplacian_coords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ³ → F) (x : ℝ³) (hf : ContDiff ℝ ∞ f) :
    (Δ f) x = ∑ j : Fin 3, coordDeriv j (coordDeriv j f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  have hd := ((ContinuousLinearMap.apply ℝ F (e j)).hasFDerivAt.comp x
    ((hf.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : ℝ³ →L[ℝ] F ↦ L (e j)) hd).symm

@[fun_prop] private theorem partial_smooth {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (coordDeriv j f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_mul {f g : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin 3) : coordDeriv j (fun x ↦ f x * g x) =
      fun x ↦ coordDeriv j f x * g x + f x * coordDeriv j g x := by
  funext x
  change coordDeriv j (f * g) x = _
  simpa [coordDeriv, mul_comm, add_comm, smul_eq_mul] using congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L (e j))
    (((hf.differentiable (by simp) x).hasFDerivAt.mul
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv)

private theorem partial_add {f g : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin 3) : coordDeriv j (fun x ↦ f x + g x) = fun x ↦ coordDeriv j f x + coordDeriv j g x := by
  funext x
  exact congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L (e j))
    (((hf.differentiable (by simp) x).hasFDerivAt.add
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv)

private theorem partial_exp {z : ℝ³ → ℂ} (hz : ContDiff ℝ ∞ z) (j : Fin 3) :
    coordDeriv j (fun x ↦ Complex.exp (z x)) = fun x ↦ Complex.exp (z x) * coordDeriv j z x := by
  funext x
  exact congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L (e j))
    ((hz.differentiable (by simp) x).hasFDerivAt.cexp.fderiv)

private theorem laplacian_mul_exp {u z : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (x : ℝ³) :
    (Δ (fun y ↦ u y * Complex.exp (z y))) x =
      Complex.exp (z x) * ((Δ u) x + 2 * ∑ j : Fin 3, coordDeriv j u x * coordDeriv j z x
        + u x * ((Δ z) x + ∑ j : Fin 3, coordDeriv j z x ^ 2)) := by
  have hs : ContDiff ℝ ∞ (fun y ↦ Complex.exp (z y)) := by fun_prop
  rw [laplacian_coords _ x (by fun_prop), laplacian_coords u x hu, laplacian_coords z x hz]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_assoc, mul_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_mul hu hs, partial_exp hz, partial_add (by fun_prop) (by fun_prop),
    partial_mul (partial_smooth hu j) hs, partial_mul hu (by fun_prop),
    partial_mul hs (partial_smooth hz j), partial_exp hz]
  ring

private theorem phase_coord {a b : ℝ³ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x : ℝ³) (j : Fin 3) :
    coordDeriv j (fun y ↦ Complex.I * (a y : ℂ) - (b y : ℂ)) x =
      Complex.I * (gradient a x j : ℂ) - (gradient b x j : ℂ) := by
  rw [gradient_coord, gradient_coord]
  have da := Complex.ofRealCLM.hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt
  have db := Complex.ofRealCLM.hasFDerivAt.comp x (hb.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : ℝ³ →L[ℝ] ℂ ↦ L (e j)) ((da.const_mul Complex.I).sub db).fderiv

private theorem phase_laplacian {a b : ℝ³ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x : ℝ³) :
    (Δ (fun y ↦ Complex.I * (a y : ℂ) - (b y : ℂ))) x =
      Complex.I * ((Δ a) x : ℂ) - ((Δ b) x : ℂ) := by
  have ha₂ : ContDiffAt ℝ 2 a x := (ha.of_le (by simp)).contDiffAt
  have hb₂ : ContDiffAt ℝ 2 b x := (hb.of_le (by simp)).contDiffAt
  have hca : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ a) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ha₂
  have hcb : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ b) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hb₂
  change (Δ ((fun y ↦ Complex.I • (Complex.ofRealCLM ∘ a) y) - Complex.ofRealCLM ∘ b)) x = _
  rw [(hca.const_smul Complex.I).laplacian_sub hcb]
  have hm := laplacian_smul Complex.I hca
  change (Δ (fun y ↦ Complex.I • (Complex.ofRealCLM ∘ a) y)) x = _ at hm
  rw [hm,
    ha₂.laplacian_CLM_comp_left (l := Complex.ofRealCLM),
    hb₂.laplacian_CLM_comp_left (l := Complex.ofRealCLM)]
  rfl

private theorem phase_square_sum (a b : ℝ³) :
    (∑ j : Fin 3, (Complex.I * (a j : ℂ) - (b j : ℂ)) ^ 2) =
      -((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * ⟪a, b⟫_ℝ : ℝ) : ℂ) := by
  rw [norm_sq_coords, norm_sq_coords, inner_coords]
  simp only [Fin.sum_univ_three]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem correction_time {U : ℝ³ → ℝ → ℂ} {a b : ℝ³ → ℝ → ℝ} {T t : ℝ} {x : ℝ³}
    (hu : ContDiffOn ℝ ∞ (U x) (Icc 0 T)) (ha : ContDiffOn ℝ ∞ (a x) (Icc 0 T))
    (hb : ContDiffOn ℝ ∞ (b x) (Icc 0 T)) (hs : UniqueDiffWithinAt ℝ (Icc 0 T) t)
    (ht : t ∈ Icc 0 T) :
    derivWithin (outerCorrection U a b x) (Icc 0 T) t =
      Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ)) *
        (derivWithin (U x) (Icc 0 T) t + U x t *
          (Complex.I * ((derivWithin (a x) (Icc 0 T) t : ℝ) : ℂ) - ((derivWithin (b x) (Icc 0 T) t : ℝ) : ℂ))) := by
  have du := (hu.differentiableOn (by simp) t ht).hasDerivWithinAt
  have da := (ha.differentiableOn (by simp) t ht).hasDerivWithinAt.ofReal_comp
  have db := (hb.differentiableOn (by simp) t ht).hasDerivWithinAt.ofReal_comp
  rw [show derivWithin (outerCorrection U a b x) (Icc 0 T) t = _ from
    (du.mul ((da.const_mul Complex.I).sub db).cexp).derivWithin hs]
  simp only [Pi.sub_apply]
  ring

private theorem correction_norm (u : ℂ) (a b : ℝ) :
    ‖u * Complex.exp (Complex.I * (a : ℂ) - (b : ℂ))‖ ^ 2 =
      ‖u‖ ^ 2 * Real.exp (-2 * b) := by
  rw [norm_mul, mul_pow, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  rw [show (Real.exp (0 - b)) ^ 2 = Real.exp (-2 * b) by rw [pow_two, ← Real.exp_add]; congr 1; ring]

private theorem amplitude_time_terms {ε T : ℝ} {H a : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T)) :
    let b := outerAmplitude ε T H a
    ε ^ 2 * |Real.log ε| * derivWithin (a x) (Icc 0 T) t = 2 * b x t - H x t ∧
    ε ^ 2 * |Real.log ε| * derivWithin (b x) (Icc 0 T) t =
      ε ^ 2 * (fastDeriv ε T (fastDeriv ε T a) x t + fastDeriv ε T H x t / (√2 * ε)) := by
  dsimp only
  have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (√(2 : ℝ)) ≠ 0 := by positivity
  have dH := (time_smooth hH x).differentiableOn (by simp) t ht
  have df := (time_smooth (fast_smooth (ε := ε) hT ha) x).differentiableOn (by simp) t ht
  constructor
  · unfold outerAmplitude fastDeriv
    field_simp
    ring
  · have hb : derivWithin (outerAmplitude ε T H a x) (Icc 0 T) t =
        (derivWithin (H x) (Icc 0 T) t +
          √2 * ε * derivWithin (fastDeriv ε T a x) (Icc 0 T) t) / 2 := by
      exact ((dH.hasDerivWithinAt.add (df.hasDerivWithinAt.const_mul (√2 * ε))).div_const 2).derivWithin
        (uniqueDiffOn_Icc hT t ht)
    have h₁ : fastDeriv ε T H x t / (√2 * ε) =
        |Real.log ε| * derivWithin (H x) (Icc 0 T) t / 2 := by
      unfold fastDeriv
      field_simp [hε.ne', hn]
      ring_nf
      rw [hs]
    have h₂ : fastDeriv ε T (fastDeriv ε T a) x t =
        |Real.log ε| * (√2 * ε * derivWithin (fastDeriv ε T a x) (Icc 0 T) t) / 2 := by
      change ε * |Real.log ε| / √2 * derivWithin (fastDeriv ε T a x) (Icc 0 T) t = _
      field_simp [hn]
      ring_nf
      rw [hs]
    rw [hb, h₁, h₂]
    ring

variable {ε T : ℝ} {U : ℝ³ → ℝ → ℂ} {H₁ H₂ a : ℝ³ → ℝ → ℝ}

theorem outer_identity (hε : 0 < ε) (hT : 0 < T)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H₂) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hwave : -fastDeriv ε T (fastDeriv ε T a) x t + (Δ (a · t)) x =
      fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - H₁ x t / ε ^ 2) :
    let b := outerAmplitude ε T H₂ a
    let R₁ : ℝ := -2 * ε ^ 2 * ⟪gradient (a · t) x, gradient (b · t) x⟫_ℝ
    let R₂ : ℝ := -2 * (‖U x t‖ ^ 2 - 1) * b x t + ε ^ 2 * (Δ (b · t)) x
      + ε ^ 2 * (‖gradient (a · t) x‖ ^ 2 - ‖gradient (b · t) x‖ ^ 2)
      - ‖U x t‖ ^ 2 * (1 - Real.exp (-2 * b x t) - 2 * b x t)
    gpResidual ε T (outerCorrection U a b) x t =
      Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ)) * (gpResidual ε T U x t - Complex.I * U x t * ((H₁ x t : ℂ) + Complex.I * (H₂ x t : ℂ))
        + 2 * (ε : ℂ) ^ 2 * ∑ j : Fin 3, fderiv ℝ (U · t) x (EuclideanSpace.single j 1)
            * (Complex.I * (gradient (a · t) x j : ℂ) - (gradient (b · t) x j : ℂ)))
      + Complex.I * outerCorrection U a b x t *
        (((ε ^ 2 * ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ + R₁ : ℝ) : ℂ) + Complex.I * (R₂ : ℂ)) := by
  dsimp only
  let b := outerAmplitude ε T H₂ a
  have hb := amplitude_smooth (ε := ε) hT hH ha
  have hUₓ := space_smooth hU ht
  have haₓ := space_smooth ha ht
  have hbₓ : ContDiff ℝ ∞ (b · t) := space_smooth hb ht
  let z (y : ℝ³) := Complex.I * (a y t : ℂ) - (b y t : ℂ)
  have hz : ContDiff ℝ ∞ z :=
    ((Complex.ofRealCLM.contDiff.comp haₓ).const_smul Complex.I).sub
      (Complex.ofRealCLM.contDiff.comp hbₓ)
  have hlap := laplacian_mul_exp hUₓ hz x
  have hcoord (j : Fin 3) : coordDeriv j z x =
      Complex.I * (gradient (a · t) x j : ℂ) - (gradient (b · t) x j : ℂ) :=
    phase_coord haₓ hbₓ x j
  have hlapz : (Δ z) x = Complex.I * ((Δ (a · t)) x : ℂ) - ((Δ (b · t)) x : ℂ) :=
    phase_laplacian haₓ hbₓ x
  simp_rw [hcoord] at hlap
  rw [hlapz, phase_square_sum] at hlap
  have htderiv := correction_time (time_smooth hU x) (time_smooth ha x) (time_smooth hb x)
    (uniqueDiffOn_Icc hT t ht) ht
  obtain ⟨hta, htb⟩ := amplitude_time_terms hε hT ht hH ha
  change _ = 2 * b x t - H₂ x t at hta
  change ε ^ 2 * |Real.log ε| * derivWithin (b x) (Icc 0 T) t = _ at htb
  have hdiff : ε ^ 2 * (Δ (a · t)) x - ε ^ 2 * |Real.log ε| * derivWithin (b x) (Icc 0 T) t =
      ε ^ 2 * ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - H₁ x t := calc
    _ = ε ^ 2 * (-fastDeriv ε T (fastDeriv ε T a) x t + (Δ (a · t)) x -
        fastDeriv ε T H₂ x t / (√2 * ε)) := by rw [htb]; ring
    _ = _ := by rw [hwave]; field_simp [hε.ne']; ring
  have hcoeff :
      (↑(ε ^ 2 * |Real.log ε|) : ℂ) * Complex.I *
        (Complex.I * ((derivWithin (a x) (Icc 0 T) t : ℝ) : ℂ) -
          ((derivWithin (b x) (Icc 0 T) t : ℝ) : ℂ)) +
      (ε : ℂ) ^ 2 * (Complex.I * ((Δ (a · t)) x : ℂ) - ((Δ (b · t)) x : ℂ)) =
        ((H₂ x t - 2 * b x t : ℝ) : ℂ) +
          Complex.I * ((ε ^ 2 * ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - H₁ x t : ℝ) : ℂ) -
          (ε : ℂ) ^ 2 * ((Δ (b · t)) x : ℂ) := calc
    _ = -(↑(ε ^ 2 * |Real.log ε| * derivWithin (a x) (Icc 0 T) t) : ℂ) +
        Complex.I * Complex.ofReal (ε ^ 2 * (Δ (a · t)) x -
          ε ^ 2 * |Real.log ε| * derivWithin (b x) (Icc 0 T) t) -
        (ε : ℂ) ^ 2 * ((Δ (b · t)) x : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    _ = _ := by rw [hta, hdiff]; push_cast; ring
  have hlap' : (Δ (outerCorrection U a b · t)) x = _ := hlap
  have hnorm : ‖outerCorrection U a b x t‖ ^ 2 = ‖U x t‖ ^ 2 * Real.exp (-2 * b x t) :=
    correction_norm (U x t) (a x t) (b x t)
  change gpResidual ε T (outerCorrection U a b) x t = _
  rw [gpResidual, htderiv, hlap', hnorm, gpResidual]
  simp only [outerCorrection, Complex.real_smul, z, coordDeriv]
  push_cast at hcoeff ⊢
  linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring))
    (Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ)) * U x t) * hcoeff

private theorem derivative_amplitude_phase {u : ℝ³ → ℂ} {x : ℝ³} (h0 : u x ≠ 0) (j : Fin 3) :
    fderiv ℝ u x (e j) = u x * ((amplitudeGradient u x j : ℂ) + Complex.I * (phaseGradient u x j : ℂ)) := by
  let w := conj (u x) * fderiv ℝ u x (e j)
  change _ = u x * (Complex.ofReal (w.re / ‖u x‖ ^ 2) +
    Complex.I * Complex.ofReal (w.im / ‖u x‖ ^ 2))
  have hs : ((‖u x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))
  push_cast
  have hw : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
    simpa [mul_comm] using Complex.re_add_im w
  rw [show (w.re : ℂ) / (‖u x‖ : ℂ) ^ 2 + Complex.I * ((w.im : ℂ) / (‖u x‖ : ℂ) ^ 2) =
      w / (‖u x‖ : ℂ) ^ 2 by rw [← mul_div_assoc, ← add_div, hw]]
  dsimp only [w]
  rw [← mul_div_assoc, ← mul_assoc, Complex.mul_conj', mul_div_cancel_left₀]
  exact_mod_cast hs

private theorem gradient_amplitude_inner {ε T : ℝ} {H a : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T)) (v : ℝ³) :
    2 * ⟪v, gradient (outerAmplitude ε T H a · t) x⟫_ℝ =
      ⟪v, gradient (H · t) x⟫_ℝ + √2 * ε * ⟪v, gradient (fastDeriv ε T a · t) x⟫_ℝ := by
  have hHₓ := ((space_smooth hH ht).differentiable (by simp) x).hasFDerivAt
  have haₓ := ((space_smooth (fast_smooth (ε := ε) hT ha) ht).differentiable (by simp) x).hasFDerivAt
  have hd := (hHₓ.add (haₓ.const_smul (√2 * ε))).const_smul (1 / 2 : ℝ)
  have heq : (fun y ↦ (1 / 2 : ℝ) • ((H · t) + (√2 * ε) • (fastDeriv ε T a · t)) y) =
      (outerAmplitude ε T H a · t) := by
    funext y
    change 1 / 2 * (H y t + √2 * ε * fastDeriv ε T a y t) = _
    unfold outerAmplitude
    ring
  change HasFDerivAt (fun y ↦ (1 / 2 : ℝ) • ((H · t) + (√2 * ε) • (fastDeriv ε T a · t)) y) _ x at hd
  rw [heq] at hd
  have hj (j : Fin 3) :
      2 * gradient (outerAmplitude ε T H a · t) x j =
        gradient (H · t) x j + √2 * ε * gradient (fastDeriv ε T a · t) x j := by
    rw [gradient_coord, gradient_coord, gradient_coord, hd.fderiv]
    change 2 * ((1 / 2 : ℝ) * (fderiv ℝ (H · t) x (e j) +
      (√2 * ε) * fderiv ℝ (fastDeriv ε T a · t) x (e j))) = _
    ring
  simp only [inner_coords, Fin.sum_univ_three]
  linear_combination v 0 * hj 0 + v 1 * hj 1 + v 2 * hj 2

theorem outer_identity_of_ne_zero (hε : 0 < ε) (hT : 0 < T)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H₂) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (h0 : U x t ≠ 0)
    (hwave : -fastDeriv ε T (fastDeriv ε T a) x t + (Δ (a · t)) x =
      fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - H₁ x t / ε ^ 2) :
    let b := outerAmplitude ε T H₂ a
    let p := amplitudeGradient (U · t) x
    let v := phaseGradient (U · t) x
    let q := ‖U x t‖ ^ 2
    let T₁ : ℝ := 2 * ε ^ 2 * ⟪p, gradient (a · t) x⟫_ℝ - √2 * ε ^ 3 * ⟪v, gradient (fastDeriv ε T a · t) x⟫_ℝ
      - 2 * ε ^ 2 * ⟪gradient (a · t) x, gradient (b · t) x⟫_ℝ
    let T₂ : ℝ := -2 * (q - 1) * b x t + ε ^ 2 * (Δ (b · t)) x + 2 * ε ^ 2 * ⟪p, gradient (b · t) x⟫_ℝ
      + 2 * ε ^ 2 * ⟪v, gradient (a · t) x⟫_ℝ + ε ^ 2 * (‖gradient (a · t) x‖ ^ 2 - ‖gradient (b · t) x‖ ^ 2)
      - q * (1 - Real.exp (-2 * b x t) - 2 * b x t)
    gpResidual ε T (outerCorrection U a b) x t =
      Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ)) * (gpResidual ε T U x t - Complex.I * U x t * ((H₁ x t : ℂ) + Complex.I * (H₂ x t : ℂ)))
      + Complex.I * outerCorrection U a b x t * ((T₁ : ℂ) + Complex.I * (T₂ : ℂ)) := by
  dsimp only
  let b := outerAmplitude ε T H₂ a
  let p := amplitudeGradient (U · t) x
  let v := phaseGradient (U · t) x
  let A := gradient (a · t) x
  let B := gradient (b · t) x
  have hsum : (∑ j : Fin 3, fderiv ℝ (U · t) x (e j) * (Complex.I * (A j : ℂ) - (B j : ℂ))) =
      U x t * (Complex.I * Complex.ofReal (⟪p, A⟫_ℝ - ⟪v, B⟫_ℝ) -
        Complex.ofReal (⟪p, B⟫_ℝ + ⟪v, A⟫_ℝ)) := by
    simp_rw [derivative_amplitude_phase (u := (U · t)) h0]
    change (∑ j : Fin 3, U x t * ((p j : ℂ) + Complex.I * (v j : ℂ)) *
      (Complex.I * (A j : ℂ) - (B j : ℂ))) = _
    simp only [inner_coords, Fin.sum_univ_three]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hB := gradient_amplitude_inner (ε := ε) (x := x) hT ht hH ha v
  change 2 * ⟪v, B⟫_ℝ = _ at hB
  have hB' := congrArg Complex.ofReal hB
  push_cast at hB'
  have h := outer_identity hε hT hU hH ha ht hwave
  dsimp only at h
  change gpResidual ε T (outerCorrection U a b) x t = _ at h ⊢
  rw [h]
  rw [hsum]
  simp only [outerCorrection]
  push_cast
  linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring))
    -(Complex.I * Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ)) * U x t * (ε : ℂ) ^ 2) * hB'

end GPFilament

end
