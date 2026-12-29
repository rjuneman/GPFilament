/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorMetric

@[expose] public noncomputable section

open Set Function Metric EuclideanSpace
open scoped ContDiff InnerProductSpace Matrix Real BigOperators Laplacian

namespace GPFilament.TubeOperator

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem time_scale_pos {ε a : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : a = 1 ∨ a = ε * |Real.log ε| / √2) : 0 < a := by
  rcases ha with rfl | rfl
  · norm_num
  · exact div_pos (mul_pos hε (abs_pos.mpr (Real.log_neg hε (by linarith)).ne))
      (Real.sqrt_pos.mpr (by norm_num))

theorem time_multiplier {ε a : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : a = 1 ∨ a = ε * |Real.log ε| / √2) :
    ε^2 * |Real.log ε| * a⁻¹ =
      (if a = 1 then 0 else √2 * ε) + (if a = 1 then ε^2 * |Real.log ε| else 0) := by
  by_cases h : a = 1
  · simp [h]
  · have H := ha.resolve_left h
    rw [ite_eq_right h,ite_eq_right h,add_zero,H]
    field_simp [hε.ne', (abs_pos.mpr (Real.log_neg hε (by linarith)).ne).ne']

theorem sample_periodic {K : Set (ℝ × P)} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {L a : ℝ} (hp : ∀ v ∈ K, Periodic (γ · v) L ∧ Periodic (e₁ · v) L ∧ Periodic (e₂ · v) L)
    (s : ℝ) {v : ℝ × P} (hv : v ∈ K) :
    sample a K γ e₁ e₂ (s+L,v) = sample a K γ e₁ e₂ (s,v) := by
  have H := hp v hv
  unfold sample
  dsimp only
  rw [periodic_deriv H.1 s,periodic_deriv (periodic_deriv H.1) s,
    periodic_deriv (periodic_deriv (periodic_deriv H.1)) s,
    show e₁ (s+L) v = e₁ s v from H.2.1 s,
    show e₂ (s+L) v = e₂ s v from H.2.2 s,
    periodic_deriv H.2.1 s,periodic_deriv H.2.2 s,periodic_deriv (periodic_deriv H.2.1) s,
    timeVelocity_periodic (fun w hw ↦ (hp w hw).1) s hv,
    timeVelocity_periodic (fun w hw ↦ (hp w hw).2.1) s hv,
    timeVelocity_periodic (fun w hw ↦ (hp w hw).2.2) s hv]

theorem coefficients_periodic {K : Set (ℝ × P)} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {L R a ε : ℝ}
    (hp : ∀ v ∈ K, Periodic (γ · v) L ∧ Periodic (e₁ · v) L ∧ Periodic (e₂ · v) L) :
    IsStagePeriodic (coefficients ε a (sample a K γ e₁ e₂)) K R L 0 0 := by
  intro s q hq y hy
  have H := sample_periodic (a := a) hp s hq
  simp only [coefficients,H,Pi.zero_apply]
  exact ⟨trivial,fun _ ↦ trivial,fun _ _ ↦ trivial,fun _ ↦ ⟨trivial,trivial⟩,⟨0,by simp⟩,trivial⟩

theorem fixed_slice_smooth {K : Set (ℝ × P)} {D : Set ℝ²} {g : ℝ × (ℝ × P) → ℝ² → ℂ}
    (hg : ContDiffOn ℝ ∞ (uncurry g) ((univ ×ˢ K) ×ˢ D)) {v : ℝ × P} (hv : v ∈ K) :
    Smooth D (fun s y ↦ g (s,v) y) := by
  let A (p : ℝ × ℝ²) : (ℝ × (ℝ × P)) × ℝ² := ((p.1,v),p.2)
  exact hg.comp (by fun_prop : ContDiffOn ℝ ∞ A (univ ×ˢ D))
    (fun p hp ↦ ⟨⟨mem_univ _,hv⟩,hp.2⟩)

theorem time_section {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × P)} {f : ℝ → ℝ × P → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) (s : ℝ) :
    DifferentiableOn ℝ (f s) K :=
  (hf.comp (by fun_prop : ContDiffOn ℝ ∞ (fun q : ℝ × P ↦ (s,q)) K)
    (fun q hq ↦ ⟨mem_univ _,hq⟩)).differentiableOn (by simp)

/-- For fixed `K` and `g`, the operator at `p` does not change if the data `U` are replaced by their constant value `U p`. -/
private theorem coefficients_apply_point (ε a : ℝ) (U : ℝ × (ℝ × P) → Data) (K : Set (ℝ × P))
    (g : ℝ × (ℝ × P) → ℝ² → ℂ) (p : ℝ × (ℝ × P)) (y : ℝ²) :
    (coefficients ε a U).apply K g p y = (coefficients ε a (fun _ ↦ U p)).apply K g p y := by
  simp only [TubeCoefficients.apply,coefficients]

theorem operator_identity {L m R T ε a : ℝ} {M : ℕ → ℝ} {k : ℕ}
    {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hT : 0 < T) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : a = 1 ∨ a = ε * |Real.log ε| / √2)
    (hf : IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    (hh : ∀ p ∈ univ ×ˢ (Icc 0 T ×ˢ K), ∀ y ∈ ball (0:ℝ²) R,
      1/2 ≤ factor (sample a (Icc 0 T ×ˢ K) γ e₁ e₂ p) (ε • y))
    {g : ℝ × (ℝ × P) → ℝ² → ℂ}
    (hg : ContDiffOn ℝ ∞ (uncurry g) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ ball 0 R))
    (s τ : ℝ) (hτ : τ ∈ Icc 0 T) (q : P) (hq : q ∈ K) (y : ℝ²) (hy : y ∈ ball 0 R) :
    tubeResidual ε (a*T) (fun s t ↦ γ s (t/a,q)) (fun s t ↦ e₁ s (t/a,q))
        (fun s t ↦ e₂ s (t/a,q)) (fun s y t ↦ g (s,(t/a,q)) y) s y (a*τ) =
      (coefficients ε a (sample a (Icc 0 T ×ˢ K) γ e₁ e₂)).apply (Icc 0 T ×ˢ K) g (s,(τ,q)) y +
      (1-‖g (s,(τ,q)) y‖^2 : ℝ)*g (s,(τ,q)) y := by
  let S := Icc 0 T ×ˢ K
  let v : ℝ × P := (τ,q)
  have hv : v ∈ S := ⟨hτ,hq⟩
  let G (x : ℝ) (z : ℝ²) := g (x,v) z
  let speed₀ := lam v
  let u := sample a S γ e₁ e₂ (s,v)
  let c := (γ · v)
  let n₁ := (e₁ · v)
  let n₂ := (e₂ · v)
  let conn := frameConnection n₁ n₂
  let H := metricAt speed₀ ε c n₁ n₂
  let U := invMetric u (ε • y)
  let b := axialVelocity u (ε • y)
  let z := ε • y
  let D := ball (0:ℝ²) R
  let hd := isOpen_ball (x := (0:ℝ²)) (ε := R)
  have hFrame : IsFramedCurve speed₀ c n₁ n₂ := hf.framed v hv
  have hG : Smooth D G := fixed_slice_smooth hg hv
  have hconn : ContDiff ℝ ∞ conn := (Field.smooth_deriv hFrame.smooth_fst).inner ℝ hFrame.smooth_snd
  have hpos := time_scale_pos hε hε' ha
  have hat : a*τ/a = τ := by field_simp
  have hspeed : speed (fun x t ↦ γ x (t/a,q)) (a*τ) = speed₀ := by
    unfold speed
    simp only [hat]
    exact hFrame.speed 0
  have hΓ := scaledTime_deriv hT hpos hτ hq (time_section hf.curve.smooth s v hv)
  have h₁ := scaledTime_deriv hT hpos hτ hq (time_section hf.fst.smooth s v hv)
  have h₂ := scaledTime_deriv hT hpos hτ hq (time_section hf.snd.smooth s v hv)
  have hDiffG : DifferentiableWithinAt ℝ (fun p : ℝ × P ↦ g (s,p) y) S v := by
    apply time_section (f := fun s p ↦ g (s,p) y) _ s v hv
    exact hg.comp (by fun_prop : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × P) ↦ (p,y)) (univ ×ˢ S))
      (fun p hp ↦ ⟨hp,hy⟩)
  have ht := scaledTime_deriv hT hpos hτ hq hDiffG
  have ht' : derivWithin (fun t ↦ g (s,(t/a,q)) y) (Icc 0 (a*T)) (a*τ) =
      a⁻¹ • paramDeriv S (1,0) g (s,v) y := ht
  have hΓ' : derivWithin (fun t ↦ γ s (t/a,q)) (Icc 0 (a*T)) (a*τ) = velocity u := hΓ
  have h₁' : derivWithin (fun t ↦ e₁ s (t/a,q)) (Icc 0 (a*T)) (a*τ) = firstVelocity u := h₁
  have h₂' : derivWithin (fun t ↦ e₂ s (t/a,q)) (Icc 0 (a*T)) (a*τ) = secondVelocity u := h₂
  have hSpeed : ‖tangent u‖ = speed₀ := hFrame.speed s
  have hFactor (x : ℝ) (w : ℝ²) (hw : w ∈ D) :
      0 < factor (sample a S γ e₁ e₂ (x,v)) (ε • w) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hh (x,v) ⟨mem_univ _,hv⟩ w hw)
  have hInv : (H s y)⁻¹ = U := metric_inv_eq hFrame s y
  have hH : Smooth D (fun x w ↦ (H x w)⁻¹) :=
    (metric_smooth (ε := ε) hFrame).contDiffOn.inv (fun p hp ↦ by
      change metricAt speed₀ ε c n₁ n₂ p.1 p.2 ≠ 0
      rw [metric_sample (a := a) (K := S) hFrame]
      exact (mul_pos hFrame.pos (hFactor _ _ hp.2)).ne')
  have hax : (H s y)⁻¹ * ⟪velocity u + (ε * y 0) • firstVelocity u +
        (ε * y 1) • secondVelocity u,speed₀⁻¹ • deriv c s⟫_ℝ = b := by
    unfold b axialVelocity
    rw [hInv,hSpeed]
    rfl
  have hrot (j : Fin 2) : rotate (ε • y) j = ε * rotate y j := rotate_smul_apply ε y j
  have hZ (j : Fin 2) : (ε • y) j = ε * y j := rfl
  have hN (j : Fin 2) :
      normalComponents n₁ n₂ s (velocity u) j = ⟪velocity u, ![firstFrame u,secondFrame u] j⟫_ℝ := by
    fin_cases j <;> rfl
  unfold tubeResidual
  simp only [hspeed,hat,ht',hΓ',h₁',h₂']
  change
    (ε^2*|Real.log ε|) • (Complex.I *
      (a⁻¹ • paramDeriv S (1,0) g (s,v) y - omegaTime u • angularDeriv (G s) y -
       ε⁻¹ • fderiv ℝ (G s) y (normalComponents n₁ n₂ s (velocity u)) -
       ((H s y)⁻¹ * ⟪velocity u + (ε*y 0) • firstVelocity u + (ε*y 1) • secondVelocity u,
          speed₀⁻¹ • deriv c s⟫_ℝ) • horizontalDeriv n₁ n₂ G s y)) +
      Δ (G s) y - (ε*speed₀*(H s y)⁻¹) •
        fderiv ℝ (G s) y (normalCurvature speed₀ c n₁ n₂ s) +
      (ε^2*(H s y)⁻¹) • horizontalDeriv n₁ n₂
        (fun x w ↦ (H x w)⁻¹ • horizontalDeriv n₁ n₂ G x w) s y +
      (1-‖G s y‖^2 : ℝ) • G s y = _
  rw [hax,hInv]
  simp_rw [horizontal_eq]
  rw [horizontal_smul hd (horizontal_smooth hd hconn hG) hH s hy,
    horizontal_metricInv hFrame s y (hFactor s y hy),hInv,horizontal_square hd hconn hG s hy]
  have hVec (j : Fin 2) : horizontal conn (alongVector conn j) s y =
      -omegaSlope u * rotate y j - omega u ^ 2 * y j :=
    horizontal_alongVector (a := a) (K := S) hFrame s y j
  simp only [hVec]
  have hAng : angularDeriv (G s) y = ∑ j : Fin 2, rotate y j • fderiv ℝ (G s) y (single j 1) :=
    fderiv_coordinates (G s) y (rotate y)
  have hCurv (j : Fin 2) : normalCurvature speed₀ c n₁ n₂ s j = curvature u j :=
    (curvature_sample (a := a) (K := S) hFrame s j).symm
  rw [fderiv_coordinates (G s) y (normalComponents n₁ n₂ s (velocity u)),
    fderiv_coordinates (G s) y (normalCurvature speed₀ c n₁ n₂ s),hAng]
  simp only [hCurv,hN]
  rw [coefficients_apply_point ε a (sample a (Icc 0 T ×ˢ K) γ e₁ e₂)]
  change _ = (coefficients ε a (fun _ : ℝ × (ℝ × P) ↦ u)).apply S g (s,v) y + _
  have hs₀ : spatial G s y = alongDeriv g (s,v) y := rfl
  have hs₁ : spatial (spatial G) s y = alongDeriv (alongDeriv g) (s,v) y := rfl
  have hMix (j : Fin 2) : spatial (normal j G) s y = alongDeriv (normalDeriv j g) (s,v) y := rfl
  have hNorm (j : Fin 2) : normal j G s y = normalDeriv j g (s,v) y := rfl
  have hNorm₂ (j l : Fin 2) : normal j (normal l G) s y = normalDeriv j (normalDeriv l g) (s,v) y := rfl
  have hNF (j : Fin 2) : fderiv ℝ (G s) y (single j 1) = normalDeriv j g (s,v) y := rfl
  have hConn' : conn s = omega u := rfl
  have hConn : frameConnection n₁ n₂ s = omega u := rfl
  have hU : invMetric u (ε • y) = U := rfl
  have hB : axialVelocity u (ε • y) = b := rfl
  have htCoef := time_multiplier hε hε' ha
  have hεinv : ((ε:ℂ)^2)*((ε:ℂ)⁻¹) = ε := by
    field_simp [show (ε:ℂ) ≠ 0 by exact_mod_cast hε.ne']
  unfold TubeCoefficients.apply
  change _ = Δ (G s) y + _ + _ + _ + _ + _ + _ + _ + _
  simp only [coefficients,hs₀,hs₁,hMix,hNorm,hNorm₂,hNF,horizontal,alongVector,hConn,hConn',
    driftReal,driftImag,hrot,hZ,← hSpeed,hU,hB,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_inv,
    Complex.ofReal_ofNat,Fin.sum_univ_two,ite_eq_right (show (1:Fin 2) ≠ 0 by decide),
    show (![firstFrame u,secondFrame u] (0:Fin 2)) = firstFrame u from rfl,
    show (![firstFrame u,secondFrame u] (1:Fin 2)) = secondFrame u from rfl,
    ite_true]
  have he (j : Fin 2) : invMetricHorizontal (sample a S γ e₁ e₂ (s,v)) (ε • y) =
      invMetricHorizontal u (ε • y) := rfl
  simp only [he 0]
  by_cases h : a = 1
  · have hAinv : (↑a : ℂ)⁻¹ = 1 := by simp [h]
    simp only [ite_eq_left h,Complex.ofReal_zero,mul_zero,zero_mul,add_zero,hAinv]
    push_cast
    linear_combination -(Complex.I * (|Real.log ε| : ℝ) *
      ((⟪velocity u, firstFrame u⟫_ℝ : ℝ) * normalDeriv 0 g (s,v) y +
        (⟪velocity u, secondFrame u⟫_ℝ : ℝ) * normalDeriv 1 g (s,v) y)) * hεinv
  · have H := congrArg (fun x : ℝ ↦ (x:ℂ)) htCoef
    simp only [ite_eq_right h,add_zero,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv] at H
    simp only [ite_eq_right h,zero_mul,add_zero]
    push_cast at H ⊢
    linear_combination (Complex.I * paramDeriv S (1,0) g (s,v) y) * H -
      (Complex.I * (|Real.log ε| : ℝ) *
      ((⟪velocity u, firstFrame u⟫_ℝ : ℝ) * normalDeriv 0 g (s,v) y +
        (⟪velocity u, secondFrame u⟫_ℝ : ℝ) * normalDeriv 1 g (s,v) y)) * hεinv

end GPFilament.TubeOperator
