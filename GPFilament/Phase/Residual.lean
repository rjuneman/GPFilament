/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ResidualProduct

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian Matrix

namespace GPFilament
open SolidAngle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The time derivative of the phase without the moving pole (`p_t` in the proof of Lemma 3.4). -/
def relativeRate (L : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ :=
  loopPhaseRate L c X (tubePoint c e₁ e₂ s z) + ⟪polarField z, normalComponents e₁ e₂ s (X s)⟫_ℝ

set_option maxHeartbeats 1500000 in
/-- P4, the exact part (`exact-first-error-remainder-identity`): the residual of the first approximation `w(|y|) e^{iφ}` in the tube. -/
theorem first_residual {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) {w : ℝ → ℝ} (hw : IsVortexProfile w) {γ E₁ E₂ : ℝ → ℝ → ℝ³}
    (h : IsConstantSpeedFamily L T γ) (he : IsOrientedNormalFrame L T γ E₁ E₂) {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} {y : ℝ²} (hy : y ≠ 0)
    (hh : 0 < tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y))
    (hx : ∀ σ, tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y) ≠ γ σ t) :
    let c := (γ · t)
    let e₁ := (E₁ · t)
    let e₂ := (E₂ · t)
    let X := fun σ ↦ derivWithin (γ σ) (Icc 0 T) t
    let Λ := |Real.log ε|
    let x := tubePoint c e₁ e₂ s (ε • y)
    let k := normalCurvature (speed γ t) c e₁ e₂ s
    let g := normalComponents e₁ e₂ s (loopBiotSavart L c x) - polarField (ε • y)
    let q := ⟪loopBiotSavart L c x, (speed γ t)⁻¹ • deriv c s⟫_ℝ
    let e := ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) / (‖y‖ : ℂ)
    tubeResidual ε T γ E₁ E₂ (fun s y t ↦ (w ‖y‖ : ℂ) * loopPhase L (γ · t) (tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y))) s y t =
      loopPhase L c x / e *
        ((ε : ℂ) * firstSource w L (speed γ t) ε c e₁ e₂ X s y
          - ((ε ^ 2 * (Λ * relativeRate L c e₁ e₂ X s (ε • y) + ‖g‖ ^ 2 + q ^ 2) : ℝ) : ℂ) * vortex w y
          - ((ε * deriv w ‖y‖ * ((tubeFactor (speed γ t) c e₁ e₂ s (ε • y))⁻¹ - 1) * ⟪k, y⟫_ℝ / ‖y‖ : ℝ) : ℂ) * e) := by
  dsimp only
  let c := (γ · t)
  let e₁ := (E₁ · t)
  let e₂ := (E₂ · t)
  let X := fun σ ↦ derivWithin (γ σ) (Icc 0 T) t
  let z := ε • y
  let x := tubePoint c e₁ e₂ s z
  let A (p : ℝ³) (u : ℝ) := loopPhase L (γ · u) p
  let B := loopBiotSavart L c x
  let b := normalComponents e₁ e₂ s B
  let v := normalComponents e₁ e₂ s (X s)
  let k := normalCurvature (speed γ t) c e₁ e₂ s
  let p := loopPhaseRate L c X x
  let H := tubeFactor (speed γ t) c e₁ e₂ s z
  let q := ⟪B, framedTangent (speed γ t) c s⟫_ℝ
  have hf : IsFramedCurve (speed γ t) c e₁ e₂ := residual_framedSlice h he ht
  have hx' : x ∈ (range c)ᶜ := fun ⟨σ, hσ⟩ ↦ hx σ hσ.symm
  have hphase := phase_curve_local hL hf.smooth (h.embedded.periodic t ht)
  have hAx : ContDiffAt ℝ ∞ (A · t) x :=
    hphase.1.contDiffAt ((exterior_open hL hf.smooth.continuous (h.embedded.periodic t ht)).mem_nhds hx')
  have hAn : ‖A x t‖ = 1 := (hphase.2 x hx').1
  have hAd (V : ℝ³) : fderiv ℝ (A · t) x V = Complex.I * (⟪B,V⟫_ℝ : ℂ) * A x t :=
    (hphase.2 x hx').2 V
  have hAl : (Δ (A · t)) x = -((‖B‖ ^ 2 : ℝ) : ℂ) * A x t :=
    (loopPhase_curve hL hf.smooth (h.embedded.periodic t ht) hx).2.1
  have hAt : derivWithin (A x) (Icc 0 T) t = Complex.I * (p : ℂ) * A x t :=
    loopPhase_time hL hT h.embedded.smooth h.embedded.periodic ht hx
  have hAs : ContDiffWithinAt ℝ ∞ (uncurry A) (univ ×ˢ Icc 0 T) (x,t) := by
    obtain ⟨d,hd⟩ := exists_freeRay hL hf.smooth (h.embedded.periodic t ht) hx
    obtain ⟨U,hU,hpU,hr⟩ := ray_neighborhood hL h.embedded.smooth h.embedded.periodic (p := (x,t)) ht hd
    apply ((solid_angle_phase hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
      h.embedded.smooth h.embedded.periodic).1 (x,t) ⟨ht,hx⟩).congr_set
    filter_upwards [hU.mem_nhds hpU] with p hp
    exact ⟨fun hp' ↦ ⟨mem_univ _,hp'.1⟩, fun hp' ↦ ray_neighborhood_exterior hr ⟨hp',hp⟩⟩
  obtain ⟨Z,hZ,hZ0,hZeq⟩ := residual_local_chart h hT he ht s z hh
  let m (x : ℝ³) (t : ℝ) := residualAmplitude w (ε⁻¹ • Z (x,t))
  change Z (x,t) = z at hZ0
  have HZ : ε⁻¹ • Z (x,t) = y := by rw [hZ0]; simp [z,smul_smul,hε.ne']
  have hm0 : m x t = residualAmplitude w y := congrArg (residualAmplitude w) HZ
  have hmS : ContDiffAt ℝ ∞ (uncurry m) (x,t) := by
    have Hm := residualAmplitude_smooth hw hy
    rw [← HZ] at Hm
    exact Hm.comp (x,t) (hZ.const_smul ε⁻¹)
  have hxs : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ (w,t)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hmX : ContDiffAt ℝ ∞ (m · t) x := by
    have J := hmS.comp x hxs
    exact J
  have hmE : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s,y),t),
      m (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 (ε • p.1.2)) p.2 =
        residualAmplitude w p.1.2 := by
    have hc : Continuous (fun p : (ℝ × ℝ²) × ℝ ↦ ((p.1.1, ε • p.1.2), p.2)) := by fun_prop
    have hmap := (hc.continuousWithinAt (s := univ ×ˢ Icc 0 T) (x := ((s,y),t))).tendsto_nhdsWithin
      (t := univ ×ˢ Icc 0 T) (fun p hp ↦ ⟨mem_univ _,hp.2⟩)
    filter_upwards [hmap.eventually hZeq] with p hp
    simp [m, hp, smul_smul, hε.ne']
  let u (x : ℝ³) (t : ℝ) := m x t * A x t
  have huX : ContDiffAt ℝ 2 (u · t) x := (hmX.mul hAx).of_le (by simp)
  have huT : DifferentiableWithinAt ℝ (uncurry u) (univ ×ˢ Icc 0 T) (x,t) :=
    (hmS.contDiffWithinAt.mul hAs).differentiableWithinAt (by simp)
  have hue : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s,y),t),
      u (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 (ε • p.1.2)) p.2 =
        (w ‖p.1.2‖ : ℂ) * loopPhase L (γ · p.2)
          (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 (ε • p.1.2)) := by
    filter_upwards [hmE] with p hp
    unfold u A
    rw [hp]
    rfl
  rw [← gpResidual_tube hL hT hε h he ht hh huX huT hue]
  have hmRes := gpResidual_tube hL hT hε h he ht hh (g := fun _ y _ ↦ residualAmplitude w y) (hmX.of_le (by simp))
    (hmS.differentiableAt (by simp)).differentiableWithinAt hmE
  have hang : angularDeriv (residualAmplitude w) y = 0 := by
    change fderiv ℝ (residualAmplitude w) y (rotPlane y) = 0
    rw [residualAmplitude_fderiv hw hy, residual_inner_rot]
    simp
  have hnorm : ‖m x t‖ = w ‖y‖ := by
    rw [hm0]
    simp [residualAmplitude, Complex.norm_real, abs_of_pos (hw.pos (norm_pos_iff.mpr hy))]
  have hh' : H ≠ 0 := hh.ne'
  have hcurv : ε * speed γ t * (speed γ t * H)⁻¹ = ε * H⁻¹ := by
    field_simp [hf.pos.ne', hh']
  have hmRes' : gpResidual ε T m x t =
      (ε ^ 2 * |Real.log ε|) • (Complex.I *
        (-ε⁻¹ • fderiv ℝ (residualAmplitude w) y v)) +
      Δ (residualAmplitude w) y - (ε * H⁻¹) • fderiv ℝ (residualAmplitude w) y k +
      (1 - (w ‖y‖)^2) • m x t := by
    rw [hmRes]
    have hHoriz : horizontalDeriv e₁ e₂ (fun _ ↦ residualAmplitude w) = fun _ _ ↦ 0 := by
      funext σ ζ
      exact residualAmplitude_horizontal hw e₁ e₂ σ ζ
    have hHoriz0 : horizontalDeriv e₁ e₂ (fun _ _ ↦ (0:ℂ)) s y = 0 := by
      simp [horizontalDeriv, angularDeriv]
    unfold tubeResidual
    change _ = _
    change _ • (Complex.I * (derivWithin (fun _ ↦ residualAmplitude w y) _ t -
      _ • angularDeriv (residualAmplitude w) y - _ - _ •
        horizontalDeriv e₁ e₂ (fun _ ↦ residualAmplitude w) s y)) +
      Δ (residualAmplitude w) y -
      (ε * speed γ t * (speed γ t * H)⁻¹) • fderiv ℝ (residualAmplitude w) y k +
      _ • horizontalDeriv e₁ e₂
        (fun σ ζ ↦ _ • horizontalDeriv e₁ e₂ (fun _ ↦ residualAmplitude w) σ ζ) s y + _ = _
    rw [hHoriz]
    simp only [hang, smul_zero, sub_zero, hcurv, hHoriz0, add_zero]
    rw [← hm0, hnorm]
    rw [show derivWithin (fun _ : ℝ ↦ m x t) (Icc 0 T) t = 0 from congrFun (derivWithin_const _ _) t]
    rw [zero_sub, neg_smul]

  have hs : Tendsto (fun p : ℝ × ℝ² ↦ ((p.1, ε⁻¹ • p.2),t)) (𝓝 (s,z))
      (𝓝[univ ×ˢ Icc 0 T] ((s,y),t)) := by
    have H : ε⁻¹ • z = y := by simp [z,smul_smul,hε.ne']
    have hc : Continuous (fun p : ℝ × ℝ² ↦ ((p.1, ε⁻¹ • p.2),t)) := by fun_prop
    rw [← H]
    exact tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt,
      Eventually.of_forall (fun _ ↦ ⟨mem_univ _, ht⟩)⟩
  have hms : ∀ᶠ p in 𝓝 (s,z),
      m (tubePoint c e₁ e₂ p.1 p.2) t = residualAmplitude w (ε⁻¹ • p.2) := by
    filter_upwards [hs.eventually hmE] with p hp
    simpa [c,e₁,e₂,smul_smul,hε.ne'] using hp
  have hmD (V : ℝ³) : fderiv ℝ (m · t) x V =
      ε⁻¹ • fderiv ℝ (residualAmplitude w) y (normalComponents e₁ e₂ s V) := by
    have hD := fderiv_tube hf (z := z) hh (g := fun _ z ↦ residualAmplitude w (ε⁻¹ • z))
      (hmX.differentiableAt (by simp)) hms V
    have hconst : horizontalDeriv e₁ e₂ (fun _ z ↦ residualAmplitude w (ε⁻¹ • z)) s z = 0 := by
      exact (residual_horizontal_scale ε⁻¹ e₁ e₂ (fun _ ↦ residualAmplitude w) s z).trans
        (residualAmplitude_horizontal hw e₁ e₂ s _)
    have hscale := fderiv_comp_smul (f := residualAmplitude w) (x := z) ε⁻¹
    rw [show ε⁻¹ • z = y by simp [z,smul_smul,hε.ne']] at hscale
    rw [hconst, hscale, smul_zero, zero_add] at hD
    exact hD
  have hdiffm : DifferentiableWithinAt ℝ (m x) (Icc 0 T) t :=
    (hmS.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.differentiableWithinAt
  have hdiffA : DifferentiableWithinAt ℝ (A x) (Icc 0 T) t :=
    (hAs.comp t (contDiffAt_const.prodMk contDiffAt_id).contDiffWithinAt
      (fun _ ht ↦ ⟨mem_univ _,ht⟩)).differentiableWithinAt (by simp)
  have hmul : derivWithin (u x) (Icc 0 T) t =
      derivWithin (m x) (Icc 0 T) t * A x t + m x t * derivWithin (A x) (Icc 0 T) t :=
    derivWithin_fun_mul hdiffm hdiffA
  let a₁ := ⟪B,e₁ s⟫_ℝ
  let a₂ := ⟪B,e₂ s⟫_ℝ
  have hframe := hf.orthonormal s
  have hin : ⟪e₁ s,e₂ s⟫_ℝ = 0 := hframe.inner_eq_zero (i := 0) (j := 1) (by decide)
  have hn₁' : ‖e₁ s‖ = 1 := hframe.norm_eq_one 0
  have hn₂' : ‖e₂ s‖ = 1 := hframe.norm_eq_one 1
  have hn₁ : ⟪e₁ s,e₁ s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁', one_pow]
  have hn₂ : ⟪e₂ s,e₂ s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂', one_pow]
  have hin' : ⟪e₂ s,e₁ s⟫_ℝ = 0 := (real_inner_comm _ _).trans hin
  have hbas₀ : hf.basis s 0 = framedTangent (speed γ t) c s := congrFun (hf.basis_coe s) 0
  have hbas₁ : hf.basis s 1 = e₁ s := congrFun (hf.basis_coe s) 1
  have hbas₂ : hf.basis s 2 = e₂ s := congrFun (hf.basis_coe s) 2
  have hcross : ∑ j, fderiv ℝ (m · t) x (hf.basis s j) *
      fderiv ℝ (A · t) x (hf.basis s j) =
      ε⁻¹ • (Complex.I * fderiv ℝ (residualAmplitude w) y b * A x t) := by
    have htang : normalComponents e₁ e₂ s (framedTangent (speed γ t) c s) = 0 := by
      ext j
      fin_cases j
      · exact hf.inner_tangent_fst s
      · exact hf.inner_tangent_snd s
    have he₁ : normalComponents e₁ e₂ s (e₁ s) = EuclideanSpace.single 0 1 := by
      ext j
      fin_cases j
      · change ⟪e₁ s,e₁ s⟫_ℝ = (EuclideanSpace.single 0 1 : ℝ²) 0
        simpa using hn₁
      · simpa [normalComponents] using hin
    have he₂ : normalComponents e₁ e₂ s (e₂ s) = EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j
      · simpa [normalComponents] using hin'
      · change ⟪e₂ s,e₂ s⟫_ℝ = (EuclideanSpace.single 1 1 : ℝ²) 1
        simpa using hn₂
    have hb : b = a₁ • EuclideanSpace.single 0 1 + a₂ • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j <;> simp [b, a₁, a₂, normalComponents]
    simp only [Fin.sum_univ_three, hbas₀, hbas₁, hbas₂, hmD, hAd, htang, he₁, he₂, map_zero, smul_zero, zero_mul, zero_add]
    rw [hb, map_add, map_smul, map_smul]
    simp only [Complex.real_smul]
    ring
  have huRes : gpResidual ε T u x t =
      A x t * (gpResidual ε T m x t +
        (2 * ε) • (Complex.I * fderiv ℝ (residualAmplitude w) y b) -
        (ε ^ 2 * (|Real.log ε| * p + ‖B‖^2) : ℝ) • m x t) := by
    unfold gpResidual
    rw [hmul, hAt]
    change _ + ε ^ 2 • Δ (fun z ↦ m z t * A z t) x + _ = _
    rw [residual_laplacian_mul (hmX.of_le (by simp)) (hAx.of_le (by simp)) (hf.basis s),
      hAl,hcross]
    simp only [u, norm_mul, hAn, mul_one, Complex.real_smul]
    push_cast
    field_simp [hε.ne']
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [huRes, hmRes', hm0]
  let P := polarField z
  let G := b - P
  let V := -|Real.log ε| • v + (2 : ℝ) • G
  let E := residualUnit y
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnz : ‖z‖ = ε * ‖y‖ := by rw [show z = ε • y from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hP : P = (ε * ‖y‖^2)⁻¹ • rotPlane y := by
    change (‖z‖ ^ 2)⁻¹ • rotPlane z = _
    rw [hnz, show z = ε • y from rfl, projection_rot_smul, smul_smul]
    congr 1
    field_simp [hε.ne',hr.ne']
  have hPy : ⟪y,P⟫_ℝ = 0 := by rw [hP, real_inner_smul_right, residual_inner_rot, mul_zero]
  have hPN : ε^2 * ‖P‖^2 = (‖y‖^2)⁻¹ := by
    rw [hP, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, residual_norm_rot]
    field_simp [hε.ne',hr.ne']
  have hPB : ‖B‖^2 = q^2 + ‖G‖^2 + 2 * ⟪P,G⟫_ℝ + ‖P‖^2 := by
    have H := (hf.basis s).sum_sq_inner_left B
    simp only [Fin.sum_univ_three, hbas₀, hbas₁, hbas₂] at H
    have hb' : b = G + P := by dsimp [G]; abel
    have hB : ‖B‖^2 = q^2 + ‖b‖^2 := by
      rw [residual_norm_plane]
      change ‖B‖^2 = ⟪B, framedTangent (speed γ t) c s⟫_ℝ^2 + (⟪B,e₁ s⟫_ℝ^2 + ⟪B,e₂ s⟫_ℝ^2)
      linear_combination -H
    rw [hB, hb', norm_add_sq_real, real_inner_comm G P]
    ring
  have hV : firstDrift L ε c e₁ e₂ X s z = V := rfl
  have hVd : fderiv ℝ (vortex w) y V =
      (fderiv ℝ (residualAmplitude w) y V +
        Complex.I * ((ε * w ‖y‖ * ⟪P,V⟫_ℝ : ℝ) : ℂ)) * E := by
    rw [residual_vortex_fderiv hw hy, hP, real_inner_smul_left]
    congr 4
    field_simp [hε.ne',hr.ne']
  have hVb : fderiv ℝ (residualAmplitude w) y V =
      -|Real.log ε| • fderiv ℝ (residualAmplitude w) y v +
        (2 : ℝ) • fderiv ℝ (residualAmplitude w) y b := by
    have hzero : fderiv ℝ (residualAmplitude w) y P = 0 := by
      rw [residualAmplitude_fderiv hw hy, hPy]; simp
    simp [V, G, hzero]
  have hVP : ⟪P,V⟫_ℝ = -|Real.log ε| * ⟪P,v⟫_ℝ + 2 * ⟪P,G⟫_ℝ := by
    rw [show V = -|Real.log ε| • v + (2:ℝ) • G from rfl, inner_add_right]
    simp [real_inner_smul_right]
  have hode : (deriv (deriv w) ‖y‖ + deriv w ‖y‖ / ‖y‖) + (1 - (w ‖y‖)^2) * w ‖y‖ =
      (‖y‖^2)⁻¹ * w ‖y‖ := by
    linear_combination (norm := ring) hw.ode ‖y‖ hr
  have hrad : Δ (residualAmplitude w) y + (1 - (w ‖y‖)^2) • residualAmplitude w y =
      (‖y‖^2)⁻¹ • residualAmplitude w y := by
    rw [residualAmplitude_laplacian hw hy, residualAmplitude]
    simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hode
  have heN : E ≠ 0 := residual_unit_ne hy
  unfold firstSource
  change _ = A x t / E * ((ε : ℂ) * (Complex.I *
    fderiv ℝ (vortex w) y (firstDrift L ε c e₁ e₂ X s z) -
      (deriv w ‖y‖ * ⟪k,y⟫_ℝ / ‖y‖^2 : ℝ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)) -
      ((ε^2 * (|Real.log ε| * (p + ⟪P,v⟫_ℝ) + ‖G‖^2 + q^2) : ℝ) : ℂ) * vortex w y -
      ((ε * deriv w ‖y‖ * (H⁻¹ - 1) * ⟪k,y⟫_ℝ / ‖y‖ : ℝ) : ℂ) * E)
  rw [hV, hVd, hVP, hVb, hPB, residual_vortex_value w hy,
    residualAmplitude_fderiv hw hy k, real_inner_comm y k]
  have hE : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I = (‖y‖ : ℂ) * E := by
    dsimp [E, residualUnit]
    field_simp [show (‖y‖ : ℂ) ≠ 0 by exact_mod_cast hr.ne']
  rw [hE]
  have hLap := eq_sub_of_add_eq hrad
  rw [hLap]
  simp only [Complex.real_smul, residualAmplitude, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_one]
  change _ = _ / E * _
  rw [div_mul_eq_mul_div, eq_div_iff heN, mul_assoc]
  apply congrArg (A x t * ·)
  have hc : (ε : ℂ)^2 * (‖P‖ : ℂ)^2 = ((‖y‖ : ℂ)^2)⁻¹ := by exact_mod_cast hPN
  rw [← hc]
  have hrC : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have heC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  change _ = _ - _ * (_ * E) - _
  push_cast
  field_simp [hrC,heC]
  ring_nf
  simp [Complex.I_sq]
  ring

end GPFilament
