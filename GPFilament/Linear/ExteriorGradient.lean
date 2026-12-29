/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorExtension

/-! # The gradient of the constant-preserving extension -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric EuclideanSpace
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {K L ρ lam r : ℝ} {c e₁ e₂ : ℝ → ℝ³} {F : ℝ³ → ℝ}

theorem normalRead_bound {e₁ e₂ w : ℝ³} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) :
    ‖(!₂[⟪w,e₁⟫_ℝ,⟪w,e₂⟫_ℝ] : ℝ²)‖ ≤ 2*‖w‖ := by
  have H (e : ℝ³) (he : ‖e‖ = 1) : ⟪w,e⟫_ℝ ^ 2 ≤ ‖w‖^2 := by
    have H := abs_real_inner_le_norm w e
    rw [he,mul_one] at H
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith [H e₁ h₁,H e₂ h₂,sq_nonneg ‖w‖]

theorem ambientGrad_bound (h : IsControlledTube K L ρ lam c e₁ e₂)
    {s : ℝ} {z : ℝ²} (hz : ‖z‖ < ρ) {G : ℝ³ → ℝ} {g : ℝ → ℝ² → ℝ}
    (hG : DifferentiableAt ℝ G (tubePoint c e₁ e₂ s z))
    (hg : ∀ᶠ p in 𝓝 (s,z), G (tubePoint c e₁ e₂ p.1 p.2) = g p.1 p.2) :
    ‖fderiv ℝ G (tubePoint c e₁ e₂ s z)‖ ≤
      (2/lam)*‖deriv (g · z) s‖ + (2+2*max K 0)*‖fderiv ℝ (g s) z‖ := by
  let D := fderiv ℝ (g s) z
  let V := ‖deriv (g · z) s‖
  let B := tubeFactor lam c e₁ e₂ s z
  let τ := framedTangent lam c s
  have hB := (tubeFactor_bounds h s hz.le).1
  have hh : 0 < B := by linarith
  have hL : 0 < lam := h.framed.pos
  have h2 : 0 ≤ 2/lam := by positivity
  let C := (2/lam)*V+(2+2*max K 0)*‖D‖
  apply ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ C by dsimp [C,V]; positivity)
  intro w
  let y : ℝ² := !₂[⟪w,e₁ s⟫_ℝ,⟪w,e₂ s⟫_ℝ]
  let α := (lam*B)⁻¹ * ⟪w,τ⟫_ℝ
  have hy : ‖y‖ ≤ 2*‖w‖ := normalRead_bound
    ((h.framed.orthonormal s).norm_eq_one 0) ((h.framed.orthonormal s).norm_eq_one 1)
  have hα : |α| ≤ (2/lam)*‖w‖ := by
    have hn : |⟪w,τ⟫_ℝ| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans_eq
      (by rw [show ‖τ‖ = 1 from h.framed.norm_tangent s,mul_one])
    have hi : (lam*B)⁻¹ ≤ 2/lam := by
      rw [mul_inv,div_eq_mul_inv,mul_comm (lam⁻¹) (B⁻¹)]
      have hInv : B⁻¹ ≤ 2 := by
        simpa using (inv_le_inv₀ hh (by norm_num : (0:ℝ) < 1/2)).mpr hB
      exact mul_le_mul_of_nonneg_right hInv (inv_nonneg.mpr hL.le)
    rw [show α = (lam*B)⁻¹ * ⟪w,τ⟫_ℝ from rfl,abs_mul,abs_of_pos (inv_pos.mpr (mul_pos hL hh))]
    exact mul_le_mul hi hn (abs_nonneg _) h2
  have hhor : ‖horizontalDeriv e₁ e₂ g s z‖ ≤ V + max K 0*lam*‖D‖ := by
    unfold horizontalDeriv angularDeriv
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    change ‖frameConnection e₁ e₂ s • D (quarterTurn z)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    have hn := D.le_opNorm (quarterTurn z)
    rw [norm_quarterTurn] at hn
    calc
      _ ≤ |frameConnection e₁ e₂ s| *(‖D‖*‖z‖) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = (|frameConnection e₁ e₂ s| *‖z‖)*‖D‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (connection_mul_norm_le h s hz.le) (norm_nonneg _)
  rw [fderiv_tube h.framed hh hG hg w]
  change ‖α • horizontalDeriv e₁ e₂ g s z + D y‖ ≤ C * ‖w‖
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ ((2/lam)*‖w‖)*(V+max K 0*lam*‖D‖) + ‖D‖*(2*‖w‖) :=
      add_le_add (mul_le_mul hα hhor (norm_nonneg _) (mul_nonneg h2 (norm_nonneg _)))
        ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
    _ = _ := by
      dsimp [C]
      field_simp [hL.ne']
      ring

def annularGrad (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (r s : ℝ) (z : ℝ²) : ℝ :=
  (annulus r (2*r)).indicator (pullGrad c e₁ e₂ F s) z

def annularOsc (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (r s : ℝ) (z : ℝ²) : ℝ :=
  (annulus r (2*r)).indicator (fun z ↦ ‖pull c e₁ e₂ F s z - tubeMean c e₁ e₂ F r s‖) z

theorem extendPull_slice_bound (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ)
    {A : ℝ} (hcut : ∀ z, ‖fderiv ℝ (transition r) z‖ ≤ A/r)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ < 2*r) :
    ‖deriv (extendPull c e₁ e₂ F r · z) s‖ ≤
        ‖deriv (tubeMean c e₁ e₂ F r) s‖ + tubeSpeedBound K*lam*annularGrad c e₁ e₂ F r s z ∧
    ‖fderiv ℝ (extendPull c e₁ e₂ F r s) z‖ ≤
        (A/r)*annularOsc c e₁ e₂ F r s z + annularGrad c e₁ e₂ F r s z := by
  let m := tubeMean c e₁ e₂ F r
  let g := pull c e₁ e₂ F
  let T := transition r
  let ext := extendPull c e₁ e₂ F r
  have hM := (tubeMean_C1_bound h hF hr hρ).1.differentiable (by simp) s |>.hasDerivAt
  by_cases hh : r < ‖z‖
  · have hza : z ∈ annulus r (2*r) := ⟨hh,hz⟩
    have hz' : z ∈ annulus (r/2) ρ := ⟨(half_lt_self hr).trans hh,hz.trans hρ⟩
    have hg := pull_smooth h hF
    have hp : (s,z) ∈ (univ ×ˢ annulus (r/2) ρ) := ⟨mem_univ _,hz'⟩
    have hgd := ((hg.contDiffAt ((isOpen_univ.prod (isOpen_annulus _ _)).mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have ht : HasDerivAt (fun q : ℝ ↦ (q,z)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    have hDs := (hgd.comp_hasDerivAt s ht).differentiableAt.hasDerivAt
    have hDy := (hgd.comp z (hasFDerivAt_prodMk_right s z)).differentiableAt.hasFDerivAt
    have hθs : ‖deriv (ext · z) s‖ ≤ ‖deriv m s‖ + tubeSpeedBound K*lam*pullGrad c e₁ e₂ F s z := by
      have hEq : (fun t ↦ ext t z) =ᶠ[𝓝 s] (fun t ↦ m t + T z*(g t z-m t)) :=
        Eventually.of_forall fun t ↦ ite_eq_left hh
      have hE := (hM.add ((hDs.sub hM).const_mul (T z))).congr_of_eventuallyEq hEq
      rw [hE.deriv]
      change ‖deriv m s+T z*(deriv (g · z) s-deriv m s)‖ ≤ _
      rw [show deriv m s+T z*(deriv (g · z) s-deriv m s) =
        (1-T z)*deriv m s+T z*deriv (g · z) s by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,Real.norm_of_nonneg (by linarith [(transition_bounds r z).2] : 0 ≤ 1-T z)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(transition_bounds r z).1])
      · rw [norm_mul,Real.norm_of_nonneg (transition_bounds r z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (transition_bounds r z).2).trans (pull_deriv_s h hF s hz')
    have hθy : ‖fderiv ℝ (ext s) z‖ ≤ (A/r)*‖g s z-m s‖+pullGrad c e₁ e₂ F s z := by
      have hc := (((transition_smooth r).differentiable (by simp) z).hasFDerivAt.mul
        (hDy.sub (hasFDerivAt_const (m s) z))).const_add (m s)
      have hd := hc.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hh] with y hy
        exact (ite_eq_left hy : ext s y = _))
      have hEq : fderiv ℝ (ext s) z = _ := hd.fderiv
      rw [hEq]
      change ‖T z • (fderiv ℝ (g s) z-0) + (g s z-m s) • fderiv ℝ T z‖ ≤ _
      rw [sub_zero,add_comm]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hcut z) (norm_nonneg _)
      · rw [norm_smul,Real.norm_of_nonneg (transition_bounds r z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (transition_bounds r z).2).trans (pull_normal_norm h hF s hz')
    simpa only [annularGrad,annularOsc,indicator_of_mem hza] using And.intro hθs hθy
  · have hza : z ∉ annulus r (2*r) := fun hza ↦ hh hza.1
    have hEq : (fun t ↦ ext t z) = m := funext fun t ↦ ite_eq_right hh
    have hn : ‖z‖ < 5*r/4 := lt_of_le_of_lt (not_lt.mp hh) (by linarith)
    have hDe : HasFDerivAt (ext s) (0 : ℝ² →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (𝕜 := ℝ) (m s) z).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn] with y hy
        exact extendPull_eq_mean hr hy.le)
    have hDe' : fderiv ℝ (ext s) z = 0 := hDe.fderiv
    rw [hEq,hDe']
    simp [m,annularGrad,annularOsc,indicator_of_notMem hza]

theorem exteriorExtension_point_bound (K : ℝ) :
    ∃ C ≥ 0, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, ∀ h : IsControlledTube K L ρ lam c e₁ e₂,
      ∀ {r : ℝ}, 0 < r → ∀ (hρ : 2*r < ρ) {F : ℝ³ → ℝ},
      ContDiffOn ℝ 1 F {x | r/2 < axisDist c x} →
      ∀ s, ∀ {z : ℝ²}, ‖z‖ < 2*r →
        ‖fderiv ℝ (exteriorExtension h F r hρ) (tubePoint c e₁ e₂ s z)‖^2 ≤
          C*(annularEnergy c e₁ e₂ F r s/r^2 + annularGrad c e₁ e₂ F r s z ^2 +
            annularOsc c e₁ e₂ F r s z ^2/r^2) := by
  obtain ⟨A,hA,hAB⟩ := transition_deriv_bound
  let B := tubeSpeedBound K
  let Q := 2+2*max K 0
  let C := 12*B^2/angularSpan + 3*(2*B+Q)^2 + 3*(Q*A)^2
  have hB := tubeSpeedBound_nonneg K
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity [angularSpan_pos]
  refine ⟨C,hC,fun {L ρ lam} {c e₁ e₂} h {r} hr hρ {F} hF s {z} hz ↦ ?_⟩
  let G := exteriorExtension h F r hρ
  let g := extendPull c e₁ e₂ F r
  let m := tubeMean c e₁ e₂ F r
  let x := tubePoint c e₁ e₂ s z
  let E := annularEnergy c e₁ e₂ F r s
  let P := annularGrad c e₁ e₂ F r s z
  let R := annularOsc c e₁ e₂ F r s z
  let t := (2/lam)*‖deriv m s‖
  have h₀ : 0 ≤ E := annularEnergy_nonneg _ _
  have hP : 0 ≤ P := by
    by_cases hz : z ∈ annulus r (2*r) <;> simp [P,annularGrad,hz,pullGrad]
  have hR : 0 ≤ R := by
    by_cases hz : z ∈ annulus r (2*r) <;> simp [R,annularOsc,hz]
  have hL : 0 < lam := h.framed.pos
  have hG := (exteriorExtension_smooth h hF hr hρ).differentiable (by simp) x
  have he : ∀ᶠ p : ℝ × ℝ² in 𝓝 (s,z), G (tubePoint c e₁ e₂ p.1 p.2) = g p.1 p.2 := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds (hz.trans hρ)] with p hp
    exact exteriorExtension_in_chart h hr hρ p.1 hp
  have hD := ambientGrad_bound h (hz.trans hρ) hG he
  obtain ⟨hS,hZ⟩ := extendPull_slice_bound h hF hr hρ (hAB hr) s hz
  have hGrad : ‖fderiv ℝ G x‖ ≤ t + (2*B+Q)*P + (Q*A/r)*R := by
    refine hD.trans ?_
    change (2/lam)*‖deriv (g · z) s‖ + Q*‖fderiv ℝ (g s) z‖ ≤ _
    refine (add_le_add (mul_le_mul_of_nonneg_left hS (by positivity))
      (mul_le_mul_of_nonneg_left hZ hQ)).trans_eq ?_
    dsimp [t,B,P,R,m]
    field_simp [hL.ne']
    ring
  have hDb := (tubeMean_C1_bound h hF hr hρ).2 s
  have ht : t^2 ≤ (4*B^2/angularSpan)*(E/r^2) := by
    have H := mul_le_mul_of_nonneg_left hDb (sq_nonneg (2/lam))
    change (2/lam)^2 * (deriv m s)^2 ≤ (2/lam)^2 * ((B*lam)^2/(angularSpan*r^2)*E) at H
    have htEq : t^2 = (2/lam)^2 * (deriv m s)^2 := by
      change ((2/lam)*‖deriv m s‖)^2 = _
      rw [mul_pow,Real.norm_eq_abs,sq_abs]
    rw [htEq]
    exact H.trans_eq (by field_simp [hL.ne',hr.ne',angularSpan_pos.ne']; ring)
  have h₁ : 12*B^2/angularSpan ≤ C := by dsimp [C]; linarith [sq_nonneg (2*B+Q),sq_nonneg (Q*A)]
  have h₂ : 3*(2*B+Q)^2 ≤ C := by
    dsimp [C]; linarith [show 0 ≤ 12*B^2/angularSpan by positivity [angularSpan_pos],sq_nonneg (Q*A)]
  have h₃ : 3*(Q*A)^2 ≤ C := by
    dsimp [C]; linarith [show 0 ≤ 12*B^2/angularSpan by positivity [angularSpan_pos],sq_nonneg (2*B+Q)]
  have hSq (v w q : ℝ) : (v+w+q)^2 ≤ 3*(v^2+w^2+q^2) := by
    nlinarith [sq_nonneg (v-w),sq_nonneg (w-q),sq_nonneg (q-v)]
  change ‖fderiv ℝ G x‖^2 ≤ C*(E/r^2+P^2+R^2/r^2)
  calc
    _ ≤ (t+(2*B+Q)*P+(Q*A/r)*R)^2 := pow_le_pow_left₀ (norm_nonneg _) hGrad 2
    _ ≤ 3*(t^2+((2*B+Q)*P)^2+((Q*A/r)*R)^2) := hSq _ _ _
    _ ≤ 3*((4*B^2/angularSpan)*(E/r^2)+((2*B+Q)*P)^2+((Q*A/r)*R)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left ht _) _) (by norm_num)
    _ = (12*B^2/angularSpan)*(E/r^2)+3*(2*B+Q)^2*P^2+3*(Q*A)^2*(R^2/r^2) := by ring
    _ ≤ _ := by
      rw [mul_add,mul_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) (mul_le_mul_of_nonneg_right h₃ (by positivity))

end GPFilament.Exterior
