/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakTest
public import GPFilament.Linear.LiftRateWeakDerivative
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftMeasure

/-! # The lower-order test term after weak axial transfer -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

set_option maxHeartbeats 650000 in
theorem weak_tangent_correction_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ m C, 0 < m ∧ 0 ≤ C ∧ ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      (∀ x, B.r₁ ≤ B.dist t x → m < ‖B.V x t‖) ∧
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ‖weakTangentCorrection B t m (s,y)‖ ≤ C*B.ε := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  obtain ⟨n,hn,hnB⟩ := Regional.lower_V_off_core hw
  let m := n/2
  let C := A/m
  have hm : 0 < m := half_pos hn
  refine ⟨m,C,hm,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hmod hpow
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hε := Ht.scales.2.2.2.1
  have hV (x : ℝ³) (hx : B.r₁ ≤ B.dist t x) : m < ‖B.V x t‖ :=
    (half_lt_self hn).trans_le (hnB Hs hmod x hx)
  refine ⟨hV,?_⟩
  intro s y hy
  let p : Q := (s,y)
  let V := (B.V · t) ∘ uncurry (B.point t)
  let F := (centeredField B p · t)
  let z := pointPhase B p t
  have hpR : ‖y‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hp' : y ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
  have hF : ContDiffAt ℝ ∞ F p := by
    let D : Set Q := univ ×ˢ ball 0 (8*B.d/B.ε)
    have h : ContDiffOn ℝ ∞ F D :=
      (centeredField_smooth Ht (p := p) hp').comp
        (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn (fun q hq ↦ ⟨hq,ht⟩)
    have hpD : p ∈ D := ⟨mem_univ _,hp'⟩
    exact (h p hpD).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hpD)
  have hVeq : V =ᶠ[𝓝 p] fun q ↦ z*F q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp')] with q hq
    exact centeredField_chart_eq Ht ht hq
  have hT : ‖along (tangentDirection B t) V p‖ ≤ A*B.ε := by
    have h := (along_const_mul_nhds (X := tangentDirection B t) hF hVeq).eq_of_nhds
    rw [h,norm_mul,show ‖z‖ = 1 from pointPhase_norm B p t,one_mul]
    exact (hAB H ht hBd he hc hl hs hmod hpow s y hy).2.1.value
  by_cases hb : B.cut ‖y‖ = 0
  · unfold weakTangentCorrection
    change ‖(B.cut ‖y‖:ℂ)*along (tangentDirection B t) V p*smoothReciprocal m (V p)‖ ≤ _
    rw [hb,Complex.ofReal_zero,zero_mul,zero_mul,norm_zero]
    exact mul_nonneg (div_nonneg hA hm.le) hε.le
  · have hv : m < ‖V p‖ := hV _ (by
      change B.r₁ ≤ B.dist t (B.point t s y)
      rw [Regional.dist_point Hs _ hpR]
      exact le_of_not_ge (fun hr ↦ hb (Regional.cut_zero Hs (norm_nonneg _) hr)))
    have hcut : ‖(B.cut ‖y‖:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Regional.cut_mem B _).1]
      exact (Regional.cut_mem B _).2
    have hi : ‖smoothReciprocal m (V p)‖ ≤ m⁻¹ := by
      rw [smoothReciprocal_eq hm hv.le,norm_inv]
      exact inv_anti₀ hm hv.le
    unfold weakTangentCorrection
    change ‖(B.cut ‖y‖:ℂ)*along (tangentDirection B t) V p * smoothReciprocal m (V p)‖ ≤ _
    rw [norm_mul,norm_mul]
    exact (mul_le_mul ((mul_le_mul hcut hT (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) hi (norm_nonneg _) (mul_nonneg hA hε.le)).trans_eq
      (by unfold C; simp only [div_eq_mul_inv]; ring)

/-- The area divided by the normal scale removes the inverse metric in the horizontal derivative. -/
def scaledWeakSource (B : FilamentData) (t : ℝ) (W : Q → ℂ) (p : Q) : ℂ :=
  (B.area t p.1 p.2/B.ε) • W p

/-- The lower-order source remaining when the horizontal derivative is transferred to the test. -/
def weakFluxCorrection (B : FilamentData) (t m : ℝ) (W : Q → ℂ) (b : ℝ → ℝ) (s : ℝ) (y : ℝ²) : ℂ :=
  (b s) • (star (weakTangentCorrection B t m (s,y))*scaledWeakSource B t W (s,y))

theorem weak_tangent_transfer_at {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) {p : Q} (hp : ‖p.2‖ < Regional.radius B)
    (hV : B.cut ‖p.2‖ ≠ 0 → m < ‖B.V (B.point t p.1 p.2) t‖)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) (W : Q → ℂ) :
    let T := tangentDirection B t
    let X := horizontal (B.e₁ · t) (B.e₂ · t)
    let U := u ∘ uncurry (B.point t)
    let V := (B.V · t) ∘ uncurry (B.point t)
    let Z := scaledWeakSource B t W p
    ⟪W p,along X U p⟫_ℝ = (1-B.cut ‖p.2‖)*⟪Z,along T U p⟫_ℝ+
      B.cut ‖p.2‖*⟪Z,V p*along T (weakQuotient B t m u) p⟫_ℝ+
        ⟪star (weakTangentCorrection B t m p)*Z,U p⟫_ℝ := by
  intro T X U V Z
  have hg (f : Q → ℂ) : along T f p = inverseMetric B t p • along X f p := by
    exact (fderiv ℝ f p).map_smul _ _
  have hε := H.scales.2.2.2.1
  have hA : B.area t p.1 p.2 ≠ 0 := (mul_pos (Regional.speed_pos H)
    (tubeMetric_pos H hp.le)).ne'
  have hscale : B.area t p.1 p.2/B.ε*inverseMetric B t p = 1 := by
    rw [← area_inverseMetric_eq B t p]
    field_simp [hA,hε.ne']
  have hU : ⟪W p,along X U p⟫_ℝ = ⟪Z,along T U p⟫_ℝ := by
    rw [hg]
    unfold Z scaledWeakSource
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,hscale,one_mul]
  have htest := weak_tangent_test_eq H hm (p := p) hp hV hu
  change along T U p = ((1-B.cut ‖p.2‖:ℝ):ℂ)*along T U p+
    (B.cut ‖p.2‖:ℂ)*V p*along T (weakQuotient B t m u) p+
    weakTangentCorrection B t m p*U p at htest
  have h₂ : ⟪Z,(B.cut ‖p.2‖:ℂ)*V p*along T (weakQuotient B t m u) p⟫_ℝ =
      B.cut ‖p.2‖*⟪Z,V p*along T (weakQuotient B t m u) p⟫_ℝ := by
    rw [mul_assoc,← Complex.real_smul,real_inner_smul_right]
  have h₃ : ⟪Z,weakTangentCorrection B t m p*U p⟫_ℝ =
      ⟪star (weakTangentCorrection B t m p)*Z,U p⟫_ℝ := by
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  calc
    _ = ⟪Z,along T U p⟫_ℝ := hU
    _ = ⟪Z,((1-B.cut ‖p.2‖:ℝ):ℂ)*along T U p+
        (B.cut ‖p.2‖:ℂ)*V p*along T (weakQuotient B t m u) p+
        weakTangentCorrection B t m p*U p⟫_ℝ := congrArg (fun z : ℂ ↦ ⟪Z,z⟫_ℝ) htest
    _ = _ := by
      rw [inner_add_right,inner_add_right,h₂,h₃,← Complex.real_smul,real_inner_smul_right]

end GPFilament.LiftRate

end
