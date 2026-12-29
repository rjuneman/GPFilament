/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftAxialRemainder
public import GPFilament.Linear.StaticLiftLogSlope
import GPFilament.Linear.LiftStaticLaplacianAlgebra
import GPFilament.Linear.LiftStaticResidual
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftStaticTimeJet

/-! # The pure axial phase derivative from the residual on a macroscopic circle -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- A derivative along a field depends only on the value of the field at the point. -/
private theorem along_eq_of_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Q → Q} {f : Q → E} {p : Q}
    (h : X p = Y p) : along X f p = along Y f p := congrArg (fderiv ℝ f p) h

set_option maxHeartbeats 800000 in
theorem exterior_axial_log_second {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {s : ℝ} {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hR : ‖y‖ < 8 * B.d / B.ε) :
    let V (u : ℝ) := B.V (B.point t u y) t
    let F (u : ℝ) := exteriorExponent B μ t (u,y)
    (iteratedDeriv 2 V s / V s).im =
      iteratedDeriv 2 (fun u ↦ B.Θ u y t) s +
        (iteratedDeriv 2 (fun u ↦ μ u y t) s + deriv F s ^ 2).im := by
  intro V F
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hV : V s ≠ 0 := by
    change B.V (B.point t s y) t ≠ 0
    rw [exterior_field_eq (p := (s,y)) H hr' hR]
    exact mul_ne_zero (norm_ne_zero_iff.mp ((hw.pos zero_lt_one).trans_le
      (lift_vortex_lower hw (H.scales.2.2.2.2.2.1.trans hr))).ne') (Complex.exp_ne_zero _)
  have he := (exterior_axial_derivatives H (s := s) hr' hR).2
  change iteratedDeriv 2 V s = _ at he
  rw [he,mul_comm (V s),mul_div_cancel_right₀ _ hV]
  let F₀ (u : ℝ) := μ u y t
  let Θ (u : ℝ) := B.Θ u y t
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hμ : ContDiff ℝ ∞ F₀ :=
    contDiffOn_univ.mp <| H.tubeSmooth.2.2.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun z _ ↦ ⟨⟨mem_univ z,hr',hR⟩,ht⟩)
  have hΘ : ContDiff ℝ ∞ Θ :=
    contDiffOn_univ.mp <| H.tubeSmooth.1.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun z _ ↦ ⟨⟨mem_univ z,mem_ball_zero_iff.mpr hR⟩,ht⟩)
  have hL : iteratedDeriv 2 (L ∘ Θ) s = L (iteratedDeriv 2 Θ s) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [L.iteratedFDeriv_comp_left hΘ.contDiffAt (by simp)]
    rfl
  have hF : F = F₀ + L ∘ Θ := rfl
  have h' : iteratedDeriv 2 F s = iteratedDeriv 2 F₀ s + L (iteratedDeriv 2 Θ s) := by
    rw [hF,iteratedDeriv_add (hμ.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
      ((L.contDiff.comp hΘ).contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))]
    change _ + iteratedDeriv 2 (L ∘ Θ) s = _
    rw [hL]
  rw [h']
  change (_ + Complex.I * ((iteratedDeriv 2 Θ s : ℝ) : ℂ) + _).im = _
  simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,zero_add]
  ring

set_option maxHeartbeats 800000 in
theorem macroscopic_laplacian_remainder {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t d : ℝ},
      IsLiftBackground w K P B μ t → B.d = d → d ∈ Ioc 0 (1 / 4) → B.ε ≤ 1 →
      ∀ s (y : ℝ²), ‖y‖ = B.R / 2 →
        let x := B.point t s y
        let p : Q := (s,y)
        ‖(Δ (B.V · t)) x - (inverseMetric B t p) ^ 2 • iteratedDeriv 2 (fun u ↦ B.V (B.point t u y) t) s‖ ≤
          C * (1 + d⁻¹ + d⁻¹ ^ 2) * B.ε ^ 2 := by
  obtain ⟨A,hA,hAB⟩ := exterior_normal_first_bound hw K P
  obtain ⟨D,hD,hDB⟩ := exterior_normal_second_bound hw K P
  obtain ⟨E,hE,hEB⟩ := exterior_tangentSquare_remainder_bound hw K P
  let C := 2 * D + max 0 K * A + E
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t d H hBd hd he s y hy x p
  let V := (B.V · t) ∘ uncurry (B.point t)
  let r := ‖y‖
  let g := inverseMetric B t p
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hε := H.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hyB : y ∈ ball (0 : ℝ²) B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by linarith))
  have hr : B.r₁ < r := by change B.r₁ < ‖y‖; rw [hy]; linarith only [H.scales.2.2.2.2.2.2.2.1,H.scales.2.2.2.2.2.1]
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr.le)
  have hd' : B.d ≤ 1 / 4 := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hp : ‖p.2‖ < Regional.radius B := (mem_ball_zero_iff.mp hyB).trans hR'
  have hf := Regional.slice_smooth Hs
  have hV : ContDiff ℝ ∞ V := hf.comp (Regional.point_smooth Hs)
  have hΔ : (Δ (B.V · t)) x = tubeLaplacian B t V p := tubeLaplacian_eq Hs hp hf
  have hT := tangentSquare_eq Hs hp.le (hV.contDiffAt (x := p))
  have hA' := along_axialDirection_two_eq ((hV.contDiffAt (x := p)).of_le (by simp))
  rw [hΔ]
  unfold tubeLaplacian
  rw [hT,hA']
  change ‖_ + (_ + _) - g ^ 2 • iteratedDeriv 2 (fun u ↦ V (u,y)) s‖ ≤ _
  rw [show (∑ i : Fin 2, along (vertical (en i)) (along (vertical (en i)) V) p) +
    along (curvatureDirection B t) V p +
    (g ^ 2 • iteratedDeriv 2 (fun u ↦ V (u,y)) s + tangentSquareRemainder B t V p) -
      g ^ 2 • iteratedDeriv 2 (fun u ↦ V (u,y)) s =
    (∑ i : Fin 2, along (vertical (en i)) (along (vertical (en i)) V) p) +
      along (curvatureDirection B t) V p + tangentSquareRemainder B t V p by abel]
  have hN (i : Fin 2) : ‖along (vertical (en i)) (along (vertical (en i)) V) p‖ ≤ D / r ^ 2 := by
    have hc := along_smooth (x := p) (X := vertical (en i)) contDiffAt_const hV.contDiffAt
    have hh := along_vertical_eq (g := fun s y ↦ along (vertical (en i)) V (s,y)) (p := p) (en i)
      (hc.differentiableAt (by simp))
    change along (vertical (en i)) (along (vertical (en i)) V) p = _ at hh
    rw [hh]
    have hEval (z : ℝ²) : along (vertical (en i)) V (s,z) =
        fderiv ℝ (fun z ↦ V (s,z)) z (en i) :=
      along_vertical_eq (g := fun s z ↦ V (s,z)) (p := (s,z)) _ (hV.differentiable (by simp) _)
    change ‖fderiv ℝ (fun z ↦ along (vertical (en i)) V (s,z)) y (en i)‖ ≤ _
    simp_rw [hEval]
    exact ((fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ V (s,z)) v (en i)) y).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hDB H hd₁ he s y hr hyB i) (norm_nonneg _)).trans_eq (by simp [r]))
  have hcurv : ‖along (curvatureDirection B t) V p‖ ≤ (A / r) * (2 * K * B.ε) := by
    let u := -(tubeMetric B t p)⁻¹ • tubeCurvature B t s
    have hh : along (curvatureDirection B t) V p = fderiv ℝ (fun z ↦ V (s,z)) y u := by
      rw [along_eq_of_direction (X := curvatureDirection B t) (Y := vertical u) (p := p) rfl]
      exact along_vertical_eq (g := fun s z ↦ V (s,z)) (p := p) u (hV.differentiable (by simp) p)
    have hmetric : (1 / 2 : ℝ) ≤ tubeMetric B t p := (Exterior.tubeFactor_bounds H.tube s hp.le).1
    have hi : (tubeMetric B t p)⁻¹ ≤ 2 :=
      (inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hmetric) (by norm_num)).2 hmetric |>.trans_eq (by norm_num)
    have hun : ‖u‖ ≤ 2 * K * B.ε := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr (tubeMetric_pos Hs hp.le))]
      exact (mul_le_mul hi (H.curvature s) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [hh]
    exact ((fderiv ℝ (fun z ↦ V (s,z)) y).le_opNorm u).trans
      (mul_le_mul (hAB H hd₁ he s y hr.le hyB) hun (norm_nonneg _) (by positivity))
  have hsum : ‖∑ i : Fin 2, along (vertical (en i)) (along (vertical (en i)) V) p‖ ≤ 2 * D / r ^ 2 :=
    (norm_sum_le ..).trans (by rw [Fin.sum_univ_two]; exact (add_le_add (hN 0) (hN 1)).trans_eq (by ring))
  have hB := ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans
    (add_le_add (add_le_add hsum hcurv) (hEB H hd' he s y hr hyB))
  refine hB.trans ?_
  have hkr : r⁻¹ = B.ε * d⁻¹ / 2 := by
    change ‖y‖⁻¹ = _
    rw [hy,FilamentData.R,hBd]
    field_simp [hd.1.ne',hε.ne']
    ring
  simp only [div_eq_mul_inv,← inv_pow,hkr]
  have hn : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.1.le
  have ha₀ : 0 ≤ A * K := mul_nonneg hA hK.le
  dsimp only [C]
  rw [max_eq_right hK.le]
  have h : D / 2 * d⁻¹ ^ 2 + A * K * d⁻¹ + E ≤
      (2 * D + K * A + E) * (1 + d⁻¹ + d⁻¹ ^ 2) := by
    nlinarith only [show 0 ≤ D * d⁻¹ by positivity,
      show 0 ≤ D * d⁻¹ ^ 2 by positivity,
      show 0 ≤ E * d⁻¹ by positivity,
      show 0 ≤ E * d⁻¹ ^ 2 by positivity,
      show 0 ≤ A * K * d⁻¹ ^ 2 by positivity,ha₀,hD]
  convert mul_le_mul_of_nonneg_right h (sq_nonneg B.ε) using 1; ring

set_option maxHeartbeats 800000 in
theorem axial_phase_second_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1 / 4)) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε →
        B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → K * B.ε * |Real.log B.ε| ≤ 1 →
          ∀ s (y : ℝ²), ‖y‖ ≤ B.R → |iteratedDeriv 2 (fun u ↦ B.Θ u y t) s| ≤ C := by
  obtain ⟨A,hA,hAB⟩ := exterior_normal_log_bound hw K P
  obtain ⟨D,hD,hDB⟩ := macroscopic_laplacian_remainder hw K P
  obtain ⟨m,hm,hlower⟩ := Regional.lower_V_off_core hw
  let k := max 0 K
  let Q₀ := k * (4 * (P.factorial : ℝ) * Real.exp 1)
  let M := Q₀ + 4
  let g₀ := 2 * k
  let H₀ := M + (M + 4 * k) ^ 2
  let R₀ := D * (1 + d⁻¹ + d⁻¹ ^ 2)
  let N := m⁻¹ + (Q₀ + 9) * (d⁻¹ / 2) +
    9 * k * (2 * k * (M + k * A) * (d⁻¹ / 2) + 2 * A * (d⁻¹ / 2) ^ 2)
  let C₀ := (3 * k / 2) ^ 2 * (g₀ ^ 2 * H₀ + R₀ * m⁻¹ + N)
  let C := C₀ + 4 * k
  have hd₀ := hd.1
  refine ⟨C,by dsimp only [C,C₀,H₀,g₀,R₀,N,M,Q₀,k]; positivity,?_⟩
  intro B μ t H hBd he hcε hmod hsmall s y hy
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hk : k = K := max_eq_right hK.le
  have hε := H.scales.2.2.2.1
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hR₁ : B.r₁ ≤ B.R / 2 := by linarith only [H.scales.2.2.2.2.2.2.2.1,H.scales.2.2.2.2.2.1]
  have hB (z : ℝ²) (hz : ‖z‖ = B.R / 2) :
      |iteratedDeriv 2 (fun u ↦ B.Θ u z t) s| ≤ C₀ := by
    let x := B.point t s z
    let p : Q := (s,z)
    let r := ‖z‖
    let V := B.V x t
    let G (u : ℝ) := exteriorExponent B μ t (u,z)
    let b := iteratedDeriv 2 (fun u ↦ B.Θ u z t) s
    let W := iteratedDeriv 2 (fun u ↦ B.V (B.point t u z) t) s
    let g := inverseMetric B t p
    have hr : B.r₁ < r := by change B.r₁ < ‖z‖; rw [hz]; linarith only [H.scales.2.2.2.2.2.2.2.1,H.scales.2.2.2.2.2.1]
    have hr₁ := H.scales.2.2.2.2.2.1.trans hr.le
    have hr₀ := zero_lt_one.trans_le hr₁
    have hzB : z ∈ ball (0 : ℝ²) B.R := mem_ball_zero_iff.mpr (hz.trans_lt (by linarith))
    have hzR := (mem_ball_zero_iff.mp hzB).le
    have hp : ‖p.2‖ < Regional.radius B := (mem_ball_zero_iff.mp hzB).trans hR'
    have hV : m ≤ ‖V‖ := by
      have hh : B.r₁ ≤ B.dist t x := by unfold x; rw [Regional.dist_point Hs _ hp]; exact hr.le
      exact hlower Hs hmod _ hh
    have hV₀ := hm.trans_le hV
    have hg := inverseMetric_bound H (p := p) hp.le
    have hI : r⁻¹ = B.ε * (d⁻¹ / 2) := by
      change ‖z‖⁻¹ = _
      rw [hz,FilamentData.R,hBd]
      field_simp [hd₀.ne',hε.ne']
      ring
    let L := (Δ (B.V · t)) x - g ^ 2 • W
    let e := (iteratedDeriv 2 (fun u ↦ μ u z t) s + deriv G s ^ 2).im
    have he' : (W / V).im = b + e :=
      exterior_axial_log_second hw H hr.le (gram_scaled_radius H hd₁ hzR).2
    have hL : ‖L‖ ≤ R₀ * B.ε ^ 2 := by
      exact hDB H hBd hd he s z hz
    have hL' : |(L / V).im| ≤ (R₀ * m⁻¹) * B.ε ^ 2 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_div]
      calc
        _ ≤ (R₀ * B.ε ^ 2) / m := div_le_div₀ (by dsimp only [R₀]; positivity) hL hm hV
        _ = _ := by ring
    have heB : |e| ≤ H₀ := by
      refine (Complex.abs_im_le_norm _).trans ((norm_add_le ..).trans ?_)
      rw [norm_pow]
      have hμ : ‖iteratedDeriv 2 (fun u ↦ μ u z t) s‖ ≤ M / r := by
        simpa only [M,Q₀,hk] using modulus_axial_le H hd₁ he s hr.le hzR (k := 2) (by decide)
      have hG : ‖deriv G s‖ ≤ M + 4 * k := by
        simpa only [M,Q₀,hk] using exterior_exponent_axial_bound H hd' he s hr.le hzR
      exact add_le_add (hμ.trans (div_le_self (by dsimp only [M,Q₀,k]; positivity) hr₁))
        (pow_le_pow_left₀ (norm_nonneg _) hG 2)
    have hlap : ((Δ (B.V · t)) x / V).im = g ^ 2 * b + (g ^ 2 * e + (L / V).im) := by
      have hL₀ : (Δ (B.V · t)) x = g ^ 2 • W + L := by unfold L; abel
      rw [hL₀,add_div,Complex.real_smul,mul_div_assoc,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,he']
      ring
    have hbnd : |g ^ 2 * e + (L / V).im| ≤ (g₀ ^ 2 * H₀ + R₀ * m⁻¹) * B.ε ^ 2 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      have hh := pow_le_pow_left₀ hg.1.le hg.2.1 2
      have h₀ := mul_le_mul hh heB (abs_nonneg _) (sq_nonneg _)
      exact (add_le_add h₀ hL').trans_eq (by dsimp only [g₀]; rw [hk]; ring)
    have hlog := (hAB H hd₁ he s z hr.le hzB).1
    have hμa := exterior_axial_log_re hw H hd₁ he s hr.le hzR
    have hμa' : |(deriv (fun u ↦ B.V (B.point t u z) t) s / V).re| ≤ M / r := by
      simpa only [M,Q₀,hk] using hμa
    have hReal := real_log_slope_bound H (p := p) hp.le (show 0 ≤ A / r ^ 2 by positivity)
      (show 0 ≤ M / r by dsimp only [M,Q₀,k]; positivity) hlog hμa' (B.Y x t)
    have hY := material_velocity_bound H hd₁ s hzB
    let NY := fderiv ℝ (B.V · t) x (B.Y x t)
    have hNrm : |(NY / V).re| ≤ (9 * k *
        (2 * k * (M + k * A) * (d⁻¹ / 2) + 2 * A * (d⁻¹ / 2) ^ 2)) * B.ε := by
      refine hReal.trans ((mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq ?_)
      change (2*K*B.ε*(M/r+K*(A/r^2)*r)+2*(A/r^2))*(9*K/B.ε) = _
      rw [mul_assoc K,show A/r^2*r = A/r by field_simp [hr₀.ne']]
      simp only [div_eq_mul_inv,← inv_pow,hI,hk]
      field_simp [hε.ne']
    have hm' : |(derivWithin (μ s z) (Icc 0 B.T) t).re| ≤ (Q₀ + 9) * (d⁻¹ / 2) * B.ε := by
      refine ((Complex.abs_re_le_norm _).trans (modulus_time_le H hd₁ he s hr.le hzR)).trans_eq ?_
      change _ / r = _
      rw [div_eq_mul_inv,hI]
      dsimp only [Q₀]
      rw [hk]
      ring
    have hout := material_field_log_re hw H s hr.le hzB
    change ((derivWithin (B.V x) (Icc 0 B.T) t + NY) / V).re = _ at hout
    rw [add_div,Complex.add_re] at hout
    have htime : |(derivWithin (B.V x) (Icc 0 B.T) t / V).re| ≤ (N - m⁻¹) * B.ε := by
      rw [show (derivWithin (B.V x) (Icc 0 B.T) t / V).re =
        (derivWithin (μ s z) (Icc 0 B.T) t).re - (NY / V).re from eq_sub_of_add_eq hout]
      exact ((abs_sub ..).trans (add_le_add hm' hNrm)).trans_eq (by unfold N; ring)
    have hε₁₀ : B.ε ^ 10 ≤ B.ε ^ 2 :=
      pow_le_pow_of_le_one hε.le he (by decide)
    have hNR : B.ε ^ 10 / ‖V‖ +
      B.c * |(derivWithin (B.V x) (Icc 0 B.T) t / V).re| ≤ N * B.ε ^ 2 := by
      have h₀ : B.ε ^ 10 / ‖V‖ ≤ B.ε ^ 2 / m := div_le_div₀ (by positivity) hε₁₀ hm hV
      have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
      have h₁ := mul_le_mul hcε htime (abs_nonneg _) hε.le
      exact (add_le_add h₀ h₁).trans_eq (by ring)
    change |b| ≤ C₀
    exact axialPhase_anchor_from_laplacian H (norm_ne_zero_iff.mp hV₀.ne') hg.1
      (by dsimp only [k]; rw [max_eq_right hK.le]; exact hg.2.2) hlap hbnd hNR
  have hC₁ (z : ℝ²) (hz : B.r₁ ≤ ‖z‖) (hz' : ‖z‖ ≤ B.R) :
      |iteratedDeriv 2 (fun u ↦ B.Θ u z t) s| ≤ C₀ + 3 * K :=
    axialPhase_second_from_circle H hd' s hR₁ (by linarith) hz hz' hB
  rcases le_total B.r₁ ‖y‖ with hr | hr
  · exact (hC₁ y hr hy).trans (by dsimp only [C]; rw [hk]; linarith only [hK])
  · have hh (z : ℝ²) (hz : ‖z‖ = B.r₁) :
        |iteratedDeriv 2 (fun u ↦ B.Θ u z t) s| ≤ C₀ + 3 * K := hC₁ z hz.ge (hz.trans_le (by linarith))
    exact (axialPhase_second_core H hsmall s hr hh).trans_eq (by dsimp only [C]; rw [hk]; ring)

set_option maxHeartbeats 800000 in
theorem exterior_tangent_second_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1 / 4)) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε →
        B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → K * B.ε * |Real.log B.ε| ≤ 1 →
          ∀ s (y : ℝ²), B.r₁ < ‖y‖ → y ∈ ball 0 B.R →
            let T := tangentDirection B t
            let V := (B.V · t) ∘ uncurry (B.point t)
            ‖along T (along T V) (s,y)‖ ≤ C * B.ε ^ 2 := by
  obtain ⟨A,hA,hAB⟩ := axial_phase_second_bound hw K P d hd
  obtain ⟨D,hD,hDB⟩ := exterior_tangentSquare_remainder_bound hw K P
  let k := max 0 K
  let M := k * (4 * (P.factorial : ℝ) * Real.exp 1) + 4
  let E := M + A + (M + 4 * k) ^ 2
  let C := (2 * k) ^ 2 * Real.exp M * E + D
  refine ⟨C,by dsimp only [C,E,M,k]; positivity,?_⟩
  intro B μ t H hBd he hc hmod hs s y hr hy T V
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hk : k = K := max_eq_right hK.le
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hε := H.scales.2.2.2.1
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr.le
  have hr₀ := zero_lt_one.trans_le hr₁
  have hyR := (mem_ball_zero_iff.mp hy).le
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hp := hyR.trans hR.le
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hR' := (gram_scaled_radius H hd₁ hyR).2
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)
  let W (u : ℝ) := V (u,y)
  let F (u : ℝ) := exteriorExponent B μ t (u,y)
  have h₂ : ‖iteratedDeriv 2 F s‖ ≤ M + A := by
    let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
    let Θ (u : ℝ) := B.Θ u y t
    let μ₀ (u : ℝ) := μ u y t
    have ht := H.scales.2.2.2.2.2.2.2.2
    have hμ : ContDiff ℝ ∞ μ₀ := contDiffOn_univ.mp <| H.tubeSmooth.2.2.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun z _ ↦ ⟨⟨mem_univ z,hr',hR'⟩,ht⟩)
    have hΘ : ContDiff ℝ ∞ Θ := contDiffOn_univ.mp <| H.tubeSmooth.1.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun z _ ↦ ⟨⟨mem_univ z,mem_ball_zero_iff.mpr hR'⟩,ht⟩)
    have hL : iteratedDeriv 2 (L ∘ Θ) s = L (iteratedDeriv 2 Θ s) := by
      simp only [iteratedDeriv_eq_iteratedFDeriv]
      rw [L.iteratedFDeriv_comp_left hΘ.contDiffAt (by simp)]
      rfl
    have hF : F = μ₀ + L ∘ Θ := rfl
    rw [hF,iteratedDeriv_add (hμ.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
      ((L.contDiff.comp hΘ).contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))]
    change ‖iteratedDeriv 2 μ₀ s + iteratedDeriv 2 (L ∘ Θ) s‖ ≤ _
    rw [hL]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · have hμB : ‖iteratedDeriv 2 μ₀ s‖ ≤ M / ‖y‖ := by
        simpa only [M,hk] using modulus_axial_le H hd₁ he s hr.le hyR (k := 2) (by decide)
      exact hμB.trans (div_le_self (by dsimp only [M,k]; positivity) hr₁)
    · change ‖Complex.I * ((iteratedDeriv 2 Θ s : ℝ) : ℂ)‖ ≤ A
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact hAB H hBd he hc hmod hs s y hyR
  have hF : ‖deriv F s‖ ≤ M + 4 * k := by
    simpa only [M,hk] using exterior_exponent_axial_bound H hd' he s hr.le hyR
  have hW : ‖iteratedDeriv 2 W s‖ ≤ Real.exp M * E := by
    have h := (exterior_axial_derivatives H (s := s) hr' hR').2
    change iteratedDeriv 2 W s = W s * (iteratedDeriv 2 F s + deriv F s ^ 2) at h
    rw [h,norm_mul]
    have hU : ‖W s‖ ≤ Real.exp M := (exterior_field_upper hw H hd₁ he s hr.le hyR).trans
      (Real.exp_le_exp.mpr (by dsimp only [M]; rw [hk]; linarith))
    refine mul_le_mul hU ((norm_add_le ..).trans (add_le_add h₂ ?_)) (norm_nonneg _) (Real.exp_pos _).le
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hF 2
  rw [tangentSquare_eq Hs (p := (s,y)) hp hV.contDiffAt,along_axialDirection_two_eq ((hV.contDiffAt (x := (s,y))).of_le (by simp))]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hg := inverseMetric_bound H (p := (s,y)) hp
  have hg' := pow_le_pow_left₀ hg.1.le hg.2.1 2
  exact (add_le_add (mul_le_mul hg' hW (norm_nonneg _) (sq_nonneg _))
    (hDB H hd' he s y hr hy)).trans_eq (by dsimp only [C]; rw [hk]; ring)

end GPFilament.StaticLift

end
