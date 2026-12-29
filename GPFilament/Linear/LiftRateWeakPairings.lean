/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakEnvelope
public import GPFilament.Linear.LiftRateBasisPairings
import GPFilament.Linear.LiftStaticCombine
import GPFilament.Linear.LiftStaticPeriods
import GPFilament.Linear.LiftEnergy
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftTube
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Curve.FieldChart

/-! # The mixed and diagonal weak axial pairings -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The second coefficient derivative in the weighted chart rate. -/
def weakRateSource (B : FilamentData) (t : ℝ) (b : ℝ → ℝ²) (s : ℝ) (y : ℝ²) : ℂ :=
  -coefficientSource (weakAxialSource B t) (deriv b) s y

theorem coeff_coordinate_mass {B : FilamentData} (hε : 0 < B.ε) (hL : 0 ≤ B.L)
    {b : ℝ → ℝ²} (hb : Continuous b) (i : Fin 2) :
    B.ε⁻¹*(∫ s in (0:ℝ)..B.L, (b s i)^2) ≤ B.coeffSq b := by
  have h (s : ℝ) : (b s i)^2 ≤ ‖b s‖^2 := by
    rw [← sq_abs (b s i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (EuclideanSpace.abs_apply_le_norm _ _) 2
  unfold FilamentData.coeffSq
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hε.le)
  exact intervalIntegral.integral_mono_on hL
    ((((EuclideanSpace.proj i).continuous.comp hb).pow 2).intervalIntegrable (μ := volume) 0 B.L)
    ((hb.norm.pow 2).intervalIntegrable (μ := volume) 0 B.L) (fun s _ ↦ h s)

set_option maxHeartbeats 850000 in
theorem weak_rate_pairings {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ ε₀ → B.ε ≤ 1/4 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        let b (s : ℝ) := B.ε • deriv a s
        |sourcePairing B t (weakRateSource B t b) (B.lift t a)| ≤ C*energy B a ∧
          ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
            |sourcePairing B t (weakRateSource B t b) u| ≤ C*(B.auxEnergy t w u+energy B a) := by
  obtain ⟨ds,hds,hDual⟩ := inverse_radius_source_mixed hw K
  obtain ⟨P₀,hP₀,hDiag⟩ := inverse_radius_source_diagonal hw K P
  obtain ⟨E₀,hE⟩ := lift_energy hw K P
  let k := max 0 K
  let E := max 0 E₀
  have hE₀ : 0 ≤ E := le_max_left _ _
  refine ⟨min (1/4) ds,lt_min (by norm_num) hds,?_⟩
  intro d hd
  have hd₄ : d ∈ Ioc 0 (1/4) := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hd₁ : d ∈ Ioc 0 1 := ⟨hd.1,hd₄.2.trans (by norm_num)⟩
  obtain ⟨A,hA,hAB⟩ := weak_axial_source_bounds hw K P d hd₄
  obtain ⟨m,D,hm,hD,hDB⟩ := weak_tangent_correction_bound hw K P d hd₄
  obtain ⟨F,hF,f,hf,hFmix⟩ := hDual d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  obtain ⟨g,hg,hG⟩ := hE d hd₁
  let A₀ := (2*k+6*k^2)*A
  let L := A+D*A₀
  let C₀ := A₀^2*(6*Real.pi)
  let C := 2*((F+P₀)*L+2*k*(1+E)+C₀)
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀,k]; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨C,by dsimp only [C,k]; positivity,min f g,lt_min hf hg,?_⟩
  intro B μ H t ht hBd he he₄ hc hl hs hm' hpow a ha hp b
  let L₀ := B.longForm t (B.lift t a)
  let S (i : Fin 2) (s : ℝ) (y : ℝ²) := -(deriv b s i) • weakAxialSource B t i (s,y)
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hε := Ht.scales.2.2.2.1
  have he₁ := he₄.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hd' := hBd.trans_le hd₁.2
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hb : ContDiff ℝ ∞ b := (ha.deriv' (n := ∞)).const_smul _
  have hbp : Periodic b B.L := fun s ↦ congrArg (B.ε • ·) (FieldChart.periodic_deriv hp s)
  have hL' := (hG Ht hBd (he.trans (min_le_right _ _)) ha hp).2.2
  have hb₀ := Projections.coeffSq_nonneg hε.le Ht.scales.1.le b
  have ha₀ := Projections.coeffSq_nonneg hε.le Ht.scales.1.le a
  have hZ := (lift_contDiff_slice Ht.toIsMovingTube ht ha hp)
  have hLZ : L₀ ≤ E*energy B a := by
    have hl₀ : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hl
    have hcomp : |Real.log B.ε| * (B.coeffSq b+B.ε^2*B.coeffSq a) ≤ energy B a :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl₀ ha₀)) (abs_nonneg _)
    have hmass : 0 ≤ |Real.log B.ε| * (B.coeffSq b+B.ε^2*B.coeffSq a) := by positivity
    calc
      L₀ ≤ E₀*(|Real.log B.ε| * (B.coeffSq b+B.ε^2*B.coeffSq a)) :=
        hL'.trans_eq (mul_assoc ..)
      _ ≤ E*(|Real.log B.ε| * (B.coeffSq b+B.ε^2*B.coeffSq a)) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 E₀) hmass
      _ ≤ E*energy B a := mul_le_mul_of_nonneg_left hcomp hE₀
  obtain ⟨hV,hDB'⟩ := hDB H ht hBd he₁ hc hl hs hm' hpow
  have hV' (p : Q) (hR : ‖p.2‖ < Regional.radius B) (hc : B.cut ‖p.2‖ ≠ 0) :
      m < ‖B.V (B.point t p.1 p.2) t‖ := by
    apply hV
    rw [Regional.dist_point Hs _ hR]
    exact le_of_not_ge (fun hr ↦ hc (Regional.cut_zero Hs (norm_nonneg _) hr))
  have hVa (x : ℝ³) (hx : B.r₁ ≤ B.dist t x) := (hV x hx).le
  have hU (s : ℝ) (y : ℝ²) (hr : 2*B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) := upper_V_closed_tube hw Ht hd' hm' s y hr hy
  have hEach (i : Fin 2) : |sourcePairing B t (S i) (B.lift t a)| ≤ (P₀*L+2*k*E+C₀)*energy B a ∧
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
        |sourcePairing B t (S i) u| ≤ (F*L+2*k+C₀)*(B.auxEnergy t w u+energy B a) := by
    let W := weakAxialSource B t i
    let b₀ (s : ℝ) := b s i
    let Z := scaledWeakSource B t W
    let Q₀ := weakLowerSource B t m W b₀
    have hW := weakAxialSource_smooth H ht i
    let proj : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have hb' : ContDiff ℝ ∞ b₀ := proj.contDiff.comp hb
    have hbDeriv (s : ℝ) : deriv b₀ s = deriv b s i :=
      (proj.hasFDerivAt.comp_hasDerivAt s ((hb.differentiable (by simp) s).hasDerivAt)).deriv
    have hS : S i = fun s y ↦ -(deriv b₀ s) • W (s,y) :=
      funext fun s ↦ funext fun y ↦ by simp only [hbDeriv]; rfl
    have hp' : Periodic b₀ B.L := fun s ↦ congrArg (fun z : ℝ² ↦ z i) (hbp s)
    have hWp := weakAxialSource_periodic H ht i
    have hWs := weakAxialSource_zero Ht i
    have hsplit {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :=
      weak_source_pairing_split Hs hm hV' (by linarith : 15/16*B.R < B.R) hW hWp hWs hb' hp' hu
    have hBes (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 B.R) := hAB H ht hBd he₁ hc hl hs hm' hpow s y hy i
    obtain ⟨hWnorm,hQnorm⟩ := weak_lower_envelope H ht hm hA hD hW hBes hDB' hb.continuous i
    have hWnorm (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 B.R) : ‖Z (s,y)‖ ≤ A₀*(max 1 ‖y‖)⁻¹ := by
      unfold A₀
      rw [hk]
      exact hWnorm s y hy
    have hQnorm (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) : ‖Q₀ s y‖ ≤ (L*B.ε)*(max 1 ‖y‖)⁻¹*‖b s‖ := by
      unfold L A₀
      rw [hk]
      exact hQnorm s y hy
    have hZc : Continuous Z := (((tubeMetric_smooth Hs).continuous.const_mul (speed B.γ t)).div_const _).smul hW.continuous
    have hQc := weakLowerSource_continuousOn Hs hm hW hb'.continuous
    have hflux {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
        |weakFluxPairing B t m Z b₀ u| ≤ 2*k*B.longForm t u+C₀*energy B a := by
      have h := weak_flux_pairing_bound Hs hm hV' hVa hd' he₄ hl hu hZc hb'.continuous hA₀ hWnorm
      refine h.trans ?_
      have hmass := (coeff_coordinate_mass hε Ht.scales.1.le hb.continuous i)
      have hle : |Real.log B.ε| * (B.ε⁻¹*∫ s in (0:ℝ)..B.L, b₀ s^2) ≤ energy B a :=
        (mul_le_mul_of_nonneg_left hmass (abs_nonneg _)).trans (derivative_square_budget Hs a)
      rw [hk]
      refine add_le_add le_rfl ?_
      calc
        _ = C₀*(|Real.log B.ε| * (B.ε⁻¹*∫ s in (0:ℝ)..B.L, b₀ s^2)) := by unfold C₀; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hle hC₀
    constructor
    · have hq := hDiag Ht hd' he₄ hm' hl hQc hb.continuous ha hp (show 0 ≤ L*B.ε by positivity)
        (fun s y hy ↦ hQnorm s y (mem_ball_zero_iff.mp hy).le)
      have hq' := hq.trans (show _ ≤ (P₀*L)*energy B a from
        (by ring : P₀*(L*B.ε)*|Real.log B.ε| * √(B.coeffSq b)*√(B.coeffSq a) =
          (P₀*L)*(B.ε*|Real.log B.ε| * √(B.coeffSq a)*√(B.coeffSq b))).le.trans
          (mul_le_mul_of_nonneg_left (derivative_diagonal_budget Hs hl a) (mul_nonneg hP₀ hL)))
      have hf' := (hflux hZ).trans (add_le_add (mul_le_mul_of_nonneg_left hLZ (by positivity)) le_rfl)
      rw [hS,hsplit hZ]
      exact ((abs_add_le ..).trans (add_le_add hq' hf')).trans_eq (by ring)
    · intro u hu
      have hq := hFmix Hs hBd (he.trans (min_le_left _ _)) hd' he₁ hu hQc hb.continuous
        (show 0 ≤ L*B.ε by positivity) hQnorm hU
      have hscale : L*B.ε/B.ε = L := mul_div_cancel_right₀ _ hε.ne'
      rw [hscale] at hq
      have hq' := hq.trans (show _ ≤ (F*L)*(B.auxEnergy t w u+energy B a) from
        (by ring : F*L*√(B.coeffSq b)*√(B.transverseEnergy t w u+B.farForm t u) =
          (F*L)*(√(B.coeffSq b)*√(B.transverseEnergy t w u+B.farForm t u))).le.trans
          (mul_le_mul_of_nonneg_left (derivative_mixed_budget Hs hm hVa hl a hu.1) (mul_nonneg hF hL)))
      have hf' := (hflux hu.1).trans (add_le_add (mul_le_mul_of_nonneg_left (long_le_aux Hs u) (by positivity)) le_rfl)
      rw [hS,hsplit hu.1]
      refine ((abs_add_le ..).trans (add_le_add hq' hf')).trans ?_
      have hE := energy_nonneg Hs a
      have hV := Regional.auxEnergy_nonneg Hs u
      nlinarith only [mul_nonneg (show 0 ≤ 2*k by unfold k; positivity) hE,mul_nonneg hC₀ hV]
  have hsplit (u : ℝ³ → ℂ) (hu : Continuous u) :
      sourcePairing B t (weakRateSource B t b) u = sourcePairing B t (S 0) u+sourcePairing B t (S 1) u := by
    have hS (i : Fin 2) : ContinuousOn (uncurry (S i)) (univ ×ˢ closedBall 0 B.R) :=
      ((((EuclideanSpace.proj i).continuous.comp (hb.deriv' (n := ∞)).continuous).comp continuous_fst).neg.smul
        (weakAxialSource_smooth H ht i).continuous).continuousOn
    refine sourcePairing_congr_add (hS 0) (hS 1) hu (Regional.point_smooth Hs).continuous Ht.scales.1.le ?_
    intro s y hy
    unfold weakRateSource coefficientSource S
    rw [Fin.sum_univ_two,neg_add]
    simp only [neg_smul,Complex.real_smul]
  constructor
  · rw [hsplit _ hZ.continuous]
    refine ((abs_add_le ..).trans (add_le_add (hEach 0).1 (hEach 1).1)).trans ?_
    have hE' := energy_nonneg Hs a
    unfold C
    nlinarith only [mul_nonneg hE' (mul_nonneg hF hL),mul_nonneg hE' (show 0 ≤ 2*k by unfold k; positivity)]
  · intro u hu
    rw [hsplit u hu.1.continuous]
    refine ((abs_add_le ..).trans (add_le_add ((hEach 0).2 hu) ((hEach 1).2 hu))).trans ?_
    have hE' := add_nonneg (Regional.auxEnergy_nonneg Hs u) (energy_nonneg Hs a)
    unfold C
    nlinarith only [mul_nonneg hE' (mul_nonneg hP₀ hL),mul_nonneg hE' (mul_nonneg (show 0 ≤ 2*k by unfold k; positivity) hE₀)]

end GPFilament.LiftRate

end
