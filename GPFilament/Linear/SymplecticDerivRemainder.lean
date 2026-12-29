/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticDerivIntegral
import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.LiftStaticExteriorNormal
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # The mixed bound for the differentiated test paired with the projection remainder -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Filter
open scoped ContDiff InnerProductSpace Interval Topology

namespace GPFilament.SymplecticDeriv

open LiftStatic LiftSize TubePairing LiftTime Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def momentRateError (B : FilamentData) (t m : ℝ) (i : Fin 2) (u : ℝ³ → ℂ) (s : ℝ) : ℝ :=
  ∫ y in ball 0 B.R, ⟪testRate B t m i (s,y),u (B.point t s y)⟫_ℝ

theorem momentRateError_continuous {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (i : Fin 2) {u : ℝ³ → ℂ} (hu : Continuous u) :
    Continuous (momentRateError B t m i u) :=
  disc_continuous ((testRate_smooth H hm i).continuous.inner
    (hu.comp (Regional.point_smooth H.toIsRateBackground.toIsStaticBackground).continuous))

theorem testRate_zero {B : FilamentData} {t m : ℝ} (hR : 0 < B.R)
    (i : Fin 2) {p : Q} (hp : 15 / 64 * B.R < ‖p.2‖) : testRate B t m i p = 0 := by
  have he : test B t i =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp] with q hq
    exact test_zero hR i hq.le
  unfold testRate along
  rw [he.fderiv_eq, he.eq_of_nhds]
  simp

theorem error_pairing_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ t},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ →
      B.ε ≤ 1 / 4 → B.ε ≤ Real.exp (-1) →
      B.ε * (1 + |Real.log B.ε|) ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → (∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖) →
      ∀ i {u : ℝ³ → ℂ}, IsSobolevSmooth u →
        B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, (B.ε * momentRateError B t m i u s) ^ 2) ≤
          C * (B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨A,hA,hAB⟩ := testRate_bounds hw K P hm
  obtain ⟨d₁,hd₁,hpair⟩ := sourcePairing_bound hw K
  obtain ⟨D,hsize⟩ := pairing_envelopes
  let V₀ := Real.exp (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)
  let N := A * (1 + V₀)
  have hN : 0 ≤ N := by dsimp only [N,V₀]; positivity
  refine ⟨min (1 / 4) d₁,lt_min (by norm_num) hd₁,?_⟩
  intro d hd
  obtain ⟨J,hJ,e,he,hJb⟩ := hpair d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  let S := N * (3 + 4 * d * max D 0)
  have hS : 0 ≤ S := by dsimp only [S]; positivity [hd.1]
  refine ⟨(J * S) ^ 2,sq_nonneg _,e,he,?_⟩
  intro B μ t H hBd hε he₄ heL helog hcore hlower i u hu
  let Hs := H.toIsRateBackground.toIsStaticBackground
  let e (s : ℝ) := B.ε * momentRateError B t m i u s
  let a (s : ℝ) : ℝ² := e s • (EuclideanSpace.single (0 : Fin 2) 1 : ℝ²)
  let G (s : ℝ) (y : ℝ²) := (B.ε * e s) • testRate B t m i (s,y)
  let L := |Real.log B.ε|
  let r (ρ : ℝ) := ρ⁻¹
  have hd' : d ≤ 1 / 4 := hd.2.trans (min_le_left _ _)
  have hd'' : B.d ≤ 1 := hBd ▸ hd'.trans (by norm_num)
  have hd₀ := H.scales.2.2.2.2.1
  have he₀ := H.scales.2.2.2.1
  have he₁ : B.ε ≤ 1 := he₄.trans (by norm_num)
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hRB : B.R = 4 * d / B.ε := by rw [FilamentData.R,hBd]
  have hL : 1 ≤ L := log_ge_one he₀ heL
  have hlog := projection_log_radius he₀ he₄ hd.1 (hd'.trans (by norm_num))
  rw [← hRB] at hlog
  have hA' := hAB H (hBd ▸ hd') he₁ hcore hlower i
  have hV₀ : 0 ≤ V₀ := (Real.exp_pos _).le
  have hAN : A ≤ N := by dsimp only [N]; nlinarith only [mul_nonneg hA hV₀]
  have heC : Continuous e := (momentRateError_continuous H hm i hu.1.continuous).const_mul _
  have ha : Continuous a :=
    heC.smul continuous_const
  have haNorm (s : ℝ) : ‖a s‖ = |e s| := by simp [a,norm_smul,Real.norm_eq_abs]
  have hG : Continuous (fun p : Q ↦ G p.1 p.2) :=
    ((heC.comp continuous_fst).const_mul _).smul (testRate_smooth H hm i).continuous
  have hρ : ContinuousOn r (Icc 1 B.R) := continuousOn_id.inv₀
    (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hn (ρ : ℝ) (hr : ρ ∈ Icc 1 B.R) : 0 ≤ r ρ := inv_nonneg.mpr (zero_le_one.trans hr.1)
  have hg : HasSourceEnvelope B t G a (N * B.ε) (fun ρ ↦ (N * B.ε) * r ρ)
      (fun ρ ↦ (N * B.ε) * r ρ) := by
    refine ⟨by positivity,hG.continuousOn,hρ.const_mul _,hρ.const_mul _,
      fun ρ hr ↦ ⟨mul_nonneg (by positivity) (hn ρ hr),mul_nonneg (by positivity) (hn ρ hr)⟩,?_,?_⟩
    · intro s y hy
      have hy' : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
        linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
      have hW : (max 1 ‖y‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      have hh := (hA' (s,y) hy').trans ((mul_le_of_le_one_right hA hW).trans hAN)
      dsimp only [G]
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg he₀.le,haNorm]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
    · intro s y hy hyR
      have hOne : 1 ≤ ‖y‖ := by linarith only [hy,H.scales.2.2.2.2.2.1]
      have hpos := zero_lt_one.trans_le hOne
      by_cases hyr : ‖y‖ < B.R
      · have hb := hA' (s,y) (mem_ball_zero_iff.mpr hyr)
        rw [max_eq_right hOne] at hb
        have hV : ‖B.V (B.point t s y) t‖ ≤ V₀ :=
          exterior_field_upper hw H hd'' he₁ s (by linarith [H.scales.2.2.2.2.2.1]) hyR
        have hb' (v : ℂ) (hv : ‖v‖ ≤ V₀) :
            |⟪v,G s y⟫_ℝ| ≤ (N * B.ε) * r ‖y‖ * ‖a s‖ := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          dsimp only [G]
          rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg he₀.le,haNorm]
          calc
            _ ≤ V₀ * (B.ε * |e s| * (A * ‖y‖⁻¹)) :=
              mul_le_mul hv (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity) (Real.exp_pos _).le
            _ = (V₀ * A) * (B.ε * r ‖y‖ * |e s|) := by dsimp only [r]; ring
            _ ≤ N * (B.ε * r ‖y‖ * |e s|) :=
              mul_le_mul_of_nonneg_right (by dsimp only [N]; nlinarith only [hA]) (by positivity)
            _ = _ := by ring
        exact ⟨hb' _ (by simpa only [norm_mul,Complex.norm_I,one_mul] using hV),hb' _ hV⟩
      · have hzero : G s y = 0 := by
          have hr : 15 / 64 * B.R < ‖y‖ := by linarith only [le_of_not_gt hyr,LiftGeometry.radius_pos H.toIsMovingTube]
          dsimp only [G]
          rw [testRate_zero (t := t) (m := m) (LiftGeometry.radius_pos H.toIsMovingTube) i (p := (s,y)) hr,smul_zero]
        rw [hzero,inner_zero_right,inner_zero_right,abs_zero]
        exact ⟨by dsimp only [r]; positivity,by dsimp only [r]; positivity⟩
  have hmatch : sourcePairing B t G u = B.coeffSq a := by
    unfold sourcePairing FilamentData.coeffSq
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [haNorm,sq_abs]
    change (∫ y in ball (0 : ℝ²) B.R, ⟪G s y,u (B.point t s y)⟫_ℝ) = e s ^ 2
    simp only [G,real_inner_smul_left,integral_const_mul]
    change B.ε * e s * momentRateError B t m i u s = _
    dsimp only [e]
    ring
  have hb := hJb Hs hBd hε hu ha hg
  rw [hmatch] at hb
  have hXa := coeffSq_nonneg he₀.le H.scales.1.le a
  rw [abs_of_nonneg hXa] at hb
  have hscale := (pairing_size_calculus hR hρ hρ hn hn).2.1 (N * B.ε) (by positivity)
  rw [hscale.1,hscale.2] at hb
  obtain ⟨hp,_,_,hq,_,_,_⟩ := hsize hR
  have heSq : B.ε * √L ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_self_iff.mpr (Or.inr hL)) he₀.le).trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) he₀.le).trans helog)
  have hq' : B.ε * amplitudeSize B.R r ≤ 2 := by
    have hc : √(Real.log B.R) ≤ 2 * √L := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (Real.log_nonneg hR),mul_pow,Real.sq_sqrt (abs_nonneg _)]
      linarith only [hlog,abs_nonneg (Real.log B.ε)]
    exact (mul_le_mul_of_nonneg_left (hq.trans hc) he₀.le).trans (by linarith only [heSq])
  have hp' : B.ε * phaseSize B.R r ≤ 4 * d * max D 0 := by
    refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (zero_le_one.trans hR)))
      he₀.le).trans_eq ?_
    rw [hRB]
    field_simp [he₀.ne']
  have hsum : N * B.ε * √L + N * B.ε * amplitudeSize B.R r + N * B.ε * phaseSize B.R r ≤ S := by
    dsimp only [S]
    nlinarith only [mul_le_mul_of_nonneg_left heSq hN,mul_le_mul_of_nonneg_left hq' hN,
      mul_le_mul_of_nonneg_left hp' hN]
  let E := B.transverseEnergy t w u + B.farForm t u
  have hE : 0 ≤ E := add_nonneg (Regional.transverseEnergy_nonneg Hs u) (Regional.farForm_nonneg Hs u)
  have h := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hJ (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  have hC : B.coeffSq a ≤ (J * S) ^ 2 * E := by
    by_cases hz : B.coeffSq a = 0
    · rw [hz]; positivity
    have hb' : √(B.coeffSq a) ≤ J * S * √E := by
      apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hXa (Ne.symm hz)))
      rw [← pow_two,Real.sq_sqrt hXa]
      exact h.trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
    rwa [Real.sq_sqrt hXa,mul_pow,Real.sq_sqrt hE] at hsq
  change _ ≤ (J * S) ^ 2 * E
  refine le_trans (le_of_eq ?_) hC
  unfold FilamentData.coeffSq
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [haNorm,sq_abs]

end GPFilament.SymplecticDeriv

end
