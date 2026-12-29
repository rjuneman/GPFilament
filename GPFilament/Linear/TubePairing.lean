/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Regional
import GPFilament.Linear.TubePairingDisc
import GPFilament.Linear.TubePairingShell
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.RegionalComparison
import GPFilament.Analysis.SobolevEmbedding

/-! # The pairing of a source with a field in the tube -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace GPFilament

open Regional DiscPhase TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem time_cauchy {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) {a E : ℝ → ℝ}
    (ha : Continuous a) (hE : IntervalIntegrable E volume 0 L) (hEn : ∀ s ∈ Icc 0 L, 0 ≤ E s) :
    IntervalIntegrable (fun s ↦ |a s| * √(E s)) volume 0 L ∧
      α*(∫ s in (0:ℝ)..L, |a s| * √(E s)) ≤ √(α*∫ s in (0:ℝ)..L, a s^2)*√(α*∫ s in (0:ℝ)..L, E s) := by
  let μ := volume.restrict (Ioc 0 L)
  have he : Integrable E μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hE
  have hs : AEStronglyMeasurable (fun s ↦ √(E s)) μ :=
    continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable
  have heq : (fun s ↦ (√(E s))^2) =ᵐ[μ] E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with s h using
      sq_sqrt (hEn s (Ioc_subset_Icc_self h))
  have hi := he.congr heq.symm
  have ha₂ : Integrable (fun s ↦ a s^2) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp ((ha.pow 2).intervalIntegrable _ _)
  have hia : Integrable (fun s ↦ |a s|^2) μ := by simpa only [sq_abs] using ha₂
  have hc := SobolevEmbedding.integral_mul_le_sqrt ha.aestronglyMeasurable hs ha₂ hi
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),integral_congr_ae heq] at hc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr
    (SobolevEmbedding.integrable_mul_of_sq ha.abs.aestronglyMeasurable hs hia hi),?_⟩
  simp only [intervalIntegral.integral_of_le hL,Real.sqrt_mul hα]
  exact (mul_le_mul_of_nonneg_left hc hα).trans_eq (by
    nth_rw 1 [← Real.sq_sqrt hα]
    ring)

private theorem lower_modulus {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1/4) : ε^(3/4:ℝ) ≤ 1/2 := by
  refine (Real.rpow_le_rpow_of_exponent_ge he (hε.trans (by norm_num)) (by norm_num : (1/2:ℝ) ≤ 3/4)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hε).trans_eq (by norm_num)

set_option maxHeartbeats 1300000 in
/-- L10, first part (in place of (8.69)): the pairing of a field with a source in the tube. In the core the source has the size `k|a(s)|`; outside it the phase and the amplitude of the source
have the sizes `p(r)|a(s)|` and `q(r)|a(s)|`. The derivative of the field along the filament enters only through the outer part of the tube. The constant `C` does not depend on `d`. -/
theorem tube_pairing {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ D, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
    IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h → ∀ {G : ℝ → ℝ² → ℂ} {a p q : ℝ → ℝ} {k : ℝ}, 0 ≤ k →
      ContinuousOn (fun z : ℝ × ℝ² ↦ G z.1 z.2) (univ ×ˢ Metric.closedBall 0 B.R) → Continuous a → ContinuousOn p (Icc 1 B.R) → ContinuousOn q (Icc 1 B.R) →
      (∀ r ∈ Icc 1 B.R, 0 ≤ p r ∧ 0 ≤ q r) → (∀ s y, ‖y‖ ≤ 2 * B.r₁ → ‖G s y‖ ≤ k * |a s|) →
      (∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R → |⟪Complex.I * B.V (B.point t s y) t, G s y⟫_ℝ| ≤ p ‖y‖ * |a s| ∧ |⟪B.V (B.point t s y) t, G s y⟫_ℝ| ≤ q ‖y‖ * |a s|) →
        |B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in Metric.ball (0 : ℝ²) B.R, ⟪G s y, h (B.point t s y)⟫_ℝ| ≤
          √(B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, a s ^ 2) * √(B.transverseEnergy t w h + B.farForm t h) *
            (D * k * √|Real.log B.ε| + C * √(∫ r in (1 : ℝ)..B.R, q r ^ 2 * r)
              + C * d ^ (-(1 / 3) : ℝ) * ((∫ r in (1 : ℝ)..B.R, p r * √(1 + Real.log (B.R / r)) * r) + √(∫ r in (1 : ℝ)..B.R, p r ^ 2 * r ^ 3))) := by
  obtain ⟨Cp,hCp,Cq,hCq,hDisc⟩ := disc_source_bounds hw
  obtain ⟨Cs,hCs,hShell⟩ := shell_mass_scaled hw K
  obtain ⟨Cm,hCm,hMul⟩ := transition_jets hw K
  obtain ⟨eM,heM,hSmall⟩ := eventually_log_small (M := Cm) (η := 1/2)
    (p := 7/8) (q := 0) (by norm_num) (by norm_num)
  obtain ⟨R₀,hR₀,hSplit⟩ := splitEnergy_integrable hw
  obtain ⟨dC,hdC,hCore⟩ := core_mass hw (K := K)
  let C := Cp*√(1+Cs)+Cq
  refine ⟨C,min dC 1,lt_min hdC zero_lt_one,?_⟩
  intro d hd
  obtain ⟨Cd,eC,heC,hMass⟩ := hCore d ⟨hd.1,hd.2.trans (min_le_left ..)⟩
  let D := coreSize K*√(max Cd 0)
  let eR := 4*d/(1+R₀)
  let ε₀ := min eC (min eM (min (1/4) eR))
  have heR : 0 < eR := div_pos (by positivity [hd.1]) (by positivity)
  refine ⟨D,ε₀,lt_min heC (lt_min heM (lt_min (by norm_num) heR)),?_⟩
  intro B t H hdB hε h hh G a p q k hk hG ha hp hq hpq hgcore hgout
  have he := (scales H).2.1
  have heC' : B.ε ≤ eC := hε.trans (min_le_left ..)
  have heM' : B.ε ≤ eM := hε.trans ((min_le_right ..).trans (min_le_left ..))
  have hε₄ : B.ε ≤ 1/4 := hε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have heR' : B.ε ≤ eR := hε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hεm := lower_modulus he hε₄
  have hεp : B.ε^(7/8:ℝ) ≤ 1 := Real.rpow_le_one he.le (hε₄.trans (by norm_num)) (by norm_num)
  have hsmall : Cm*B.ε^(7/8:ℝ) ≤ 1/2 := by
    have Hs := hSmall he heM'
    rw [Real.rpow_zero,mul_one] at Hs
    exact (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log B.ε)])).trans Hs
  have hM s (y : ℝ²) (h₁ : B.r₁ ≤ ‖y‖) (h₂ : ‖y‖ ≤ 2*B.r₁) :=
    (hMul H hεm hεp s h₁ h₂).1.trans hsmall
  have hr₁ := H.scales.2.2.2.2.2.1
  have hR := (scales H).2.2.2.1
  have h₈ := (scales H).2.2.2.2.2
  have hR₂ : 2 ≤ B.R := by linarith
  have hR₁ : 1 ≤ B.R := by linarith
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hL := H.scales.1.le
  let α := B.ε⁻¹
  have hα : 0 ≤ α := inv_nonneg.mpr he.le
  let z := B.reduced t w h
  let M (s : ℝ) := ∫ y in ball 0 (4*B.r₁), ‖z s y‖^2
  let SE (s : ℝ) := splitEnergy w B.R (z s)
  let SM (s : ℝ) := shellMass w B.R (z s)
  let E := B.transverseEnergy t w h + B.farForm t h
  have hE : 0 ≤ E := add_nonneg (transverseEnergy_nonneg H h) (farForm_nonneg H h)
  have hR₀' : R₀ ≤ B.R := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+R₀)).mp heR'
    rw [FilamentData.R,hdB,le_div_iff₀ he]
    linarith
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hεm hh.1
  have hiSE : IntervalIntegrable SE volume 0 B.L := by
    simpa only [splitEnergy_agree hR (hZZ _)] using hSplit hR₀' hZ _ hL
  have hSE : ∀ s ∈ Icc 0 B.L, 0 ≤ SE s := fun s _ ↦ splitEnergy_nonneg w (z s) hR.le
  have hSM : ∀ s ∈ Icc 0 B.L, 0 ≤ SM s := fun s _ ↦ shellMass_nonneg w B.R (z s)
  have hMnon : ∀ s ∈ Icc 0 B.L, 0 ≤ M s := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hiSM,hSMbound⟩ := hShell hd.1 H hdB hεm hh hiSE
  have hSEbound : α*(∫ s in (0:ℝ)..B.L, SE s) ≤ E := by
    change inEnergy B t w h ≤ E
    unfold E
    rw [transverseEnergy_eq]
    linarith [outEnergy_nonneg B t h,farForm_nonneg H h]
  have hdPow : 1 ≤ d ^ (-(2/3):ℝ) := by
    rw [← Real.rpow_zero d]
    exact Real.rpow_le_rpow_of_exponent_ge hd.1 (hd.2.trans (min_le_right ..)) (by norm_num)
  have hSbound : α*(∫ s in (0:ℝ)..B.L, SE s+SM s) ≤ (1+Cs)*d^(-(2/3):ℝ)*E := by
    rw [intervalIntegral.integral_add hiSE hiSM,mul_add]
    have h := mul_le_mul_of_nonneg_right hdPow hE
    calc
      _ ≤ d^(-(2/3):ℝ)*E + Cs*d^(-(2/3):ℝ)*E :=
        add_le_add (hSEbound.trans (by simpa only [one_mul] using h)) hSMbound
      _ = _ := by ring
  have hMbound : α*(∫ s in (0:ℝ)..B.L, M s) ≤ max Cd 0* |Real.log B.ε| * E :=
    (hMass H hdB heC' hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cd 0) (abs_nonneg _)) hE)
  have nested {r : ℝ} {F : ℝ × ℝ² → ℝ} (hF : ContinuousOn F (Icc 0 B.L ×ˢ closedBall 0 r)) :
      IntervalIntegrable (fun s ↦ ∫ y in ball 0 r, F (s,y)) volume 0 B.L :=
    intervalIntegrable_nested measurableSet_ball ((hF.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  have hiM : IntervalIntegrable M volume 0 B.L :=
    nested ((reduced_smooth H hw hεm hh.1).continuousOn.norm.pow 2 |>.mono
      (fun p hp ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.2)
        (by linarith : 4*B.r₁ < radius B))⟩))
  let F (u : ℝ × ℝ²) := ⟪G u.1 u.2,h (B.point t u.1 u.2)⟫_ℝ
  have hF : ContinuousOn F (univ ×ˢ closedBall 0 B.R) :=
    hG.inner (hh.1.continuous.comp (point_smooth H).continuous).continuousOn
  have hiF := nested (hF.mono (prod_mono (subset_univ _) Subset.rfl))
  have hiFa := nested (hF.abs.mono (prod_mono (subset_univ _) Subset.rfl))
  let P := phaseSize B.R p
  let Q := amplitudeSize B.R q
  let A := √(α*∫ s in (0:ℝ)..B.L, a s^2)
  have hP : 0 ≤ P := phaseSize_nonneg hR₁ fun r hr ↦ (hpq r hr).1
  have hQ : 0 ≤ Q := amplitudeSize_nonneg _ _
  let m (s : ℝ) := |a s| * √(M s)
  let b (s : ℝ) := |a s| * √(SE s)
  let c (s : ℝ) := |a s| * √(SE s+SM s)
  obtain ⟨him,hm⟩ := time_cauchy hL hα ha hiM hMnon
  obtain ⟨hib,hb⟩ := time_cauchy hL hα ha hiSE hSE
  obtain ⟨hic,hc⟩ := time_cauchy hL hα ha (hiSE.add hiSM) (fun s hs ↦ add_nonneg (hSE s hs) (hSM s hs))
  have hs (s : ℝ) : (∫ y in ball 0 B.R, |F (s,y)|) ≤ coreSize K*k*m s + Cq*Q*b s + Cp*P*c s := by
    have hGs : ContinuousOn (G s) (closedBall 0 B.R) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun _ hy ↦ ⟨mem_univ _,hy⟩)
    have hD := hDisc hR₂ hp hq hpq isOpen_ball (closedBall_subset_ball hRR)
      ((contDiff_slice_reduced H hw hεm hh.1 s).of_le (by simp))
    refine (slice_source H hw hεm hh.1 hM s hk hGs hp hq hpq (hgcore s) (hgout s)).trans ?_
    calc
      _ ≤ coreSize K*k*m s + |a s| * (Cp*P*√(SE s+SM s) + Cq*Q*√(SE s)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hD (abs_nonneg (a s))) _
      _ = _ := by dsimp only [m,b,c]; ring
  have hAbs : |∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, F (s,y)| ≤
      ∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, |F (s,y)| := by
    refine (intervalIntegral.abs_integral_le_integral_abs
      (f := fun s ↦ ∫ y in ball 0 B.R, F (s,y)) (μ := volume) hL).trans ?_
    exact intervalIntegral.integral_mono_on hL hiF.abs hiFa (fun s _ ↦ by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (ball (0:ℝ²) B.R)) (fun y ↦ F (s,y)))
  have hInt : (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, |F (s,y)|) ≤
      (coreSize K*k)*(∫ s in (0:ℝ)..B.L, m s) + (Cq*Q)*(∫ s in (0:ℝ)..B.L, b s) +
        (Cp*P)*(∫ s in (0:ℝ)..B.L, c s) := by
    have hi₁ := him.const_mul (coreSize K*k)
    have hi₂ := hib.const_mul (Cq*Q)
    have hi₃ := hic.const_mul (Cp*P)
    have h := intervalIntegral.integral_mono_on hL hiFa ((hi₁.add hi₂).add hi₃) (fun s _ ↦ hs s)
    rwa [intervalIntegral.integral_add (hi₁.add hi₂) hi₃,intervalIntegral.integral_add hi₁ hi₂,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hdp : √(d^(-(2/3):ℝ)) = d^(-(1/3):ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hd.1.le]
    congr 1
    norm_num
  have hm' : α*(∫ s in (0:ℝ)..B.L, m s) ≤ A*(√(max Cd 0)*√|Real.log B.ε| * √E) := by
    refine hm.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hMbound).trans_eq ?_) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (mul_nonneg (le_max_right ..) (abs_nonneg _)),Real.sqrt_mul (le_max_right ..)]
  have hb' : α*(∫ s in (0:ℝ)..B.L, b s) ≤ A*√E :=
    hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSEbound) (Real.sqrt_nonneg _))
  have hc' : α*(∫ s in (0:ℝ)..B.L, c s) ≤ A*(√(1+Cs)*d^(-(1/3):ℝ)*√E) := by
    refine hc.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hSbound).trans_eq ?_) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (by positivity : 0 ≤ (1+Cs)*d^(-(2/3):ℝ)),Real.sqrt_mul (by positivity : 0 ≤ 1+Cs),hdp]
  have hdThird : 0 ≤ d^(-(1/3):ℝ) := Real.rpow_nonneg hd.1.le _
  have hCQ : Cq ≤ C := le_add_of_nonneg_left (by positivity)
  have hCP : Cp*√(1+Cs) ≤ C := le_add_of_nonneg_right hCq
  change |α*(∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, F (s,y))| ≤
    A*√E*(D*k*√|Real.log B.ε|+C*Q+C*d^(-(1/3):ℝ)*P)
  rw [abs_mul,abs_of_nonneg hα]
  refine (mul_le_mul_of_nonneg_left (hAbs.trans hInt) hα).trans ?_
  calc
    _ = coreSize K*k*(α*∫ s in (0:ℝ)..B.L, m s) + Cq*Q*(α*∫ s in (0:ℝ)..B.L, b s) +
        Cp*P*(α*∫ s in (0:ℝ)..B.L, c s) := by ring
    _ ≤ coreSize K*k*(A*(√(max Cd 0)*√|Real.log B.ε| * √E)) +
        Cq*Q*(A*√E) + Cp*P*(A*(√(1+Cs)*d^(-(1/3):ℝ)*√E)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm' (mul_nonneg (coreSize_nonneg K) hk))
        (mul_le_mul_of_nonneg_left hb' (mul_nonneg hCq hQ))) (mul_le_mul_of_nonneg_left hc' (mul_nonneg hCp hP))
    _ = A*√E*(D*k*√|Real.log B.ε|+Cq*Q+(Cp*√(1+Cs))*d^(-(1/3):ℝ)*P) := by dsimp only [D]; ring
    _ ≤ _ := by gcongr

end GPFilament
