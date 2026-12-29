/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTubeDensity

/-! # Assembling the pointwise regional error estimates -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior PhaseForm Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
theorem tube_point_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) → B.ε ≤ B.ε^(3/4:ℝ) →
      C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
      ∀ s {y : ℝ²}, ‖y‖ < B.R →
        let x := B.point t s y
        let z := B.reduced t w h s
        |tubeWeight B t s y*(splitDensity B t h x-tangentialDensity B t h s y)-referenceDensity B w z y| ≤
          C*B.ε^(3/4:ℝ)*coreErrorDensity B z y +
            (C*(B.d+B.ε^(3/4:ℝ))+6*τ)*phaseErrorDensity w z y +
            C*B.ε^(7/8:ℝ)*tangentialDensity B t h s y +
            C*B.c*defectPotentialDensity w z y + (C/τ)*B.c^2*‖h x‖^2 := by
  obtain ⟨Cr,hCr,hRaw⟩ := raw_core_comparison hw K
  obtain ⟨Cp,hCp,hPhase⟩ := phase_reference_jet hw K
  obtain ⟨Cf,hCf,hFlux⟩ := flux_reference_bound hw K
  let C := 100*(1+Cr+Cp+Cf+|K|+K^2*(1+Cf))
  have hC : 0 < C := by dsimp [C]; positivity
  have hCrC : Cr ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
  have hCpC : Cp ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
  have hCfC : Cf ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
  refine ⟨C,hC,?_⟩
  intro B t H hε hpow hpow' hsmall h hh τ hτ hτ₁ s y hy
  let x := B.point t s y
  let z := B.reduced t w h s
  let q := planarQuotient w z
  let u := ψ B t h x
  let a := B.cut ‖y‖
  let J := tubeWeight B t s y
  let e := B.ε^(3/4:ℝ)
  let δ := B.ε^(7/8:ℝ)
  let D := coreErrorDensity B z y
  let P := phaseErrorDensity w z y
  let Vp := defectPotentialDensity w z y
  let M := (closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
  let A := fderiv ℝ h x
  let F := fderiv ℝ (ψ B t h) x
  let T₀ := ‖A (B.tangent t s)‖^2
  let T₁ := ‖V B t x‖^2*‖F (B.tangent t s)‖^2
  let T := tangentialDensity B t h s y
  have hK := (scales H).1
  have hd := H.scales.2.2.2.2.1
  have he : 0 ≤ e := Real.rpow_nonneg (scales H).2.1.le _
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hδ₁ : δ ≤ 1 := hpow.trans (hε.trans (by norm_num))
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  have hy' := hy.trans hRR
  have hJ := tubeFactor_bounds H.tube s hy'.le
  change (1/2:ℝ) ≤ J ∧ J ≤ 3/2 at hJ
  have hJ₀ : 0 ≤ J := (by norm_num : (0:ℝ) ≤ 1/2).trans hJ.1
  have hJ' : |J-1| ≤ 4*K*B.d := by
    have hMetric := tube_metric_error H s y
    have hb := mul_le_mul_of_nonneg_left hy.le (show 0 ≤ K*B.ε by positivity [(scales H).2.1.le])
    exact hMetric.trans (hb.trans_eq (by unfold FilamentData.R; field_simp [(scales H).2.1.ne']))
  have hJcore (hyc : ‖y‖ ≤ 2*B.r₁) : |J-1| ≤ 2*K^2*e := by
    have hMetric := tube_metric_error H s y
    have hb := mul_le_mul_of_nonneg_left hyc (show 0 ≤ K*B.ε by positivity [(scales H).2.1.le])
    have hc := mul_le_mul_of_nonneg_left H.scales.2.2.2.2.2.2.1 (show 0 ≤ 2*K*B.ε by positivity [(scales H).2.1.le])
    exact hMetric.trans (hb.trans (by nlinarith only [hc,mul_le_mul_of_nonneg_left hpow' (sq_nonneg K)]))
  have ha := cut_mem B ‖y‖
  have ha₀ : 0 ≤ a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  have ha₂ : 0 ≤ 1-a := sub_nonneg.mpr ha₁
  have ha₃ : 1-a ≤ 1 := by linarith
  have hM : 0 ≤ M := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hD : 0 ≤ D := by
    unfold D coreErrorDensity
    exact add_nonneg (mul_nonneg ha₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hM
  have hP : 0 ≤ P := indicator_nonneg (fun _ _ ↦ by unfold planarGradSq; positivity) _
  have hVp : 0 ≤ Vp := indicator_nonneg (fun _ _ ↦ by positivity) _
  have hT : T = (1-a)*T₀+a*T₁ := rfl
  have hT₀ : 0 ≤ T₀ := sq_nonneg _
  have hT₁ : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  let C₀ := 2*Cr+6*K^2
  have hRaw' :
      |J*((1-a)*(raw B t h x-T₀))-(1-a)*planarFormDensity w z y| ≤
        C₀*e*D + 2*Cr*δ*((1-a)*T₀) := by
    by_cases hr : 2*B.r₁ < ‖y‖
    · rw [show a = 1 from cut_one H hr.le]
      simp only [sub_self,zero_mul,mul_zero,abs_zero,add_zero]
      exact mul_nonneg (mul_nonneg (show 0 ≤ C₀ by dsimp [C₀]; positivity) he) hD
    have hr₂ := le_of_not_gt hr
    have hM' : M = ‖z y‖^2 := indicator_of_mem (mem_closedBall_zero_iff.mpr hr₂) _
    have hRawB := hRaw H hε ((mul_le_mul_of_nonneg_right hCrC hδ).trans hsmall) hh s hr₂
    change |raw B t h x-T₀-planarFormDensity w z y| ≤ _ at hRawB
    let G := planarGradSq z y
    have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hw₁ : 0 ≤ w ‖y‖ ∧ w ‖y‖ ≤ 1 := by
      by_cases hy₀ : y = 0
      · simp [hy₀,hw.apply_zero]
      · exact ⟨(hw.pos (norm_pos_iff.mpr hy₀)).le,(hw.lt_one (norm_pos_iff.mpr hy₀)).le⟩
    have hV : ‖vortex w y‖ ≤ 1 := by rw [hw.norm_vortex]; exact hw₁.2
    have hI : ⟪vortex w y,z y⟫_ℝ^2 ≤ ‖z y‖^2 := by
      have hInner : |⟪vortex w y,z y⟫_ℝ| ≤ ‖z y‖ :=
        (abs_real_inner_le_norm (vortex w y) (z y)).trans
          (mul_le_of_le_one_left (norm_nonneg (z y)) hV)
      have h := pow_le_pow_left₀ (abs_nonneg _) hInner 2
      simpa only [sq_abs] using h
    have hrb : |planarFormDensity w z y| ≤ G+3*‖z y‖^2 := by
      unfold planarFormDensity
      refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
      have hw₂ := pow_le_one₀ hw₁.1 hw₁.2 (n := 2)
      simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw₂),
        abs_of_nonneg (sq_nonneg ‖z y‖),abs_of_nonneg (sq_nonneg ⟪vortex w y,z y⟫_ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
      change |G|+(1-w ‖y‖^2)*‖z y‖^2+2*⟪vortex w y,z y⟫_ℝ^2 ≤ _
      rw [abs_of_nonneg hG]
      nlinarith only [hI,mul_nonneg (sq_nonneg (w ‖y‖)) (sq_nonneg ‖z y‖)]
    have heq : J*((1-a)*(raw B t h x-T₀))-(1-a)*planarFormDensity w z y =
        J*(1-a)*(raw B t h x-T₀-planarFormDensity w z y) +
          (J-1)*(1-a)*planarFormDensity w z y := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg ha₂,abs_of_nonneg hJ₀]
    change |raw B t h x-T₀-planarFormDensity w z y| ≤ Cr*δ*(T₀+G+‖z y‖^2) at hRawB
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hJ.2 ha₂) hRawB (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right (hJcore hr₂) ha₂) hrb (abs_nonneg _) (by positivity)
    have hD' : D = (1-a)*G + M := rfl
    rw [hD']
    rw [hM'] at *
    have hW : (1-a)*‖z y‖^2 ≤ ‖z y‖^2 := mul_le_of_le_one_left (sq_nonneg _) ha₃
    dsimp only [C₀]
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hW (mul_nonneg hCr.le hδ),
      mul_le_mul_of_nonneg_left hW (mul_nonneg (sq_nonneg K) he),mul_le_mul_of_nonneg_left hpow
        (mul_nonneg hCr.le (add_nonneg (mul_nonneg ha₂ hG) (sq_nonneg ‖z y‖))),
      mul_nonneg (mul_nonneg hCr.le hδ)
        (add_nonneg (mul_nonneg ha₂ hT₀) (add_nonneg (mul_nonneg ha₂ hG) (mul_nonneg ha₂ (sq_nonneg ‖z y‖)))) ,
      mul_nonneg (mul_nonneg (sq_nonneg K) he) (mul_nonneg ha₂ hG)]
  have hPhase' :
      |J*(a*(phase B t h x-T₁))-a*planarPhaseDensity w q y| ≤
        (6*Cp+Cp+6*Cp)*e*D +
          (2*(Cp+8)*e+24*K*B.d+6*τ)*P +
          2*δ*(a*T₁)+32 * |K| * B.c*Vp+(2*K^2/τ)*B.c^2*‖h x‖^2 := by
    by_cases hr : B.r₁ < ‖y‖
    · have hδC := (mul_le_mul_of_nonneg_right hCpC hδ).trans hsmall
      obtain ⟨hQu,hAmp,hCmp⟩ := hPhase H hε hpow hδC hh s hr hy'
      have hy₀ := (scales H).2.2.1.trans hr
      have hy₁ := H.scales.2.2.2.2.2.1.trans hr.le
      have hP' : P = normalPhaseEnergy
        (fun j ↦ fderiv ℝ q y (EuclideanSpace.single j 1)) (q y) := by
        unfold P phaseErrorDensity
        rw [indicator_of_mem (fun hy ↦ hy₁.not_gt (mem_ball_zero_iff.mp hy))]
        change planarGradSq q y + (q y).im^2 = _
        simp only [normalPhaseEnergy,planarGradSq,Fin.sum_univ_two]
      have hQ : |planarPhaseDensity w q y| ≤ 6*P := by
        rw [planarPhaseDensity_normal,hP']
        exact (abs_normalPhase_le (hw.pos hy₀).le (hw.lt_one hy₀).le
          (by norm_num : (0:ℝ) ≤ 2) (angularCoefficient_bound hy₁) _ _).trans_eq (by norm_num)
      have hIm : (q y).im^2 ≤ P := by
        rw [hP']
        unfold normalPhaseEnergy
        exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hAmp' : u.im^2 ≤ 2*P+Cp*δ*M := hAmp.trans (by linarith only [hIm])
      have hρ := (point_modulus_error H hw hε s hy' hr.le).1
      have hρ₂ : ‖V B t x‖^2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hρ 2).trans_eq (by norm_num)
      have hDefect := eDefect_tube_bound H hw hε h s hr.le hy' hQu
      have hs := sDefect_young H hw hε h s hr.le hy' hτ
      have hL := phase_long_error H h s hy' hr.le
      have heq := phase_sub_long_eq H h s y
      let Ln := 2*‖V B t x‖^2*phaseDrift B.c (V B t) (B.Y · t) x (B.tangent t s)*(F (B.tangent t s)).re*u.im
      let Sd := ‖V B t x‖^2*(B.sDefect t x*(u.re*u.im))
      let Ed := ‖V B t x‖^2*(B.eDefect t x*‖u‖^2)
      let P₀ := planarPhaseDensity w q y
      let Pu := normalPhase ‖V B t x‖ (tubeDrift B t s y) (normalJet B t h s y) u
      change phase B t h x-T₁ = Pu-Ln-Sd+Ed at heq
      have hcmp : |Pu-P₀| ≤ Cp*e*P+Cp*δ*M := by
        have hP'' : P = planarGradSq q y+(q y).im^2 := by rw [hP']; simp [planarGradSq,Fin.sum_univ_two,normalPhaseEnergy]
        rw [hP'']
        exact hCmp
      have hSd : |Sd| ≤ τ*u.im^2 + K^2/τ*B.c^2*‖h x‖^2 := by
        unfold Sd
        rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        exact hs
      have hEd : |Ed| ≤ 16*K*B.c*Vp := by
        unfold Ed
        rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        exact hDefect
      have hLn : |Ln| ≤ δ*T₁+δ*(4*(2*P+Cp*δ*M)) := by
        have hamp : ‖V B t x‖^2*u.im^2 ≤ 4*(2*P+Cp*δ*M) :=
          mul_le_mul hρ₂ hAmp' (sq_nonneg _) (by norm_num)
        exact hL.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hamp) hδ).trans_eq (by ring))
      have heq' : J*(a*(phase B t h x-T₁))-a*P₀ =
        J*a*(Pu-P₀+(-Ln-Sd+Ed)) + (J-1)*a*P₀ := by rw [heq]; ring
      rw [heq']
      have hJbound : 0 ≤ J*a := mul_nonneg hJ₀ ha₀
      have hJbound' : J*a ≤ 2 := (mul_le_of_le_one_right hJ₀ ha₁).trans (hJ.2.trans (by norm_num))
      have ht_bound : |J*a*(Pu-P₀+(-Ln-Sd+Ed))| ≤
        2*(Cp*e*P+Cp*δ*M)+2*δ*(a*T₁)+2*δ*(4*(2*P+Cp*δ*M))+
          2*(τ*u.im^2+K^2/τ*B.c^2*‖h x‖^2)+2*(16*K*B.c*Vp) := by
        rw [abs_mul,abs_of_nonneg hJbound]
        refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl
          ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)))) hJbound).trans ?_
        rw [abs_neg]
        have hA := mul_le_mul hJbound' hcmp (abs_nonneg _) (by norm_num)
        have hB := mul_le_mul_of_nonneg_left hLn hJbound
        have hT : J*(a*(δ*T₁)) ≤ 2*δ*(a*T₁) := by
          calc
            _ = J*(δ*(a*T₁)) := by ring
            _ ≤ 2*(δ*(a*T₁)) := mul_le_mul_of_nonneg_right (hJ.2.trans (by norm_num : (3/2:ℝ) ≤ 2))
              (mul_nonneg hδ (mul_nonneg ha₀ hT₁))
            _ = _ := by ring
        have hL := mul_le_mul_of_nonneg_right hJbound' (show 0 ≤ δ*(4*(2*P+Cp*δ*M)) by positivity)
        have hS := mul_le_mul hJbound' hSd (abs_nonneg _) (by norm_num)
        have hE := mul_le_mul hJbound' hEd (abs_nonneg _) (by norm_num)
        nlinarith only [hA,hB,hT,hL,hS,hE]
      have hMetric : |(J-1)*a*P₀| ≤ 24*K*B.d*P := by
        rw [abs_mul,abs_mul,abs_of_nonneg ha₀,mul_assoc]
        calc
          _ ≤ (4*K*B.d)*(1*(6*P)) := mul_le_mul hJ'
            (mul_le_mul ha₁ hQ (abs_nonneg _) zero_le_one) (by positivity) (by positivity)
          _ = 24*K*B.d*P := by ring
      refine ((abs_add_le _ _).trans (add_le_add ht_bound hMetric)).trans ?_
      have hτ' := mul_le_mul_of_nonneg_left hAmp' hτ.le
      have hMδ : 0 ≤ Cp*δ*M := by positivity
      have hM' : M ≤ D := le_add_of_nonneg_left (mul_nonneg ha₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hδe : δ ≤ e := hpow
      have hMassBound : Cp*δ*M ≤ Cp*e*D :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδe hCp.le) hM' hM (by positivity)
      have hMassError : 2*Cp*δ*M+8*Cp*δ^2*M+2*Cp*τ*δ*M ≤ (6*Cp+Cp+6*Cp)*e*D := by
        nlinarith only [hMassBound,mul_le_of_le_one_left hMδ hδ₁,mul_le_of_le_one_left hMδ hτ₁,
          show 0 ≤ Cp*e*D by positivity]
      have hPhaseError : (2*Cp*e+16*δ+4*τ+24*K*B.d)*P ≤
          (2*(Cp+8)*e+24*K*B.d+6*τ)*P := by
        nlinarith only [mul_le_mul_of_nonneg_right hδe hP,mul_nonneg hτ.le hP]
      rw [abs_of_pos hK,show 2*K^2/τ = 2*(K^2/τ) by ring]
      nlinarith only [hτ',hMassError,hPhaseError]
    · have ha' : a = 0 := cut_zero H (norm_nonneg _) (le_of_not_gt hr)
      rw [ha']
      simp only [zero_mul,sub_zero,abs_zero,mul_zero,add_zero]
      positivity
  have hFlux' :
      |J*cutFlux B t h x - referenceFlux B w z y| ≤ (2*Cf+2*K^2*Cf)*e*D := by
    obtain ⟨hRef,hcut⟩ := hFlux H hε hpow ((mul_le_mul_of_nonneg_right hCfC hδ).trans hsmall) h s hy'
    change |referenceFlux B w z y| ≤ Cf*M at hRef
    change |cutFlux B t h x-referenceFlux B w z y| ≤ Cf*e*M at hcut
    rw [show J*cutFlux B t h x - referenceFlux B w z y =
      J*(cutFlux B t h x-referenceFlux B w z y)+(J-1)*referenceFlux B w z y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hJ₀]
    have h₁ := mul_le_mul (hJ.2.trans (by norm_num : (3/2:ℝ) ≤ 2)) hcut (abs_nonneg _) (by norm_num)
    have h₂ : |J-1| * |referenceFlux B w z y| ≤ (2*K^2*Cf)*e*M := by
      by_cases hr : y ∈ closedBall (0:ℝ²) (2*B.r₁)
      · exact (mul_le_mul (hJcore (mem_closedBall_zero_iff.mp hr)) hRef (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · have hz : M = 0 := indicator_of_notMem hr _
        rw [hz] at hRef ⊢
        have h := abs_nonneg (referenceFlux B w z y)
        rw [mul_zero] at hRef
        rw [le_antisymm hRef h,mul_zero,mul_zero]
    have hM' : M ≤ D := le_add_of_nonneg_left (mul_nonneg ha₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact (add_le_add h₁ h₂).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hM' (mul_nonneg hCf.le he),
        mul_le_mul_of_nonneg_left hM' (mul_nonneg (mul_nonneg (sq_nonneg K) hCf.le) he)])
  dsimp only
  rw [tube_density_split H h s hy']
  unfold referenceDensity
  change |J*((1-a)*(raw B t h x-T₀)+a*(phase B t h x-T₁)-cutFlux B t h x)-
    ((1-a)*planarFormDensity w z y+a*planarPhaseDensity w q y-referenceFlux B w z y)| ≤
    C*e*D+(C*(B.d+e)+6*τ)*P+C*δ*T+C*B.c*Vp+C/τ*B.c^2*‖h x‖^2
  rw [show J*((1-a)*(raw B t h x-T₀)+a*(phase B t h x-T₁)-cutFlux B t h x)-
    ((1-a)*planarFormDensity w z y+a*planarPhaseDensity w q y-referenceFlux B w z y) =
      (J*((1-a)*(raw B t h x-T₀))-(1-a)*planarFormDensity w z y)+
      (J*(a*(phase B t h x-T₁))-a*planarPhaseDensity w q y)-
      (J*cutFlux B t h x-referenceFlux B w z y) by ring]
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hRaw' hPhase') hFlux').trans ?_)
  rw [hT]
  have hb₀ : C₀+(6*Cp+Cp+6*Cp)+(2*Cf+2*K^2*Cf) ≤ C := by dsimp [C,C₀]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
  have hb₁ : 2*(Cp+8)*e+24*K*B.d ≤ C*(B.d+e) := by
    have hc₁ : 2*(Cp+8) ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
    have hc₂ : 24*K ≤ C := by dsimp [C]; nlinarith [abs_of_pos hK,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
    nlinarith only [mul_le_mul_of_nonneg_right hc₁ he,mul_le_mul_of_nonneg_right hc₂ hd.le]
  have hb₂ : 2*Cr*δ*((1-a)*T₀)+2*δ*(a*T₁) ≤ C*δ*((1-a)*T₀+a*T₁) := by
    have h₁ : 2*Cr ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
    have h₂ : 2 ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hδ) (mul_nonneg ha₂ hT₀))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hδ) (mul_nonneg ha₀ hT₁))
  have hb₃ : 32 * |K| ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
  have hb₄ : 2*K^2 ≤ C := by dsimp [C]; nlinarith [abs_nonneg K,sq_nonneg K,mul_nonneg (sq_nonneg K) hCf.le]
  have hmass := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb₄ hτ.le) (sq_nonneg B.c))
    (sq_nonneg ‖h x‖)
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb₀ he) hD,
    mul_le_mul_of_nonneg_right hb₁ hP,hb₂,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb₃ hc) hVp,
    hmass]

end GPFilament.Regional

end
