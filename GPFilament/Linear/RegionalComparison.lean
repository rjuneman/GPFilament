/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalIntegralComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The uniform error bound for the tube form -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Regional

open DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The fixed-core mass estimate used in absorbing the comparison error. -/
def HasCoreMass (w : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
    IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
    ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 (4*B.r₁), ‖B.reduced t w h s y‖^2) ≤
        C * |Real.log B.ε| * (B.transverseEnergy t w h + B.farForm t h)

theorem eventually_log_small {M η p q : ℝ} (hη : 0 < η) (hqp : q < p) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      M*ε^p*(1+|Real.log ε|) ≤ η*ε^q := by
  let r := p-q
  have hr : 0 < r := sub_pos.mpr hqp
  have hpow : Tendsto (fun ε : ℝ ↦ ε^r) (𝓝[>]0) (𝓝 0) := by
    have H := (Real.continuousAt_rpow_const 0 r (.inr hr.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [Real.zero_rpow hr.ne'] using H
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero hr).abs
  simp only [abs_zero] at hlog
  have hF := (hpow.add hlog).const_mul M
  simp only [add_zero,mul_zero] at hF
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, M*(ε^r+|Real.log ε*ε^r|) < η :=
    hF (gt_mem_nhds hη)
  obtain ⟨ε₀,hε₀,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hle
  have H : M*(ε^r+|Real.log ε*ε^r|) ≤ η := (h ⟨hε,hle⟩).le
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hε.le r)] at H
  have h := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hε.le q)
  have heq : ε^p = ε^r*ε^q := by rw [← Real.rpow_add hε]; congr 1; dsimp [r]; ring
  rw [heq]
  nlinarith only [h]

set_option maxHeartbeats 1500000 in
theorem tube_comparison {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ)
    (hCore : HasCoreMass w K) : TubeComparison w K := by
  obtain ⟨C,hC,hI⟩ := integrated_tube_error hw K
  obtain ⟨Cd,hCd,hD⟩ := disc_error_weight_bounds hw
  obtain ⟨Cp,hCp,hPot⟩ := integrated_disc_potential hw
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨R₀,hR₀,hSi⟩ := splitEnergy_integrable hw
  obtain ⟨dCore,hdCore,hCore⟩ := hCore
  intro η hη
  let k := |K|
  let A := (C+6)*Cd*k+C*k
  let d₀ := min dCore (η/(4*(1+A)))
  let τ := min 1 (η/(4*(1+A)))
  let F := (8*C*Cp+2*C)/τ
  have hk : 0 ≤ k := abs_nonneg _
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hη (by positivity))
  have hd₀ : 0 < d₀ := lt_min hdCore (div_pos hη (by positivity))
  refine ⟨d₀,hd₀,F,by dsimp only [F]; positivity,?_⟩
  intro d hd
  have hd' : d ∈ Ioc 0 dCore := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨Cm,εm,hεm,hMass⟩ := hCore d hd'
  obtain ⟨Cs,hCs,hShell⟩ := shell_mass hw K hd.1
  let D := 2*C*Cd*k + C*Cd*k*max Cm 0+2*C + C*Cp*k*(4*d)*(1+Cs)
  let η₀ := min (η/2) (1/4:ℝ)
  have hη₀ : 0 < η₀ := lt_min (half_pos hη) (by norm_num)
  obtain ⟨εs,hεs,hSmall⟩ := eventually_log_small (M := D) hη₀ (show (1/16:ℝ) < 3/4 by norm_num)
  obtain ⟨εa,hεa,hSmallA⟩ := eventually_small_rpow (show (0:ℝ) < 3/4 by norm_num) (C := 1)
    (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨εb,hεb,hSmallB⟩ := eventually_small_rpow (show (0:ℝ) < 7/8 by norm_num) (C := C) zero_lt_one
  let ε₀ := min 1 (min εa (min εb (min εm (min εs (4*d/R₀)))))
  refine ⟨ε₀,by dsimp only [ε₀]; positivity [hd.1],?_⟩
  intro B t H hdB hε h hh
  have he := (scales H).2.1
  have hK := (scales H).1
  have hε₁ : B.ε ≤ 1 := hε.trans (min_le_left _ _)
  have hsmall : B.ε^(3/4:ℝ) ≤ 1/2 := by
    have H := hSmallA he (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [one_mul] using H
  have hcut := hSmallB he (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεm' := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεs' := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))
  have hεR := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))))
  have hR₀' : R₀ ≤ B.R := by
    rw [le_div_iff₀ hR₀] at hεR
    unfold FilamentData.R
    rw [hdB,le_div_iff₀ he,mul_comm]
    exact hεR
  have hV := hA H hsmall
  have hpow : B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he hε₁ (by norm_num)
  have hpow' : B.ε ≤ B.ε^(3/4:ℝ) := by
    conv_lhs => rw [← Real.rpow_one B.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he hε₁ (by norm_num)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτ' : τ*(4*(1+A)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hd'' : d*(4*(1+A)) ≤ η := (le_div_iff₀ (by positivity)).mp
    (hd.2.trans (min_le_right _ _))
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hR := (scales H).2.2.2.1
  have hL := H.scales.1.le
  let z := B.reduced t w h
  let S := ball (0:ℝ²) B.R
  let I := ∫ s in (0:ℝ)..B.L, splitEnergy w B.R (z s)
  let P := ∫ s in (0:ℝ)..B.L, shellMass w B.R (z s)
  let M := ∫ x, ‖h x‖^2
  let N := B.transverseEnergy t w h
  let T := B.longForm t h
  let U := B.farForm t h
  let G := ∫ s in (0:ℝ)..B.L, ∫ y in S, coreErrorDensity B (z s) y
  let E := ∫ s in (0:ℝ)..B.L, ∫ y in S, phaseErrorDensity w (z s) y
  let W := ∫ s in (0:ℝ)..B.L, ∫ y in S, defectPotentialDensity w (z s) y
  let Mz := ∫ s in (0:ℝ)..B.L, ∫ y in S, ‖z s y‖^2
  let Mc := ∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2
  let Mx := ∫ s in (0:ℝ)..B.L, ∫ y in S, ‖h (B.point t s y)‖^2
  let e := B.ε^(3/4:ℝ)
  let δ := B.ε^(7/8:ℝ)
  let l := |Real.log B.ε|
  have hl : 0 ≤ l := abs_nonneg _
  have hN : 0 ≤ N := transverseEnergy_nonneg H h
  have hU : 0 ≤ U := farForm_nonneg H h
  have hT : 0 ≤ T := longForm_nonneg H h
  have hUT : U ≤ T := farForm_le_longForm H ha hV hh.1
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₀ : 0 ≤ I := intervalIntegral.integral_nonneg hL fun _ _ ↦ splitEnergy_nonneg _ _ hR.le
  have he₀ : 0 ≤ e := Real.rpow_nonneg he.le _
  have hδ₀ : 0 ≤ δ := Real.rpow_nonneg he.le _
  have hlam := H.tube.framed.pos
  have hNk : lam B t*I ≤ k*N := by
    have hI' : B.ε⁻¹*I ≤ N := by
      change inEnergy B t w h ≤ B.transverseEnergy t w h
      rw [transverseEnergy_eq]
      exact le_add_of_nonneg_right (outEnergy_nonneg B t h)
    calc
      _ = speed B.γ t*(B.ε⁻¹*I) := by unfold lam; ring
      _ ≤ k*N := mul_le_mul (H.speed_mem.2.trans (le_abs_self K)) hI'
        (mul_nonneg (inv_nonneg.mpr he.le) hI₀) hk
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hsmall hh.1
  have hIi : IntervalIntegrable (fun s ↦ splitEnergy w B.R (z s)) volume 0 B.L := by
    have H := hSi hR₀' hZ B.L hL
    simpa only [splitEnergy_agree hR (hZZ _)] using H
  obtain ⟨hPi,hPs⟩ := hShell H hdB hsmall hh hIi
  have hPk : lam B t*P ≤ k*Cs*(N+U) := by
    calc
      _ = speed B.γ t*(B.ε⁻¹*P) := by unfold lam; ring
      _ ≤ speed B.γ t*(Cs*(N+U)) := mul_le_mul_of_nonneg_left hPs (speed_pos H).le
      _ ≤ _ := (mul_le_mul_of_nonneg_right (H.speed_mem.2.trans (le_abs_self K))
        (mul_nonneg hCs (add_nonneg hN hU))).trans_eq (by ring)
  have hMk : lam B t*Mc ≤ k*max Cm 0*l*(N+U) := by
    have hM' := hMass H hdB hεm' hh
    calc
      _ = speed B.γ t*(B.ε⁻¹*Mc) := by unfold lam; ring
      _ ≤ speed B.γ t*(Cm*l*(N+U)) := mul_le_mul_of_nonneg_left hM' (speed_pos H).le
      _ ≤ speed B.γ t*(max Cm 0*l*(N+U)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
          (add_nonneg hN hU)) (speed_pos H).le
      _ ≤ _ := (mul_le_mul_of_nonneg_right (H.speed_mem.2.trans (le_abs_self K))
        (mul_nonneg (mul_nonneg (le_max_right _ _) hl) (add_nonneg hN hU))).trans_eq (by ring)
  obtain ⟨hG,hE⟩ := hD H hsmall hh.1 hIi
  have hGk : lam B t*G ≤ Cd*(k*N+k*max Cm 0*l*(N+U)) := by
    refine (mul_le_mul_of_nonneg_left hG hlam.le).trans ?_
    calc
      _ = Cd*(lam B t*I+lam B t*Mc) := by dsimp only [I,Mc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hNk hMk) hCd
  have hEk : lam B t*E ≤ Cd*k*N :=
    (mul_le_mul_of_nonneg_left hE hlam.le).trans
      ((by dsimp only [I]; ring : lam B t*(Cd*I) = Cd*(lam B t*I)).le.trans
        ((mul_le_mul_of_nonneg_left hNk hCd).trans_eq (by ring)))
  obtain ⟨_,hMz,hMx⟩ := disc_mass_bound H hw hsmall hh
  have hW : B.c*W ≤ (τ+Cp*B.c*B.R)*I+(Cp*B.c^2/τ)*Mz+Cp*B.c*B.R*P := by
    have hWslice (s : ℝ) : (∫ y in S, defectPotentialDensity w (z s) y) =
        ∫ y in S \ ball (0:ℝ²) 1, ‖planarQuotient w (z s) y‖^2 / ‖y‖ := by
      unfold defectPotentialDensity
      exact indicator_disc_integral (A := (ball (0:ℝ²) 1)ᶜ) measurableSet_ball.compl measurableSet_ball
    unfold W
    simp_rw [hWslice]
    exact hPot H hsmall hh hIi hPi hc hτ
  have hWk : B.c*(lam B t*W) ≤
      (τ+Cp*B.c*B.R)*k*N+(8*Cp/τ)*B.c^2*M+(Cp*B.c*B.R)*k*Cs*(N+U) := by
    calc
      _ = lam B t*(B.c*W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hlam.le
      _ = (τ+Cp*B.c*B.R)*(lam B t*I)+(Cp*B.c^2/τ)*(lam B t*Mz)+(Cp*B.c*B.R)*(lam B t*P) := by ring
      _ ≤ _ := (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hNk (by positivity))
        (mul_le_mul_of_nonneg_left hMz (by positivity)))
        (mul_le_mul_of_nonneg_left hPk (by positivity))).trans_eq (by ring)
  have hCR : B.c*B.R ≤ 4*d*e*l := by
    have hEq : B.c*B.R = 4*d*B.ε*l := by
      unfold FilamentData.c FilamentData.R
      rw [hdB]
      unfold l
      field_simp [he.ne']
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (by positivity [hd.1])) hl
  have hBound : |tubePart B t h-discPart B t w h| ≤
      C*e*(lam B t*G)+(C*(d+e)+6*τ)*(lam B t*E)+
        2*C*δ*T+C*(B.c*(lam B t*W))+(C/τ)*B.c^2*(lam B t*Mx) := by
    refine (hI H hsmall hpow hpow' hcut hh hτ hτ₁).trans_eq ?_
    rw [← hdB]
    change C*e*(lam B t*G)+(C*(B.d+e)+6*τ)*(lam B t*E)+
      2*C*δ*T+C*B.c*(lam B t*W)+(C/τ)*B.c^2*(lam B t*Mx) = _
    ring
  have hg := mul_le_mul_of_nonneg_left hGk (show 0 ≤ C*e by positivity)
  have hp := mul_le_mul_of_nonneg_left hEk (show 0 ≤ C*(d+e)+6*τ by positivity [hd.1])
  have ht : 2*C*δ*T ≤ 2*C*e*T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hT
  have hv := mul_le_mul_of_nonneg_left hWk hC.le
  have hm := mul_le_mul_of_nonneg_left hMx (show 0 ≤ C/τ*B.c^2 by positivity)
  let Eall := N+U+T
  let Elog := e*(1+l)
  have hElog : 0 ≤ Elog := mul_nonneg he₀ (add_nonneg zero_le_one hl)
  have hNall : N ≤ Eall := by dsimp only [Eall]; linarith only [hU,hT]
  have hTall : T ≤ Eall := by dsimp only [Eall]; linarith only [hN,hU]
  have hNUall : N+U ≤ Eall := le_add_of_nonneg_right hT
  have heLog : e ≤ Elog := by dsimp only [Elog]; nlinarith only [mul_nonneg he₀ hl]
  have helLog : e*l ≤ Elog := by dsimp only [Elog]; nlinarith only [he₀]
  have hlead₁ : ((C*d+6*τ)*Cd*k+C*τ*k)*N ≤ A*(d+τ)*N := by
    apply mul_le_mul_of_nonneg_right _ hN
    dsimp only [A]
    nlinarith only [mul_nonneg (mul_nonneg hCd hk) hd.1.le, mul_nonneg (mul_nonneg hC.le hk) hd.1.le,
      mul_nonneg (mul_nonneg (mul_nonneg hC.le hCd) hk) hτ.le]
  have hNerror : 2*C*Cd*k*(e*N) ≤ 2*C*Cd*k*(Elog*Eall) :=
    mul_le_mul_of_nonneg_left (mul_le_mul heLog hNall hN hElog) (by positivity)
  have hMassError : C*Cd*k*max Cm 0*(e*l*(N+U)) ≤ C*Cd*k*max Cm 0*(Elog*Eall) :=
    mul_le_mul_of_nonneg_left (mul_le_mul helLog hNUall (add_nonneg hN hU) hElog) (by positivity)
  have hLongError : 2*C*(e*T) ≤ 2*C*(Elog*Eall) :=
    mul_le_mul_of_nonneg_left (mul_le_mul heLog hTall hT hElog) (by positivity)
  have hPotError : C*Cp*k*(B.c*B.R)*(N+Cs*(N+U)) ≤ C*Cp*k*(4*d)*(1+Cs)*(Elog*Eall) := by
    have hCRlog : B.c*B.R ≤ (4*d)*Elog := hCR.trans ((by ring : 4*d*e*l = (4*d)*(e*l)).le.trans
      (mul_le_mul_of_nonneg_left helLog (by positivity [hd.1])))
    have hWeight : N+Cs*(N+U) ≤ (1+Cs)*Eall := by
      rw [add_mul,one_mul]
      exact add_le_add hNall (mul_le_mul_of_nonneg_left hNUall hCs)
    have hWeight₀ : 0 ≤ N+Cs*(N+U) := by positivity
    calc
      _ = (C*Cp*k)*((B.c*B.R)*(N+Cs*(N+U))) := by ring
      _ ≤ (C*Cp*k)*((4*d)*Elog*((1+Cs)*Eall)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hCRlog hWeight hWeight₀ (by positivity [hd.1])) (by positivity)
      _ = C*Cp*k*(4*d)*(1+Cs)*(Elog*Eall) := by ring
  have hB : |tubePart B t h-discPart B t w h| ≤
      A*(d+τ)*N+D*e*(1+l)*(N+U+T)+F*B.c^2*M := by
    refine hBound.trans ?_
    calc
      _ ≤ C*e*(Cd*(k*N+k*max Cm 0*l*(N+U)))+(C*(d+e)+6*τ)*(Cd*k*N)+2*C*e*T+
          C*((τ+Cp*B.c*B.R)*k*N+(8*Cp/τ)*B.c^2*M+(Cp*B.c*B.R)*k*Cs*(N+U))+
          (C/τ)*B.c^2*(2*M) := add_le_add (add_le_add (add_le_add (add_le_add hg hp) ht) hv) hm
      _ = ((C*d+6*τ)*Cd*k+C*τ*k)*N + 2*C*Cd*k*(e*N) + C*Cd*k*max Cm 0*(e*l*(N+U)) +
          2*C*(e*T) + C*Cp*k*(B.c*B.R)*(N+Cs*(N+U)) + F*B.c^2*M := by
        dsimp only [F]
        ring
      _ ≤ A*(d+τ)*N + 2*C*Cd*k*(Elog*Eall) + C*Cd*k*max Cm 0*(Elog*Eall) +
          2*C*(Elog*Eall) + C*Cp*k*(4*d)*(1+Cs)*(Elog*Eall) + F*B.c^2*M :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hlead₁ hNerror) hMassError)
          hLongError) hPotError) le_rfl
      _ = A*(d+τ)*N+D*e*(1+l)*(N+U+T)+F*B.c^2*M := by dsimp only [D,Elog,Eall]; ring
  have hl' : D*e*(1+l) ≤ η₀*B.ε^(1/16:ℝ) := hSmall he hεs'
  have he' : B.ε^(1/16:ℝ) ≤ 1 := Real.rpow_le_one he.le hε₁ (by norm_num)
  have hlead : A*(d+τ) ≤ η/2 := by nlinarith only [hd'',hτ',hd.1,hτ]
  have hSmall' : D*e*(1+l) ≤ min (η/2) ((1/4:ℝ)*B.ε^(1/16:ℝ)) := by
    refine le_min ?_ (hl'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg he.le _)))
    exact (hl'.trans (mul_le_of_le_one_right (by dsimp [η₀]; positivity) he')).trans (min_le_left _ _)
  exact hB.trans (by
    have hn := mul_le_mul_of_nonneg_right hlead hN
    have hs := mul_le_mul_of_nonneg_right (hSmall'.trans (min_le_left _ _)) hN
    have hD₀ : 0 ≤ D := by dsimp [D]; positivity [hd.1,le_max_right Cm 0]
    have hu := mul_le_mul_of_nonneg_left hUT (mul_nonneg (mul_nonneg hD₀ he₀) (add_nonneg zero_le_one hl))
    have hlong := mul_le_mul_of_nonneg_right (hSmall'.trans (min_le_right _ _)) hT
    change _ ≤ η*N + (1/2:ℝ)*B.ε^(1/16:ℝ)*T+F*B.c^2*M
    nlinarith only [hn,hs,hu,hlong])

end GPFilament.Regional

end
