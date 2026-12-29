/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftChartJets
public import GPFilament.Linear.StaticLiftPhaseRecovery
import GPFilament.Linear.LiftBackgroundEnvelopes
import GPFilament.Linear.LiftStaticAxialPhase
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Approximation.UpdateVortex

/-! # Weighted spatial jets of the phase and the modulus in the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.StaticLift

open LiftSize LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

def normalComponent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ²) (f : Q → E) (p : Q) : E :=
  fderiv ℝ (fun y ↦ f (p.1,y)) p.2 a

theorem weighted_log {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    z*(1+|Real.log z|) ≤ 1 := by
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hh
  rw [abs_of_nonpos (Real.log_nonpos hz.le hz₁)]
  calc
    _ ≤ z*(1+(z⁻¹-1)) := mul_le_mul_of_nonneg_left (add_le_add_right hh _) hz.le
    _ = _ := by rw [add_sub_cancel, mul_inv_cancel₀ hz.ne']

theorem zero_normal_jet_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Q → E} {s : ℝ} {y : ℝ²} {j : ℕ}
    (hf : ContDiffAt ℝ ∞ (fun z ↦ f (z,y)) s) :
    ‖iteratedDeriv j (fun z ↦ iteratedFDeriv ℝ 0 (fun v ↦ f (z,v)) y) s‖ =
      ‖iteratedDeriv j (fun z ↦ f (z,y)) s‖ := by
  let L := (continuousMultilinearCurryFin0 ℝ ℝ² E).symm
  have he : (fun z ↦ iteratedFDeriv ℝ 0 (fun v ↦ f (z,v)) y) = L ∘ fun z ↦ f (z,y) := by
    funext z
    simp [L,iteratedFDeriv_zero_eq_comp]
  rw [he,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (L ∘ fun z ↦ f (z,y)) = L.toLinearIsometry.toContinuousLinearMap ∘ (fun z ↦ f (z,y)) from rfl,
    L.toLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_left hf (by simp)]
  exact L.toLinearIsometry.norm_compContinuousMultilinearMap _

theorem phase_normal_weighted {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) {i j : ℕ} (hi : 1 ≤ i) (hij : i+j ≤ 3) :
    (1+‖y‖)^i * ‖tubeJet B.T B.Θ i j 0 s y t‖ ≤ (1+2*max 0 K)^3+8*max 0 K := by
  let r := ‖y‖
  let k := max 0 K
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hk : k = K := max_eq_right hK
  have hk₀ : 0 ≤ k := le_max_left _ _
  have hε := H.scales.2.2.2.1
  have hrR := (gram_scaled_radius H (hd.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hy).2
  by_cases hr : r ≤ 2*B.r₁
  · have hh := H.coreJets i j 0 hij (by decide) s y (mem_closedBall_zero_iff.mpr hr)
    have hm : ‖tubeJet B.T B.Θ i j 0 s y t‖ ≤ 1 := by
      have hh' := (le_max_right _ _).trans hh
      simpa only [show i ≠ 0 by omega, ite_false, Nat.zero_le, ite_true] using hh'.trans hsmall
    have hr' : r ≤ 2*k := hr.trans (mul_le_mul_of_nonneg_left
      (H.scales.2.2.2.2.2.2.1.trans (le_max_right _ _)) (by norm_num))
    have hpow : (1+r)^i ≤ (1+2*k)^3 := by
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hr' 1) _).trans
        (pow_le_pow_right₀ (by linarith only [hk₀]) (by omega))
    exact (mul_le_mul hpow hm (norm_nonneg _) (by positivity)).trans (by
      rw [mul_one]; exact le_add_of_nonneg_right (by positivity))
  · have hr' : B.r₁ ≤ r := by
      linarith only [lt_of_not_ge hr,H.scales.2.2.2.2.2.1]
    have hr₁ := H.scales.2.2.2.2.2.1.trans hr'
    have hr₀ := zero_lt_one.trans_le hr₁
    have hscaled : B.ε*r ≤ 1 := by
      calc
        _ ≤ B.ε*B.R := mul_le_mul_of_nonneg_left hy hε.le
        _ = 4*B.d := by rw [FilamentData.R]; field_simp [hε.ne']
        _ ≤ 1 := by linarith
    have hh := H.phaseJets i j 0 hi hij (by decide) s y hr' hrR
    have hpow : (1+r)^i ≤ 8*r^i := by
      calc
        _ ≤ (2*r)^i := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; gcongr; exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 3 by omega)).trans_eq (by norm_num)
    have hbound : r^i * ‖tubeJet B.T B.Θ i j 0 s y t‖ ≤ K := by
      simp only [Nat.zero_le,ite_true] at hh
      by_cases hi₁ : i = 1
      · rw [ite_eq_left hi₁,hi₁] at hh
        rw [hi₁,pow_one]
        have h := weighted_log (mul_pos hε hr₀) hscaled
        refine (mul_le_mul_of_nonneg_left hh hr₀.le).trans ?_
        calc
          _ = K*(B.ε*r*(1+|Real.log (B.ε*r)|)) := by ring
          _ ≤ K*1 := mul_le_mul_of_nonneg_left h hK
          _ = _ := mul_one _
      · rw [ite_eq_right hi₁] at hh
        refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hr₀.le _)).trans ?_
        change r^i * ((K*B.ε) * r^(1-(i:ℝ))) ≤ K
        rw [← Real.rpow_natCast,mul_left_comm,← Real.rpow_add hr₀]
        have he : (i : ℝ)+(1-i) = 1 := by ring
        rw [he,Real.rpow_one]
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hscaled hK).trans_eq (mul_one K)
    calc
      _ ≤ (8*r^i) * ‖tubeJet B.T B.Θ i j 0 s y t‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ 8*K := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ _ := by
        change 8*K ≤ (1+2*k)^3+8*k
        have hkn : K ≤ k := le_max_right _ _
        linarith only [hkn,show 0 ≤ (1+2*k)^3 by positivity]

theorem phase_scaled_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) {A : ℝ} (hA : 0 ≤ A)
    (hss : |iteratedDeriv 2 (fun z ↦ B.Θ z y t) s| ≤ A) (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let d := 1+‖y‖
    let M := (1+2*max 0 K)^3+12*max 0 K+A
    let Θ (q : Q) := B.Θ q.1 q.2 t
    JetAt 2 ((fun q ↦ Θ q - Θ (s,y)) ∘ dilatedChart d y) (s,0) (4*M) ∧
      JetAt 2 (normalComponent a Θ ∘ dilatedChart d y) (s,0) (4*M/d) := by
  intro d M Θ
  let U := ball (0:ℝ²) (8*B.d/B.ε)
  have hU : y ∈ U := mem_ball_zero_iff.mpr
    (gram_scaled_radius H (hd.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hy).2
  have hΘ : ContDiffOn ℝ ∞ Θ (univ ×ˢ U) := H.toIsRateBackground.toIsStaticBackground.smooth.1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hd₀ : 0 < d := by dsimp only [d]; positivity
  have hN (j i : ℕ) (hi : 1 ≤ i) (hij : i+j ≤ 3) :
      d^i * ‖tubeJet B.T B.Θ i j 0 s y t‖ ≤ M :=
    (phase_normal_weighted H hd hsmall s hy hi hij).trans (by
      dsimp only [M]
      linarith only [hA,show 0 ≤ max 0 K from le_max_left _ _])
  have hS : ContDiffAt ℝ ∞ (fun z ↦ Θ (z,y)-Θ (s,y)) s := by
    have hh := SymbolCalculus.smooth_section_right (f := fun z v ↦ Θ (z,v)) hΘ hU
    exact ((contDiffOn_univ.mp hh).contDiffAt).sub contDiffAt_const
  constructor
  · refine (jetAt_of_mixed isOpen_univ isOpen_ball (mem_univ s) hU hd₀ hM (m := 2)
      (hΘ.sub (contDiffOn_const (c := Θ (s,y)))) (fun j i hij ↦ ?_)).mono le_rfl (by norm_num)
    by_cases hi : i = 0
    · subst i
      rw [zero_normal_jet_norm (f := fun q ↦ Θ q - Θ (s,y)) (y := y) hS,pow_zero,one_mul]
      change ‖iteratedDeriv j (fun z ↦ Θ (z,y)-Θ (s,y)) s‖ ≤ M
      have hΘs := (contDiffOn_univ.mp
        (SymbolCalculus.smooth_section_right (f := fun z v ↦ Θ (z,v)) hΘ hU)).contDiffAt (x := s)
      have hj : j ≤ 2 := by omega
      interval_cases j
      · simpa only [iteratedDeriv_zero,sub_self,norm_zero] using hM
      · rw [iteratedDeriv_fun_sub (hΘs.of_le (by simp)) contDiffAt_const,iteratedDeriv_const,ite_eq_right (by decide : (1:ℕ) ≠ 0),sub_zero,iteratedDeriv_one,Real.norm_eq_abs]
        exact (axialPhase_first_bound H hd s hy).trans (by
          dsimp only [M]
          linarith only [hA,le_max_right 0 K,le_max_left 0 K,show 0 ≤ (1+2*max 0 K)^3 by positivity])
      · rw [iteratedDeriv_fun_sub (hΘs.of_le (by simp)) contDiffAt_const,iteratedDeriv_const,ite_eq_right (by decide : (2:ℕ) ≠ 0),sub_zero,Real.norm_eq_abs]
        exact hss.trans (by dsimp only [M]; exact le_add_of_nonneg_left (by positivity))
    · have hEq : (fun z ↦ iteratedFDeriv ℝ i (fun v ↦ Θ (z,v)-Θ (s,y)) y) =
          fun z ↦ iteratedFDeriv ℝ i (fun v ↦ Θ (z,v)) y := by
        funext z
        exact iteratedFDeriv_sub_const_apply (by omega) (Θ (s,y))
      rw [hEq]
      exact hN j i (by omega) (by omega)
  · refine (jetAt_of_normal_mixed isOpen_univ isOpen_ball (mem_univ _) hU hd₀ hM hΘ
      (m := 2) (a := a) fun j k hjk ↦ hN j (k+1) (by omega) (by omega)).mono le_rfl ?_
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM ha) hd₀.le) (by positivity)).trans_eq (by ring)

theorem scaled_value_and_normal {f : Q → ℂ} {D : Set ℝ²} {s : ℝ} {y a : ℝ²}
    {L : ℝ} (hD : IsOpen D) (hy : y ∈ D) (hL : 0 ≤ L) (ha : ‖a‖ ≤ 1)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (hb : ∀ j i, i+j ≤ 3 →
      (1+‖y‖)^i * ‖iteratedDeriv j (fun z ↦ iteratedFDeriv ℝ i (fun v ↦ f (z,v)) y) s‖ ≤ L) :
    let d := 1+‖y‖
    JetAt 2 (f ∘ dilatedChart d y) (s,0) (4*L) ∧
      JetAt 2 (normalComponent a f ∘ dilatedChart d y) (s,0) (4*L/d) := by
  intro d
  have hd : 0 < d := by dsimp only [d]; positivity
  constructor
  · refine (jetAt_of_mixed isOpen_univ hD (mem_univ s) hy hd hL (m := 2) hf
      (fun j i h ↦ hb j i (by omega))).mono le_rfl (by norm_num)
  · refine (jetAt_of_normal_mixed isOpen_univ hD (mem_univ _) hy hd hL hf (m := 2) (a := a)
      (fun j i hi ↦ hb j (i+1) (by omega))).mono le_rfl ?_
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hL ha) hd.le) (by positivity)).trans_eq (by ring)

theorem modulus_scaled_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he : B.ε ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R)
    (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let d := 1+‖y‖
    let L := 8*(max 0 K*(4*(P.factorial:ℝ)*Real.exp 1)+4)
    let f (q : Q) := μ q.1 q.2 t
    JetAt 2 (f ∘ dilatedChart d y) (s,0) (4*L) ∧
      JetAt 2 (normalComponent a f ∘ dilatedChart d y) (s,0) (4*L/d) := by
  intro d L f
  let U := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyU : y ∈ U := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],(gram_scaled_radius H hd hy).2⟩
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ U) :=
    H.tubeSmooth.2.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨hp, ht⟩)
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  refine scaled_value_and_normal hU hyU (by dsimp only [L]; positivity) ha hf (fun j i hij ↦ ?_)
  rw [← tubeJet_zero_time (F := μ) (T := B.T)]
  have hh := lift_modulus_jet_le H hd he hij s hr hy (i := i) (k := j)
  have hpow : d^i ≤ 8*‖y‖^i := by
    calc
      _ ≤ (2*‖y‖)^i := pow_le_pow_left₀ (by dsimp only [d]; positivity) (by dsimp only [d]; linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 3 by omega)).trans_eq (by norm_num)
  refine (mul_le_mul hpow hh (norm_nonneg _) (by positivity)).trans ?_
  have hpower : ‖y‖^i * ‖y‖^(-1-(i:ℝ)) = ‖y‖⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr₀]
    ring_nf
    exact Real.rpow_neg_one _
  dsimp only [L]
  rw [max_eq_right hK]
  calc
    _ = (8*(K*(4*(P.factorial:ℝ)*Real.exp 1)+4))*‖y‖⁻¹ := by rw [← hpower]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((inv_le_one₀ hr₀).mpr hr₁)

theorem core_error_scaled_jet {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ 2*B.r₁) (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let d := 1+‖y‖
    let L := (1+2*max 0 K)^3
    let f (q : Q) := B.v q.1 q.2 t - GLSolvability.vortex w q.2
    JetAt 2 (f ∘ dilatedChart d y) (s,0) (4*L) ∧
      JetAt 2 (normalComponent a f ∘ dilatedChart d y) (s,0) (4*L/d) := by
  intro d L f
  let U := ball (0:ℝ²) (8*B.d/B.ε)
  have hyU : y ∈ U := mem_ball_zero_iff.mpr (by
    have hR : 8*B.d/B.ε = 2*B.R := by rw [FilamentData.R]; ring
    rw [hR]
    linarith only [hy,H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1])
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ U) :=
    H.toIsRateBackground.toIsStaticBackground.smooth.2.sub
      (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  refine scaled_value_and_normal isOpen_ball hyU (by dsimp only [L]; positivity) ha hf (fun j i hij ↦ ?_)
  rw [← tubeJet_zero_time (F := fun u z τ ↦ B.v u z τ - GLSolvability.vortex w z) (T := B.T) (t := t)]
  have h := H.coreJets i j 0 hij (by decide) s y (mem_closedBall_zero_iff.mpr hy)
  have h₀ : ‖tubeJet B.T (fun u z τ ↦ B.v u z τ - GLSolvability.vortex w z) i j 0 s y t‖ ≤ 1 :=
    ((le_max_left _ _).trans (by simpa only [Nat.zero_le,ite_true] using h)).trans hsmall
  have hr' : ‖y‖ ≤ 2*max 0 K := hy.trans (mul_le_mul_of_nonneg_left
    (H.scales.2.2.2.2.2.2.1.trans (le_max_right _ _)) (by norm_num))
  have hpow : d^i ≤ L :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hr' 1) _).trans
      (pow_le_pow_right₀ (show 1 ≤ 1+2*max 0 K by linarith [le_max_left 0 K]) (by omega))
  exact (mul_le_mul hpow h₀ (norm_nonneg _) (by dsimp only [L]; positivity)).trans_eq (mul_one _)

theorem vortex_scaled_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ (s : ℝ) (y a : ℝ²), ‖a‖ ≤ 1 →
      let d := 1+‖y‖
      let f (q : Q) := GLSolvability.vortex w q.2
      JetAt 2 (f ∘ dilatedChart d y) (s,0) C ∧
        JetAt 2 (normalComponent a f ∘ dilatedChart d y) (s,0) (C/d) := by
  obtain ⟨A,hA,hAB⟩ := ProfileUpdate.vortex_jets hw 3
  have hh (i : ℕ) : ∃ C, ∀ y ∈ closedBall (0:ℝ²) 3,
      ‖iteratedFDeriv ℝ i (GLSolvability.vortex w) y‖ ≤ C :=
    isCompact_closedBall _ _ |>.exists_bound_of_continuousOn
      (hw.toGL.contDiff_vortex.continuous_iteratedFDeriv (by simp)).continuousOn
  choose D hD using hh
  let C := max A (64 * max 0 (max (D 0) (max (D 1) (max (D 2) (D 3)))))
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨4*C, by positivity, fun s y a ha ↦ ?_⟩
  refine scaled_value_and_normal isOpen_univ (mem_univ _) hC ha
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn (fun j i hij ↦ ?_)
  cases j with
  | succ j => simpa only [iteratedDeriv_const,Nat.succ_ne_zero,ite_false,norm_zero,mul_zero] using hC
  | zero =>
    simp only [iteratedDeriv_zero]
    by_cases hy : 3 < ‖y‖
    · have h := hAB i (by omega) y hy
      rw [zero_sub,Real.rpow_neg (by positivity),Real.rpow_natCast] at h
      exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by
        rw [mul_left_comm, mul_inv_cancel₀ (by positivity),mul_one])).trans (le_max_left _ _)
    · let M := max 0 (max (D 0) (max (D 1) (max (D 2) (D 3))))
      have hDi : D i ≤ M := by
        have hi : i ≤ 3 := by omega
        interval_cases i <;> dsimp only [M] <;> exact le_max_of_le_right (by simp)
      have hd : (1+‖y‖)^i ≤ 64 :=
        (pow_le_pow_left₀ (by positivity) (show 1+‖y‖ ≤ 4 by linarith [le_of_not_gt hy]) i).trans
          ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show i ≤ 3 by omega)).trans_eq (by norm_num))
      exact (mul_le_mul hd ((hD i y (mem_closedBall_zero_iff.mpr (le_of_not_gt hy))).trans hDi)
        (norm_nonneg _) (by norm_num)).trans (le_max_right _ _)

end GPFilament.StaticLift

end
