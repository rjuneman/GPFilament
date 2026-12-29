/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundSlopeIdentity
public import GPFilament.Linear.LiftBackgroundEnvelopes
import GPFilament.Approximation.InnerFieldValueBounds

/-! # Small normal perturbations and the tangential logarithmic slopes -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem scaled_phase_log_le {x R : ℝ} (hx : 0 < x) (hR : x ≤ R) :
    x * (1 + |Real.log x|) ≤ Real.exp 1 + R * (1 + |Real.log R|) := by
  by_cases hx₁ : x ≤ 1
  · have H := InnerField.eps_log_power_le hx hx₁ 1
    norm_num at H
    exact H.trans (le_add_of_nonneg_right (by positivity [hx.le.trans hR]))
  · have hL := Real.log_nonneg (le_of_not_ge hx₁)
    have hLR := Real.log_le_log hx hR
    rw [abs_of_nonneg hL]
    exact (mul_le_mul hR (by linarith [le_abs_self (Real.log R)]) (by positivity)
      (hx.le.trans hR)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem tube_slope_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {K d : ℝ} (hK : 0 ≤ K)
    (hd : 0 < d) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      B.d = d → IsTubeBackground w K P B μ t → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε →
        let x := B.point t s y
        let r := ‖y‖
        |modulusSlope (B.V · t) x (B.tangent t s)| ≤ C * B.ε ∧
        |phaseSlope (B.V · t) x (B.tangent t s)| ≤ C * B.ε ∧
        (∀ u : ℝ², let n := B.normalVector t u s
          |modulusSlope (B.V · t) x n - logDeriv w r * (⟪y,u⟫_ℝ / r)| ≤ C * B.ε * ‖u‖ ∧
          |phaseSlope (B.V · t) x n - ⟪Exterior.quarterTurn y,u⟫_ℝ / r ^ 2| ≤
            C * B.ε * |Real.log B.ε| * ‖u‖) := by
  let M := modulusConstant K P d
  let A := K^2 / (8*d)
  let Z := Real.exp 1 + 8*d * (1+|Real.log (8*d)|)
  let L := K * (2+|Real.log (8*d)|)
  let C := 2*K * (K+M+A*(1+K*Z+M)) + M + L
  have hM : 0 ≤ M := (modulus_constant_pos hK hd P).le
  have hA : 0 ≤ A := by unfold A; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t hBd h he₁ hLog s y hr hy x r
  let J := Exterior.quarterTurn y
  let E := B.ε
  let l := |Real.log E|
  have he := h.positive.2.2.1
  have ht := h.scales.2.2.2
  have hr₁ : 1 ≤ r := h.scales.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hr' : B.r₁/2 < ‖y‖ := by linarith only [hr,h.scales.2.1]
  have hEr : E * r ≤ 8*d := by
    rw [← hBd,mul_comm]
    exact (le_div_iff₀ he).mp hy.le
  have hMu : ‖fderiv ℝ (fun z ↦ μ s z t) y‖ ≤ M * E / r := by
    have H := modulus_simple h he₁ (i := 1) (k := 0) (q := 0) (by decide) (by decide) s y hr hy
    simpa only [norm_jet_space,Nat.zero_le,ite_true,pow_one,hBd,M,E,r] using H
  have hMus : ‖deriv (fun z ↦ μ z y t) s‖ ≤ M * E := by
    have H := modulus_simple h he₁ (i := 0) (k := 1) (q := 0) (by decide) (by decide) s y hr hy
    simpa only [norm_jet_zero h.positive.2.1 ht,iteratedDerivWithin_zero,iteratedDeriv_one,
      Nat.zero_le,ite_true,pow_zero,div_one,hBd,M,E] using H
  have hΘ : ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ ≤ K * E * (1+|Real.log (E*r)|) := by
    simpa only [norm_jet_space,Nat.zero_le,ite_true,E,r] using
      h.phaseJets 1 0 0 (by decide) (by decide) (by decide) s y hr hy
  have hΘs : |deriv (fun z ↦ B.Θ z y t) s| ≤ K := by
    simpa only [norm_jet_zero h.positive.2.1 ht,iteratedDerivWithin_zero,iteratedDeriv_one,
      Nat.zero_le,ite_true,Real.norm_eq_abs] using
      h.phaseRate 1 0 (by decide) (by decide) (by decide) s y (mem_ball_zero_iff.mpr hy)
  have hThetaOp : ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ ≤ L*E*l :=
    hΘ.trans ((mul_le_mul_of_nonneg_left (phase_log_le he hr₁ hEr hLog)
      (mul_nonneg hK he.le)).trans_eq (by unfold L l; ring))
  have hMuOp : ‖fderiv ℝ (fun z ↦ μ s z t) y‖ ≤ M*E :=
    hMu.trans (div_le_self (by positivity) hr₁)
  have hMuJ : ‖fderiv ℝ (fun z ↦ μ s z t) y J‖ ≤ M*E := by
    refine ((fderiv ℝ (fun z ↦ μ s z t) y).le_opNorm J).trans ?_
    rw [show ‖J‖ = r from Exterior.norm_quarterTurn y]
    exact ((mul_le_mul_of_nonneg_right hMu hr₀.le)).trans_eq (div_mul_cancel₀ _ hr₀.ne')
  have hThetaJ : |fderiv ℝ (fun z ↦ B.Θ s z t) y J| ≤ K*Z := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm J).trans ?_
    rw [show ‖J‖ = r from Exterior.norm_quarterTurn y]
    refine (mul_le_mul_of_nonneg_right hΘ hr₀.le).trans ?_
    calc
      _ = K * ((E*r) * (1+|Real.log (E*r)|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_phase_log_le (mul_pos he hr₀) hEr) hK
  have hα : |frameConnection (B.e₁ · t) (B.e₂ · t) s| ≤ A := by
    simpa only [A,hBd] using connection_le h s
  have hC' : 2*K * (K+M+A*(1+K*Z+M)) ≤ C := by
    unfold C
    exact le_add_of_nonneg_right hM |>.trans (le_add_of_nonneg_right hL)
  have hC₀ : 2*K*(M+A*M) ≤ C := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*K)).trans hC'
    nlinarith only [hK,hA,hZ,mul_nonneg hA (mul_nonneg hK hZ)]
  have hC₁ : M+L ≤ C := by unfold C; nlinarith only [show 0 ≤ 2*K * (K+M+A*(1+K*Z+M)) by positivity]
  have hSc := tangentScale_bounds (s := s) h hy.le
  obtain ⟨hm,hp⟩ := tangent_slopes (s := s) hw h hr' hy
  have hMus₁ : ‖deriv (fun z ↦ μ z y t) s‖ ≤ M :=
    hMus.trans (mul_le_of_le_one_right hM he₁)
  have hMuJ₁ : ‖fderiv ℝ (fun z ↦ μ s z t) y J‖ ≤ M :=
    hMuJ.trans (mul_le_of_le_one_right hM he₁)
  refine ⟨?_,?_,?_⟩
  · rw [hm,abs_mul,abs_of_pos (inv_pos.mpr hSc.1),abs_sub_comm]
    have HJ : |frameConnection (B.e₁ · t) (B.e₂ · t) s *
        (fderiv ℝ (fun z ↦ μ s z t) y J).re| ≤ A*M := by
      rw [abs_mul]
      exact mul_le_mul hα ((Complex.abs_re_le_norm _).trans hMuJ₁) (abs_nonneg _) hA
    have HB := (abs_sub _ _).trans (add_le_add HJ ((Complex.abs_re_le_norm _).trans hMus₁))
    calc
      _ ≤ (2*K*E) * (A*M+M) :=
        mul_le_mul hSc.2 HB (abs_nonneg _) (by positivity)
      _ = (2*K*(M+A*M))*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₀ he.le
  · rw [hp,abs_mul,abs_of_pos (inv_pos.mpr hSc.1)]
    have H₁ := (abs_add_le ..).trans (add_le_add hΘs ((Complex.abs_im_le_norm _).trans hMus₁))
    have H₂ := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (by norm_num : |(1:ℝ)| ≤ 1) hThetaJ)) ((Complex.abs_im_le_norm _).trans hMuJ₁))
    have HJ : |frameConnection (B.e₁ · t) (B.e₂ · t) s *
        (1 + fderiv ℝ (fun z ↦ B.Θ s z t) y J + (fderiv ℝ (fun z ↦ μ s z t) y J).im)| ≤
        A*(1+K*Z+M) := by
      rw [abs_mul]
      exact mul_le_mul hα H₂ (abs_nonneg _) hA
    have H₃ := (abs_sub _ _).trans (add_le_add H₁ HJ)
    calc
      _ ≤ (2*K*E) * (K+M+A*(1+K*Z+M)) :=
        mul_le_mul hSc.2 H₃ (abs_nonneg _) (by positivity)
      _ = (2*K*(K+M+A*(1+K*Z+M)))*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' he.le
  · intro u n
    obtain ⟨hm,hp⟩ := normal_slopes (s := s) hw h hr' hy u
    have hMμ := (((fderiv ℝ (fun z ↦ μ s z t) y).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hMuOp (norm_nonneg _)))
    have hMΘ := (((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hThetaOp (norm_nonneg _)))
    constructor
    · rw [hm,add_sub_cancel_left]
      exact ((Complex.abs_re_le_norm _).trans hMμ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hL,hC₁]) he.le)
          (norm_nonneg _))
    · rw [hp,add_assoc,add_sub_cancel_left]
      have hμl : M*E*‖u‖ ≤ M*E*l*‖u‖ := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hLog) (norm_nonneg _)
      refine ((abs_add_le ..).trans (add_le_add
        (show |fderiv ℝ (fun z ↦ B.Θ s z t) y u| ≤ L*E*l*‖u‖ by
          rw [← Real.norm_eq_abs]
          exact hMΘ) (((Complex.abs_im_le_norm _).trans hMμ).trans hμl))).trans ?_
      calc
        _ = (M+L)*E*l*‖u‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ he.le) (abs_nonneg _))
          (norm_nonneg _)

end GPFilament.LiftBackground
