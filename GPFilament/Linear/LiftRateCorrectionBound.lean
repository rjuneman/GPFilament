/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCorrectionFormula
public import GPFilament.Linear.LiftRateTangentJets
import GPFilament.Linear.LiftRateCenteredGradient
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # The first time derivative of the longitudinal correction on a basis lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize StaticLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The basis correction, with its radial cutoff and the regular phase removed. -/
def centeredCorrection (B : FilamentData) (i : Fin 2) (p : Q) (r : ℝ) : ℂ :=
  (B.cut ‖p.2‖ : ℂ)*longitudinalCorrection (tangentDirection B r)
    ((B.V · r) ∘ uncurry (B.point r)) (basisLift B r i) p/pointPhase B p r

set_option maxHeartbeats 650000 in
theorem centered_correction_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        TimeBound (Icc 0 B.T) t (centeredCorrection B i (s,y)) (C*B.ε^2/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  obtain ⟨G,hG,hGB⟩ := centered_tangent_jets hw K P d hd
  obtain ⟨m,hm,hmB⟩ := Regional.lower_V_off_core hw
  let I := max m⁻¹ (A/m^2)
  let D := 2*G*I+16*A^2*I^2
  let C := 4*G*A*I+16*A^2*I*D
  have hI : 0 ≤ I := (inv_nonneg.mpr hm.le).trans (le_max_left _ _)
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B μ H t ht hBd he hc hl hs hmod hpow s y hy i
  let p : Q := (s,y)
  let δ := 1+‖y‖
  let S := Icc 0 B.T
  let F (r : ℝ) := (centeredField B p · r)
  let T (r : ℝ) := tangentDirection B r
  let N := vertical (e i)
  let g (r : ℝ) := along N (F r)
  let l (r : ℝ) := along (T r) (F r) p
  let v (r : ℝ) := (F r p)⁻¹
  let b (r : ℝ) := g r p*v r
  let db (r : ℝ) := along (T r) (g r) p*v r-g r p*l r*(v r)^2
  have Ht := H t ht
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hδ : 0 < δ := by unfold δ; positivity
  by_cases hr : ‖y‖ ≤ B.r₁
  · have hcut := Regional.cut_zero Ht.toIsRateBackground.toIsStaticBackground (norm_nonneg y) hr
    have heq (r : ℝ) (_hr : r ∈ S) : centeredCorrection B i p r = 0 := by
      unfold centeredCorrection
      change (B.cut ‖y‖ : ℂ)*_/_ = _
      rw [hcut,Complex.ofReal_zero,zero_mul,zero_div]
    exact (TimeBound.of_const (0:ℂ) (by rw [norm_zero]; positivity : ‖(0:ℂ)‖ ≤ C*B.ε^2/δ)).congr ht heq
  have hpR : ‖y‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hV (r : ℝ) (hr' : r ∈ S) : m ≤ ‖B.V (B.point r s y) r‖ := by
    have Hs := (H r hr').toIsRateBackground.toIsStaticBackground
    apply hmB Hs hmod
    rw [Regional.dist_point Hs _ hpR]
    exact (lt_of_not_ge hr).le
  have hF : TimeBound S t (fun r ↦ F r p) A := (hAB H ht hBd he hc hl hs hmod hpow s y hy).1
  have hl' : TimeBound S t l (A*B.ε) := (hAB H ht hBd he hc hl hs hmod hpow s y hy).2.1
  have hg : TimeBound S t (fun r ↦ g r p) (A/δ) := (hAB H ht hBd he hc hl hs hmod hpow s y hy).2.2 i
  obtain ⟨hTT,hTN⟩ := hGB H ht hBd he hc hl hs hmod hpow s y (e i) hy (by simp)
  have hv : TimeBound S t v I := hF.complex_inv hm (by
    have h := hV t ht
    have hp' : y ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
    change m ≤ ‖B.V (B.point t p.1 p.2) t‖ at h
    rw [centeredField_value Ht (p := p) hp',norm_mul] at h
    simpa only [pointPhase,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul] using h)
  have hb : TimeBound S t b (2*(A/δ)*I) := hg.mul hv
  have hdB : TimeBound S t db (D*B.ε/δ) := by
    have h := (hTN.mul hv).sub ((hg.mul hl').mul (hv.mul hv))
    have heq (r : ℝ) (_hr : r ∈ S) : db r = along (T r) (g r) p*v r-g r p*l r*(v r*v r) := by
      unfold db
      rw [pow_two]
    refine (h.congr ht heq).mono ?_
    change 2*(G*B.ε/δ)*I+2*(2*(A/δ)*(A*B.ε))*(2*I*I) ≤ D*B.ε/δ
    calc
      _ = (2*G*I+8*A^2*I^2)*B.ε/δ := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
        unfold D
        nlinarith only [mul_nonneg (sq_nonneg A) (sq_nonneg I)]) Ht.scales.2.2.2.1.le) hδ.le
  have hψ : ‖((B.cut ‖y‖*liftCutoff B p : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Regional.cut_mem B _).1]
    exact (mul_le_mul (Regional.cut_mem B _).2 (gram_cutoff_abs_le B y) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hI₂ : ‖(2*Complex.I : ℂ)‖ = 2 := by rw [norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
  have hS := (hTT.neg.mul hb).sub ((((hl'.mul hv).im.ofReal.const_mul (2*Complex.I)).mul hF).mul hdB)
  have hEq (r : ℝ) (hr' : r ∈ S) : centeredCorrection B i p r =
      ((B.cut ‖y‖*liftCutoff B p : ℝ) : ℂ)*(-(along (T r) (along (T r) (F r)) p)*b r-
        2*Complex.I*((l r*v r).im:ℂ)*F r p*db r) := by
    have h := centered_correction_formula (H r hr') (p := p) hy i (norm_pos_iff.mp (hm.trans_le (hV r hr')))
    unfold centeredCorrection
    rw [mul_div_assoc,h,Complex.ofReal_mul]
    ring
  refine ((hS.const_mul _).congr ht hEq).mono ?_
  rw [hI₂]
  refine (mul_le_of_le_one_left (by have := Ht.scales.2.2.2.1; positivity) hψ).trans ?_
  change 2*(G*B.ε^2)*(2*(A/δ)*I)+2*(2*(2*(2*(A*B.ε)*I))*A)*(D*B.ε/δ) ≤ C*B.ε^2/δ
  simp only [C,div_eq_mul_inv]
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
