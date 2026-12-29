/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateDriftProjection
import GPFilament.Linear.LiftRateRealLogBounds
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # Phase projections with one time derivative and a frozen test field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem real_inner_mul_self (v q : ℂ) : ⟪v,v*q⟫_ℝ = ‖v‖^2*q.re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im]
  ring

set_option maxHeartbeats 850000 in
theorem centered_exterior_normal_projection {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R → ∀ i : Fin 2,
        let p : Q := (s,y)
        TimeBound (Icc 0 B.T) t (fun r ↦ ⟪centeredField B p p t,along (vertical (e i)) (centeredField B p · r) p⟫_ℝ)
          (C/‖y‖^2) := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  obtain ⟨J,hJ,hJB⟩ := exterior_normal_log_time_bound hw K P
  obtain ⟨m,hm,hmB⟩ := Regional.lower_V_off_core hw
  let k := max 0 K
  let M := k*(4*(P.factorial:ℝ)*Real.exp 1)+6
  let C := 4*J+16*M*A/m
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hmod hpow s y hr hy i p
  let S := Icc 0 B.T
  let F (r : ℝ) := centeredField B p p r
  let n (r : ℝ) := along (vertical (e i)) (centeredField B p · r) p
  let q (r : ℝ) := n r/F r
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hε := Ht.scales.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hpR : ‖y‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hV (r : ℝ) (ht' : r ∈ S) : m ≤ ‖F r‖ ∧ ‖F r‖ ≤ 2 := by
    have Hs := (H r ht').toIsRateBackground.toIsStaticBackground
    have h' : B.r₁ ≤ B.dist r (B.point r s y) := by rwa [Regional.dist_point Hs _ hpR]
    have h₀ := hmB Hs hmod _ h'
    have h₁ := (remainder_outer_V hw (H r ht') hd' hmod s hr hy).2
    have hp' : y ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
    change m ≤ ‖B.V (B.point r p.1 p.2) r‖ at h₀
    change ‖B.V (B.point r p.1 p.2) r‖ ≤ 2 at h₁
    rw [centeredField_value (H r ht') (p := p) hp',norm_mul] at h₀ h₁
    simpa only [pointPhase,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul] using And.intro h₀ h₁
  have hn := (hAB H ht hBd he hc hl hs hmod hpow s y hy).2.2 i
  obtain ⟨z,hz,hzB⟩ := centered_exterior_value_rate Ht hd' he hw hmod s hr hy
  have hz' : ‖z‖ ≤ 2*M*B.ε := by
    unfold M
    rw [show k = K from max_eq_right (zero_le_one.trans (gram_background_K Ht))]
    exact hzB
  have hz : HasDerivWithinAt F z S t := hz
  have hn' : F t ≠ 0 := norm_pos_iff.mp (hm.trans_le (hV t ht).1)
  obtain ⟨q₁,hq₁⟩ : ∃ q₁, HasDerivWithinAt q q₁ S t := by
    obtain ⟨n₁,hn₁,_⟩ := hn.rate
    have hi := ((hasFDerivAt_inv hn').restrictScalars ℝ).comp_hasDerivWithinAt t hz
    have hn₁ : HasDerivWithinAt n n₁ S t := hn₁
    exact ⟨_,(hn₁.mul hi).congr (fun r _ ↦ div_eq_mul_inv (n r) (F r)) (div_eq_mul_inv (n t) (F t))⟩
  have hq : TimeBound S t (fun r ↦ (q r).re) (J/‖y‖^2) := by
    have h := hJB H ht hd' he hmod s y hr hy (e i)
    rw [show ‖e i‖ = 1 by simp,mul_one] at h
    exact h.congr ht (fun r hr' ↦ congrArg Complex.re (centeredField_normal_log (H r hr') (p := p) hy (e i)))
  obtain ⟨v,hv,hvB⟩ := hq.rate
  have hq₁re : |q₁.re| ≤ J/‖y‖^2 := by
    have he := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hq₁).derivWithin (uniqueDiffOn_Icc hT t ht)
    change derivWithin (fun r ↦ (q r).re) S t = q₁.re at he
    rw [← he,hv.derivWithin (uniqueDiffOn_Icc hT t ht),← Real.norm_eq_abs]
    exact hvB
  have hprod (r : ℝ) (hr' : r ∈ S) : n r = F r*q r := by
    unfold q
    have hn' := norm_pos_iff.mp (hm.trans_le (hV r hr').1)
    field_simp [hn']
  have hInner := ((hz.mul hq₁).congr hprod (hprod t ht))
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ (F t)
  have hD := L.hasFDerivAt.comp_hasDerivWithinAt t hInner
  have hF := (hV t ht).2
  have hqnorm : ‖q t‖ ≤ A/m/‖y‖ := by
    unfold q
    rw [norm_div]
    have hnB : ‖n t‖ ≤ A/‖y‖ := hn.value.trans (div_le_div_of_nonneg_left hA hr₀ (by linarith))
    exact (div_le_div₀ (by positivity) hnB hm (hV t ht).1).trans_eq (by ring)
  have hεr := (gram_scaled_radius Ht hd' (mem_ball_zero_iff.mp hy).le).1
  have hε' : B.ε ≤ 4/‖y‖ := (le_div_iff₀ hr₀).mpr hεr
  have hproj (z : ℂ) (hz : |z.re| ≤ J/‖y‖^2) : |⟪F t,F t*z⟫_ℝ| ≤ 4*J/‖y‖^2 := by
    rw [real_inner_mul_self,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hF 2) hz (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  have hproj₀ : |⟪F t,z*q t⟫_ℝ| ≤ (16*M*A/m)/‖y‖^2 := by
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [norm_mul]
    refine (mul_le_mul hF (mul_le_mul (hz'.trans (mul_le_mul_of_nonneg_left hε' (by positivity))) hqnorm
      (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans_eq ?_
    rw [pow_two]
    field_simp [hm.ne',hr₀.ne']
    ring
  refine ⟨?_,_,hD,?_⟩
  · change |⟪F t,n t⟫_ℝ| ≤ _
    rw [hprod t ht]
    exact (hproj _ (by simpa only [Real.norm_eq_abs] using hq.value)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  · change |⟪F t,z*q t+F t*q₁⟫_ℝ| ≤ _
    rw [add_comm (z*q t),inner_add_right]
    exact ((abs_add_le ..).trans (add_le_add (hproj _ hq₁re) hproj₀)).trans_eq (by unfold C; ring)

end GPFilament.LiftRate

end
