/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRotated
public import GPFilament.Linear.LiftRateAreaSecond
import GPFilament.Linear.LiftRateComponents
import GPFilament.Linear.LiftRateConnectionWeights
import GPFilament.Linear.LiftStaticExteriorNormal
import GPFilament.Linear.LiftStaticTimeJet

/-! # The exterior phase and amplitude bounds for the second material lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 650000 in
theorem second_material_lift_exterior_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        let r := ‖y‖
        let x := B.point t s y
        let V := B.V x t
        let Z := Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (timeLift B a) x t
        |⟪Complex.I*V,Z⟫_ℝ| ≤ C*B.c*‖a s‖*(r⁻¹^2+B.ε^(1/8:ℝ)/r+B.ε^(9/8:ℝ)) ∧
          |⟪V,Z⟫_ℝ| ≤ C*B.c*‖a s‖*(r⁻¹+B.ε^(1/8:ℝ)) := by
  obtain ⟨A,hA,hAB⟩ := exteriorSum_time_bounds hw K P
  let k := max 0 K
  let M₀ := k*(4*(P.factorial : ℝ)*Real.exp 1)+9
  let N := k*(40*k^7+32*k^5+35*k^3)+9*k^2/2
  let M := M₀+3*k/2+N+1
  let U := Real.exp (k*(4*(P.factorial : ℝ)*Real.exp 1)+3)
  let C := U^2*(w 1)⁻¹*(2+6*M+4*M^2)*A
  have hM₀ : 0 ≤ M₀ := by unfold M₀; positivity
  have hM : 0 ≤ M := by unfold M N; positivity
  have hw₁ := hw.pos one_pos
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ tH t ht a ha hp hd he s y hr hy r x V Z
  have H := tH t ht
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hk : k = K := max_eq_right hK.le
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have he₀ := H.scales.2.2.2.1
  have hT := H.toIsMovingTube.positive.2.1
  have hχ := gram_cutoff_abs_le B y
  let δ := B.ε^(1/8:ℝ)
  let η := B.ε^(9/8:ℝ)
  let χ := matchingCutoff (B.R/4) y
  let b := fieldDivergence (B.Y · t) x / 2
  let m₁ := valueTimeJet B.T μ s y 1 t
  let m₂ := valueTimeJet B.T μ s y 2 t
  let G := exteriorSum w B μ a s y t
  let j := exteriorSumRate w B μ a s y 1 t
  let J := exteriorSumRate w B μ a s y 2 t
  obtain ⟨b₁,hb₁,hb₁B⟩ := material_divergence_rate tH ht hd s hy
  let F := J + 2*(m₁+(b : ℂ))*j + ((m₁+(b : ℂ))^2+(m₂+(b₁ : ℂ)))*G
  have hb : |b| ≤ 3*K/2 := by
    unfold b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (LiftStatic.lift_divergence_le H _) (by norm_num)
  let D : Set ℝ² := {z | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],(gram_scaled_radius H hd hy₀).2⟩
  have hm₁ : ‖m₁‖ ≤ M₀/r := by
    have H' := gram_hasDeriv_jet_t hT hD hyD H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
    have h := H'.derivWithin (uniqueDiffOn_Icc hT t ht)
    simp only [gramJetValue_zero] at h
    change derivWithin (μ s y) (Icc 0 B.T) t = m₁ at h
    rw [← h]
    simpa only [M₀,hk] using LiftStatic.modulus_time_le H hd he s hr hy₀
  have hm₂ : ‖m₂‖ ≤ M₀/r+δ := by
    have e := (gram_jet_eval_le (fun _ ↦ (0:ℝ²)) (fun i ↦ Fin.elim0 i) 0 2 s y t (F := μ)).trans
      (modulus_time₂_bounds H hd he s hr hy₀).1
    change ‖m₂‖ ≤ _ at e
    exact e.trans (add_le_add (div_le_div_of_nonneg_right (by dsimp only [M₀]; rw [hk]; linarith) hr₀.le) le_rfl)
  have hδ : 0 ≤ δ := Real.rpow_nonneg he₀.le _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one he₀.le he (by norm_num)
  have hη : 0 ≤ η := Real.rpow_nonneg he₀.le _
  have hMr : M₀ ≤ M := by
    dsimp only [M,N]
    nlinarith only [show 0 ≤ 3*k/2+(k*(40*k^7+32*k^5+35*k^3)+9*k^2/2) by positivity]
  have hxr : |(m₁+(b : ℂ)).re| ≤ M := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact ((abs_add_le ..).trans (add_le_add ((Complex.abs_re_le_norm m₁).trans
      (hm₁.trans (div_le_self hM₀ hr₁))) hb)).trans (by
        dsimp only [M]
        rw [← hk]
        linarith only [show 0 ≤ N by unfold N; positivity])
  have hxi : |(m₁+(b : ℂ)).im| ≤ M/r := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using
      (Complex.abs_im_le_norm m₁).trans (hm₁.trans (div_le_div_of_nonneg_right hMr hr₀.le))
  have hyr : |(m₂+(b₁ : ℂ)).re| ≤ M := by
    rw [Complex.add_re,Complex.ofReal_re]
    have h₀ : |m₂.re| ≤ M₀+1 := (Complex.abs_re_le_norm m₂).trans
      (hm₂.trans (add_le_add (div_le_self hM₀ hr₁) hδ₁))
    have h₁ : |b₁| ≤ N := by simpa only [N,hk] using hb₁B
    exact ((abs_add_le ..).trans (add_le_add h₀ h₁)).trans (by
      dsimp only [M]
      linarith only [show 0 ≤ 3*k/2 by positivity])
  have hyi : |(m₂+(b₁ : ℂ)).im| ≤ M/r+δ := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using
      (Complex.abs_im_le_norm m₂).trans (hm₂.trans
        (add_le_add (div_le_div_of_nonneg_right hMr hr₀.le) le_rfl))
  obtain ⟨hGr,hGi,hjr,hji,hJr,hJi⟩ := hAB H hd he a s y hr hy
  obtain ⟨hFr,hFi⟩ := exterior_second_components hr₁ (mul_nonneg hA (norm_nonneg (a s)))
    hM hδ hη hGr hGi hjr hji hJr hJi hxr hxi hyr hyi
  have hwr : w 1 ≤ w r := hw.toGL.strictMonoOn.monotoneOn (by norm_num) hr₀.le hr₁
  have hwr₀ := hw₁.trans_le hwr
  have hwχ : |χ / w r| ≤ (w 1)⁻¹ := by
    rw [abs_div,abs_of_pos hwr₀,← one_div]
    exact (div_le_div_of_nonneg_right hχ hwr₀.le).trans (div_le_div_of_nonneg_left zero_le_one hw₁ hwr)
  have hV : ‖V‖ ≤ U := by
    simpa only [U,hk] using LiftStatic.exterior_field_upper hw H hd he s hr hy₀
  have heq : Z = V * ((B.c*(χ/w r) : ℝ) : ℂ) * (Complex.I*F) := by
    have hf := H.tubeField t ht s y (mem_ball_zero_iff.mpr hyD.2)
    have h := rotated_second_lift tH ht hd s hr hy hw ha hp hb₁
    change Z = _
    unfold Z V
    rw [h,hf.1,hf.2 hyD.1,← vortex_eq,residual_vortex_value w (norm_ne_zero_iff.mp hr₀.ne')]
    dsimp only [r,x,χ,F,m₂,m₁,valueTimeJet,b,G,j,J,residualAmplitude]
    push_cast
    have hwc : (w ‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hwr₀.ne'
    field_simp [hwc]
    ring
  have hphase : ⟪Complex.I*V,Z⟫_ℝ = ‖V‖^2 * (B.c*(χ/w r)*F.re) := by
    rw [heq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  have hamp : ⟪V,Z⟫_ℝ = -(‖V‖^2 * (B.c*(χ/w r)*F.im)) := by
    rw [heq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hB : ‖V‖^2 ≤ U^2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  have H' {v e : ℝ} (hv : |v| ≤ (2+6*M+4*M^2)*(A*‖a s‖)*e) :
      |‖V‖^2*(B.c*(χ/w r)*v)| ≤ C*B.c*‖a s‖*e := by
    simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖V‖),abs_of_nonneg hc]
    have h := mul_le_mul hB
      (mul_le_mul (mul_le_mul_of_nonneg_left hwχ hc) hv (abs_nonneg _) (by positivity))
      (by positivity) (sq_nonneg U)
    exact h.trans_eq (by unfold C; ring)
  rw [hphase,hamp,abs_neg]
  exact ⟨H' hFr,H' hFi⟩

end GPFilament.LiftRate

end
