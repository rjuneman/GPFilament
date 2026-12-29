/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateArea
public import GPFilament.Linear.LiftRateMaterial
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube

/-! # The difference between the rate of tube area and the common length rate -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 600000 in
theorem area_time_gap {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) (y : ℝ²) :
    |derivWithin (fun r ↦ B.area r s y) (Icc 0 B.T) t - derivWithin (speed B.γ) (Icc 0 B.T) t| ≤
      (2*K^5 + 4*K^3)*B.ε*‖y‖ := by
  let S := Icc 0 B.T
  let g := speed B.γ
  let v (r : ℝ) := iteratedDeriv 2 (B.γ · r) s
  let e₁ := B.e₁ s
  let e₂ := B.e₂ s
  let F (r : ℝ) := ⟪v r,e₁ r⟫_ℝ * y 0 + ⟪v r,e₂ r⟫_ℝ * y 1
  obtain ⟨g',hg,hg'⟩ := gram_speed_section H .time s
  obtain ⟨v',hv,hv'⟩ := gram_curve_section H (f := B.γ) (by simp) .time s (k := 2) (by decide)
  obtain ⟨e₁',he₁,he₁'⟩ := gram_curve_section H (f := B.e₁) (by simp) .time s (k := 0) (by decide)
  obtain ⟨e₂',he₂,he₂'⟩ := gram_curve_section H (f := B.e₂) (by simp) .time s (k := 0) (by decide)
  have he := H.scales.2.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hU := uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1 t ht
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hg₀ := gram_speed_pos H
  have hgi := inv_anti₀ (inv_pos.mpr hK) H.speed_mem.1
  rw [inv_inv] at hgi
  have Hgv : HasDerivWithinAt g g' S t := hg
  have Hv : HasDerivWithinAt v v' S t := hv
  have H₁ : HasDerivWithinAt e₁ e₁' S t := by
    simpa only [e₁,GramParameter.sectionFn,GramParameter.domain,GramParameter.point,iteratedDeriv_zero] using he₁
  have H₂ : HasDerivWithinAt e₂ e₂' S t := by
    simpa only [e₂,GramParameter.sectionFn,GramParameter.domain,GramParameter.point,iteratedDeriv_zero] using he₂
  let F' := (⟪v t,e₁'⟫_ℝ+⟪v',e₁ t⟫_ℝ)*y 0 + (⟪v t,e₂'⟫_ℝ+⟪v',e₂ t⟫_ℝ)*y 1
  have hF : HasDerivWithinAt F F' S t :=
    (((Hv.inner ℝ H₁).mul_const (y 0)).add ((Hv.inner ℝ H₂).mul_const (y 1)))
  have hnorm (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedDeriv j (f · t) s‖ ≤ K := by
    simpa only [iteratedDerivWithin_zero] using H.curveJets f hf j hj 0 (by decide) s
  have hv₀ := hnorm B.γ (by simp) 2 (by decide)
  have h₁ : ‖e₁ t‖ ≤ K := by simpa only [e₁,iteratedDeriv_zero] using hnorm B.e₁ (by simp) 0 (by decide)
  have h₂ : ‖e₂ t‖ ≤ K := by simpa only [e₂,iteratedDeriv_zero] using hnorm B.e₂ (by simp) 0 (by decide)
  have hamb {x z : ℝ³} (hx : ‖x‖ ≤ K) (hz : ‖z‖ ≤ K) : |⟪x,z⟫_ℝ| ≤ K^2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hx hz (norm_nonneg _) hK.le).trans_eq (by ring))
  have hyB {u : ℝ} {M : ℝ} (hu : |u| ≤ M) (i : Fin 2) : |u*y i| ≤ M*‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul hu (EuclideanSpace.abs_apply_le_norm _ _) (abs_nonneg _) ((abs_nonneg _).trans hu)
  have hFB : |F t| ≤ 2*K^2*‖y‖ :=
    ((abs_add_le ..).trans (add_le_add (hyB (hamb hv₀ h₁) 0) (hyB (hamb hv₀ h₂) 1))).trans_eq (by ring)
  have hF'B : |F'| ≤ 4*K^2*‖y‖ := by
    have H₀ := (abs_add_le ⟪v t,e₁'⟫_ℝ ⟪v',e₁ t⟫_ℝ).trans (add_le_add (hamb hv₀ he₁') (hamb hv' h₁))
    have H₁ := (abs_add_le ⟪v t,e₂'⟫_ℝ ⟪v',e₂ t⟫_ℝ).trans (add_le_add (hamb hv₀ he₂') (hamb hv' h₂))
    exact ((abs_add_le ..).trans (add_le_add (hyB H₀ 0) (hyB H₁ 1))).trans_eq (by ring)
  have hEq : EqOn (fun r ↦ B.area r s y) (fun r ↦ g r - B.ε*(g r)⁻¹*F r) S := by
    intro r hr
    simpa only [g,F,v,e₁,e₂,div_eq_mul_inv] using gram_area_eq H.toIsMovingTube hr s y
  have hder := (Hgv.sub (((Hgv.inv hg₀.ne').const_mul B.ε).mul hF)).congr hEq (hEq ht)
  have hh := hder.derivWithin hU
  have hh' := Hgv.derivWithin hU
  change derivWithin (speed B.γ) S t = g' at hh'
  rw [hh,hh',sub_sub_cancel_left,abs_neg]
  have hInv : |-g'/(g t)^2| ≤ K^3 := by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg (g t)),div_eq_mul_inv,← inv_pow]
    exact (mul_le_mul hg' (pow_le_pow_left₀ (inv_nonneg.mpr hg₀.le) hgi 2)
      (sq_nonneg _) hK.le).trans_eq (by ring)
  have h₃ : |B.ε*(-g'/(g t)^2)*F t| ≤ (B.ε*K^3)*(2*K^2*‖y‖) := by
    rw [abs_mul,abs_mul,abs_of_nonneg he.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hInv he.le) hFB (abs_nonneg _) (by positivity)
  have h₄ : |B.ε*(g t)⁻¹*F'| ≤ (B.ε*K)*(4*K^2*‖y‖) := by
    rw [abs_mul,abs_mul,abs_of_nonneg he.le,abs_of_nonneg (inv_nonneg.mpr hg₀.le)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgi he.le) hF'B (abs_nonneg _) (by positivity)
  exact ((abs_add_le ..).trans (add_le_add h₃ h₄)).trans_eq (by ring)

/-- The nonuniform part of the divergence has an extra normal distance factor. -/
theorem materialLength_remainder {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    |fieldDivergence (B.Y · t) (B.point t s y) / 2 - lengthRate B t| ≤
      (2*K^6 + 4*K^4 + K^5)*B.ε*‖y‖ := by
  have Ht := H t ht
  let S := Icc 0 B.T
  let g := speed B.γ t
  let a := B.area t s y
  let b := fieldDivergence (B.Y · t) (B.point t s y)
  let g' := derivWithin (speed B.γ) S t
  let a' := derivWithin (fun r ↦ B.area r s y) S t
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hT := Ht.toIsMovingTube.positive.2.1
  have hg : 0 < g := gram_speed_pos Ht
  have hgInv : g⁻¹ ≤ K := by
    have H' := inv_anti₀ (inv_pos.mpr hK) Ht.speed_mem.1
    rwa [inv_inv] at H'
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hfac := (Exterior.tubeFactor_bounds (LiftGeometry.large_tube Ht.toIsMovingTube ht) s
    (hy₀.trans (by linarith : B.R ≤ 2*B.R))).1
  have ha : K⁻¹ / 2 ≤ a := by
    unfold a FilamentData.area
    exact (by ring : K⁻¹/2 = K⁻¹*(1/2)).le.trans
      (mul_le_mul Ht.speed_mem.1 hfac (by norm_num) hg.le)
  have ha₀ : 0 < a := (half_pos (inv_pos.mpr hK)).trans_le ha
  have haInv : a⁻¹ ≤ 2*K := by
    have H' := inv_anti₀ (half_pos (inv_pos.mpr hK)) ha
    simpa only [inv_div,div_inv_eq_mul] using H'
  obtain ⟨j,hj,hjB⟩ := gram_speed_section Ht .time s
  have hg' : |g'| ≤ K := by
    have h := hj.derivWithin (uniqueDiffOn_Icc hT t ht)
    change g' = j at h
    simpa only [h] using hjB
  have hb : a' = b*a :=
    (area_material_derivative H ht s hy).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hDiffA : |a'-g'| ≤ (2*K^5 + 4*K^3)*B.ε*‖y‖ := area_time_gap Ht s y
  have haDiff : |g-a| ≤ K^2*B.ε*‖y‖ := by
    rw [abs_sub_comm]
    exact (gram_area_value Ht s hy₀).2
  change |b/2-g'/(2*g)| ≤ _
  rw [show b/2-g'/(2*g) = (a'-g')*a⁻¹/2 + g'*(g-a)*a⁻¹*g⁻¹/2 by
    rw [hb]
    field_simp [ha₀.ne',hg.ne']
    ring]
  have e₁ : |(a'-g')*a⁻¹/2| ≤ (2*K^6+4*K^4)*B.ε*‖y‖ := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hDiffA haInv (inv_nonneg.mpr ha₀.le) (by positivity)) (by norm_num)).trans_eq (by ring)
  have e₂ : |g'*(g-a)*a⁻¹*g⁻¹/2| ≤ K^5*B.ε*‖y‖ := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_mul,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr ha₀.le),abs_of_nonneg (inv_nonneg.mpr hg.le)]
    have H₁ := mul_le_mul hg' haDiff (abs_nonneg _) hK.le
    have H₂ := mul_le_mul H₁ haInv (inv_nonneg.mpr ha₀.le) (by positivity)
    have H₃ := mul_le_mul H₂ hgInv (inv_nonneg.mpr hg.le) (by positivity)
    exact (div_le_div_of_nonneg_right H₃ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  exact ((abs_add_le ..).trans (add_le_add e₁ e₂)).trans_eq (by ring)

end GPFilament.LiftRate

end
