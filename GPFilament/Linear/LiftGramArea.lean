/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramParameter
import GPFilament.Linear.LiftTube
import GPFilament.Phase.Derivatives

/-! # The area density and its two parameter derivatives -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem gram_background_K {w K P B μ t} (H : IsLiftBackground w K P B μ t) : 1 ≤ K :=
  H.scales.2.2.2.2.2.1.trans H.scales.2.2.2.2.2.2.1

theorem gram_speed_pos {w K P B μ t} (H : IsLiftBackground w K P B μ t) :
    0 < speed B.γ t :=
  (inv_pos.mpr (zero_lt_one.trans_le (gram_background_K H))).trans_le H.speed_mem.1

theorem gram_area_eq {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ}
    (ht : t ∈ Icc 0 B.T) (s : ℝ) (y : ℝ²) :
    B.area t s y = speed B.γ t - (B.ε / speed B.γ t) *
      (⟪iteratedDeriv 2 (B.γ · t) s, B.e₁ s t⟫_ℝ * y 0 +
        ⟪iteratedDeriv 2 (B.γ · t) s, B.e₂ s t⟫_ℝ * y 1) := by
  have he := H.positive.2.2.1
  have hsp : 0 < speed B.γ t := (div_pos_iff_of_pos_right he).mp (H.tubes t ht).framed.pos
  have hγ : ContDiff ℝ ∞ (B.γ · t) := contDiffOn_univ.mp <|
    (H.frameSmooth B.γ (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx ↦ ⟨hx,ht⟩)
  have heq : deriv (B.curve t) = fun u ↦ B.ε⁻¹ • deriv (B.γ · t) u := by
    funext u
    exact deriv_const_smul B.ε⁻¹ (hγ.differentiable (by simp) u)
  have hdγ : ContDiff ℝ ∞ (deriv (B.γ · t)) := (hγ.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'
  have heq₂ : deriv (deriv (B.curve t)) s = B.ε⁻¹ • iteratedDeriv 2 (B.γ · t) s := by
    rw [heq]
    change deriv (B.ε⁻¹ • deriv (B.γ · t)) s = _
    rw [deriv_const_smul B.ε⁻¹ (hdγ.differentiable (by simp) s),
      show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [FilamentData.area,tubeFactor,residual_inner_plane,normalCurvature,heq₂,
    Matrix.cons_val_zero,Matrix.cons_val_one,real_inner_smul_left]
  field_simp [he.ne',hsp.ne']

theorem gram_area_value {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ)
    {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    |B.area t s y| ≤ (3 / 2) * K ∧
      |B.area t s y - speed B.γ t| ≤ K ^ 2 * B.ε * ‖y‖ := by
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have h := Exterior.tubeFactor_bounds (LiftGeometry.large_tube H.toIsMovingTube ht) s
    (hy.trans (by linarith : B.R ≤ 2 * B.R))
  unfold FilamentData.area
  have hsp := gram_speed_pos H
  constructor
  · rw [abs_of_nonneg (mul_nonneg hsp.le (by linarith [h.1]))]
    exact (mul_le_mul H.speed_mem.2 h.2 (by linarith [h.1]) hK).trans_eq (mul_comm _ _)
  · unfold tubeFactor
    rw [mul_sub, mul_one, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg hsp.le]
    calc
      _ ≤ speed B.γ t * (‖normalCurvature _ _ _ _ s‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hsp.le
      _ ≤ K * ((K * B.ε) * ‖y‖) :=
        mul_le_mul H.speed_mem.2 (mul_le_mul_of_nonneg_right (H.curvature s) (norm_nonneg _))
          (by positivity) hK
      _ = _ := by ring

/-- Each of the curve and frame sections has bounded parameter derivatives. -/
theorem gram_curve_section {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)))
    (p : GramParameter) (s : ℝ) {k : ℕ} (hk : k ≤ 3) :
    ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ iteratedDeriv k (f · b) a) s t)
      c (p.domain B.T) (p.point s t) ∧ ‖c‖ ≤ K := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  cases p
  · have hs : ContDiff ℝ ∞ (f · t) := contDiffOn_univ.mp <|
      (H.frameSmooth f hf).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x hx ↦ ⟨hx,ht⟩)
    have hj : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n (f · t)) := by
      intro n
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using hs
      | succ n ih => rw [iteratedDeriv_succ]; exact (ih.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'
    have hd := ((hj k).differentiable (by simp) s).hasDerivAt
    refine ⟨_,hd.hasDerivWithinAt,?_⟩
    rw [← iteratedDeriv_succ]
    simpa only [iteratedDerivWithin_zero] using H.curveJets f hf (k + 1) (by omega) 0 (by decide) s
  · have hj : ∀ n : ℕ, ContDiffOn ℝ ∞
        (fun a : ℝ × ℝ ↦ iteratedDeriv n (f · a.2) a.1) (univ ×ˢ Icc 0 B.T) := by
      intro n
      induction n with
      | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using H.frameSmooth f hf
      | succ n ih =>
        simpa only [iteratedDeriv_succ] using
          PhaseKernel.spatial_deriv_smooth (uniqueDiffOn_Icc hT)
            (f := fun a b ↦ iteratedDeriv n (f · b) a) ih
    have hs : ContDiffOn ℝ ∞ (fun τ ↦ iteratedDeriv k (f · τ) s) (Icc 0 B.T) :=
      (hj k).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨mem_univ s,hx⟩)
    refine ⟨_,(hs.differentiableOn (by simp) t ht).hasDerivWithinAt,?_⟩
    simpa only [iteratedDerivWithin_one] using H.curveJets f hf k (by omega) 1 (by decide) s

theorem gram_speed_section {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (p : GramParameter) (s : ℝ) :
    ∃ c, HasDerivWithinAt (p.sectionFn (fun _ τ ↦ speed B.γ τ) s t)
      c (p.domain B.T) (p.point s t) ∧ |c| ≤ K := by
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  cases p
  · exact ⟨0,hasDerivWithinAt_const _ _ _,by simpa using hK⟩
  · obtain ⟨c,hc,hcK⟩ := gram_curve_section H (f := B.γ) (by simp) .time 0 (k := 1) (by decide)
    let v := deriv (B.γ · t) 0
    have hv : 0 < ‖v‖ := gram_speed_pos H
    change HasDerivWithinAt (fun τ ↦ iteratedDeriv 1 (B.γ · τ) 0)
      c (Icc 0 B.T) t at hc
    simp only [iteratedDeriv_one] at hc
    have hn := hc.norm_sq.sqrt (pow_ne_zero 2 hv.ne')
    rw [show (fun τ ↦ Real.sqrt (‖deriv (B.γ · τ) 0‖ ^ 2)) =
      (fun τ ↦ speed B.γ τ) from funext (fun τ ↦ Real.sqrt_sq (norm_nonneg _))] at hn
    have he : (2 * ⟪deriv (B.γ · t) 0,c⟫_ℝ) /
        (2 * √(‖deriv (B.γ · t) 0‖ ^ 2)) = ⟪v,c⟫_ℝ / ‖v‖ := by
      change (2 * ⟪v,c⟫_ℝ) / (2 * √(‖v‖ ^ 2)) = ⟪v,c⟫_ℝ / ‖v‖
      rw [Real.sqrt_sq (norm_nonneg _)]
      field_simp
    rw [he] at hn
    refine ⟨_,hn,?_⟩
    rw [abs_div,abs_of_pos hv]
    exact (div_le_iff₀ hv).2 ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hcK hv.le).trans_eq (mul_comm _ _)))

set_option maxHeartbeats 1000000 in
theorem gram_area_section {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (p : GramParameter) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ B.area b a y) s t)
      c (p.domain B.T) (p.point s t) ∧ |c| ≤ K + 16 * K ^ 3 + 8 * K ^ 5 := by
  let S := p.domain B.T
  let x := p.point s t
  let g := p.sectionFn (fun _ τ ↦ speed B.γ τ) s t
  let a := p.sectionFn (fun u τ ↦ iteratedDeriv 2 (B.γ · τ) u) s t
  let e₁ := p.sectionFn B.e₁ s t
  let e₂ := p.sectionFn B.e₂ s t
  obtain ⟨g',hg,hg'⟩ := gram_speed_section H p s
  obtain ⟨a',ha,ha'⟩ := gram_curve_section H (f := B.γ) (by simp) p s (k := 2) (by decide)
  obtain ⟨b',hb,hb'⟩ := gram_curve_section H (f := B.e₁) (by simp) p s (k := 0) (by decide)
  obtain ⟨c',hc,hc'⟩ := gram_curve_section H (f := B.e₂) (by simp) p s (k := 0) (by decide)
  have he := H.toIsMovingTube.positive.2.2.1
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hsp : 0 < g x := by simpa [g,x] using gram_speed_pos H
  have hsInv : (g x)⁻¹ ≤ K := by
    have h := H.speed_mem.1
    have hn : 0 < K := zero_lt_one.trans_le (gram_background_K H)
    simpa [g,x] using (inv_le_inv₀ (gram_speed_pos H) (inv_pos.mpr hn)).mpr h
  have hza : ‖a x‖ ≤ K := by
    simpa [a,x,iteratedDerivWithin_zero] using H.curveJets B.γ (by simp) 2 (by decide) 0 (by decide) s
  have hzb : ‖e₁ x‖ ≤ K := by
    simpa [e₁,x,iteratedDerivWithin_zero,iteratedDeriv_zero] using H.curveJets B.e₁ (by simp) 0 (by decide) 0 (by decide) s
  have hzc : ‖e₂ x‖ ≤ K := by
    simpa [e₂,x,iteratedDerivWithin_zero,iteratedDeriv_zero] using H.curveJets B.e₂ (by simp) 0 (by decide) 0 (by decide) s
  have hg₀ : HasDerivWithinAt g g' S x := hg
  have ha₀ : HasDerivWithinAt a a' S x := ha
  have hb₀ : HasDerivWithinAt e₁ b' S x := by simpa only [e₁,iteratedDeriv_zero,GramParameter.sectionFn] using hb
  have hc₀ : HasDerivWithinAt e₂ c' S x := by simpa only [e₂,iteratedDeriv_zero,GramParameter.sectionFn] using hc
  let F := (fun u ↦ ⟪a u,e₁ u⟫_ℝ * y 0) + (fun u ↦ ⟪a u,e₂ u⟫_ℝ * y 1)
  let F' := (⟪a' ,e₁ x⟫_ℝ + ⟪a x,b'⟫_ℝ) * y 0 + (⟪a' ,e₂ x⟫_ℝ + ⟪a x,c'⟫_ℝ) * y 1
  have hF : HasDerivWithinAt F F' S x := by
    simpa only [F,F',add_comm ⟪a x,b'⟫_ℝ,add_comm ⟪a x,c'⟫_ℝ] using
      ((ha₀.inner ℝ hb₀).mul_const (y 0)).add ((ha₀.inner ℝ hc₀).mul_const (y 1))
  have hinner {u v : ℝ³} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) : |⟪u,v⟫_ℝ| ≤ K ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hu hv (norm_nonneg _) hK).trans_eq (by ring))
  have hF₀ : |F x| ≤ 2 * K ^ 2 * ‖y‖ := by
    simp only [F,Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact (add_le_add
      (mul_le_mul (hinner hza hzb) (EuclideanSpace.abs_apply_le_norm _ _) (abs_nonneg _) (sq_nonneg _))
      (mul_le_mul (hinner hza hzc) (EuclideanSpace.abs_apply_le_norm _ _) (abs_nonneg _) (sq_nonneg _))).trans_eq (by ring)
  have hF₁ : |F'| ≤ 4 * K ^ 2 * ‖y‖ := by
    unfold F'
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact (add_le_add
      (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hinner ha' hzb) (hinner hza hb')))
        (EuclideanSpace.abs_apply_le_norm _ _) (abs_nonneg _) (by positivity))
      (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hinner ha' hzc) (hinner hza hc')))
        (EuclideanSpace.abs_apply_le_norm _ _) (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hder := hg₀.sub (((hg₀.inv hsp.ne').const_mul B.ε).mul hF)
  have hEq : EqOn (fun u ↦ g u - B.ε * (g u)⁻¹ * F u)
      (p.sectionFn (fun a b ↦ B.area b a y) s t) S := by
    intro u hu
    cases p with
    | along =>
      simpa only [g,a,e₁,e₂,F,GramParameter.sectionFn,div_eq_mul_inv,Pi.add_apply] using
        (gram_area_eq H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 u y).symm
    | time =>
      simpa only [g,a,e₁,e₂,F,GramParameter.sectionFn,div_eq_mul_inv,Pi.add_apply] using
        (gram_area_eq H.toIsMovingTube hu s y).symm
  have hx : x ∈ S := p.mem_domain H.scales.2.2.2.2.2.2.2.2
  refine ⟨_,hder.congr hEq.symm (hEq hx).symm,?_⟩
  have hInv' : |-g' / (g x) ^ 2| ≤ K ^ 3 := by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg (g x)),div_eq_mul_inv,← inv_pow]
    exact (mul_le_mul hg' (pow_le_pow_left₀ (inv_nonneg.mpr hsp.le) hsInv 2)
      (sq_nonneg _) hK).trans_eq (by ring)
  have hεr := (gram_scaled_radius H hd hy).1
  have hrest : |B.ε * (-g' / g x ^ 2) * F x + B.ε * (g x)⁻¹ * F'| ≤
      16 * K ^ 3 + 8 * K ^ 5 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg he.le,abs_of_nonneg (inv_nonneg.mpr hsp.le)]
    calc
      _ ≤ (B.ε * K ^ 3) * (2 * K ^ 2 * ‖y‖) + (B.ε * K) * (4 * K ^ 2 * ‖y‖) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hInv' he.le) hF₀ (abs_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hsInv he.le) hF₁ (abs_nonneg _) (by positivity))
      _ = (2 * K ^ 5 + 4 * K ^ 3) * (B.ε * ‖y‖) := by ring
      _ ≤ (2 * K ^ 5 + 4 * K ^ 3) * 4 := mul_le_mul_of_nonneg_left hεr (by positivity)
      _ = _ := by ring
  exact ((abs_sub _ _).trans (add_le_add hg' hrest)).trans_eq (by ring)


end GPFilament.LiftSize

end
