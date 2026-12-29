/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramExterior
public import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftGramCoreEstimates
import GPFilament.Linear.LiftTube

/-! # The parameter derivatives of the Gram density in the core -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1000000 in
theorem gram_core_derivative {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ p : GramParameter, ∀ s i j, ∀ y : ℝ², ‖y‖ ≤ B.r₁ → y ∈ ball 0 B.R →
        ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ gramDensity B i j a b y) s t)
          c (p.domain B.T) (p.point s t) ∧ |c| ≤ C := by
  obtain ⟨A,hA,hAw⟩ := gram_vortex_fderiv_le hw
  let G := max 0 (3 / 2 * K) + max 0 (K + 16 * K ^ 3 + 8 * K ^ 5)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨6 * G * (A + 4) * (A + 4), by positivity, ?_⟩
  intro P B μ t H hd hsmall p s i j y hr hy
  let S := p.domain B.T
  let x := p.point s t
  let D := ball (0 : ℝ²) (8 * B.d / B.ε)
  let W := GLSolvability.vortex w
  let Δ (a : ℝ) (z : ℝ²) (b : ℝ) := B.v a z b - W z
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hyD : y ∈ D := mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr
    (by linarith [H.scales.2.2.2.2.2.1])
  have hΔ : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ²) × ℝ ↦ Δ a.1.1 a.1.2 a.2) ((univ ×ˢ D) ×ˢ Icc 0 B.T) :=
    H.tubeSmooth.2.1.sub ((hw.toGL.contDiff_vortex.comp contDiff_fst.snd).contDiffOn)
  have hjet (n k q : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) (hq : q ≤ 1) :
      ‖tubeJet B.T Δ n k q s y t‖ ≤ 1 ∧
        (n = 1 → ‖tubeJet B.T B.Θ n k q s y t‖ ≤ 1) := by
    have h := H.coreJets n k q (by omega) (by omega) s y hyc
    rw [ite_eq_left hq] at h
    refine ⟨((le_max_left _ _).trans h).trans hsmall,?_⟩
    intro hn'
    subst n
    simpa only [Nat.one_ne_zero,ite_false] using ((le_max_right _ _).trans h).trans hsmall
  let v := p.sectionFn (fun a b ↦ B.v a y b) s t
  have hV : ‖W y‖ ≤ 1 := gram_vortex_norm_le hw y
  obtain ⟨hv,v',hv',hvB⟩ := p.value_hasDeriv_le hT isOpen_ball hyD hΔ ht s
    (fun k hk q hq ↦ (hjet 0 k q (by decide) hk hq).1)
  have hv'₀ : HasDerivWithinAt v v' S x := by
    have hh := hv'.add_const (W y)
    cases p <;> simpa [Δ,v,S,x,GramParameter.sectionFn,sub_add_cancel] using hh
  have hv₀ : ‖v x‖ ≤ 2 := by
    simp only [v,x,GramParameter.section_point]
    calc
      ‖B.v s y t‖ = ‖Δ s y t + W y‖ := by rw [show Δ s y t = B.v s y t - W y from rfl,sub_add_cancel]
      _ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hwD : ‖fderiv ℝ W y‖ ≤ A :=
    (hAw y).trans (mul_le_of_le_one_right hA
      ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2 (le_max_left _ _)))
  let z (j : Fin 2) := p.sectionFn (fun a b ↦ translationCore B b a j y) s t
  have hχ := gram_cutoff_abs_le B y
  have hz (j : Fin 2) : ‖z j x‖ ≤ A + 4 ∧
      ∃ c, HasDerivWithinAt (z j) c S x ∧ ‖c‖ ≤ A + 4 := by
    let u := EuclideanSpace.single j (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    obtain ⟨hν,ν',hν',hνB⟩ := p.normal_hasDeriv_le hT isOpen_ball hyD hΔ ht s u hu.le
      (fun k hk q hq ↦ (hjet 1 k q (by decide) hk hq).1)
    obtain ⟨hθ,θ',hθ',hθB⟩ := p.normal_hasDeriv_le hT isOpen_ball hyD H.tubeSmooth.1 ht s u hu.le
      (fun k hk q hq ↦ (hjet 1 k q (by decide) hk hq).2 rfl)
    have hder (a b : ℝ) (hb : b ∈ Icc 0 B.T) :
        fderiv ℝ (fun z ↦ Δ a z b) y =
          fderiv ℝ (fun z ↦ B.v a z b) y - fderiv ℝ W y := by
      let J (z : ℝ²) : (ℝ × ℝ²) × ℝ := ((a,z),b)
      have hJ : ContDiff ℝ ∞ J := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
      have hm : MapsTo J D ((univ ×ˢ D) ×ˢ Icc 0 B.T) :=
        fun z hz ↦ ⟨⟨mem_univ _,hz⟩,hb⟩
      have hbv : DifferentiableAt ℝ (fun z ↦ B.v a z b) y :=
        ((H.tubeSmooth.2.1.comp hJ.contDiffOn hm).contDiffAt
          (isOpen_ball.mem_nhds hyD)).differentiableAt (by simp)
      exact fderiv_sub hbv (hw.toGL.contDiff_vortex.differentiable (by simp) y)
    have hwDu : ‖fderiv ℝ W y u‖ ≤ A := by
      simpa only [hu,mul_one] using ((fderiv ℝ W y).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hwD (norm_nonneg u))
    have hν₀ : ‖fderiv ℝ (fun z ↦ B.v s z t) y u‖ ≤ A + 1 := by
      have hh := (norm_add_le (fderiv ℝ (fun z ↦ Δ s z t) y u) (fderiv ℝ W y u)).trans
        (add_le_add hν hwDu)
      rw [hder s t ht] at hh
      rw [IsSubApply.sub_apply,sub_add_cancel] at hh
      exact hh.trans_eq (add_comm _ _)
    let χ := matchingCutoff (B.R / 4) y
    have hχ₀ : ‖(χ : ℂ)‖ ≤ 1 := by simpa [χ,Complex.norm_real,Real.norm_eq_abs] using hχ
    constructor
    · simp only [z,x,GramParameter.section_point]
      unfold translationCore
      dsimp only
      rw [norm_mul]
      refine ((mul_le_mul_of_nonneg_right hχ₀ (norm_nonneg _))).trans ?_
      rw [one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
      exact (add_le_add hν₀ (mul_le_mul hθ
        (by simpa only [v,x,GramParameter.section_point] using hv₀) (norm_nonneg _) zero_le_one)).trans (by linarith)
    · let V₁ := p.sectionFn (fun a b ↦ fderiv ℝ (fun z ↦ B.v a z b) y u) s t
      let Θ₁ := p.sectionFn (fun a b ↦ fderiv ℝ (fun z ↦ B.Θ a z b) y u) s t
      have hEq : EqOn
          (fun a ↦ p.sectionFn (fun b c ↦ fderiv ℝ (fun z ↦ Δ b z c) y u) s t a + fderiv ℝ W y u)
          V₁ S := by
        intro a ha
        cases p with
        | along =>
          dsimp only [GramParameter.sectionFn,V₁]
          rw [hder a t ht]
          rw [IsSubApply.sub_apply,sub_add_cancel]
        | time =>
          dsimp only [GramParameter.sectionFn,V₁]
          rw [hder s a ha]
          rw [IsSubApply.sub_apply,sub_add_cancel]
      have hx : x ∈ S := p.mem_domain ht
      have hν₁ := (hν'.add_const (fderiv ℝ W y u)).congr hEq.symm (hEq hx).symm
      have hθ₁ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x hθ').const_mul Complex.I
      have hh := (hν₁.add (hθ₁.mul hv'₀)).const_mul (χ : ℂ)
      refine ⟨(χ : ℂ) * (ν' + ((Complex.I * (θ' : ℂ)) * v x +
        (Complex.I * (Θ₁ x : ℂ)) * v')), ?_, ?_⟩
      · cases p <;> simpa [z, GramParameter.sectionFn,χ,u,translationCore,Θ₁,V₁,v,x,GramParameter.point,Function.comp_def,Pi.add_def,Pi.mul_def] using hh
      · have hvx : ‖v x‖ ≤ 2 := hv₀
        have hθx : ‖Θ₁ x‖ ≤ 1 := by simpa only [Θ₁,x,GramParameter.section_point] using hθ
        change ‖(χ : ℂ) * (ν' + ((Complex.I * (θ' : ℂ)) * v x +
          (Complex.I * (Θ₁ x : ℂ)) * v'))‖ ≤ A + 4
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right hχ₀ (norm_nonneg _)).trans ?_
        rw [one_mul]
        have hprod₁ : ‖(Complex.I * (θ' : ℂ)) * v x‖ ≤ 1 * 2 := by
          rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
          exact mul_le_mul hθB hvx (norm_nonneg _) zero_le_one
        have hprod₂ : ‖(Complex.I * (Θ₁ x : ℝ)) * v'‖ ≤ 1 * 1 := by
          rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
          exact mul_le_mul hθx hvB (norm_nonneg _) zero_le_one
        exact ((norm_add_le _ _).trans (add_le_add hνB
          ((norm_add_le _ _).trans (add_le_add hprod₁ hprod₂)))).trans (by linarith)

  obtain ⟨cᵢ,hcᵢ,hci⟩ := (hz i).2
  obtain ⟨cⱼ,hcⱼ,hcj⟩ := (hz j).2
  obtain ⟨a',ha',haB⟩ := gram_area_section H hd p s (mem_ball_zero_iff.mp hy).le
  let a := p.sectionFn (fun s t ↦ B.area t s y) s t
  let F (k : Fin 2) := if k = 0 then z i else z j
  let F' (k : Fin 2) := if k = 0 then cᵢ else cⱼ
  have hf (k : Fin 2) : HasDerivWithinAt (F k) (F' k) S x ∧
      ‖F k x‖ ≤ A + 4 ∧ ‖F' k‖ ≤ A + 4 := by
    by_cases h : k = 0
    · simpa only [F,F',h,ite_true] using And.intro hcᵢ (And.intro (hz i).1 hci)
    · simpa only [F,F',h,ite_false] using And.intro hcⱼ (And.intro (hz j).1 hcj)
  have hA₀ : |a x| ≤ G := by
    simp only [a,x,GramParameter.section_point]
    exact (gram_area_value H s (mem_ball_zero_iff.mp hy).le).1.trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _)))
  have hA₁ : |a'| ≤ G := haB.trans
    ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))
  obtain ⟨c,hc,hcB⟩ := gram_det_hasDerivWithin_le ha'
    (fun k ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (hf k).1)
    (fun k ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x (hf k).1)
    hA₀ hA₁
    (fun k ↦ (Complex.abs_re_le_norm _).trans (hf k).2.1)
    (fun k ↦ (Complex.abs_re_le_norm _).trans (hf k).2.2)
    (fun k ↦ (Complex.abs_im_le_norm _).trans (hf k).2.1)
    (fun k ↦ (Complex.abs_im_le_norm _).trans (hf k).2.2)
  have heq : EqOn (fun u ↦ a u * ((z i u).re * (z j u).im - (z i u).im * (z j u).re))
      (p.sectionFn (fun a b ↦ gramDensity B i j a b y) s t) S := by
    intro u hu
    have he (τ s : ℝ) (hτ : τ ∈ Icc 0 B.T) :
        gramDensity B i j s τ y = B.area τ s y *
          ⟪Complex.I * translationCore B τ s i y,translationCore B τ s j y⟫_ℝ := by
      unfold gramDensity
      rw [translation_eq_core_at H hτ s i hy,translation_eq_core_at H hτ s j hy,lift_pairing_mul]
      simp [Complex.norm_exp,Complex.mul_re]
    cases p
    · simpa only [a,z,GramParameter.sectionFn,lift_pairing_eq_det] using (he t u ht).symm
    · simpa only [a,z,GramParameter.sectionFn,lift_pairing_eq_det] using (he u s hu).symm
  have hc' : HasDerivWithinAt
      (fun u ↦ a u * ((z i u).re * (z j u).im - (z i u).im * (z j u).re)) c S x := by
    simpa [F,Function.comp_def] using hc
  exact ⟨c,hc'.congr heq.symm (heq (p.mem_domain ht)).symm,hcB⟩

end GPFilament.LiftSize

end
