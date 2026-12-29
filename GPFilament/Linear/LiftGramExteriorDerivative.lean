/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramExterior
public import GPFilament.Linear.LiftGramArea

/-! # The parameter derivatives of the exterior Gram density -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1000000 in
theorem gram_exterior_derivative {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ p : GramParameter, ∀ s i j, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ gramDensity B i j a b y) s t)
          c (p.domain B.T) (p.point s t) ∧ |c| ≤ C / ‖y‖ ^ 3 := by
  obtain ⟨A,hA,hAw⟩ := gram_vortex_jet_bounds hw
  let L := K * (4 * (P.factorial : ℝ) * Real.exp 1)
  let M := max 0 (L + 21)
  let N := max 0 (16 * K)
  let U := max 0 (L + 3)
  let V := max 0 (K + 16 * K ^ 3 + 8 * K ^ 5) + max 0 (3 / 2 * K) * (1 + 2 * U)
  let G := V * Real.exp (2 * U)
  have hM : 0 ≤ M := le_max_left _ _
  have hN : 0 ≤ N := le_max_left _ _
  have hU : 0 ≤ U := le_max_left _ _
  have hG : 0 ≤ G := by dsimp [G,V]; positivity
  refine ⟨6 * G * (A + M) * (1 + M + N), by positivity, ?_⟩
  intro B μ t H hd he₁ p s i j y hr hy
  let r := ‖y‖
  let S := p.domain B.T
  let x := p.point s t
  let Θ := ball (0 : ℝ²) (8 * B.d / B.ε)
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyΘ : y ∈ Θ := mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hyD : y ∈ D := ⟨by linarith [H.scales.2.2.2.2.2.1],mem_ball_zero_iff.mp hyΘ⟩
  have hμB (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet B.T μ 1 k q s y t‖ ≤ M / r ^ 2 :=
    (gram_modulus_normal_jet H hd he₁ hk hq s hr (mem_ball_zero_iff.mp hy).le).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg r))
  have hΘB (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet B.T B.Θ 1 k q s y t‖ ≤ N / r :=
    (gram_phase_jet H hd hk hq s hr (mem_ball_zero_iff.mp hy).le).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hr₀.le)
  have hmB (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet B.T μ 0 k q s y t‖ ≤ U :=
    (gram_modulus_zero_jet H hd he₁ hk hq s hr (mem_ball_zero_iff.mp hy).le).trans (le_max_right _ _)
  let a (k : Fin 2) := p.sectionFn (fun a b ↦ (gramExteriorJet w B μ k a b y).re) s t
  let b (k : Fin 2) := p.sectionFn (fun a b ↦ (gramExteriorJet w B μ k a b y).im) s t
  have he (k : Fin 2) :
      (|a k x| ≤ (A + M) / r ^ 2 ∧ |b k x| ≤ (1 + M + N) / r) ∧
        ∃ a' b', HasDerivWithinAt (a k) a' S x ∧ HasDerivWithinAt (b k) b' S x ∧
          |a'| ≤ (A + M) / r ^ 2 ∧ |b'| ≤ (1 + M + N) / r := by
    let u := EuclideanSpace.single k (1 : ℝ)
    have hu : ‖u‖ ≤ 1 := by simp [u]
    obtain ⟨hν,ν',hν',hνB⟩ := p.normal_hasDeriv_le hT hD hyD H.tubeSmooth.2.2 ht s u hu (fun n hn m hm ↦ hμB n m hn hm)
    obtain ⟨hθ,θ',hθ',hθB⟩ := p.normal_hasDeriv_le hT isOpen_ball hyΘ H.tubeSmooth.1 ht s u hu (fun n hn m hm ↦ hΘB n m hn hm)
    have hw₁ : |w r| ≤ 1 := by rw [abs_of_pos (hw.pos hr₀)]; exact (hw.lt_one hr₀).le
    have hν'₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hν'
    have hν'₂ := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x hν'
    have hdiv (D : ℝ) (hD : 0 ≤ D) : D / r ^ 2 ≤ D / r :=
      div_le_div_of_nonneg_left hD hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le])
    have hdiv₃ : A / r ^ 3 ≤ A / r ^ 2 :=
      div_le_div_of_nonneg_left hA (sq_pos_of_pos hr₀) (by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg r) hr₁)
    have hmul {v H₀ : ℝ} (hv : |v| ≤ H₀) : |w r * v| ≤ H₀ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _)).trans (by simpa using hv)
    constructor
    · simp only [a,b,x,GramParameter.section_point,gram_exterior_jet_re,gram_exterior_jet_im]
      have hνr := (Complex.abs_re_le_norm (fderiv ℝ (fun z ↦ μ s z t) y u)).trans hν
      have hνi := (Complex.abs_im_le_norm (fderiv ℝ (fun z ↦ μ s z t) y u)).trans (hν.trans (hdiv M hM))
      exact ⟨((abs_add_le _ _).trans (add_le_add ((hAw k y hr₁).1.trans hdiv₃) (hmul hνr))).trans_eq
          (by ring),
        ((abs_add_le _ _).trans (add_le_add (hAw k y hr₁).2
          (hmul ((abs_add_le _ _).trans (add_le_add hνi (by simpa [Real.norm_eq_abs] using hθ)))))).trans_eq
          (by ring)⟩
    · refine ⟨w r * ν'.re,w r * (ν'.im + θ'),?_,?_,?_,?_⟩
      · have hh := ((hν'₁.const_mul (w r)).const_add (gramRadial w k y))
        cases p <;> simpa [a, u, GramParameter.sectionFn,Function.comp_def,gram_exterior_jet_re,r] using hh
      · have hh := ((hν'₂.add hθ').const_mul (w r)).const_add (gramAngular w k y)
        cases p <;> simpa [b,u,GramParameter.sectionFn,Function.comp_def,Pi.add_def,gram_exterior_jet_im,r] using hh
      · exact (hmul ((Complex.abs_re_le_norm _).trans hνB)).trans
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r))
      · have hbnd : |ν'.im + θ'| ≤ M / r + N / r :=
          (abs_add_le _ _).trans (add_le_add
            ((Complex.abs_im_le_norm _).trans (hνB.trans (hdiv M hM)))
            (by simpa only [Real.norm_eq_abs] using hθB))
        exact (hmul hbnd).trans (by rw [add_div,add_div]; linarith [one_div_nonneg.mpr hr₀.le])
  choose a' b' hda hdb ha' hb' using fun k ↦ (he k).2
  obtain ⟨m,μ',hm',hμ'⟩ := p.value_hasDeriv_le hT hD hyD H.tubeSmooth.2.2 ht s (fun n hn m hm ↦ hmB n m hn hm)
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans m)) (by norm_num : (0 : ℝ) ≤ 2))
  let Cχ := matchingCutoff (B.R / 4) y ^ 2
  have hχ : 0 ≤ Cχ := sq_nonneg _
  have hχ₁ : Cχ ≤ 1 := by
    dsimp [Cχ]
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (gram_cutoff_abs_le B y)
  let g := p.sectionFn (fun a b ↦ B.area b a y * Cχ * Real.exp (2 * (μ a y b).re)) s t
  obtain ⟨q,hq,hqB⟩ := gram_area_section H hd p s (mem_ball_zero_iff.mp hy).le
  have hArea := (gram_area_value H s (mem_ball_zero_iff.mp hy).le).1
  have hExp := ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hm').const_mul 2).exp
  have hWeight := (hq.mul_const Cχ).mul hExp
  let g' := (q * Cχ) * Real.exp (2 * (μ s y t).re) +
    B.area t s y * Cχ * (Real.exp (2 * (μ s y t).re) * (2 * μ'.re))
  have hg' : HasDerivWithinAt g g' S x := by
    cases p <;> simpa [g,g',S,x,GramParameter.sectionFn,GramParameter.point,Function.comp_def,Pi.mul_def] using hWeight
  have hg : |g x| ≤ G := by
    simp only [g,x,GramParameter.section_point,abs_mul,abs_of_nonneg hχ,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ((3 / 2) * K * 1) * Real.exp (2 * U) :=
        mul_le_mul (mul_le_mul hArea hχ₁ hχ (by positivity)) hm (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by
        dsimp [G,V]
        gcongr
        have h₀ : (3 / 2) * K ≤ max 0 (3 / 2 * K) := le_max_right _ _
        nlinarith only [h₀, le_max_left 0 (K + 16 * K ^ 3 + 8 * K ^ 5),
          mul_nonneg (le_max_left 0 (3 / 2 * K)) (show 0 ≤ 2 * U by positivity)]
  have hgB : |g'| ≤ G := by
    unfold g'
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg hχ,abs_of_pos (Real.exp_pos _),abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (max 0 (K + 16 * K ^ 3 + 8 * K ^ 5) * 1) * Real.exp (2 * U) +
          (max 0 (3 / 2 * K) * 1) * (Real.exp (2 * U) * (2 * U)) := by
        gcongr
        · exact hqB.trans (le_max_right _ _)
        · exact hArea.trans (le_max_right _ _)
        · exact (Complex.abs_re_le_norm _).trans hμ'
      _ ≤ _ := by
        dsimp [G,V]
        have hpos : 0 ≤ max 0 (3 / 2 * K) * Real.exp (2 * U) := by positivity
        nlinarith only [hpos]
  obtain ⟨c,hc,hcB⟩ := gram_det_hasDerivWithin_le hg' hda hdb hg hgB
    (fun k ↦ (he k).1.1) ha' (fun k ↦ (he k).1.2) hb'
  have heq : EqOn (fun u ↦ g u * (a 0 u * b 1 u - b 0 u * a 1 u))
      (p.sectionFn (fun a b ↦ gramDensity B 0 1 a b y) s t) S := by
    intro u hu
    cases p
    · simpa only [g,a,b,Cχ,GramParameter.sectionFn,lift_pairing_eq_det] using
        (gram_density_exterior hw H ht 0 1 u hr hy).symm
    · simpa only [g,a,b,Cχ,GramParameter.sectionFn,lift_pairing_eq_det] using
        (gram_density_exterior hw H hu 0 1 s hr hy).symm
  have hx : x ∈ S := p.mem_domain ht
  have hc' := hc.congr heq.symm (heq hx).symm
  have hbd : |c| ≤ (6 * G * (A + M) * (1 + M + N)) / r ^ 3 := hcB.trans_eq (by field_simp)
  have hdiag (k : Fin 2) : ∃ v, HasDerivWithinAt
      (p.sectionFn (fun a b ↦ gramDensity B k k a b y) s t) v S x ∧
        |v| ≤ (6 * G * (A + M) * (1 + M + N)) / r ^ 3 := by
    have hh : (fun a b ↦ gramDensity B k k a b y) = fun _ _ ↦ 0 := by
      funext a b
      rw [gramDensity,lift_pairing_eq_det]
      ring
    rw [hh]
    exact ⟨0, by cases p <;> exact hasDerivWithinAt_const _ _ _, by rw [abs_zero]; positivity⟩
  have hflip : ∃ v, HasDerivWithinAt (p.sectionFn (fun a b ↦ gramDensity B 1 0 a b y) s t) v S x ∧
      |v| ≤ (6 * G * (A + M) * (1 + M + N)) / r ^ 3 := by
    have hh : (fun a b ↦ gramDensity B 1 0 a b y) = fun a b ↦ -gramDensity B 0 1 a b y := by
      funext a b
      simp only [gramDensity, lift_pairing_skew (B.translation b 1 a y), mul_neg]
    rw [hh]
    exact ⟨-c, by cases p <;> exact hc'.neg, by simpa only [abs_neg] using hbd⟩
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact ⟨c,hc',hbd⟩
  · exact hflip
  · exact hdiag 1


end GPFilament.LiftSize

end
