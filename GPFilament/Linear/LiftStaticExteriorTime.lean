/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticMaterial
public import GPFilament.Linear.LiftStaticTimeJet
public import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.MovingCalculus
import GPFilament.Linear.PhaseFormJets
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftGramParameter

/-! # The exterior material time derivative of a constant lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize GLSolvability
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem translationCore_exterior {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {τ : ℝ} (ht : τ ∈ Icc 0 B.T)
    (s : ℝ) (i : Fin 2) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    translationCore B τ s i y = (matchingCutoff (B.R / 4) y : ℂ) * Complex.exp (μ s y τ) * residualUnit y *
      gramExteriorJet w B μ i s τ y := by
  have hr₁ := H.scales.2.2.2.2.2.1
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hr₁.trans hr))
  have hy' : ‖y‖ < 8 * B.d / B.ε := by
    rw [LiftGeometry.radius_eq]
    linarith [mem_ball_zero_iff.mp hy, LiftGeometry.radius_pos H.toIsMovingTube]
  have hv := (H.tubeField τ ht s y (mem_ball_zero_iff.mpr hy')).2 (by linarith)
  unfold translationCore gramExteriorJet
  dsimp only
  rw [lift_v_normal_eq_at hw H ht s hy hr, hv, ← vortex_eq,
    residual_vortex_fderiv hw hy₀, residualAmplitude_fderiv hw hy₀,
    residual_vortex_value w hy₀]
  unfold gramRadial gramAngular residualAmplitude
  ring

theorem exterior_jet_time {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s i y, B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
        let G := fun τ ↦ gramExteriorJet w B μ i s τ y
        |(G t).re| ≤ C / ‖y‖ ^ 2 ∧ |(G t).im| ≤ C / ‖y‖ ∧
          ∃ j, HasDerivWithinAt G j (Icc 0 B.T) t ∧
            |j.re| ≤ C / ‖y‖ ^ 2 ∧ |j.im| ≤ C / ‖y‖ := by
  obtain ⟨A,hA,hAw⟩ := gram_vortex_jet_bounds hw
  let M := max 0 (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 21)
  let N := max 0 (16 * K)
  let C := A + M + N + 1
  have hM : 0 ≤ M := le_max_left _ _
  have hN : 0 ≤ N := le_max_left _ _
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he s i y hr hy G
  let r := ‖y‖
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyΘ := mem_ball_zero_iff.mpr (gram_scaled_radius H hd hy).2
  have hyD : y ∈ D := ⟨by linarith [H.scales.2.2.2.2.2.1],mem_ball_zero_iff.mp hyΘ⟩
  have hμB (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet B.T μ 1 k q s y t‖ ≤ M / r ^ 2 :=
    (gram_modulus_normal_jet H hd he hk hq s hr hy).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg r))
  have hΘB (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet B.T B.Θ 1 k q s y t‖ ≤ N / r :=
    (gram_phase_jet H hd hk hq s hr hy).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hr₀.le)
  let u := EuclideanSpace.single i (1 : ℝ)
  have hu : ‖u‖ ≤ 1 := by simp [u]
  obtain ⟨hν,ν',hν',hνB⟩ := GramParameter.time.normal_hasDeriv_le hT hD hyD
    H.tubeSmooth.2.2 ht s u hu (fun k hk q hq ↦ hμB k q hk hq)
  obtain ⟨hθ,θ',hθ',hθB⟩ := GramParameter.time.normal_hasDeriv_le hT isOpen_ball hyΘ
    H.tubeSmooth.1 ht s u hu (fun k hk q hq ↦ hΘB k q hk hq)
  have hw₁ : |w r| ≤ 1 := by rw [abs_of_pos (hw.pos hr₀)]; exact (hw.lt_one hr₀).le
  have hdiv : M / r ^ 2 ≤ M / r :=
    div_le_div_of_nonneg_left hM hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le])
  have hdiv₃ : A / r ^ 3 ≤ A / r ^ 2 :=
    div_le_div_of_nonneg_left hA (sq_pos_of_pos hr₀) (by
      rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg r) hr₁)
  have hmul {v H₀ : ℝ} (hv : |v| ≤ H₀) : |w r * v| ≤ H₀ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _)).trans (by simpa using hv)
  have hRC : (A + M) / r ^ 2 ≤ C / r ^ 2 :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _)
  have hIC : (1 + M + N) / r ≤ C / r :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hr₀.le
  have hνr := (Complex.abs_re_le_norm (fderiv ℝ (fun z ↦ μ s z t) y u)).trans hν
  have hνi := (Complex.abs_im_le_norm (fderiv ℝ (fun z ↦ μ s z t) y u)).trans (hν.trans hdiv)
  refine ⟨?_,?_,?_⟩
  · simp only [G,gram_exterior_jet_re]
    exact ((abs_add_le ..).trans (add_le_add ((hAw i y hr₁).1.trans hdiv₃)
      (hmul hνr))).trans ((by rw [add_div] : A / r ^ 2 + M / r ^ 2 = (A + M) / r ^ 2).le.trans hRC)
  · simp only [G,gram_exterior_jet_im]
    exact ((abs_add_le ..).trans (add_le_add (hAw i y hr₁).2
      (hmul ((abs_add_le ..).trans (add_le_add hνi (by simpa only [Real.norm_eq_abs] using hθ)))))).trans
        ((by rw [add_div,add_div]; ring : 1 / r + (M / r + N / r) = (1 + M + N) / r).le.trans hIC)
  · let j : ℂ := (w r : ℂ) * (ν' + Complex.I * θ')
    refine ⟨j,?_,?_,?_⟩
    · change HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun z ↦ μ s z τ) y u)
        ν' (Icc 0 B.T) t at hν'
      change HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun z ↦ B.Θ s z τ) y u)
        θ' (Icc 0 B.T) t at hθ'
      have hθc : HasDerivWithinAt (fun τ ↦ (fderiv ℝ (fun z ↦ B.Θ s z τ) y u : ℂ))
          (θ' : ℂ) (Icc 0 B.T) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hθ' 
      have hg := ((hν'.add (hθc.const_mul Complex.I)).const_mul (w r : ℂ)).add_const
        ((gramRadial w i y : ℂ) + Complex.I * gramAngular w i y)
      have hG : G = fun τ ↦ (w r : ℂ) *
          (fderiv ℝ (fun z ↦ μ s z τ) y u + Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z τ) y u : ℝ))
            + ((gramRadial w i y : ℂ) + Complex.I * gramAngular w i y) := by
        funext τ
        unfold G gramExteriorJet
        dsimp only [u,r]
        ring
      rw [hG]
      exact hg
    · simp only [j,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
      exact (hmul ((Complex.abs_re_le_norm _).trans hνB)).trans
        ((div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)).trans hRC)
    · simp only [j,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add]
      have hJ : |ν'.im + θ'| ≤ M / r + N / r :=
        (abs_add_le ..).trans (add_le_add
          ((Complex.abs_im_le_norm _).trans (hνB.trans hdiv))
          (by simpa only [Real.norm_eq_abs] using hθB))
      exact (hmul hJ).trans
        ((by rw [add_div] : M / r + N / r = (M + N) / r).le.trans
          (div_le_div_of_nonneg_right (show M + N ≤ C by dsimp only [C]; linarith) hr₀.le))

theorem exterior_material_identity {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (s : ℝ) (i : Fin 2) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R)
    {j : ℂ} (hj : HasDerivWithinAt (fun τ ↦ gramExteriorJet w B μ i s τ y) j (Icc 0 B.T) t) :
    let a : ℝ → ℝ² := fun _ ↦ EuclideanSpace.single i 1
    let x := B.point t s y
    let m := derivWithin (μ s y) (Icc 0 B.T) t
    let b := ((fieldDivergence (B.Y · t) x / 2 : ℝ) : ℂ)
    let G := gramExteriorJet w B μ i s t y
    movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t =
      B.V x t * ((matchingCutoff (B.R / 4) y / w ‖y‖ : ℝ) : ℂ) * (m * G + j + b * G) := by
  intro a x m b G
  let S := Icc 0 B.T
  let χ := matchingCutoff (B.R / 4) y
  let U := residualUnit y
  let f (τ : ℝ) := (χ : ℂ) * Complex.exp (μ s y τ) * U * gramExteriorJet w B μ i s τ y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hr₁ := H.scales.2.2.2.2.2.1
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hr₁.trans hr))
  have hw₀ := hw.pos (zero_lt_one.trans_le (hr₁.trans hr))
  have hy' : ‖y‖ < 8 * B.d / B.ε := by
    rw [LiftGeometry.radius_eq]
    linarith [mem_ball_zero_iff.mp hy, LiftGeometry.radius_pos H.toIsMovingTube]
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith,hy'⟩
  have hμ : HasDerivWithinAt (μ s y) m S t := by
    have Hμ := gram_hasDeriv_jet_t hT hD hyD H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
    have h : DifferentiableWithinAt ℝ (μ s y) S t := by
      simpa only [gramJetValue_zero] using Hμ.differentiableWithinAt
    exact h.hasDerivWithinAt
  have hexp : HasDerivWithinAt (fun τ ↦ Complex.exp (μ s y τ))
      (Complex.exp (μ s y t) * m) S t := by
    have hh := ((Complex.hasDerivAt_exp (μ s y t)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivWithinAt t hμ
    change HasDerivWithinAt (fun τ ↦ Complex.exp (μ s y τ)) (m * Complex.exp (μ s y t)) S t at hh
    simpa only [mul_comm] using hh
  have hd : HasDerivWithinAt f (((χ : ℂ) * Complex.exp (μ s y t) * U) * (m * G + j)) S t := by
    have hh := ((hexp.const_mul (χ : ℂ)).mul_const U).mul hj
    have he : (((χ : ℂ) * Complex.exp (μ s y t) * U) * (m * G + j)) =
        ((χ : ℂ) * (Complex.exp (μ s y t) * m) * U) * G +
          ((χ : ℂ) * Complex.exp (μ s y t) * U) * j := by ring
    rw [he]
    simpa only [f,G,Function.comp_apply,smul_eq_mul,Pi.mul_def,add_comm, mul_comm, mul_left_comm] using hh
  have ha : Periodic a B.L := fun _ ↦ rfl
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    contDiff_const.contDiffOn
  have hreg := (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ ha)).2.1.1
  have hf (τ : ℝ) (hτ : τ ∈ S) :
      B.lift τ a (B.point τ s y) = Complex.exp (Complex.I * B.Θ s y τ) * f τ := by
    rw [((lift_tube H.toIsMovingTube hτ ha).1 s y hy).2,Fin.sum_univ_two]
    have htr := translation_eq_core_at H hτ s i hy
    have hcore := translationCore_exterior hw H hτ s i hr hy
    have Hf : B.translation τ i s y = Complex.exp (Complex.I * B.Θ s y τ) * f τ := htr.trans
      (congrArg (fun z ↦ Complex.exp (Complex.I * B.Θ s y τ) * z) hcore)
    fin_cases i <;> simp [a,EuclideanSpace.single] <;> exact Hf
  rw [movingDeriv_tube_rotated H hreg s hy hd.differentiableWithinAt hf,
    hd.derivWithin (uniqueDiffOn_Icc hT t ht)]
  have hV := (H.tubeField t ht s y (mem_ball_zero_iff.mpr hy')).1
  rw [(H.tubeField t ht s y (mem_ball_zero_iff.mpr hy')).2 hyD.1,
    ← vortex_eq,residual_vortex_value w hy₀] at hV
  change _ = B.V (B.point t s y) t * ((χ / w ‖y‖ : ℝ) : ℂ) * _
  rw [hV]
  dsimp only [f,U,residualAmplitude,b,G,x]
  push_cast
  field_simp [hw₀.ne']

theorem exterior_material_components {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s i y, B.r₁ ≤ ‖y‖ → y ∈ ball (0 : ℝ²) B.R →
        let x := B.point t s y
        let a : ℝ → ℝ² := fun _ ↦ EuclideanSpace.single i 1
        let Z := Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t
        |⟪Complex.I * B.V x t,Z⟫_ℝ| ≤ C * B.c / ‖y‖ ^ 2 ∧
          |⟪B.V x t,Z⟫_ℝ| ≤ C * B.c / ‖y‖ := by
  obtain ⟨A,hA,hAB⟩ := exterior_jet_time hw K P
  let B₀ := max 0 (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 9) + max 0 (3 * K / 2)
  let m₀ := w 1
  let U := max 0 (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)
  let C := (Real.exp U) ^ 2 * m₀⁻¹ * (A + 3 * A * B₀)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hm₀ : 0 < m₀ := hw.pos zero_lt_one
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he s i y hr hy x a Z
  let r := ‖y‖
  let V := B.V x t
  let χ := matchingCutoff (B.R / 4) y
  let m := derivWithin (μ s y) (Icc 0 B.T) t
  let b := fieldDivergence (B.Y · t) x / 2
  let G := gramExteriorJet w B μ i s t y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hwr := hm₀.trans_le (hw.toGL.strictMonoOn.monotoneOn (by norm_num) hr₀.le hr₁)
  have hχ := gram_cutoff_abs_le B y
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  obtain ⟨hre,him,j,hj,hjre,hjim⟩ := hAB H hd he s i y hr (mem_ball_zero_iff.mp hy).le
  have hm : ‖m‖ ≤ B₀ / r := (modulus_time_le H hd he s hr (mem_ball_zero_iff.mp hy).le).trans
    (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))) hr₀.le)
  have hb : |b| ≤ B₀ := by
    unfold b
    rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right (lift_divergence_le H x) (by norm_num)).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))
  let z := Complex.I * (m * G + j + (b : ℂ) * G)
  have hz : |z.re| ≤ (A + 3 * A * B₀) / r ∧ |z.im| ≤ (A + 3 * A * B₀) / r ^ 2 :=
    rotated_time_components hr₁ hA hB₀ hre him hjre hjim hm hb
  have hZ : Z = V * ((B.c * (χ / w r) : ℝ) : ℂ) * z := by
    unfold Z
    rw [exterior_material_identity hw H s i hr hy hj]
    change _ = B.V x t * ((B.c * (χ / w r) : ℝ) : ℂ) * z
    dsimp only [z,V,b,G,m,χ,x,r]
    push_cast
    ring
  have hyv := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hVB : ‖V‖ ≤ Real.exp U := by
    have Hf := H.tubeField t ht s y (mem_ball_zero_iff.mpr hyv)
    have hμ := gram_modulus_zero_jet H hd he (k := 0) (q := 0) (by decide) (by decide) s hr
      (mem_ball_zero_iff.mp hy).le
    simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_zero] at hμ
    change ‖B.V (B.point t s y) t‖ ≤ _
    rw [Hf.1,Hf.2 (by linarith only [hr,H.scales.2.2.2.2.2.1]),norm_mul,norm_mul,Complex.norm_exp,
      Complex.norm_exp]
    have hphase : (Complex.I * (B.Θ s y t : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hphase,Real.exp_zero,one_mul]
    have he' : (μ s y t).re ≤ U :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hμ.trans (le_max_right _ _)))
    exact (mul_le_mul_of_nonneg_right (lift_vortex_norm_le hw y) (Real.exp_pos _).le).trans
      ((one_mul _).le.trans (Real.exp_le_exp.mpr he'))
  have hW : |B.c * (χ / w r)| ≤ B.c * m₀⁻¹ := by
    rw [abs_mul,abs_div,abs_of_nonneg hc,abs_of_pos hwr]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hχ hwr.le).trans
      ((div_le_div_of_nonneg_left zero_le_one hm₀ (hw.toGL.strictMonoOn.monotoneOn (by norm_num) hr₀.le hr₁)).trans_eq (one_div _))) hc
  have hV₂ : ‖V‖ ^ 2 ≤ (Real.exp U) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVB 2
  have help (k : ℝ) (hk : 0 ≤ k) (v : ℝ) (hv : |v| ≤ (A + 3 * A * B₀) / k) :
      |‖V‖ ^ 2 * (B.c * (χ / w r) * v)| ≤ C * B.c / k := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖V‖)]
    exact (mul_le_mul hV₂ (mul_le_mul hW hv (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by dsimp only [C]; ring)
  have him' : ⟪Complex.I * V,Z⟫_ℝ = ‖V‖ ^ 2 * (B.c * (χ / w r) * z.im) := by
    rw [hZ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    ring
  have hre' : ⟪V,Z⟫_ℝ = ‖V‖ ^ 2 * (B.c * (χ / w r) * z.re) := by
    rw [hZ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  change |⟪Complex.I * V,Z⟫_ℝ| ≤ _ ∧ |⟪V,Z⟫_ℝ| ≤ _
  rw [him',hre']
  exact ⟨help _ (sq_nonneg r) _ hz.2,help _ hr₀.le _ hz.1⟩

end GPFilament.LiftStatic

end
