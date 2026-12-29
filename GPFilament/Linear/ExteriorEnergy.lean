/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorGradient
public import GPFilament.Linear.ExteriorIntegral

/-! # The uniform energy bound for the tube extension -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {K L ρ lam r : ℝ} {c e₁ e₂ : ℝ → ℝ³} {F : ℝ³ → ℝ}

theorem integrableOn_tube_of_continuous (h : IsControlledTube K L ρ lam c e₁ e₂)
    {b : ℝ} (hb : b ≤ ρ) {f : ℝ³ → ℝ} (hf : Continuous f) :
    IntegrableOn f {x | axisDist c x < b} := by
  obtain ⟨T,hT,hsub⟩ := tube_subset_compact h hb
  exact (hf.continuousOn.integrableOn_compact hT).mono_set hsub

private theorem indicator_sq {E : Type*} (A : Set E) (f : E → ℝ) (x : E) :
    (A.indicator f x)^2 = A.indicator (fun x ↦ f x^2) x := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem annularEnergy_integrable (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) :
    IntegrableOn (annularEnergy c e₁ e₂ F r) (Ico 0 L) := by
  let B := closedBall (0:ℝ²) (2*r) \ ball 0 r
  let D (p : ℝ × ℝ²) := pullGrad c e₁ e₂ F p.1 p.2 ^ 2
  have hm : MapsTo (fun p : ℝ × ℝ² ↦ p) (Icc 0 L ×ˢ B) (univ ×ˢ annulus (r/2) ρ) :=
    fun p hp ↦ ⟨mem_univ _,annulus_in_middle hr hρ
      ⟨le_of_not_gt (fun hlt ↦ hp.2.2 (mem_ball_zero_iff.mpr hlt)),mem_closedBall_zero_iff.mp hp.2.1⟩⟩
  have hd : ContinuousOn D (Icc 0 L ×ˢ B) :=
    ((pullGrad_continuous h hF).mono hm).pow 2
  have H := integrableOn_annularBlock hd
  rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at H
  exact H.integral_prod_left

theorem annularEnergy_le_shell (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) :
    (lam/2) * (∫ s in Ico 0 L, annularEnergy c e₁ e₂ F r s) ≤
      ∫ x in {x | r < axisDist c x ∧ axisDist c x < 2*r}, ‖fderiv ℝ F x‖^2 := by
  let B := closedBall (0:ℝ²) (2*r) \ ball 0 r
  let A := tubeJacobian lam c e₁ e₂
  let D (p : ℝ × ℝ²) := pullGrad c e₁ e₂ F p.1 p.2 ^ 2
  have hm : MapsTo (fun p : ℝ × ℝ² ↦ p) (Icc 0 L ×ˢ B) (univ ×ˢ annulus (r/2) ρ) :=
    fun p hp ↦ ⟨mem_univ _,annulus_in_middle hr hρ
      ⟨le_of_not_gt (fun hlt ↦ hp.2.2 (mem_ball_zero_iff.mpr hlt)),mem_closedBall_zero_iff.mp hp.2.1⟩⟩
  have hd : ContinuousOn D (Icc 0 L ×ˢ B) :=
    ((pullGrad_continuous h hF).mono hm).pow 2
  have hc : ContinuousOn (fun p ↦ A p*D p) (Icc 0 L ×ˢ B) :=
    (tubeJacobian_continuous h.framed).continuousOn.mul hd
  have hi := integrableOn_annularBlock hc
  rw [integral_shell_nested h (by positivity : 0 < 2*r) hρ.le (f := fun x ↦ ‖fderiv ℝ F x‖^2) hi,
    ← integral_const_mul]
  have hi' := hi
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi'
  apply setIntegral_mono_on ((annularEnergy_integrable h hF hr hρ).const_mul _) hi'.integral_prod_left measurableSet_Ico
  intro s hs
  unfold annularEnergy
  rw [← integral_const_mul]
  have hm' : MapsTo (fun z : ℝ² ↦ (s,z)) B (Icc 0 L ×ˢ B) :=
    fun z hz ↦ ⟨Ico_subset_Icc_self hs,hz⟩
  have hsub : annulus r (2*r) ⊆ B :=
    fun z hz ↦ ⟨mem_closedBall_zero_iff.mpr hz.2.le,fun hball ↦ hz.1.not_ge (mem_ball_zero_iff.mp hball).le⟩
  have hco : IsCompact B := (isCompact_closedBall _ _).diff isOpen_ball
  have hd' := ((hd.comp (continuous_const.prodMk continuous_id).continuousOn hm').integrableOn_compact (μ := volume) hco).mono_set hsub
  have hc' := ((hc.comp (continuous_const.prodMk continuous_id).continuousOn hm').integrableOn_compact (μ := volume) hco).mono_set hsub
  apply setIntegral_mono_on (hd'.const_mul _) hc' (isOpen_annulus r (2*r)).measurableSet
  intro z hz
  exact mul_le_mul_of_nonneg_right (tubeJacobian_bounds h (s,z) (hz.2.le.trans hρ.le)).1 (sq_nonneg _)

theorem extension_inner_energy (K : ℝ) :
    ∃ B ≥ 0, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, ∀ h : IsControlledTube K L ρ lam c e₁ e₂,
      ∀ {r : ℝ}, 0 < r → ∀ (hρ : 2*r < ρ) {F : ℝ³ → ℝ},
      ContDiffOn ℝ 1 F {x | r/2 < axisDist c x} →
      (∫ x in {x | axisDist c x < 2*r}, ‖fderiv ℝ (exteriorExtension h F r hρ) x‖^2) ≤
        B * ∫ x in {x | r < axisDist c x ∧ axisDist c x < 2*r}, ‖fderiv ℝ F x‖^2 := by
  obtain ⟨C,hC,hCB⟩ := exteriorExtension_point_bound K
  let Q := 4*π+1+(4+16*angularSpan^2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [Real.pi_pos]
  refine ⟨3*C*Q,by positivity,fun {L ρ lam} {c e₁ e₂} h {r} hr hρ {F} hF ↦ ?_⟩
  let A := tubeJacobian lam c e₁ e₂
  let V := ball (0:ℝ²) (2*r)
  let W := annulus r (2*r)
  let B := closedBall (0:ℝ²) (2*r) \ ball 0 r
  let X := uncurry (tubePoint c e₁ e₂)
  let G := exteriorExtension h F r hρ
  let E := annularEnergy c e₁ e₂ F r
  let d (s : ℝ) (z : ℝ²) := pullGrad c e₁ e₂ F s z ^ 2
  let q (s : ℝ) (z : ℝ²) := (pull c e₁ e₂ F s z-tubeMean c e₁ e₂ F r s)^2
  let e (x : ℝ³) := ‖fderiv ℝ G x‖^2
  let w (s : ℝ) (z : ℝ²) := E s/r^2 + W.indicator (d s) z + W.indicator (q s) z/r^2
  have hGc := (exteriorExtension_smooth h hF hr hρ).continuous_fderiv (by simp)
  have hec : Continuous e := hGc.norm.pow 2
  have hc := (tubeJacobian_continuous h.framed).mul (hec.comp (tubePoint_smooth h.framed).continuous)
  have hcI : IntegrableOn (fun p ↦ A p * e (X p)) (Ico 0 L ×ˢ V) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  have hiOuter := hcI
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hiOuter
  have hiOuter' := hiOuter.integral_prod_left
  have hW : MeasurableSet W := (isOpen_annulus _ _).measurableSet
  have hWV : W ⊆ V := fun z hz ↦ mem_ball_zero_iff.mpr hz.2
  have hWB : W ⊆ B := fun z hz ↦ ⟨mem_closedBall_zero_iff.mpr hz.2.le,
    fun hball ↦ hz.1.not_ge (mem_ball_zero_iff.mp hball).le⟩
  have hqC (s : ℝ) : ContinuousOn (q s) B := by
    have hm : MapsTo (fun z ↦ (s,z)) B (univ ×ˢ annulus (r/2) ρ) :=
      fun z hz ↦ ⟨mem_univ _,annulus_in_middle hr hρ
        ⟨le_of_not_gt (fun hl ↦ hz.2 (mem_ball_zero_iff.mpr hl)),mem_closedBall_zero_iff.mp hz.1⟩⟩
    exact ((((pull_smooth h hF).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hm).sub continuousOn_const).pow 2)
  have hcB : IsCompact B := (isCompact_closedBall _ _).diff isOpen_ball
  let : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hI0 (s : ℝ) : IntegrableOn (fun _ : ℝ² ↦ E s/r^2) V := integrable_const _
  have hiD (s : ℝ) : IntegrableOn (W.indicator (d s)) V :=
    (integrableOn_indicator_iff hW.nullMeasurableSet).mpr
      (((pullGradSq_continuous_slice h hF hr hρ s).integrableOn_compact hcB).mono_set
        (fun z hz ↦ hWB hz.1))
  have hiQ (s : ℝ) : IntegrableOn (W.indicator (q s)) V :=
    (integrableOn_indicator_iff hW.nullMeasurableSet).mpr
      (((hqC s).integrableOn_compact hcB).mono_set (fun z hz ↦ hWB hz.1))
  have hw (s : ℝ) : IntegrableOn (w s) V :=
    ((hI0 s).add (hiD s)).add ((hiQ s).div_const _)
  have hws (s : ℝ) : (∫ z in V, w s z) ≤ Q*E s := by
    have hD₀ : IntegrableOn (fun z ↦ E s/r^2 + W.indicator (d s) z) V := (hI0 s).add (hiD s)
    have hQ₀ : IntegrableOn (fun z ↦ W.indicator (q s) z/r^2) V := (hiQ s).div_const _
    rw [show (∫ z in V, w s z) = _ from integral_add hD₀ hQ₀,integral_add (hI0 s) (hiD s),
      integral_const,measureReal_restrict_apply_univ,smul_eq_mul,integral_div]
    simp only [setIntegral_indicator hW,inter_eq_right.mpr hWV]
    change volume.real (ball (0:ℝ²) (2*r))*(E s/r^2)+E s+(∫ z in W,q s z)/r^2 ≤ _
    rw [normBall_measureReal _ (by positivity)]
    have H := div_le_div_of_nonneg_right (slice_oscillation h hF hr hρ s) (sq_nonneg r)
    refine (add_le_add_right H _).trans_eq ?_
    dsimp [Q]
    field_simp [hr.ne']
    ring
  have hJC : 0 ≤ (3/2)*lam*C := mul_nonneg (mul_nonneg (by norm_num) h.framed.pos.le) hC
  have hSlice (s : ℝ) : (∫ z in V, A (s,z)*e (X (s,z))) ≤ ((3/2)*lam*C) * (Q*E s) := by
    have hi : IntegrableOn (fun z ↦ A (s,z)*e (X (s,z))) V :=
      (((hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))).mono_set ball_subset_closedBall
    have H : ∫ z in V, A (s,z)*e (X (s,z)) ≤ ∫ z in V, ((3/2)*lam*C)*w s z := by
      apply setIntegral_mono_on hi ((hw s).const_mul _) measurableSet_ball
      intro z hz
      have hz' : ‖z‖ < 2*r := mem_ball_zero_iff.mp hz
      have hB := hCB h hr hρ hF s hz'
      have hWz : 0 ≤ w s z := by
        have h₁ := annularEnergy_nonneg (c := c) (e₁ := e₁) (e₂ := e₂) (F := F) r s
        have h₂ : 0 ≤ W.indicator (d s) z := by
          by_cases hz : z ∈ W <;> simp [hz]; exact sq_nonneg _
        have h₃ : 0 ≤ W.indicator (q s) z := by
          by_cases hz : z ∈ W <;> simp [hz]; exact sq_nonneg _
        exact add_nonneg (add_nonneg (div_nonneg h₁ (sq_nonneg _)) h₂)
          (div_nonneg h₃ (sq_nonneg _))
      have heq : annularGrad c e₁ e₂ F r s z ^2 = W.indicator (d s) z :=
        indicator_sq W (pullGrad c e₁ e₂ F s) z
      have heq' : annularOsc c e₁ e₂ F r s z ^2 = W.indicator (q s) z := by
        rw [annularOsc,indicator_sq]
        congr 1
        funext z
        rw [Real.norm_eq_abs,sq_abs]
      rw [heq,heq'] at hB
      have hB' : e (X (s,z)) ≤ C*w s z := hB
      have hJ : 0 ≤ (3/2)*lam := mul_nonneg (by norm_num) h.framed.pos.le
      exact (mul_le_mul (tubeJacobian_bounds h (s,z) (hz'.le.trans hρ.le)).2 hB'
        (sq_nonneg _) hJ).trans_eq (by ring)
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hws s) hJC)
  rw [integral_tube_nested h (by positivity : 0 < 2*r) hρ.le hcI]
  change (∫ s in Ico 0 L, ∫ z in V, A (s,z)*e (X (s,z))) ≤ _
  have HE := annularEnergy_integrable h hF hr hρ
  refine (setIntegral_mono_on hiOuter' ((HE.const_mul Q).const_mul _) measurableSet_Ico
    (fun s _ ↦ hSlice s)).trans ?_
  rw [integral_const_mul,integral_const_mul]
  calc
    _ = (3*C*Q)*((lam/2)*(∫ s in Ico 0 L,E s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (annularEnergy_le_shell h hF hr hρ) (by positivity)

theorem extension_energy (K : ℝ) :
    ∃ B ≥ 0, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, ∀ h : IsControlledTube K L ρ lam c e₁ e₂,
      ∀ {r : ℝ}, 0 < r → ∀ (hρ : 2*r < ρ) {F : ℝ³ → ℝ},
      ContDiffOn ℝ 1 F {x | r/2 < axisDist c x} →
      IntegrableOn (fun x ↦ F x^2) {x | r < axisDist c x} →
      IntegrableOn (fun x ↦ ‖fderiv ℝ F x‖^2) {x | r < axisDist c x} →
      Integrable (fun x ↦ exteriorExtension h F r hρ x ^2) ∧
      Integrable (fun x ↦ ‖fderiv ℝ (exteriorExtension h F r hρ) x‖^2) ∧
      ∫ x, ‖fderiv ℝ (exteriorExtension h F r hρ) x‖^2 ≤
        B * ∫ x in {x | r < axisDist c x}, ‖fderiv ℝ F x‖^2 := by
  obtain ⟨B,hB,hBI⟩ := extension_inner_energy K
  refine ⟨B+1,by positivity,fun {L ρ lam} {c e₁ e₂} h {r} hr hρ {F} hF hFi hGi ↦ ?_⟩
  let G := exteriorExtension h F r hρ
  let T := {x | axisDist c x < 2*r}
  let U := {x | r < axisDist c x}
  let W := {x | r < axisDist c x ∧ axisDist c x < 2*r}
  let e (x : ℝ³) := ‖fderiv ℝ F x‖ ^2
  let g (x : ℝ³) := ‖fderiv ℝ G x‖ ^2
  have hT : MeasurableSet T := (isOpen_lt (continuous_axisDist c) continuous_const).measurableSet
  have hTU : Tᶜ ⊆ U := fun x hx ↦ show r < axisDist c x from
    (by linarith : r < 2*r).trans_le (not_lt.mp hx)
  have hs := exteriorExtension_smooth h hF hr hρ
  have hg (x : ℝ³) (hx : x ∈ Tᶜ) : G =ᶠ[𝓝 x] F := by
    have hh : 7*r/4 < axisDist c x := (by linarith : 7*r/4 < 2*r).trans_le (not_lt.mp hx)
    filter_upwards [(isOpen_lt continuous_const (continuous_axisDist c)).mem_nhds hh] with y hy
    exact exteriorExtension_agree h hr hρ hy.le
  have heq : EqOn g e Tᶜ := fun x hx ↦
    congrArg (fun D : ℝ³ →L[ℝ] ℝ ↦ ‖D‖^2) (hg x hx).fderiv_eq
  have hi₀ : IntegrableOn (fun x ↦ G x^2) T :=
    integrableOn_tube_of_continuous h hρ.le (hs.continuous.pow 2)
  have hi₁ : IntegrableOn (fun x ↦ G x^2) Tᶜ :=
    (hFi.mono_set hTU).congr_fun (fun x hx ↦ congrArg (fun v : ℝ ↦ v^2) (hg x hx).eq_of_nhds.symm) hT.compl
  have hj₀ : IntegrableOn g T :=
    integrableOn_tube_of_continuous h hρ.le ((hs.continuous_fderiv (by simp)).norm.pow 2)
  have hj₁ : IntegrableOn g Tᶜ := (hGi.mono_set hTU).congr_fun heq.symm hT.compl
  have H₀ : Integrable (fun x ↦ G x^2) := by
    rw [← integrableOn_univ,← union_compl_self T]
    exact hi₀.union hi₁
  have H₁ : Integrable g := by
    rw [← integrableOn_univ,← union_compl_self T]
    exact hj₀.union hj₁
  refine ⟨H₀,H₁,?_⟩
  change (∫ x, g x) ≤ (B+1)*(∫ x in U,e x)
  rw [← integral_add_compl hT H₁,setIntegral_congr_fun hT.compl heq]
  have hu₀ : (∫ x in W,e x) ≤ ∫ x in U,e x :=
    setIntegral_mono_set hGi (.of_forall fun _ ↦ sq_nonneg _) (show W ⊆ U from fun _ hx ↦ hx.1).eventuallySubset
  have hu₁ : (∫ x in Tᶜ,e x) ≤ ∫ x in U,e x :=
    setIntegral_mono_set hGi (.of_forall fun _ ↦ sq_nonneg _) hTU.eventuallySubset
  exact (add_le_add ((hBI h hr hρ hF).trans (mul_le_mul_of_nonneg_left hu₀ hB)) hu₁).trans_eq (by ring)

end GPFilament.Exterior
