/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarCoreMoment
public import GPFilament.Linear.PlanarHigher
public import GPFilament.Linear.PlanarExterior

/-! # The translation block on the core and with a vanishing boundary trace -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace GPFilament.PlanarCoercivity

theorem moment_integrable {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun r ↦ χ r * (w r / r * α r + deriv w r * β r) * r) volume 0 R := by
  obtain ⟨a,b,ha,hb,hpos⟩ := QuadraticGround.exists_extensions hw
  have haC : ContinuousOn a (Icc 0 R) := fun r hr ↦ (hpos r hr.1).1.continuousAt.continuousWithinAt
  have hbC : ContinuousOn b (Icc 0 R) := fun r hr ↦ (hpos r hr.1).2.1.continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun r ↦ χ r * (a r * α r + b r * β r) * r) (Icc 0 R) := by fun_prop
  refine (hc.intervalIntegrable_of_Icc hR).congr fun r hr ↦ ?_
  rw [uIoc_of_le hR] at hr
  rw [ha hr.1,hb hr.1]
  rfl

theorem moment_cut {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    {P R : ℝ} (hP : 0 ≤ P) (hPR : P ≤ R) (hχ₂ : ∀ r ≥ P, χ r = 0)
    {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) :
    blockMoment w χ α β R = blockMoment w χ α β P := by
  have hI := moment_integrable hw hχ hα hβ (hP.trans hPR)
  unfold blockMoment
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI.mono_set (by rw [uIcc_of_le hP,uIcc_of_le (hP.trans hPR)]; exact Icc_subset_Icc_right hPR))
    (hI.mono_set (by rw [uIcc_of_le hPR,uIcc_of_le (hP.trans hPR)]; exact Icc_subset_Icc_left hP))]
  have he : (∫ r in P..R, χ r * (w r / r * α r + deriv w r * β r) * r) = 0 := by
    rw [← intervalIntegral.integral_zero (a := P) (b := R) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hPR]
    exact fun r hr ↦ by simp [hχ₂ r hr.1]
  rw [he,add_zero]

theorem core_control {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {P : ℝ} (hP : 0 < P) :
    ∃ B > 0, ∀ {α β : ℝ → ℝ}, ContDiff ℝ 1 α → ContDiff ℝ 1 β →
      IntervalIntegrable (blockSquares w α β) volume 0 P →
      (∫ r in (0 : ℝ)..P, mass α β r * r) + mass α β P ≤
        B * ((∫ r in (0 : ℝ)..P, blockSquares w α β r) + blockMoment w χ α β P ^ 2) := by
  obtain ⟨a,b,ha,hb,hab⟩ := QuadraticGround.exists_extensions hw
  have haC : ContinuousOn a (Icc 0 P) := fun r hr ↦ (hab r hr.1).1.continuousAt.continuousWithinAt
  have hbC : ContinuousOn b (Icc 0 P) := fun r hr ↦ (hab r hr.1).2.1.continuousAt.continuousWithinAt
  have hap (r) (hr : r ∈ Icc 0 P) := (hab r hr.1).2.2.1
  have hbp (r) (hr : r ∈ Icc 0 P) := (hab r hr.1).2.2.2
  have hminC : ContinuousOn (fun r ↦ min (a r) (b r)) (Icc 0 P) := continuous_min.comp_continuousOn (haC.prodMk hbC)
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_forall_le' hminC (fun r hr ↦ lt_min (hap r hr) (hbp r hr)) (a := 0)
  have hminA : ∀ r ∈ Icc 0 P, c ≤ a r := fun r hr ↦ (hmin r hr).trans (min_le_left _ _)
  have hminB : ∀ r ∈ Icc 0 P, c ≤ b r := fun r hr ↦ (hmin r hr).trans (min_le_right _ _)
  have hmaxC : ContinuousOn (fun r ↦ max (a r) (b r)) (Icc 0 P) := continuous_max.comp_continuousOn (haC.prodMk hbC)
  obtain ⟨rmax,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le) hmaxC
  let U := (max (a rmax) (b rmax)) ^ 2
  have hU₀ : 0 ≤ U := sq_nonneg _
  have hUA (r) (hr : r ∈ Icc 0 P) : a r ^ 2 ≤ U :=
    pow_le_pow_left₀ (hap r hr).le ((le_max_left _ _).trans (hmax hr)) 2
  have hUB (r) (hr : r ∈ Icc 0 P) : b r ^ 2 ≤ U :=
    pow_le_pow_left₀ (hbp r hr).le ((le_max_right _ _).trans (hmax hr)) 2
  let p (r : ℝ) := χ r * a r ^ 2
  let q (r : ℝ) := χ r * b r ^ 2
  have hp : ContinuousOn p (Icc 0 P) := hχ.continuousOn.mul (haC.pow 2)
  have hq : ContinuousOn q (Icc 0 P) := hχ.continuousOn.mul (hbC.pow 2)
  have hp₀ (r : ℝ) (_ : r ∈ Icc 0 P) : 0 ≤ p r := mul_nonneg (hχ₀ r) (sq_nonneg _)
  have hq₀ (r : ℝ) (_ : r ∈ Icc 0 P) : 0 ≤ q r := mul_nonneg (hχ₀ r) (sq_nonneg _)
  have hχnear : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < χ r := hχ.continuousAt.eventually (Ioi_mem_nhds hχ₁)
  have hχP : ∃ r ∈ Ioo 0 P, 0 < χ r := by
    have hs : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) P] 0, r ∈ Ioo 0 P := self_mem_nhdsWithin
    exact @Eventually.exists _ _ _ (left_nhdsWithin_Ioo_neBot hP) (hs.and (hχnear.filter_mono nhdsWithin_le_nhds))
  have hMoment : 0 < ∫ r in (0 : ℝ)..P, (p r + q r) * r := by
    apply intervalIntegral.integral_pos hP ((hp.add hq).mul continuousOn_id)
    · exact fun r hr ↦ mul_nonneg (add_nonneg (hp₀ r ⟨hr.1.le,hr.2⟩) (hq₀ r ⟨hr.1.le,hr.2⟩)) hr.1.le
    · obtain ⟨r,hr,hχr⟩ := hχP
      have hr' := Ioo_subset_Icc_self hr
      refine ⟨r,hr',mul_pos (add_pos_of_pos_of_nonneg ?_ (hq₀ r hr')) hr.1⟩
      exact mul_pos hχr (sq_pos_of_pos (hap r hr'))
  obtain ⟨C,hC,hCE⟩ := normalized_core hP hp hq hp₀ hq₀ hMoment
  let d := c ^ 2 / (1 + P ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdc : d * (1 + P ^ 2) = c ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hd₁ : d ≤ c ^ 2 := by nlinarith [mul_nonneg hd.le (sq_nonneg P)]
  let K := (1 + P ^ 2) / d
  refine ⟨(1 + U) * C * (1 + K),by positivity,?_⟩
  intro α β hα hβ hS
  let A (r : ℝ) := α r / a r
  let B (r : ℝ) := β r / b r
  let S := ∫ r in (0 : ℝ)..P, blockSquares w α β r
  have hA (r) (hr : r ∈ Icc 0 P) : ContDiffAt ℝ 1 A r :=
    hα.contDiffAt.div ((hab r hr.1).1.of_le (by simp)) (hap r hr).ne'
  have hB (r) (hr : r ∈ Icc 0 P) : ContDiffAt ℝ 1 B r :=
    hβ.contDiffAt.div ((hab r hr.1).2.1.of_le (by simp)) (hbp r hr).ne'
  have hAc : ContinuousOn A (Icc 0 P) := fun r hr ↦ (hA r hr).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Icc 0 P) := fun r hr ↦ (hB r hr).continuousAt.continuousWithinAt
  have hAd : ContinuousOn (deriv A) (Icc 0 P) := fun r hr ↦
    ((hA r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hBd : ContinuousOn (deriv B) (Icc 0 P) := fun r hr ↦
    ((hB r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hAr (r) (hr : r ∈ Icc 0 P) : α r = a r * A r := by
    dsimp [A]
    field_simp [(hap r hr).ne']
  have hBr (r) (hr : r ∈ Icc 0 P) : β r = b r * B r := by
    dsimp [B]
    field_simp [(hbp r hr).ne']
  have he (r) (hr : r ∈ Ioo 0 P) : blockSquares w α β r =
      (a r ^ 2 * deriv A r ^ 2 + b r ^ 2 * deriv B r ^ 2) * r + 2 * a r * b r * (B r - A r) ^ 2 / r := by
    have hr' := Ioo_subset_Icc_self hr
    have hae : a =ᶠ[𝓝 r] (fun s : ℝ ↦ w s / s) := ha.eventuallyEq_of_mem (Ioi_mem_nhds hr.1)
    have hbe := hb.eventuallyEq_of_mem (Ioi_mem_nhds hr.1)
    have hA' := ((hα.differentiable (by simp) r).hasDerivAt.div
      (((hab r hr.1.le).1.differentiableAt (by simp)).hasDerivAt) (hap r hr').ne').deriv
    have hB' := ((hβ.differentiable (by simp) r).hasDerivAt.div
      (((hab r hr.1.le).2.1.differentiableAt (by simp)).hasDerivAt) (hbp r hr').ne').deriv
    change deriv A r = _ at hA'
    change deriv B r = _ at hB'
    unfold blockSquares
    have har : a r = w r / r := ha hr.1
    simp only [logDeriv_apply,← hae.deriv_eq,← hbe.deriv_eq,← har,← hb hr.1]
    have hw' : w r = a r * r := (div_eq_iff hr.1.ne').1 (ha hr.1).symm
    rw [hw']
    rw [hA',hB']
    dsimp only [A,B, Pi.div_apply]
    field_simp [(hap r hr').ne',(hbp r hr').ne',hr.1.ne']
    ring
  have hs₀ : 0 ≤ S := by
    apply intervalIntegral.integral_nonneg hP.le
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      simp [blockSquares,hw.apply_zero]
    · exact squares_nonneg hw α β h
  have hdA : d * weightedSquare P (deriv A) ≤ S := by
    unfold weightedSquare
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hP.le (((hAd.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP.le |>.const_mul _) hS fun r hr ↦ ?_
    rw [he r hr]
    have hle := hd₁.trans (pow_le_pow_left₀ hc.le (hminA r (Ioo_subset_Icc_self hr)) 2)
    have hterm := mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg (deriv A r)) hr.1.le)
    have hb' := hbp r (Ioo_subset_Icc_self hr)
    have ha' := hap r (Ioo_subset_Icc_self hr)
    have hr₀ := hr.1
    nlinarith [show 0 ≤ b r ^ 2 * deriv B r ^ 2 * r by positivity,
      show 0 ≤ 2 * a r * b r * (B r - A r) ^ 2 / r by positivity]
  have hdB : d * weightedSquare P (deriv B) ≤ S := by
    unfold weightedSquare
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hP.le (((hBd.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP.le |>.const_mul _) hS fun r hr ↦ ?_
    rw [he r hr]
    have hle := hd₁.trans (pow_le_pow_left₀ hc.le (hminB r (Ioo_subset_Icc_self hr)) 2)
    have hterm := mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg (deriv B r)) hr.1.le)
    have hb' := hbp r (Ioo_subset_Icc_self hr)
    have ha' := hap r (Ioo_subset_Icc_self hr)
    have hr₀ := hr.1
    nlinarith [show 0 ≤ a r ^ 2 * deriv A r ^ 2 * r by positivity,
      show 0 ≤ 2 * a r * b r * (B r - A r) ^ 2 / r by positivity]
  have hdD : d * weightedSquare P (fun r ↦ B r - A r) ≤ S := by
    unfold weightedSquare
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hP.le
      ((((hBc.sub hAc).pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP.le |>.const_mul _) hS fun r hr ↦ ?_
    rw [he r hr]
    have hr' := Ioo_subset_Icc_self hr
    have hr₀ := hr.1
    have hprod := mul_le_mul (hminA r hr') (hminB r hr') hc.le (hap r hr').le
    have hdr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le 2) hd.le
    have hle : d * r ^ 2 ≤ 2 * a r * b r := by nlinarith
    have hx : d * ((B r - A r) ^ 2 * r) ≤ 2 * a r * b r * (B r - A r) ^ 2 / r := by
      apply (le_div_iff₀ hr.1).2
      nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg (B r - A r))]
    exact hx.trans (by nlinarith [show 0 ≤ (a r ^ 2 * deriv A r ^ 2 + b r ^ 2 * deriv B r ^ 2) * r by positivity])
  have hanchor {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 P))
      (hfc : ContinuousOn (deriv f) (Icc 0 P)) (hfd : ∀ r ∈ Ioo 0 P, HasDerivAt f (deriv f r) r)
      (hs : d * weightedSquare P (deriv f) ≤ S) : weightedSquare P (fun r ↦ f r - f P) ≤ K * S := by
    have h := weighted_anchor hP.le hf hfd hfc
    have h' : weightedSquare P (deriv f) ≤ S / d := (le_div_iff₀ hd).2 (by linarith)
    refine h.trans ((mul_le_mul_of_nonneg_left h' (sq_nonneg P)).trans ?_)
    rw [show P ^ 2 * (S / d) = P ^ 2 / d * S by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hd.le) hs₀
  have hCA := hanchor hAc hAd (fun r hr ↦ ((hA r (Ioo_subset_Icc_self hr)).differentiableAt (by simp)).hasDerivAt) hdA
  have hCB := hanchor hBc hBd (fun r hr ↦ ((hB r (Ioo_subset_Icc_self hr)).differentiableAt (by simp)).hasDerivAt) hdB
  have hCD : weightedSquare P (fun r ↦ B r - A r) ≤ K * S := by
    have hh := (le_div_iff₀ hd).2 (show weightedSquare P (fun r ↦ B r - A r) * d ≤ S by linarith)
    refine hh.trans ?_
    rw [show S / d = (1 / d) * S by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [sq_nonneg P]) hd.le) hs₀
  have hm : (∫ r in (0 : ℝ)..P, (p r * A r + q r * B r) * r) = blockMoment w χ α β P := by
    unfold blockMoment
    apply intervalIntegral.integral_congr_Ioo_of_le hP.le
    intro r hr
    have har : a r = w r / r := ha hr.1
    change (p r * A r + q r * B r) * r = χ r * (w r / r * α r + deriv w r * β r) * r
    rw [← har,← hb hr.1,hAr r (Ioo_subset_Icc_self hr),hBr r (Ioo_subset_Icc_self hr)]
    dsimp [p,q]
    ring
  have hnorm := hCE hAc hBc (mul_nonneg (by dsimp [K]; positivity) hs₀) hCA hCB hCD
  rw [hm] at hnorm
  have hma := weightedSquare_compare hP.le hα.continuous.continuousOn hAc fun r hr ↦ by
    rw [hAr r hr,mul_pow]
    exact mul_le_mul_of_nonneg_right (hUA r hr) (sq_nonneg _)
  have hmb := weightedSquare_compare hP.le hβ.continuous.continuousOn hBc fun r hr ↦ by
    rw [hBr r hr,mul_pow]
    exact mul_le_mul_of_nonneg_right (hUB r hr) (sq_nonneg _)
  have htr : mass α β P ≤ U * (A P ^ 2 + B P ^ 2) := by
    have hPP : P ∈ Icc 0 P := ⟨hP.le,le_rfl⟩
    rw [mass,hAr P hPP,hBr P hPP,mul_pow,mul_pow,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hUA P hPP) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (hUB P hPP) (sq_nonneg _))
  have hmass : (∫ r in (0 : ℝ)..P, mass α β r * r) = weightedSquare P α + weightedSquare P β := by
    unfold weightedSquare
    have hαi : IntervalIntegrable (fun r ↦ α r ^ 2 * r) volume 0 P := ((hα.continuous.pow 2).mul continuous_id).intervalIntegrable 0 P
    have hβi : IntervalIntegrable (fun r ↦ β r ^ 2 * r) volume 0 P := ((hβ.continuous.pow 2).mul continuous_id).intervalIntegrable 0 P
    rw [← intervalIntegral.integral_add hαi hβi]
    exact intervalIntegral.integral_congr fun r _ ↦ by simp only [mass]; ring
  rw [hmass]
  have hscale := mul_le_mul_of_nonneg_left hnorm hU₀
  have hpos : 0 ≤ K := by dsimp [K]; positivity
  have hG : K * S + blockMoment w χ α β P ^ 2 ≤ (1 + K) * (S + blockMoment w χ α β P ^ 2) := by
    nlinarith [mul_nonneg hpos (sq_nonneg (blockMoment w χ α β P))]
  have hupper := mul_le_mul_of_nonneg_left hG (mul_nonneg hU₀ hC.le)
  nlinarith [mul_nonneg hC.le (show 0 ≤ (1 + K) * (S + blockMoment w χ α β P ^ 2) by positivity)]


theorem one_dirichlet {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {P : ℝ} (hP : 0 < P)
    (hw₈ : ∀ r ≥ P, 8 ≤ w r ^ 2 * r ^ 2) (hχ₂ : ∀ r ≥ P, χ r = 0) :
    ∃ B > 0, ∀ {R : ℝ}, P ≤ R → ∀ {α β : ℝ → ℝ},
      ContDiff ℝ 1 α → ContDiff ℝ 1 β → α R = 0 → β R = 0 →
      ∀ {C : ℝ}, (∀ r ∈ Ioc 0 R, |α r - β r| ≤ C * r) →
      (∫ r in (0 : ℝ)..R, blockEnergy w 1 α β r) ≤
        B * (discBlock w 1 α β R + blockMoment w χ α β R ^ 2) := by
  obtain ⟨B,hB,hcore⟩ := core_control hw hχ hχ₀ hχ₁ hP
  refine ⟨14 + 28 * B,by positivity,?_⟩
  intro R hPR α β hα hβ ha hb C h₁
  have hR := hP.trans_le hPR
  obtain ⟨hD,hS,heq⟩ := planar_kernel hw (le_refl 1) hR hα hβ h₁ (fun h ↦ False.elim (h rfl))
  have hE := energy_integrable hw hR.le hD hα.continuous hβ.continuous
  have hsub : uIcc 0 P ⊆ uIcc 0 R := by
    rw [uIcc_of_le hP.le,uIcc_of_le hR.le]
    exact Icc_subset_Icc_right hPR
  have hsub' : uIcc P R ⊆ uIcc 0 R := by
    rw [uIcc_of_le hPR,uIcc_of_le hR.le]
    exact Icc_subset_Icc_left hP.le
  have hcore' := hcore hα hβ (hS.mono_set hsub)
  have hext := exterior_bound hw hP hPR hw₈ (le_refl 1) hα hβ (hE.mono_set hsub')
  have hDI : discBlock w 1 α β R = (∫ r in (0 : ℝ)..R, blockDensity w 1 α β r) := by simp [discBlock,ha,hb]
  have hflux : flux w α β R = 0 := by simp [flux,mass,ha,hb]
  have hPflux : flux w α β P ≤ mass α β P := by
    have hf := (mul_le_mul_of_nonneg_left (hw.toGL.logDeriv_lt_inv hP).le hP.le)
    change P * logDeriv w P ≤ P * (1 / P) at hf
    rw [mul_one_div_cancel hP.ne'] at hf
    unfold flux
    exact mul_le_of_le_one_left (by unfold mass; positivity) hf
  have hSP : (∫ r in (0 : ℝ)..P, blockSquares w α β r) ≤ discBlock w 1 α β R := by
    simp [ha,hb] at heq
    rw [hDI,heq]
    refine intervalIntegral.integral_mono_interval le_rfl hP.le hPR ?_ hS
    exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ squares_nonneg hw α β hr.1)
  have hS₀ : 0 ≤ ∫ r in (0 : ℝ)..P, blockSquares w α β r := by
    refine intervalIntegral.integral_nonneg hP.le fun r hr ↦ ?_
    rcases hr.1.eq_or_lt with h | h
    · subst r
      simp [blockSquares,hw.apply_zero]
    · exact squares_nonneg hw α β h
  have hD₀ : 0 ≤ discBlock w 1 α β R := hS₀.trans hSP
  have hMP := moment_cut hw hχ hP.le hPR hχ₂ hα.continuous hβ.continuous
  have hmass : (∫ r in (0 : ℝ)..P, mass α β r * r) + mass α β P ≤
      B * (discBlock w 1 α β R + blockMoment w χ α β R ^ 2) := by
    rw [hMP]
    exact hcore'.trans (mul_le_mul_of_nonneg_left (add_le_add hSP le_rfl) hB.le)
  have hmi : IntervalIntegrable (fun r ↦ mass α β r * r) volume 0 P := by
    apply Continuous.intervalIntegrable
    unfold mass
    fun_prop (discharger := assumption)
  have hinner : (∫ r in (0 : ℝ)..P, blockEnergy w 1 α β r) ≤
      (∫ r in (0 : ℝ)..P, blockDensity w 1 α β r) + 2 * (∫ r in (0 : ℝ)..P, mass α β r * r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hD.mono_set hsub) (hmi.const_mul _)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hP.le (hE.mono_set hsub)
      ((hD.mono_set hsub).add (hmi.const_mul _)) fun r hr ↦ ?_
    have hr₀ : 0 ≤ r := hr.1.le
    have hm : 0 ≤ mass α β r := by unfold mass; positivity
    have h₀ : mass α β r / (1 + r ^ 2) ≤ mass α β r := div_le_self hm (by nlinarith)
    simp only [blockEnergy,blockDensity,mass] at h₀ ⊢
    nlinarith [mul_le_mul_of_nonneg_right h₀ hr₀,
      show 0 ≤ w r ^ 2 * (α r ^ 2 + β r ^ 2) * r by positivity,
      show 0 ≤ w r ^ 2 * β r ^ 2 * r by positivity]
  have hE₀ := intervalIntegral.integral_nonneg (μ := volume) hP.le (fun r hr ↦ blockEnergy_nonneg w 1 α β hr.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hE.mono_set hsub) (hE.mono_set hsub')]
  have hDsplit := intervalIntegral.integral_add_adjacent_intervals (hD.mono_set hsub) (hD.mono_set hsub')
  rw [← hDI] at hDsplit
  rw [hflux] at hext
  have htrace : 0 ≤ mass α β P := by unfold mass; positivity
  nlinarith [sq_nonneg (blockMoment w χ α β R)]

end GPFilament.PlanarCoercivity
