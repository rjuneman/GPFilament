/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAnglePhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The change of the phase of the closed curve `c` under the displacement `g`, as a real function. -/
def phaseIncrement (L : ℝ) (c g : ℝ → ℝ³) (x : ℝ³) : ℝ := ∫ σ in (0 : ℝ)..1, loopPhaseRate L (fun s ↦ c s + σ • g s) g x

private theorem phase_ode {f : ℝ → ℂ} {v : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ f (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (he : ∀ t ∈ Icc 0 1, derivWithin f (Icc 0 1) t = Complex.I*(v t : ℂ)*f t) :
    f 1 = f 0*Complex.exp (Complex.I*((∫ s in (0:ℝ)..1, v s : ℝ) : ℂ)) := by
  let S := Icc (0:ℝ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  let J (t : ℝ) := ∫ s in (0:ℝ)..t, v s
  let w (t : ℝ) := v (Set.projIcc 0 1 zero_le_one t)
  have hw : Continuous w := hv.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun t ↦ (Set.projIcc 0 1 zero_le_one t).property)
  have hwv (t : ℝ) (ht : t ∈ S) : w t = v t := by simp [w,Set.projIcc_of_mem zero_le_one ht]
  have hJ (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt J (v t) S t := by
    have H := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
      (hw.intervalIntegrable _ _) hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
    rw [hwv t ht] at H
    refine H.hasDerivWithinAt.congr (fun z hz ↦ ?_) ?_
    · apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hz.1] at hs
      exact (hwv s ⟨hs.1,hs.2.trans hz.2⟩).symm
    · apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (hwv s ⟨hs.1,hs.2.trans ht.2⟩).symm
  let E (t : ℝ) := Complex.exp (-Complex.I*(J t : ℂ))
  have hE (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt E ((-Complex.I)*(v t : ℂ)*E t) S t := by
    have H₀ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hJ t ht)).const_mul (-Complex.I)
    have h : HasDerivWithinAt E (E t*((-Complex.I)*(v t : ℂ))) S t := H₀.cexp
    rwa [mul_comm (E t)] at h
  have hD (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (fun t ↦ f t*E t) 0 S t := by
    have H₀ := (hF.differentiableOn (by simp) t ht).hasDerivWithinAt
    rw [he t ht] at H₀
    have h := H₀.mul (hE t ht)
    rw [show (Complex.I*(v t : ℂ)*f t)*E t + f t*((-Complex.I)*(v t : ℂ)*E t) = 0 by ring] at h
    exact h
  have hzero : (fun t ↦ f t*E t) 0 = f 0 := by simp [E,J]
  have H₀ := eq_of_derivWithin_eq (f := fun t ↦ f t*E t) (g := fun _ ↦ f 0)
    (fun t ht ↦ (hD t ht).differentiableWithinAt) (differentiableOn_const _)
    (fun t ht ↦ (hD t (mem_Icc_of_Ico ht)).derivWithin (hS _ (mem_Icc_of_Ico ht)) |>.trans
      ((hasDerivWithinAt_const t S (f 0)).derivWithin (hS _ (mem_Icc_of_Ico ht))).symm) hzero
    1 ⟨zero_le_one,le_rfl⟩
  have h1 : f 1 = f 0*Complex.exp (Complex.I*(J 1 : ℂ)) := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero (-Complex.I*(J 1 : ℂ)))
    change f 1*E 1 = f 0*Complex.exp (Complex.I*(J 1 : ℂ))*E 1
    rw [show f 0*Complex.exp (Complex.I*(J 1 : ℂ))*E 1 = f 0 by simp [E,mul_assoc,← Complex.exp_add]]
    exact H₀
  exact h1

private theorem rate_continuous {F : ℝ → ℂ} {v : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Icc 0 1)) (hn : ∀ t ∈ Icc 0 1, F t ≠ 0)
    (he : ∀ t ∈ Icc 0 1, derivWithin F (Icc 0 1) t = Complex.I*(v t : ℂ)*F t) :
    ContinuousOn v (Icc 0 1) := by
  let S := Icc (0:ℝ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  have D := (hF.derivWithin hS (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).continuousOn
  have h := ((continuousOn_const (c := -Complex.I)).mul D).div hF.continuousOn hn
  refine (Complex.continuous_re.comp_continuousOn h).congr (fun t ht ↦ ?_)
  change v t = ((-Complex.I)*derivWithin F S t/F t).re
  rw [he t ht, ← mul_assoc, mul_div_cancel_right₀ _ (hn t ht)]
  simp [← mul_assoc Complex.I, Complex.I_mul_I]

set_option maxHeartbeats 600000 in
/-- The phases of two curves differ by the factor `exp (i Φ)`, if no curve between them meets the point. -/
theorem loopPhase_increment {L : ℝ} (hL : 0 < L) {c g : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) (hcp : Periodic c L) (hgp : Periodic g L) {x : ℝ³}
    (hx : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s, x ≠ c s + σ • g s) :
    loopPhase L (fun s ↦ c s + g s) x = loopPhase L c x * Complex.exp (Complex.I * (phaseIncrement L c g x : ℂ)) := by
  let S := Icc (0:ℝ) 1
  let γ (s t : ℝ) := c s+t • g s
  let F (t : ℝ) := loopPhase L (γ · t) x
  let v (t : ℝ) := loopPhaseRate L (γ · t) g x
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  have hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ S) :=
    ((hc.comp contDiff_fst).add (contDiff_snd.smul (hg.comp contDiff_fst))).contDiffOn
  have hp (t : ℝ) (_ : t ∈ S) : Periodic (γ · t) L := fun s ↦ by
    change c (s+L)+t • g (s+L) = _
    rw [hcp s,hgp s]
  have hmap : MapsTo (fun t ↦ (x,t)) S (curveExterior S γ) := fun t ht ↦ ⟨ht,hx t ht⟩
  have H := solid_angle_phase (K := S) (γ := γ) hL (convex_Icc 0 1) hS hγ hp
  have hA : ContDiff ℝ ∞ (fun t : ℝ ↦ (x,t)) := contDiff_const.prodMk contDiff_id
  have hF : ContDiffOn ℝ ∞ F S := (H.1.comp hA.contDiffOn hmap).congr (fun _ _ ↦ rfl)
  have hn (t : ℝ) (ht : t ∈ S) : F t ≠ 0 := by
    have H₀ := (H.2 (x,t) (hmap ht)).1
    change ‖F t‖ = 1 at H₀
    exact norm_ne_zero_iff.mp (by rw [H₀]; norm_num)
  have he (t : ℝ) (ht : t ∈ S) : derivWithin F S t = Complex.I*(v t : ℂ)*F t := by
    have H₀ := loopPhase_time (T := 1) (γ := γ) hL zero_lt_one hγ hp ht (hx t ht)
    have hd (s : ℝ) : derivWithin (γ s) S t = g s := by
      simpa only [one_smul,id_eq,γ] using! (((hasDerivAt_id t).smul_const (g s)).const_add (c s)).hasDerivWithinAt.derivWithin (hS t ht)
    rw [show (fun s ↦ derivWithin (γ s) S t) = g from funext hd] at H₀
    exact H₀
  have Hresult := phase_ode (f := F) (v := v) hF (rate_continuous (F := F) (v := v) hF hn he) he
  have E₀ : (γ · (0:ℝ)) = c := funext fun s ↦ by simp [γ]
  have E₁ : (γ · (1:ℝ)) = (fun s ↦ c s+g s) := funext fun s ↦ by simp [γ]
  change loopPhase L (γ · (1:ℝ)) x = loopPhase L (γ · (0:ℝ)) x *
    Complex.exp (Complex.I*(phaseIncrement L c g x : ℂ)) at Hresult
  rwa [E₀,E₁] at Hresult

end GPFilament
