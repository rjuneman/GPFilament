/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidual
import GPFilament.Approximation.UpdateResidual
import Mathlib.Analysis.Calculus.MeanValue

/-! # Exact centring of the inner field -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament

open LeadingProfile PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem linear_core_lower {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ c > 0, ∀ {r : ℝ}, 0 < r → r ≤ 2 → 2*c*r ≤ w r := by
  obtain ⟨a,ha,hlim,_⟩ := hw.exists_hasFDerivAt_zero
  obtain ⟨ρ,hρ,hball⟩ := mem_nhdsWithin_iff.mp (hlim (ball_mem_nhds a (half_pos ha)))
  let d := min ρ 2
  have hd : 0 < d := lt_min hρ (by norm_num)
  have hd₂ : d ≤ 2 := min_le_right _ _
  have hcont : ContinuousOn (fun r ↦ w r / r) (Icc d 2) :=
    (hw.continuousOn.mono (show Icc d 2 ⊆ Ici 0 from fun _ hr ↦ hd.le.trans hr.1)).div continuousOn_id
      (fun r hr ↦ (hd.trans_le hr.1).ne')
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd₂) hcont
  have hs₀ : 0 < s := hd.trans_le hs.1
  let c := min (a/2) (w s/s) / 2
  refine ⟨c,half_pos (lt_min (half_pos ha) (div_pos (hw.pos hs₀) hs₀)),?_⟩
  intro r hr hr₂
  apply (le_div_iff₀ hr).mp
  have hc : 2*c = min (a/2) (w s/s) := by dsimp [c]; ring
  rw [hc]
  by_cases hdr : d ≤ r
  · exact (min_le_right _ _).trans (hmin (show r ∈ Icc d 2 from ⟨hdr,hr₂⟩))
  · have hρ' : r < ρ := (lt_of_not_ge hdr).trans_le (min_le_left _ _)
    have h := hball (show r ∈ ball (0:ℝ) ρ ∩ Ioi 0 from
      ⟨mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs,abs_of_pos hr] using hρ'),hr⟩)
    change w r/r ∈ ball a (a/2) at h
    have h' : |w r/r-a| < a/2 := by simpa only [mem_ball,Real.dist_eq] using h
    exact (min_le_left _ _).trans (by linarith only [(abs_lt.mp h').1])

/-- A normal slice inherits the derivative bound for an arbitrary parameter set. -/
private theorem core_normal_bound {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {K : Set Q} {B : ℝ} {Ξ : Q → ℝ² → ℂ}
    (hΞ : IsSymbol 1 B 0 K (ball 0 5) Ξ) {v : Q} (hv : v ∈ K) :
    ∀ y ∈ ball (0:ℝ²) 5, DifferentiableAt ℝ (Ξ v) y ∧ ‖fderiv ℝ (Ξ v) y‖ ≤ B := by
  let D := ball (0:ℝ²) 5
  have hD : IsOpen D := isOpen_ball
  have hs : ContDiffOn ℝ ∞ (Ξ v) D :=
    hΞ.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy ↦ ⟨hv,hy⟩)
  intro y hy
  have hdiff := (hs.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨hdiff,?_⟩
  let a := 1+‖y‖
  let A (η : ℝ²) := y+a • η
  let V := A ⁻¹' D
  let f (z : Q × ℝ²) := Ξ z.1 (A z.2)
  let J := (continuousMultilinearCurryFin0 ℝ (Q × ℝ²) ℂ).symm
  let T := K ×ˢ V
  have hA : HasFDerivAt A (a • ContinuousLinearMap.id ℝ ℝ²) 0 :=
    (ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt.const_smul a |>.const_add y
  have hV : IsOpen V := hD.preimage (by dsimp [A]; fun_prop)
  have hA₀ : A 0 = y := by simp [A]
  have h₀ : (0:ℝ²) ∈ V := by change A 0 ∈ D; rwa [hA₀]
  have hT : (v,0) ∈ T := ⟨hv,h₀⟩
  have hf : ContDiffOn ℝ ∞ f T :=
    hΞ.smooth.comp (by dsimp [A]; fun_prop : ContDiff ℝ ∞ (fun z : Q × ℝ² ↦ (z.1,A z.2))).contDiffOn
      (fun z hz ↦ ⟨hz.1,hz.2⟩)
  have hDer := ((J.contDiff.comp_contDiffOn hf).differentiableOn (by simp) _ hT).hasFDerivWithinAt
  have hι : HasFDerivAt (fun η : ℝ² ↦ (v,η)) (inr ℝ Q ℝ²) 0 :=
    (hasFDerivAt_const v (0:ℝ²)).prodMk (hasFDerivAt_id _)
  have hmap : MapsTo (fun η : ℝ² ↦ (v,η)) V T := fun _ hη ↦ ⟨hv,hη⟩
  have hRest := (hDer.comp 0 hι.hasFDerivWithinAt hmap).hasFDerivAt (hV.mem_nhds h₀)
  have hψ := hdiff.hasFDerivAt
  rw [← hA₀] at hψ
  have hNormal := (J.toContinuousLinearMap.hasFDerivAt.comp 0 (hψ.comp 0 hA)).unique hRest
  have hB := hΞ.bound v hv y hy 1 le_rfl
  rw [Real.rpow_zero,mul_one,← norm_fderivWithin_iteratedFDerivWithin] at hB
  simp only [iteratedFDerivWithin_zero_eq_comp] at hB
  change ‖fderivWithin ℝ (J ∘ f) T (v,0)‖ ≤ B at hB
  have hL : ‖(fderivWithin ℝ (J ∘ f) T (v,0)).comp (inr ℝ Q ℝ²)‖ ≤ B :=
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one _ _ _))).trans hB
  rw [← hNormal] at hL
  have hEq : J.toContinuousLinearMap.comp ((fderiv ℝ (Ξ v) y).comp
      (a • ContinuousLinearMap.id ℝ ℝ²)) =
      J.toContinuousLinearMap.comp (a • fderiv ℝ (Ξ v) y) := by
    ext z
    simp
  rw [hA₀,hEq] at hL
  change ‖J.toLinearIsometry.toContinuousLinearMap.comp (a • fderiv ℝ (Ξ v) y)‖ ≤ B at hL
  rw [J.toLinearIsometry.norm_toContinuousLinearMap_comp,norm_smul,
    Real.norm_of_nonneg (by dsimp [a]; positivity)] at hL
  exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ a from le_add_of_nonneg_right (norm_nonneg y))).trans hL

/-- I8: the vortex with a small correction that vanishes at the origin has no other zero. -/
theorem innerFactor_eq_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ c > 0, ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {K : Set Q} {B : ℝ} {Ξ : Q → ℝ² → ℂ}, B ≤ c →
    IsSymbol 1 B 0 K (Metric.ball 0 5) Ξ → (∀ v ∈ K, Ξ v 0 = 0) → ∀ v ∈ K, ∀ y, innerFactor w (Ξ v) y = 0 ↔ y = 0 := by
  obtain ⟨c,hc,hLower⟩ := linear_core_lower hw
  refine ⟨c,hc,?_⟩
  intro Q _ _ K B Ξ hB hΞ h0 v hv y
  constructor
  · intro h
    by_contra hn
    have hy : 0 < ‖y‖ := norm_pos_iff.mpr hn
    have hsum : GLSolvability.vortex w y + (coreCut y : ℂ)*Ξ v y = 0 :=
      (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
    by_cases hFar : 2 ≤ ‖y‖
    · simp only [ProfileUpdate.coreCut_zero hFar,Complex.ofReal_zero,zero_mul,add_zero] at hsum
      exact hw.toGL.vortex_ne_zero hn hsum
    · have h2 : ‖y‖ < 2 := lt_of_not_ge hFar
      have hyD : y ∈ ball (0:ℝ²) 5 := mem_ball_zero_iff.mpr (h2.trans (by norm_num))
      have hD := core_normal_bound hΞ hv
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hD z hz).1)
        (fun z hz ↦ (hD z hz).2) (convex_ball (0:ℝ²) 5) (mem_ball_self (by norm_num)) hyD
      rw [h0 v hv,sub_zero,sub_zero] at hlip
      have hcut : ‖(coreCut y : ℂ)‖ ≤ 1 := by
        have hc₀ : 0 ≤ coreCut y := Real.smoothTransition.nonneg _
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc₀]
        exact Real.smoothTransition.le_one _
      have hNorm := congrArg norm (add_eq_zero_iff_eq_neg.mp hsum)
      rw [norm_neg,norm_mul,← vortex_eq,hw.norm_vortex] at hNorm
      have hupper : w ‖y‖ ≤ c*‖y‖ := calc
        _ ≤ ‖Ξ v y‖ := hNorm.le.trans (mul_le_of_le_one_left (norm_nonneg _) hcut)
        _ ≤ _ := hlip.trans (mul_le_mul_of_nonneg_right hB hy.le)
      linarith only [hLower hy h2.le,hupper,mul_pos hc hy]
  · rintro rfl
    simp [innerFactor,← vortex_eq,vortex,h0 v hv]

/-- I8 (§5.1, §6.2): the inner field of a family of curves vanishes exactly on the curve. -/
theorem inner_factor {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∃ (q : ℕ) (C : ℝ), ∀ {ε R R₁ G : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ},
      ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → IsTubeFamily L 6 M m K lam γ e₁ e₂ → IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β →
      IsPhaseBounded L ρ₀ 6 (C₀ 6) K lam γ e₁ e₂ Φ β → ∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R,
        Complex.exp (innerExponent w ε R Φ β (s, v) y) * innerFactor w (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s, v)) y = 0 ↔ y = 0 := by
  obtain ⟨c,hc,hZero⟩ := innerFactor_eq_zero hw
  obtain ⟨d,hd,hInner⟩ := inner_field_properties (P := P) hw hL hm M C₀ hρ₀
  obtain ⟨q,C,hBound⟩ := hInner 1
  let C' := max 0 C/c
  refine ⟨d,hd,q,C',?_⟩
  intro ε R R₁ G K lam γ e₁ e₂ Φ β hε' hlog hRR₁ hρ hs hGate hTube hPhase hPhaseBound
  have hBg := (hBound hε' hlog hRR₁ hρ hs hTube hPhase hPhaseBound).1
  have hε := hs.scales.2.1
  have hG := hs.scales.1
  have hR₁ : 8 ≤ R₁ := (show (8:ℝ) ≤ 20 by norm_num).trans (hs.scales.2.2.2.1.trans hRR₁)
  have hCC : C ≤ c*C' := by
    dsimp [C']
    rw [mul_comm c,div_mul_cancel₀ _ hc.ne']
    exact le_max_right _ _
  have hg : ε*(C*G^q) ≤ c := calc
    _ ≤ ε*((c*C')*G^q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCC (by positivity)) hε.le
    _ = c*(C'*G^q*ε) := by ring
    _ ≤ c := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hGate hc.le
  let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
  have h0 : ∀ u ∈ (univ : Set ℝ) ×ˢ K, Ξ u 0 = 0 := by
    intro u _
    simp only [Ξ,cutProfile,innerCorrection,(firstCorrection_equation hw hR₁).2.1,mul_zero]
  intro s v hv y _hy
  rw [mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  exact hZero hg hBg.correction.core h0 (s,v) ⟨mem_univ _,hv⟩ y

end GPFilament
