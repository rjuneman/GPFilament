/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStep
public import GPFilament.Approximation.TubeField
public import GPFilament.Approximation.InnerFieldMatching
public import GPFilament.Phase.SolidAngleCurve

/-! # The global field and core cutoff after a tube step -/

@[expose] public noncomputable section

open Set Metric Function Filter GLSolvability
open scoped ContDiff Topology

namespace GPFilament.Cycle

open PhaseKernel ProfileUpdate InnerField SymbolCalculus TubeCutoff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem physical_mem {T c t : ℝ} (hc : 0 < c) (ht : t ∈ Icc 0 (c*T)) :
    t/c ∈ Icc 0 T :=
  ⟨div_nonneg ht.1 hc.le,(div_le_iff₀ hc).mpr (by simpa only [mul_comm T c] using ht.2)⟩

theorem physical_smooth {T c : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ³ → ℝ → E} (hc : 0 < c)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ F x (t/c)) (univ ×ˢ Icc 0 (c*T)) := by
  let P (q : ℝ³ × ℝ) := (q.1,q.2/c)
  have hP : ContDiff ℝ ∞ P := by unfold P; fun_prop
  exact hF.comp hP.contDiffOn (fun _ hq ↦ ⟨hq.1,physical_mem hc hq.2⟩)

theorem inner_value_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {T R : ℝ}
    {κ Ξ : Family ℝ} (hκ : Smooth (Icc 0 T) (ball 0 R) κ)
    (hΞ : Smooth (Icc 0 T) (ball 0 R) Ξ) :
    Smooth (Icc 0 T) (ball 0 R) (fun v y ↦ Complex.exp (κ v y)*innerFactor w (Ξ v) y) := by
  have hW : Smooth (Icc 0 T) (ball 0 R) (vortexFamily w) :=
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  exact hκ.cexp.mul ((hW.add (cutPart_smooth hΞ)).mul (logFamily_smooth hw isOpen_ball hΞ).cexp)

set_option maxHeartbeats 1500000 in
theorem stage_global_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ} (hL : 0 < L)
    (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {S : StageSetting} {b : ℝ → Background} {Y : StageData} {Γ : ℝ → ℝ → ℝ³}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {ρ C G : ℝ} {k : ℕ},
      0 < S.T → 0 < S.c → 0 < S.ε → 0 < S.ϱ → 20 ≤ S.R → S.ε*S.R ≤ d → S.ε*S.R ≤ ρ →
      let γ (s t : ℝ) := (stageGeometry L b S Y s t).1
      let e₁ (s t : ℝ) := (stageGeometry L b S Y s t).2.1
      let e₂ (s t : ℝ) := (stageGeometry L b S Y s t).2.2
      IsTubeFamily L 3 M m₀ (Icc 0 S.T) Y.lam γ e₁ e₂ →
      (∀ s, ∀ t ∈ Icc 0 S.T, ‖γ s t-Γ s (S.c*t)‖ ≤ S.ϱ/32) →
      IsStagePhase L ρ b (fun _ ↦ C) S 0 Y Φ βₐ →
      (∀ v y, 15/32*S.R ≤ ‖y‖ → Y.Θ v y = 0) →
      (∀ s t y, Y.Θ (s+L,t) y = Y.Θ (s,t) y) →
      ContDiffOn ℝ ∞ (uncurry Y.α) (univ ×ˢ Icc 0 S.T) →
      ContDiffOn ℝ ∞ (uncurry Y.β) (univ ×ˢ Icc 0 S.T) →
      IsSmallBackground w k G S.ε (Icc 0 S.T) S.R (stageExponent w L b S Y Φ βₐ)
        (stageCorrection hw L b S Y) →
      ∃ U : ℝ³ → ℝ → ℂ, ∃ χ : ℝ³ → ℝ → ℝ,
        ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 (S.c*S.T)) ∧
        ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 (S.c*S.T)) ∧
        (∀ x, ∀ t ∈ Icc 0 (S.c*S.T), U x t = 0 →
          ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (S.c*S.T)] (x,t), uncurry χ q = 1) ∧
        IsStageField hw L b S Y Φ βₐ U ∧
        (∀ v ∈ uSet (Icc 0 S.T), ∀ y ∈ ball 0 S.R,
          χ (stagePoint L b S Y v y) (S.c*v.2) = matchingCutoff 8 y) ∧
        IsExteriorField L S.T S.c (2/3*S.ϱ) Γ γ Y.α Y.β χ U := by
  obtain ⟨dF,hdF,hF⟩ := tube_field (P := ℝ) (E := ℂ) hL hm₀ M
  obtain ⟨dC,hdC,hC⟩ := core_cutoff (P := ℝ) hL hm₀ M
  obtain ⟨dR,hdR,hRad⟩ := uniform_radius (P := ℝ) hL hm₀ M
  refine ⟨min dF (min dC dR),lt_min hdF (lt_min hdC hdR),?_⟩
  intro S b Y Γ Φ βₐ ρ C G k hT hc hε hϱ hR hd hρ γ e₁ e₂ hTube hClose hPhase hΘcut hΘper hα hβ hBg
  let κ := stageExponent w L b S Y Φ βₐ
  let Ξ := stageCorrection hw L b S Y
  let u (v : ℝ × ℝ) (y : ℝ²) := Complex.exp (κ v y)*innerFactor w (Ξ v) y
  let V (x : ℝ³) (t : ℝ) := loopPhase L (γ · t) x * Complex.exp (Complex.I*Y.α x t-Y.β x t)
  let r := 15/32*S.R
  have hKu := uniqueDiffOn_Icc hT
  have hKv := convex_Icc (𝕜 := ℝ) (0:ℝ) S.T
  have heR : S.ε*S.R = 5*S.ϱ/4 := by unfold StageSetting.R; field_simp [hε.ne']
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < S.R := by dsimp [r]; linarith
  have hPhaseS := (solid_angle_phase hL hKv hKu hTube.curve.smooth
    (fun t ht ↦ (hTube.periodic t ht).1)).1
  have hVM : ContDiffOn ℝ ∞ (uncurry V) {p | p.2 ∈ Icc 0 S.T ∧ ∀ s, S.ε*r < ‖p.1-γ s p.2‖} := by
    have H : ContDiffOn ℝ ∞ (uncurry fun x t ↦ Complex.exp (Complex.I*Y.α x t-Y.β x t))
        (univ ×ˢ Icc 0 S.T) := by
      have hα' := Complex.ofRealCLM.contDiff.comp_contDiffOn hα
      have hβ' := Complex.ofRealCLM.contDiff.comp_contDiffOn hβ
      exact ((contDiffOn_const.mul hα').sub hβ').cexp
    refine (hPhaseS.mono ?_).mul (H.mono (fun _ h ↦ ⟨mem_univ _,h.1⟩))
    intro p hp
    refine ⟨hp.1,fun s he ↦ ?_⟩
    have hh := hp.2 s
    rw [he,sub_self,norm_zero] at hh
    exact (not_lt_of_ge (mul_nonneg hε.le hr)) hh
  have hPoint (s t : ℝ) (y : ℝ²) :
      stagePoint L b S Y (s,t) y = tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y) := rfl
  have hPer (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 S.T) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      u (s+L,t) y = u (s,t) y := by
    have H := profiles_periodic (R₁ := S.δ/S.ε) hw hTube hPhase.1 hε hρ s ht hy
    obtain ⟨hγ,he₁,he₂⟩ := hTube.periodic t ht
    have hp : stagePoint L b S Y (s+L,t) y = stagePoint L b S Y (s,t) y := by
      simp only [hPoint,tubePoint,hγ s,he₁ s,he₂ s]
    have hΞeq : Ξ (s+L,t) y = Ξ (s,t) y := by
      change cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) Y.lam γ e₁ e₂) (s+L,t) y +
        Y.Θ (s+L,t) y = _
      rw [H.2,hΘper]
      rfl
    have hκeq : κ (s+L,t) y = κ (s,t) y := by
      unfold κ stageExponent
      rw [H.1,hp]
    change Complex.exp (κ (s+L,t) y)*innerFactor w (Ξ (s+L,t)) y = _
    simp only [hκeq,innerFactor,logPart,hΞeq]
    rfl
  have hOverlap (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 S.T) (y : ℝ²) (hy : r < ‖y‖) (hy' : ‖y‖ < S.R) :
      V (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y)) t = u (s,t) y := by
    have H := profiles_match (R₁ := S.δ/S.ε) (lam := Y.lam) hw hPhase.1 hε hR hρ s ht y hy.le hy'
    have hΞeq : Ξ (s,t) y = cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) Y.lam γ e₁ e₂) (s,t) y := by
      change _ + Y.Θ (s,t) y = _
      rw [hΘcut (s,t) y hy.le,add_zero]
    rw [← hPoint]
    rw [← hPoint] at H
    unfold V u κ stageExponent
    rw [Complex.exp_add,← H]
    simp only [innerFactor,logPart,hΞeq]
    ring
  obtain ⟨U,hU,hU₁,hU₂⟩ := hF (u := u) (V := V) hε hr hr' (hd.trans (min_le_left _ _)) hKv hKu
    hTube (inner_value_smooth hw hBg.smooth (WaveResidual.background_smooth hw hBg)) hPer hVM hOverlap
  obtain ⟨χ,hχ,hχ₁,hχ₂,hZero⟩ := hC hε (by linarith) ((hd.trans (min_le_right _ _)).trans (min_le_left _ _))
    hKv hKu hTube
  have hRadial (t : ℝ) (ht : t ∈ Icc 0 S.T) : IsTubeRadius L (γ · t) (S.ε*S.R) :=
    hRad (by norm_num) hKu hTube t ht _ ⟨mul_pos hε (by linarith),
      (hd.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hNonzero (t : ℝ) (ht : t ∈ Icc 0 S.T) (x : ℝ³) (hx : ∀ s, 6*S.ε ≤ ‖x-γ s t‖) : U x t ≠ 0 := by
    by_cases h : ∀ s, S.ε*r < ‖x-γ s t‖
    · rw [hU₂ t ht x h]
      have hslice : ContDiff ℝ ∞ (γ · t) := MotionTaylor.slice_smooth hTube.curve.smooth ht
      have hNorm := ((SolidAngle.phase_curve_local hL hslice (hTube.periodic t ht).1).2 x (by
        rintro ⟨s,rfl⟩
        have hh := hx s
        rw [sub_self,norm_zero] at hh
        linarith)).1
      exact mul_ne_zero (fun he ↦ by rw [he,norm_zero] at hNorm; norm_num at hNorm) (Complex.exp_ne_zero _)
    · push Not at h
      obtain ⟨s,hs⟩ := h
      have hdist : infDist x (range (γ · t)) < S.ε*S.R :=
        (infDist_le_dist_of_mem (mem_range_self s)).trans_lt
          (by rw [dist_eq_norm]; exact hs.trans_lt (mul_lt_mul_of_pos_left hr' hε))
      obtain ⟨q,hq,hqx⟩ := (tubePoint_bijOn (hTube.framed t ht) hL (hTube.periodic t ht).1 (hRadial t ht)).surjOn hdist
      let y : ℝ² := S.ε⁻¹ • q.2
      have hy : S.ε • y = q.2 := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
      have hn : S.ε*‖y‖ = ‖q.2‖ := by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm hy
      have hny : y ∈ ball 0 S.R := by
        apply mem_ball_zero_iff.mpr
        exact lt_of_mul_lt_mul_left (by rw [hn]; exact mem_ball_zero_iff.mp hq.2) hε.le
      have hxy : tubePoint (γ · t) (e₁ · t) (e₂ · t) q.1 (S.ε • y) = x := by rw [hy]; exact hqx
      have hn₆ : 6 ≤ ‖y‖ := by
        have hh := hx q.1
        rw [← hxy] at hh
        have hf := (hTube.framed t ht).normal_norm q.1 (S.ε • y)
        change ‖(S.ε • y) 0 • e₁ q.1 t + (S.ε • y) 1 • e₂ q.1 t‖ = _ at hf
        unfold tubePoint at hh
        rw [show γ q.1 t + (S.ε • y) 0 • e₁ q.1 t + (S.ε • y) 1 • e₂ q.1 t - γ q.1 t =
          (S.ε • y) 0 • e₁ q.1 t + (S.ε • y) 1 • e₂ q.1 t by abel,
          hf,norm_smul,Real.norm_of_nonneg hε.le] at hh
        exact le_of_mul_le_mul_left (by simpa only [mul_comm 6 S.ε] using hh) hε
      rw [← hxy,hU₁ q.1 t ht y hny]
      have hW : GLSolvability.vortex w y ≠ 0 := by
        have hy₀ : 0 < ‖y‖ := by linarith
        intro he
        have H := hw.toGL.norm_vortex_eq (norm_pos_iff.mp hy₀)
        rw [he,norm_zero] at H
        exact (hw.pos hy₀).ne' H.symm
      have hcut : coreCut y = 0 := coreCut_zero (by linarith)
      exact mul_ne_zero (Complex.exp_ne_zero _) (by
        simp only [innerFactor,hcut,Complex.ofReal_zero,zero_mul,add_zero]
        exact mul_ne_zero hW (Complex.exp_ne_zero _))
  have hTime (t : ℝ) : S.c*t/S.c = t := by field_simp [hc.ne']
  let Up (x : ℝ³) (t : ℝ) := U x (t/S.c)
  let χp (x : ℝ³) (t : ℝ) := χ x (t/S.c)
  refine ⟨Up,χp,physical_smooth hc hU,physical_smooth hc hχ,?_,?_,?_,?_⟩
  · intro x t ht hz
    let P (q : ℝ³ × ℝ) := (q.1,q.2/S.c)
    have hP : Continuous P := by unfold P; fun_prop
    have hmap : MapsTo P (univ ×ˢ Icc 0 (S.c*S.T)) (univ ×ˢ Icc 0 S.T) :=
      fun q hq ↦ ⟨hq.1,physical_mem hc hq.2⟩
    have H := hP.continuousWithinAt (x := (x,t)) (s := univ ×ˢ Icc 0 (S.c*S.T))
    exact (H.tendsto_nhdsWithin hmap).eventually (hZero U hNonzero x (t/S.c) (physical_mem hc ht) hz)
  · intro v hv y hy
    simpa only [Up,hTime,hPoint] using hU₁ v.1 v.2 hv.2 y hy
  · intro v hv y hy
    simpa only [χp,hTime,hPoint] using hχ₁ v.1 v.2 hv.2 y hy
  · intro x t ht hx
    have hd' (s : ℝ) : (2/3-1/32)*S.ϱ ≤ ‖x-γ s t‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub x (γ s t) (Γ s (S.c*t))
      linarith [hx s,hClose s t ht]
    have hcut (s : ℝ) : 8*S.ε ≤ ‖x-γ s t‖ := by
      have H := mul_le_mul_of_nonneg_left hR hε.le
      rw [heR] at H
      linarith [hd' s]
    have hext (s : ℝ) : S.ε*r < ‖x-γ s t‖ := by
      have H : S.ε*r = (15/32)*(5*S.ϱ/4) := by dsimp [r]; rw [← heR]; ring
      rw [H]
      linarith [hd' s]
    exact ⟨by simpa only [χp,hTime] using hχ₂ t ht x hcut,
      by simpa only [Up,hTime,V] using hU₂ t ht x hext⟩

end GPFilament.Cycle
