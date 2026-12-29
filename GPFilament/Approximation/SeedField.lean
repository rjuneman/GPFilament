/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeField
public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.UpdateResidual
import GPFilament.Approximation.InnerFieldMatching
import GPFilament.Phase.SolidAngleCurve
import GPFilament.Approximation.MotionTaylorLift
import GPFilament.Approximation.WaveResidualBackground

/-! # The initial global field in slow time -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Seed

open PhaseKernel ProfileUpdate InnerField TubeCutoff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem inner_value_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {T R : ℝ}
    {κ Ξ : Family ℝ} (hκ : Smooth (Icc 0 T) (ball 0 R) κ)
    (hΞ : Smooth (Icc 0 T) (ball 0 R) Ξ) :
    Smooth (Icc 0 T) (ball 0 R) (fun v y ↦ Complex.exp (κ v y)*innerFactor w (Ξ v) y) := by
  have hW : Smooth (Icc 0 T) (ball 0 R) (vortexFamily w) :=
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  exact hκ.cexp.mul ((hW.add (cutPart_smooth hΞ)).mul (logFamily_smooth hw isOpen_ball hΞ).cexp)

set_option maxHeartbeats 1500000 in
theorem global_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ} (hL : 0 < L)
    (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {T ε R R₁ ϱ ρ G : ℝ} {k : ℕ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {Θ : Family ℝ},
      0 < T → 0 < ε → 0 < ϱ → 20 ≤ R → ε*R = 5*ϱ/4 → ε*R ≤ d → ε*R ≤ ρ →
      IsTubeFamily L 3 M m₀ (Icc 0 T) lam γ e₁ e₂ →
      IsRelativePhase L ρ (Icc 0 T) γ e₁ e₂ Φ β →
      (∀ v y, 15/32*R ≤ ‖y‖ → Θ v y = 0) →
      (∀ s t y, Θ (s+L,t) y = Θ (s,t) y) →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) + Θ
      IsSmallBackground w k G ε (Icc 0 T) R κ Ξ →
      ∃ (U : ℝ³ → ℝ → ℂ) (χ : ℝ³ → ℝ → ℝ),
        ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T) ∧
        ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 T) ∧
        (∀ x, ∀ t ∈ Icc 0 T, U x t = 0 →
          ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 T] (x,t), uncurry χ q = 1) ∧
        (∀ v ∈ uSet (Icc 0 T), ∀ y ∈ ball 0 R,
          let X := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          U X v.2 = Complex.exp (κ v y)*innerFactor w (Ξ v) y ∧ χ X v.2 = matchingCutoff 8 y) ∧
        (∀ x, ∀ t ∈ Icc 0 T, (∀ s, 2/3*ϱ ≤ ‖x-γ s t‖) →
          χ x t = 0 ∧ U x t = loopPhase L (γ · t) x) := by
  obtain ⟨dF,hdF,hF⟩ := tube_field (P := ℝ) (E := ℂ) hL hm₀ M
  obtain ⟨dC,hdC,hC⟩ := core_cutoff (P := ℝ) hL hm₀ M
  obtain ⟨dR,hdR,hRad⟩ := uniform_radius (P := ℝ) hL hm₀ M
  refine ⟨min dF (min dC dR),lt_min hdF (lt_min hdC hdR),?_⟩
  intro T ε R R₁ ϱ ρ G k lam γ e₁ e₂ Φ β Θ hT hε hϱ hR heR hd hρ hTube hPhase hΘcut hΘper κ Ξ hBg
  let u (v : ℝ × ℝ) (y : ℝ²) := Complex.exp (κ v y)*innerFactor w (Ξ v) y
  let V (x : ℝ³) (t : ℝ) := loopPhase L (γ · t) x
  let r := 15/32*R
  have hKu := uniqueDiffOn_Icc hT
  have hKv : Convex ℝ (Icc 0 T) := convex_Icc _ _
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < R := by dsimp [r]; linarith
  have hPhaseS := (solid_angle_phase hL hKv hKu hTube.curve.smooth
    (fun t ht ↦ (hTube.periodic t ht).1)).1
  have hVM : ContDiffOn ℝ ∞ (uncurry V) {p | p.2 ∈ Icc 0 T ∧ ∀ s, ε*r < ‖p.1-γ s p.2‖} := by
    refine hPhaseS.mono ?_
    intro p hp
    refine ⟨hp.1,fun s he ↦ ?_⟩
    have hh := hp.2 s
    rw [he,sub_self,norm_zero] at hh
    exact (not_lt_of_ge (mul_nonneg hε.le hr)) hh
  have hPer (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ²) (hy : y ∈ ball 0 R) :
      u (s+L,t) y = u (s,t) y := by
    have H := profiles_periodic (R₁ := R₁) hw hTube hPhase hε hρ s ht hy
    have hΞeq : Ξ (s+L,t) y = Ξ (s,t) y := by
      change cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s+L,t) y +
        Θ (s+L,t) y = _
      rw [H.2,hΘper]
      rfl
    change Complex.exp (κ (s+L,t) y)*innerFactor w (Ξ (s+L,t)) y = _
    simp only [κ,H.1,innerFactor,logPart,hΞeq]
    rfl
  have hOverlap (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ²) (hy : r < ‖y‖) (hy' : ‖y‖ < R) :
      V (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)) t = u (s,t) y := by
    have H := profiles_match (R₁ := R₁) (lam := lam) hw hPhase hε hR hρ s ht y hy.le hy'
    have hΞeq : Ξ (s,t) y = cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,t) y := by
      change _ + Θ (s,t) y = _
      rw [hΘcut (s,t) y hy.le,add_zero]
    simp only [V,u,κ,← H,innerFactor,logPart,hΞeq]
  obtain ⟨U,hU,hU₁,hU₂⟩ := hF (u := u) (V := V) hε hr hr' (hd.trans (min_le_left _ _)) hKv hKu
    hTube (inner_value_smooth hw hBg.smooth (WaveResidual.background_smooth hw hBg)) hPer hVM hOverlap
  obtain ⟨χ,hχ,hχ₁,hχ₂,hZero⟩ := hC hε (by linarith) ((hd.trans (min_le_right _ _)).trans (min_le_left _ _))
    hKv hKu hTube
  have hRadial (t : ℝ) (ht : t ∈ Icc 0 T) : IsTubeRadius L (γ · t) (ε*R) :=
    hRad (by norm_num) hKu hTube t ht _ ⟨mul_pos hε (by linarith),
      (hd.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hNonzero (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ³) (hx : ∀ s, 6*ε ≤ ‖x-γ s t‖) : U x t ≠ 0 := by
    by_cases h : ∀ s, ε*r < ‖x-γ s t‖
    · rw [hU₂ t ht x h]
      have hslice : ContDiff ℝ ∞ (γ · t) := MotionTaylor.slice_smooth hTube.curve.smooth ht
      have hNorm := ((SolidAngle.phase_curve_local hL hslice (hTube.periodic t ht).1).2 x (by
        rintro ⟨s,rfl⟩
        have hh := hx s
        rw [sub_self,norm_zero] at hh
        linarith)).1
      intro he
      change V x t = 0 at he
      change ‖V x t‖ = 1 at hNorm
      rw [he,norm_zero] at hNorm
      exact zero_ne_one hNorm
    · push Not at h
      obtain ⟨s,hs⟩ := h
      have hdist : infDist x (range (γ · t)) < ε*R :=
        (infDist_le_dist_of_mem (mem_range_self s)).trans_lt
          (by rw [dist_eq_norm]; exact hs.trans_lt (mul_lt_mul_of_pos_left hr' hε))
      obtain ⟨q,hq,hqx⟩ := (tubePoint_bijOn (hTube.framed t ht) hL (hTube.periodic t ht).1 (hRadial t ht)).surjOn hdist
      let y : ℝ² := ε⁻¹ • q.2
      have hy : ε • y = q.2 := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
      have hn : ε*‖y‖ = ‖q.2‖ := by simpa only [norm_smul,Real.norm_of_nonneg hε.le] using congrArg norm hy
      have hny : y ∈ ball 0 R := by
        apply mem_ball_zero_iff.mpr
        exact lt_of_mul_lt_mul_left (by rw [hn]; exact mem_ball_zero_iff.mp hq.2) hε.le
      have hxy : tubePoint (γ · t) (e₁ · t) (e₂ · t) q.1 (ε • y) = x := by rw [hy]; exact hqx
      have hn₆ : 6 ≤ ‖y‖ := by
        have hh := hx q.1
        rw [← hxy] at hh
        have hf := (hTube.framed t ht).normal_norm q.1 (ε • y)
        change ‖(ε • y) 0 • e₁ q.1 t + (ε • y) 1 • e₂ q.1 t‖ = _ at hf
        unfold tubePoint at hh
        rw [show γ q.1 t + (ε • y) 0 • e₁ q.1 t + (ε • y) 1 • e₂ q.1 t - γ q.1 t =
          (ε • y) 0 • e₁ q.1 t + (ε • y) 1 • e₂ q.1 t by abel,
          hf,norm_smul,Real.norm_of_nonneg hε.le] at hh
        exact le_of_mul_le_mul_left (by simpa only [mul_comm 6 ε] using hh) hε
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
  refine ⟨U,χ,hU,hχ,hZero U hNonzero,?_ ,?_⟩
  · intro v hv y hy
    exact ⟨hU₁ v.1 v.2 hv.2 y hy,hχ₁ v.1 v.2 hv.2 y hy⟩
  · intro x t ht hx
    have hcut (s : ℝ) : 8*ε ≤ ‖x-γ s t‖ := by
      have H := mul_le_mul_of_nonneg_left hR hε.le
      rw [heR] at H
      linarith [hx s]
    have hext (s : ℝ) : ε*r < ‖x-γ s t‖ := by
      have H : ε*r = (15/32)*(5*ϱ/4) := by dsimp [r]; rw [← heR]; ring
      rw [H]
      linarith [hx s]
    exact ⟨hχ₂ t ht x hcut,hU₂ t ht x hext⟩

end GPFilament.Seed
