/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepFamily
import GPFilament.Approximation.CycleField
public import GPFilament.Approximation.TubeField
public import GPFilament.Approximation.InnerFieldMatching
public import GPFilament.Phase.SolidAngleCurve

/-! # The global field and core cutoff of a family of stages -/

@[expose] public noncomputable section

open Set Metric Function Filter GLSolvability
open scoped ContDiff Topology

namespace GPFilament.CycleFamily

open GPFilament.Cycle PhaseKernel ProfileUpdate InnerField SymbolCalculus TubeCutoff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "TimeParam" => ℝ × P
local notation "AxialParam" => ℝ × (ℝ × P)

def exponent (w : ℝ → ℝ) (L : ℝ) (b : ℝ → Background) (S : SettingFamily P) (Y : StageFamily P)
    (Φ : ℝ → TimeParam → ℝ² → ℝ) (β : ℝ → TimeParam → ℝ) (v : AxialParam) (y : ℝ²) : ℂ :=
  stageExponent w L b (S.member v.2.2) (Y.member v.2.2)
    (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (v.1,v.2.1) y

def correction {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background)
    (S : SettingFamily P) (Y : StageFamily P) (v : AxialParam) (y : ℝ²) : ℂ :=
  stageCorrection hw L b (S.member v.2.2) (Y.member v.2.2) (v.1,v.2.1) y

def point (L : ℝ) (b : ℝ → Background) (S : SettingFamily P) (Y : StageFamily P)
    (v : AxialParam) (y : ℝ²) : ℝ³ :=
  stagePoint L b (S.member v.2.2) (Y.member v.2.2) (v.1,v.2.1) y

def residual {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background)
    (S : SettingFamily P) (Y : StageFamily P) (Φ : ℝ → TimeParam → ℝ² → ℝ)
    (β : ℝ → TimeParam → ℝ) (U : P → ℝ³ → ℝ → ℂ) (v : AxialParam) (y : ℝ²) : ℂ :=
  fieldResidual hw L b (S.member v.2.2) (Y.member v.2.2)
    (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (U v.2.2) (v.1,v.2.1) y

theorem physical_family_data {T c : ℝ} (hc : 0 < c) (V : Set P) :
    let F (z : P × ℝ³ × ℝ) : ℝ³ × TimeParam := (z.2.1,z.2.2/c,z.1)
    ContDiff ℝ ∞ F ∧ MapsTo F (V ×ˢ univ ×ˢ Icc 0 (c*T)) (univ ×ˢ (Icc 0 T ×ˢ V)) := by
  intro F
  exact ⟨by unfold F; fun_prop,fun _ hz ↦ ⟨hz.2.1,physical_mem hc hz.2.2,hz.1⟩⟩

set_option maxHeartbeats 1500000 in
theorem stage_family_global_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ} (hL : 0 < L)
    (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {V : Set P} {S : SettingFamily P} {b : ℝ → Background} {Y : StageFamily P}
      {Γ : ℝ → TimeParam → ℝ³} {Φ : ℝ → TimeParam → ℝ² → ℝ} {βₐ : ℝ → TimeParam → ℝ}
      {ρ G : ℝ} {C₀ : ℕ → ℝ} {k : ℕ},
      IsOpen V → Convex ℝ V → 0 < S.T → 0 < S.c → 0 < S.ε → 0 < S.ϱ → 20 ≤ S.R →
      S.ε*S.R ≤ d → S.ε*S.R ≤ ρ →
      let K := Icc 0 S.T ×ˢ V
      let γ (s : ℝ) (t : TimeParam) := (familyGeometry L b S Y s t).1
      let e₁ (s : ℝ) (t : TimeParam) := (familyGeometry L b S Y s t).2.1
      let e₂ (s : ℝ) (t : TimeParam) := (familyGeometry L b S Y s t).2.2
      IsTubeFamily L 3 M m₀ K Y.lam γ e₁ e₂ →
      (∀ s, ∀ t ∈ K, ‖γ s t-Γ s (S.c*t.1,t.2)‖ ≤ S.ϱ/32) →
      IsFamilyPhase V L ρ b C₀ S 0 Y Φ βₐ →
      (∀ v ∈ uSet K, ∀ y, 15/32*S.R ≤ ‖y‖ → Y.Θ v y = 0) →
      (∀ s t, t ∈ K → ∀ y, Y.Θ (s+L,t) y = Y.Θ (s,t) y) →
      IsSmoothSlabFamily V S.T Y.α → IsSmoothSlabFamily V S.T Y.β →
      IsSmallBackground w k G S.ε K S.R (exponent w L b S Y Φ βₐ) (correction hw L b S Y) →
      ∃ U : P → ℝ³ → ℝ → ℂ, ∃ χ : P → ℝ³ → ℝ → ℝ,
        ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ U z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 (S.c*S.T)) ∧
        IsSmoothSlabFamily V (S.c*S.T) χ ∧
        (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (S.c*S.T), U p x t = 0 →
          ∀ᶠ q in 𝓝[V ×ˢ univ ×ˢ Icc 0 (S.c*S.T)] (p,x,t), χ q.1 q.2.1 q.2.2 = 1) ∧
        (∀ p ∈ V, IsStageField hw L b (S.member p) (Y.member p)
          (fun s t ↦ Φ s (t,p)) (fun s t ↦ βₐ s (t,p)) (U p)) ∧
        (∀ v ∈ uSet K, ∀ y ∈ ball 0 S.R, χ v.2.2 (point L b S Y v y) (S.c*v.2.1) = matchingCutoff 8 y) ∧
        (∀ p ∈ V, IsExteriorField L S.T S.c (2/3*S.ϱ) (fun s t ↦ Γ s (t,p))
          (fun s t ↦ γ s (t,p)) (Y.α p) (Y.β p) (χ p) (U p)) := by
  obtain ⟨dF,hdF,hF⟩ := tube_field (P := TimeParam) (E := ℂ) hL hm₀ M
  obtain ⟨dC,hdC,hC⟩ := core_cutoff (P := TimeParam) hL hm₀ M
  obtain ⟨dR,hdR,hRad⟩ := uniform_radius (P := TimeParam) hL hm₀ M
  refine ⟨min dF (min dC dR),lt_min hdF (lt_min hdC hdR),?_⟩
  intro V S b Y Γ Φ βₐ ρ G C₀ k ho hv hT hc hε hϱ hR hd hρ K γ e₁ e₂ hTube hClose hPhase hΘcut hΘper hα hβ hBg
  let κ := exponent w L b S Y Φ βₐ
  let Ξ := correction hw L b S Y
  let u (v : AxialParam) (y : ℝ²) := Complex.exp (κ v y)*innerFactor w (Ξ v) y
  let Uout (x : ℝ³) (t : TimeParam) := loopPhase L (γ · t) x * Complex.exp (Complex.I*Y.α t.2 x t.1-Y.β t.2 x t.1)
  let r := 15/32*S.R
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKv : Convex ℝ K := (convex_Icc 0 S.T).prod hv
  have heR : S.ε*S.R = 5*S.ϱ/4 := by unfold SettingFamily.R; field_simp [hε.ne']
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < S.R := by dsimp [r]; linarith
  have hPhaseS := (solid_angle_phase hL hKv hKu hTube.curve.smooth
    (fun t ht ↦ (hTube.periodic t ht).1)).1
  have hVM : ContDiffOn ℝ ∞ (uncurry Uout) {p | p.2 ∈ K ∧ ∀ s, S.ε*r < ‖p.1-γ s p.2‖} := by
    have ambient {f : P → ℝ³ → ℝ → ℝ} (hf : IsSmoothSlabFamily V S.T f) :
        ContDiffOn ℝ ∞ (uncurry fun x (t : TimeParam) ↦ f t.2 x t.1) (univ ×ˢ K) :=
      hf.comp (show ContDiffOn ℝ ∞ (fun x : ℝ³ × TimeParam ↦ (x.2.2,x.1,x.2.1)) (univ ×ˢ K) by fun_prop)
        (fun _ hz ↦ ⟨hz.2.2,hz.1,hz.2.1⟩)
    have H : ContDiffOn ℝ ∞ (uncurry fun x (t : TimeParam) ↦ Complex.exp (Complex.I*Y.α t.2 x t.1-Y.β t.2 x t.1))
        (univ ×ˢ K) := by
      have hα' := Complex.ofRealCLM.contDiff.comp_contDiffOn (ambient hα)
      have hβ' := Complex.ofRealCLM.contDiff.comp_contDiffOn (ambient hβ)
      exact ((contDiffOn_const.mul hα').sub hβ').cexp
    refine (hPhaseS.mono ?_).mul (H.mono (fun _ h ↦ ⟨mem_univ _,h.1⟩))
    intro p hp
    refine ⟨hp.1,fun s he ↦ ?_⟩
    have hh := hp.2 s
    rw [he,sub_self,norm_zero] at hh
    exact (not_lt_of_ge (mul_nonneg hε.le hr)) hh
  have hPoint (s : ℝ) (t : TimeParam) (y : ℝ²) :
      point L b S Y (s,t) y = tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y) := rfl
  have hExp (s : ℝ) (t : TimeParam) (y : ℝ²) : κ (s,t) y =
      innerExponent w S.ε S.R Φ βₐ (s,t) y +
        (Complex.I*Y.α t.2 (point L b S Y (s,t) y) t.1 - Y.β t.2 (point L b S Y (s,t) y) t.1) := rfl
  have hPer (s : ℝ) (t : TimeParam) (ht : t ∈ K) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      u (s+L,t) y = u (s,t) y := by
    have H := profiles_periodic (R₁ := S.δ/S.ε) hw hTube hPhase.1 hε hρ s ht hy
    obtain ⟨hγ,he₁,he₂⟩ := hTube.periodic t ht
    have hp : point L b S Y (s+L,t) y = point L b S Y (s,t) y := by
      simp only [hPoint,tubePoint,hγ s,he₁ s,he₂ s]
    have hΞeq : Ξ (s+L,t) y = Ξ (s,t) y := by
      change cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) Y.lam γ e₁ e₂) (s+L,t) y +
        Y.Θ (s+L,t) y = _
      rw [H.2,hΘper s t ht y]
      rfl
    have hκeq : κ (s+L,t) y = κ (s,t) y := by
      rw [hExp,hExp,show innerExponent w S.ε S.R Φ βₐ (s+L,t) y = _ from H.1]
      exact congrArg (fun x ↦ innerExponent w S.ε S.R Φ βₐ (s,t) y + (Complex.I*Y.α t.2 x t.1-Y.β t.2 x t.1)) hp
    change Complex.exp (κ (s+L,t) y)*innerFactor w (Ξ (s+L,t)) y = _
    simp only [hκeq,innerFactor,logPart,hΞeq]
    rfl
  have hOverlap (s : ℝ) (t : TimeParam) (ht : t ∈ K) (y : ℝ²) (hy : r < ‖y‖) (hy' : ‖y‖ < S.R) :
      Uout (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y)) t = u (s,t) y := by
    have H := profiles_match (R₁ := S.δ/S.ε) (lam := Y.lam) hw hPhase.1 hε hR hρ s ht y hy.le hy'
    have hΞeq : innerFactor w (Ξ (s,t)) y = innerFactor w
        (cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) Y.lam γ e₁ e₂) (s,t)) y := by
      have hh : Ξ (s,t) y = cutProfile S.R
          (innerCorrection hw L S.ε (S.δ/S.ε) Y.lam γ e₁ e₂) (s,t) y := by
        change _ + Y.Θ (s,t) y = _
        rw [hΘcut (s,t) ⟨mem_univ _,ht⟩ y hy.le,add_zero]
        rfl
      simp only [innerFactor,logPart,hh]
    change loopPhase L (γ · t) (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y)) *
      Complex.exp (Complex.I*Y.α t.2 (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y)) t.1 -
        Y.β t.2 (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (S.ε • y)) t.1) =
        Complex.exp (κ (s,t) y)*innerFactor w (Ξ (s,t)) y
    rw [← hPoint] at H ⊢
    rw [hExp,Complex.exp_add,hΞeq,← H]
    ring
  obtain ⟨U,hU,hU₁,hU₂⟩ := hF (u := u) (V := Uout) hε hr hr' (hd.trans (min_le_left _ _)) hKv hKu
    hTube (by
      have hW : Smooth K (ball 0 S.R) (vortexFamily w) :=
        (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
      exact hBg.smooth.cexp.mul ((hW.add (cutPart_smooth (WaveResidual.background_smooth hw hBg))).mul
        (logFamily_smooth hw isOpen_ball (WaveResidual.background_smooth hw hBg)).cexp)) hPer hVM hOverlap
  obtain ⟨χ,hχ,hχ₁,hχ₂,hZero⟩ := hC hε (by linarith) ((hd.trans (min_le_right _ _)).trans (min_le_left _ _))
    hKv hKu hTube
  have hRadial (t : TimeParam) (ht : t ∈ K) : IsTubeRadius L (γ · t) (S.ε*S.R) :=
    hRad (by norm_num) hKu hTube t ht _ ⟨mul_pos hε (by linarith),
      (hd.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hNonzero (t : TimeParam) (ht : t ∈ K) (x : ℝ³) (hx : ∀ s, 6*S.ε ≤ ‖x-γ s t‖) : U x t ≠ 0 := by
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
  let Up (p : P) (x : ℝ³) (t : ℝ) := U x (t/S.c,p)
  let χp (p : P) (x : ℝ³) (t : ℝ) := χ x (t/S.c,p)
  obtain ⟨hP,hmap⟩ := physical_family_data hc V
  refine ⟨Up,χp,hU.comp hP.contDiffOn hmap,hχ.comp hP.contDiffOn hmap,?_,?_,?_,?_⟩
  · intro p hp x t ht hz
    have H := hP.continuous.continuousWithinAt (x := (p,x,t))
      (s := V ×ˢ univ ×ˢ Icc 0 (S.c*S.T))
    exact (H.tendsto_nhdsWithin hmap).eventually (hZero U hNonzero x (t/S.c,p)
      ⟨physical_mem hc ht,hp⟩ hz)
  · intro p hp v hv y hy
    change Up p (point L b S Y (v.1,v.2,p) y) (S.c*v.2) = u (v.1,v.2,p) y
    simpa only [Up,hTime,hPoint] using hU₁ v.1 (v.2,p) ⟨hv.2,hp⟩ y hy
  · intro v hv y hy
    simpa only [χp,hTime,hPoint] using hχ₁ v.1 v.2 hv.2 y hy
  · intro p hp x t ht hx
    let q : TimeParam := (t,p)
    have hq : q ∈ K := ⟨ht,hp⟩
    have hd' (s : ℝ) : (2/3-1/32)*S.ϱ ≤ ‖x-γ s q‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub x (γ s q) (Γ s (S.c*t,p))
      linarith [hx s,hClose s q hq]
    have hcut (s : ℝ) : 8*S.ε ≤ ‖x-γ s q‖ := by
      have H := mul_le_mul_of_nonneg_left hR hε.le
      rw [heR] at H
      linarith [hd' s]
    have hext (s : ℝ) : S.ε*r < ‖x-γ s q‖ := by
      have H : S.ε*r = (15/32)*(5*S.ϱ/4) := by dsimp [r]; rw [← heR]; ring
      rw [H]
      linarith [hd' s]
    exact ⟨by simpa only [χp,hTime,q] using hχ₂ q hq x hcut,
      by simpa only [Up,hTime,Uout,q] using hU₂ q hq x hext⟩

end GPFilament.CycleFamily
