/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ApproximationGeometry
public import GPFilament.Conclusion.StageTerminal
import GPFilament.Phase.Quantitative
import GPFilament.Curve.Chart
import GPFilament.Conclusion.TerminalCurve

/-! # Initial curves, constant speed, and normal profiles of the approximation sequence -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Approximation.Sequence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem initial_chart {L R ρ ρ₁ 𝔞 : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : Background} (hs : b.IsSmooth L 𝔞)
    (hb : b.IsBounded L R 0 0) {g : ℝ → ℝ} {lam : ℝ} (hg : b.IsChart L ρ₁ 0 0 g lam) :
    b.graph 0 g = b.c := by
  have hgraph : b.graph 0 0 = b.c := by
    funext x
    simp [Background.graph]
  have hZero : b.IsChart L ρ₁ 0 0 0 1 :=
    ⟨⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩,ChartPrimitive.mean_const 0,
      ⟨fun _ ↦ by simpa using h𝔾.pos.2.le,by simpa using h𝔾.pos.2.le⟩,fun s ↦ by
        rw [hgraph]; exact hs.loop.framed.speed s⟩
  have hEx := (h𝔾.chart hs hb (β := 0) hZero.graph_smooth.1 hZero.graph_smooth.2
    (fun s i hi ↦ by simp [h𝔾.pos.1]) (by simpa using h𝔾.pos.1)).2
  have he : (g,lam) = ((0 : ℝ → ℝ), (1 : ℝ)) := hEx.unique hg hZero
  obtain rfl : g = 0 := congrArg Prod.fst he
  exact hgraph

theorem initial_stage {L R ρ ρ₁ 𝔞 : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background} (hs : (b 0).IsSmooth L 𝔞)
    (hb : (b 0).IsBounded L R 0 0) {S : StageSetting} {X : StageData}
    (hChart : IsChartFamily L ρ₁ (Icc 0 S.T) (fun τ ↦ b (S.c*τ)) X.z X.g X.lam)
    (hT : 0 ≤ S.T) (hZero : ∀ s, X.z s 0 = 0) (β : ℝ → ℝ → ℝ) (s : ℝ) :
    (stageTerminal L b S X β).Γ s 0 = (b 0).c s := by
  have hC := hChart 0 ⟨le_rfl,hT⟩
  have hC' : (b 0).IsChart L ρ₁ 0 0 (X.g · 0) (X.lam 0) := by
    simpa only [mul_zero,hZero,Prod.fst_zero,Prod.snd_zero,Pi.zero_def] using hC
  have heq := congrFun (initial_chart h𝔾 hs hb hC') s
  change (stageGeometry L b S X s (0/S.c)).1 = _
  simpa only [zero_div,stageGeometry,turnedGeometry,chartGeometry,mul_zero,hZero,Prod.fst_zero,Pi.zero_def] using heq

theorem constant_speed {L T V c : ℝ} {D : TerminalStage} {M : ℕ → ℝ} {n : ℕ}
    {m : ℝ} {lam : ℝ → ℝ} (hc : 0 < c) (hct : c*V = T) (hEmb : IsEmbeddedFamily L T D.Γ)
    (hTube : IsTubeFamily L n M m (Icc 0 V) lam (fun s τ ↦ D.Γ s (c*τ))
      (fun s τ ↦ D.e₁ s (c*τ)) (fun s τ ↦ D.e₂ s (c*τ))) :
    IsConstantSpeedFamily L T D.Γ := by
  refine ⟨hEmb, fun t ht s ↦ ?_⟩
  have hτ := ModulationTime.div_mem hc hct ht
  have hf := (hTube.framed _ hτ).speed
  have he : c*(t/c) = t := mul_div_cancel₀ _ hc.ne'
  simp only [he] at hf
  exact (hf s).trans (hf 0).symm

theorem smooth_profile {L T ε : ℝ} {D : TerminalStage} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : ContDiffOn ℝ ∞ (uncurry D.U) (univ ×ˢ Icc 0 T)) (hΓ : IsEmbeddedFamily L T D.Γ)
    (he : IsOrientedNormalFrame L T D.Γ D.e₁ D.e₂)
    (hβ : ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2) := by
  have hUs := ModulationTime.space_slice hu ht
  have hΓs := (ModulationTime.space_slice hΓ.smooth ht).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ))
  have he₁ := (ModulationTime.space_slice he.smooth.1 ht).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ))
  have he₂ := (ModulationTime.space_slice he.smooth.2 ht).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ))
  have hy (i : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ (ε • z.2 : ℝ²) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.const_smul ε)
  have hP : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦
      tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) z.1 (ε • z.2)) :=
    (hΓs.add ((hy 0).smul he₁)).add ((hy 1).smul he₂)
  have hβs := Complex.ofRealCLM.contDiff.comp
    ((ModulationTime.space_slice hβ ht).comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ)))
  exact (Complex.contDiff_exp.comp ((contDiff_const.mul hβs).neg)).mul (hUs.comp hP)

/-- Restrict a joint spatial derivative bound to the normal variables. -/
theorem normal_jet {f : ℝ × ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (s : ℝ) (y : ℝ²) :
    ‖iteratedFDeriv ℝ j (fun z ↦ f (s,z)) y‖ ≤ ‖iteratedFDeriv ℝ j f (s,y)‖ := by
  let A := PhaseKernel.freezeLeft (J := ℝ²) s
  have H := PhaseKernel.affine_iterated_bound A
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set (ℝ × ℝ²)))
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ²))
    (mapsTo_univ _ _) (mem_univ y) (hf.contDiffOn.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
  simp only [iteratedFDerivWithin_univ] at H
  exact H.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ²)))

theorem nearest_normal {L c₀ : ℝ} (hL : 0 < L)
    {γ e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve c₀ γ e₁ e₂) (hp : Periodic γ L) (x : ℝ³) :
    ∃ (s : ℝ) (z : ℝ²), x = tubePoint γ e₁ e₂ s z ∧ ‖z‖ = infDist x (range γ) := by
  have hcpt : IsCompact (range γ) := by
    rw [← hp.image_Icc hL 0]
    exact isCompact_Icc.image hf.smooth.continuous
  obtain ⟨_, ⟨s,rfl⟩, hs⟩ := hcpt.exists_infDist_eq_dist (range_nonempty γ) x
  have hmin : IsLocalMin (fun u ↦ ‖x - γ u‖ ^ 2) s := Filter.Eventually.of_forall fun u ↦ by
    have H := Metric.infDist_le_dist_of_mem (x := x) (mem_range_self (f := γ) u)
    rw [hs, dist_eq_norm, dist_eq_norm] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H 2
  have hd := (hf.smooth.differentiable (by simp) s).hasDerivAt
  have h0 := hmin.hasDerivAt_eq_zero ((hd.const_sub x).norm_sq)
  rw [inner_neg_right] at h0
  have ho : ⟪x-γ s, deriv γ s⟫_ℝ = 0 := by linarith
  rw [← hf.tangentB s, real_inner_smul_right, mul_eq_zero] at ho
  have ho' := ho.resolve_left hf.pos.ne'
  let z : ℝ² := WithLp.toLp 2 ![⟪x-γ s,e₁ s⟫_ℝ,⟪x-γ s,e₂ s⟫_ℝ]
  have hz : z 0 • e₁ s + z 1 • e₂ s = x-γ s := by
    have H := hf.expand s (x-γ s)
    rw [ho',zero_smul,zero_add] at H
    exact H
  refine ⟨s,z,?_,?_⟩
  · unfold tubePoint
    rw [add_assoc, hz]
    abel
  · rw [← hf.normal_norm s z, hz, hs, dist_eq_norm]

theorem core_slope {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ (a r : ℝ), 0 < a ∧ 0 < r ∧ ∀ u ∈ Ioo 0 r, a * u ≤ w u := by
  obtain ⟨α,hα,hlim,_⟩ := hw.toGL.exists_origin_bounds
  have hgate : ∀ᶠ u in 𝓝[>] (0:ℝ), α/2 < w u/u := hlim (Ioi_mem_nhds (half_lt_self hα))
  obtain ⟨r,hr,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgate
  exact ⟨α/2,r,half_pos hα,hr,fun u hu ↦ ((lt_div_iff₀ hu.1).mp (hnear hu)).le⟩

theorem terminal_zeros {L T ε a r η : ℝ} {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (hL : 0 < L) (hε : 0 < ε) (hr : 0 < r) (_ha : 0 < a)
    (hslope : ∀ u ∈ Ioo 0 r, a*u ≤ w u) (hηa : η < a) (hηr : η < w r/2)
    {D : TerminalStage} {lam : ℝ → ℝ}
    (hframe : ∀ t ∈ Icc 0 T, IsFramedCurve (lam t) (D.Γ · t) (D.e₁ · t) (D.e₂ · t))
    (hp : ∀ t ∈ Icc 0 T, Periodic (D.Γ · t) L)
    (hcentre : ∀ t ∈ Icc 0 T, ∀ s, D.U (D.Γ s t) t = 0)
    (hmod : ∀ t ∈ Icc 0 T, ∀ x, w (infDist x (range (D.Γ · t))/ε)/2 - η ≤ ‖D.U x t‖)
    (hs : ∀ t ∈ Icc 0 T, ∀ s, ContDiff ℝ ∞ (D.profile ε s t))
    (hcore : ∀ t ∈ Icc 0 T, ∀ s, ∀ y ∈ ball (0:ℝ²) r,
      ‖fderiv ℝ (D.profile ε s t) y - fderiv ℝ (GLSolvability.vortex w) y‖ ≤ η) :
    ∀ t ∈ Icc 0 T, ∀ x, D.U x t = 0 ↔ x ∈ range (D.Γ · t) := by
  intro t ht x
  refine ⟨fun hzero ↦ ?_, fun ⟨s,h⟩ ↦ h ▸ hcentre t ht s⟩
  have hsmall : infDist x (range (D.Γ · t)) / ε < r := by
    by_contra! hbig
    have hw' := hw.toGL.strictMonoOn.monotoneOn hr.le (hr.le.trans hbig) hbig
    have h := hmod t ht x
    rw [hzero,norm_zero] at h
    linarith
  obtain ⟨s,z,hx,hz⟩ := nearest_normal hL (hframe t ht) (hp t ht) x
  let y := ε⁻¹ • z
  have hy : ε • y = z := by simp [y,smul_smul,hε.ne']
  have hyn : ‖y‖ = infDist x (range (D.Γ · t))/ε := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),hz,div_eq_inv_mul]
  have hyb : y ∈ ball (0:ℝ²) r := mem_ball_zero_iff.mpr (hyn.trans_lt hsmall)
  have he : D.profile ε s t y = 0 := by
    unfold TerminalStage.profile
    rw [hy,← hx,hzero,mul_zero]
  have he₀ : D.profile ε s t 0 = 0 := by
    simp [TerminalStage.profile,tubePoint,hcentre t ht s]
  let f := D.profile ε s t - GLSolvability.vortex w
  have hf := (hs t ht s).sub hw.toGL.contDiff_vortex
  have hd : ∀ u ∈ ball (0:ℝ²) r, ‖fderiv ℝ f u‖ ≤ η := by
    intro u hu
    rw [fderiv_sub ((hs t ht s).differentiable (by simp) u)
      (hw.toGL.contDiff_vortex.differentiable (by simp) u)]
    exact hcore t ht s u hu
  have hdiff := (convex_ball (0:ℝ²) r).norm_image_sub_le_of_norm_fderiv_le
     (fun u _ ↦ hf.differentiable (by simp) u) hd (mem_ball_self hr) hyb
  have hval : f 0 = 0 := by simp [f,he₀,GLSolvability.vortex]
  change ‖f y - f 0‖ ≤ η * ‖y - 0‖ at hdiff
  rw [hval, sub_zero, sub_zero] at hdiff
  have hy₀ : y = 0 := by
    by_contra hy₀
    have hny := norm_pos_iff.mpr hy₀
    have hlo := hslope ‖y‖ ⟨hny, hyn.trans_lt hsmall⟩
    change ‖D.profile ε s t y - GLSolvability.vortex w y‖ ≤ η*‖y‖ at hdiff
    rw [he,zero_sub,norm_neg,hw.toGL.norm_vortex_eq hy₀] at hdiff
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hηa hny)) (hlo.trans hdiff)
  refine ⟨s,?_⟩
  rw [hy₀,smul_zero] at hy
  simpa only [← hy, tubePoint, WithLp.ofLp_zero, Pi.zero_apply, zero_smul, add_zero] using hx.symm

end GPFilament.Approximation.Sequence
