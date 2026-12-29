/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualTubeGeometry
public import GPFilament.Approximation.StageResidualDecomposition
public import GPFilament.Approximation.StageResidualProfile
import GPFilament.Approximation.CycleField

/-! # The physical jets of the field and the cut residual in the stage tube -/

@[expose] public noncomputable section

open Set Metric Function Filter GLSolvability
open scoped ContDiff Topology

namespace GPFilament.StageResidual

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem covered_by_tube {L d a : ℝ} (hL : 0 < L) {c e₁ e₂ : ℝ → ℝ³}
    (hF : IsFramedCurve a c e₁ e₂) (hper : Periodic c L)
    (hRad : IsTubeRadius L c d) {x : ℝ³} (hx : ∃ s, ‖x-c s‖ < d) :
    ∃ s, ∃ z ∈ ball (0:ℝ²) d, tubePoint c e₁ e₂ s z = x := by
  obtain ⟨s,hs⟩ := hx
  have hdist : infDist x (range c) < d :=
    (infDist_le_dist_of_mem (mem_range_self s)).trans_lt (by rwa [dist_eq_norm])
  obtain ⟨q,hq,heq⟩ := (tubePoint_bijOn hF hL hper hRad).surjOn hdist
  exact ⟨q.1,q.2,hq.2,heq⟩

set_option maxHeartbeats 4000000 in
/-- The two jets transferred below use only the stage data inside its true tube. -/
theorem physical_tube_jets {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {S : StageSetting} {b : ℝ → Background} {X : StageData}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {B A : ℝ},
    0 < S.ε → S.ε ≤ 1 → 0 < S.c → S.ε ≤ 2*S.c → 0 < S.T → S.ε*S.R ≤ d →
    let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
    let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
    let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
    let V := (univ ×ˢ Icc 0 S.T) ×ˢ ball 0 S.R
    let W := (univ : Set ℝ³) ×ˢ Icc 0 (S.c*S.T)
    IsTubeFamily L (n+2) M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ →
    (∀ g ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³)),
      IsBoundedFamily n M (Icc 0 S.T) (Cycle.physicalRate S.T S.c g)) →
    IsStageField hw L b S X Φ βₐ X.U →
    (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T, ∀ y ∈ ball 0 S.R,
      X.χ (stagePoint L b S X v y) (S.c*v.2) = matchingCutoff 8 y) →
    ContDiffOn ℝ ∞ (uncurry X.U) W → ContDiffOn ℝ ∞ (uncurry X.χ) W →
    JetBound n V (fun q ↦ Complex.exp (stageExponent w L b S X Φ βₐ q.1 q.2) *
      innerFactor w (stageCorrection hw L b S X q.1) q.2) B →
    JetBound n V (fun q ↦ Complex.exp (stageExponent w L b S X Φ βₐ q.1 q.2 +
      logPart w (stageCorrection hw L b S X q.1) q.2)) B →
    JetBound n V (fun q ↦ (matchingCutoff 8 q.2 : ℂ) * fieldResidual hw L b S X Φ βₐ X.U q.1 q.2) A →
    ∀ x τ, τ ∈ Icc 0 S.T → (∃ s, ‖x-γ s τ‖ < S.ε*S.R) →
      ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k (uncurry X.U) W (x,S.c*τ)‖ ≤ C*B / S.ε^k ∧
        ‖iteratedFDerivWithin ℝ k (fun p ↦ (X.χ p.1 p.2 : ℂ) *
          gpResidual S.ε (S.c*S.T) X.U p.1 p.2) W (x,S.c*τ)‖ ≤ C*B*A / S.ε^k := by
  obtain ⟨r,hr,hRad⟩ := TubeCutoff.uniform_radius (P := ℝ) hL hm₀ M
  obtain ⟨d,hd,D,hGeom⟩ := tube_geometry hL hm₀ M
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro n
  obtain ⟨B,hB,V,hV,hGeom'⟩ := hGeom n
  obtain ⟨C,hC,hTransfer⟩ := tube_transfer (E := ℝ³) (F := ℂ) n (D := D) hB hV
  let P : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let Q := max 1 (‖P‖*(2:ℝ)^n)
  refine ⟨C*Q,by positivity [show 0 ≤ Q from zero_le_one.trans (le_max_left _ _)],?_⟩
  intro w hw S b X Φ βₐ B₁ A hε hε₁ hc hεc hT hd' γ e₁ e₂ V₁ W
    hTube hRate hField hCut hU hχ hB₁ hExp hA x τ hτ hnear k hk
  let Y := tubeMap γ e₁ e₂
  let R₀ := S.ε*S.R
  have hR₀ : 0 < R₀ := by
    obtain ⟨s,hs⟩ := hnear
    exact (norm_nonneg _).trans_lt hs
  have hK := uniqueDiffOn_Icc hT
  have hTi : IsTubeFamily L (n+1) M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ :=
    IsTubeFamily.of_le hTube (by omega)
  obtain ⟨hY,hJ,hV',hInv⟩ :=
    hGeom' (hd'.trans (min_le_right _ _)) hT hc hTi
      (hRate γ (by simp)) (hRate e₁ (by simp)) (hRate e₂ (by simp))
  obtain ⟨s,z,hz,hxy⟩ := covered_by_tube hL (hTube.framed τ hτ) (hTube.periodic τ hτ).1
    (hRad (by omega) hK hTube τ hτ R₀ ⟨hR₀,hd'.trans (min_le_left _ _)⟩) hnear
  have hY₀ : Y ((s,z),τ) = x := hxy
  have hpt (p : (ℝ × ℝ²) × ℝ) :
      stagePoint L b S X (p.1.1,p.2) (S.ε⁻¹ • p.1.2) = Y p := by
    change tubePoint (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1.1 (S.ε • (S.ε⁻¹ • p.1.2)) = _
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    rfl
  have hy {p : (ℝ × ℝ²) × ℝ} (hp : p ∈ tubeDomain R₀ ×ˢ Icc 0 S.T) :
      S.ε⁻¹ • p.1.2 ∈ ball (0:ℝ²) S.R := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul,div_lt_iff₀ hε]
    simpa only [R₀,mul_comm] using mem_ball_zero_iff.mp hp.1.2
  let u (q : (ℝ × ℝ) × ℝ²) := Complex.exp (stageExponent w L b S X Φ βₐ q.1 q.2) *
    innerFactor w (stageCorrection hw L b S X q.1) q.2
  have hUbound := hTransfer (X := Y) (u := u) (f := uncurry X.U) (a₀ := (s,z))
    hε hε₁ hc hεc hT hτ hz hY hJ hV' hInv hB₁ hU
    (fun p hp ↦ by
      change X.U (Y p) (S.c*p.2) = u ((p.1.1,p.2),S.ε⁻¹ • p.1.2)
      rw [← hpt p]
      exact hField (p.1.1,p.2) ⟨mem_univ _,hp.2⟩ _ (hy hp)) k hk
  let E (p : ℝ³ × ℝ) := (X.χ p.1 p.2 : ℂ) * gpResidual S.ε (S.c*S.T) X.U p.1 p.2
  have hCW : ContDiffOn ℝ ∞ E W :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hχ).mul (CutSource.residual_smooth (ε := S.ε) (mul_pos hc hT) hU)
  let r (q : (ℝ × ℝ) × ℝ²) := Complex.exp (stageExponent w L b S X Φ βₐ q.1 q.2 +
      logPart w (stageCorrection hw L b S X q.1) q.2) *
      ((matchingCutoff 8 q.2 : ℂ) * fieldResidual hw L b S X Φ βₐ X.U q.1 q.2)
  have hV₁ : UniqueDiffOn ℝ V₁ := (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  have hprod : JetBound n V₁ r (Q*B₁*A) :=
    (hExp.bilinear P hA hV₁).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 _) hB₁.nonneg) hA.nonneg)
  have hCbound := hTransfer (X := Y) (u := r) (f := E) (a₀ := (s,z))
    hε hε₁ hc hεc hT hτ hz hY hJ hV' hInv hprod hCW
    (fun p hp ↦ by
      simpa only [hpt p] using core_pullback hw (Φ := Φ) (βₐ := βₐ)
        (hCut (p.1.1,p.2) ⟨mem_univ _,hp.2⟩ _ (hy hp))) k hk
  rw [hY₀] at hUbound hCbound
  refine ⟨hUbound.trans ?_,hCbound.trans_eq ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (le_max_left _ _)) hB₁.nonneg) (by positivity)
  · congr 1
    ring

/-- The strict exterior and the actual tube cover the slab. The cut core vanishes as a germ on the strict exterior. -/
theorem glue_physical_jets {L ε c T ϱ B A Q : ℝ} (hL : 0 < L) (hc : 0 < c) (hϱ : 0 < ϱ)
    {Γ γ : ℝ → ℝ → ℝ³} {α β χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (c*T)))
    (hPer : ∀ t ∈ Icc 0 (c*T), Periodic (Γ · t) L)
    (hNear : ∀ s τ, τ ∈ Icc 0 T → ‖γ s τ-Γ s (c*τ)‖ ≤ ϱ/32)
    (hExterior : IsExteriorField L T c (2/3*ϱ) Γ γ α β χ U)
    (hA : 0 ≤ A) {n : ℕ} (hε : 0 < ε) :
    let S := (univ : Set ℝ³) ×ˢ Icc 0 (c*T)
    let E (p : ℝ³ × ℝ) := (χ p.1 p.2 : ℂ) * gpResidual ε (c*T) U p.1 p.2
    (∀ x τ, τ ∈ Icc 0 T → (∃ s, ‖x-γ s τ‖ < 5*ϱ/4) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (uncurry U) S (x,c*τ)‖ ≤ B / ε^k ∧
        ‖iteratedFDerivWithin ℝ k E S (x,c*τ)‖ ≤ A / ε^k) →
    (∀ x τ, τ ∈ Icc 0 T → (∀ s, 2/3*ϱ < ‖x-Γ s (c*τ)‖) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (uncurry U) S (x,c*τ)‖ ≤ Q / ε^k) →
    ∀ x τ, τ ∈ Icc 0 T → ∀ k ≤ n,
      ‖iteratedFDerivWithin ℝ k (uncurry U) S (x,c*τ)‖ ≤ max B Q / ε^k ∧
      ‖iteratedFDerivWithin ℝ k E S (x,c*τ)‖ ≤ A / ε^k := by
  intro S E hTube hFar x τ hτ k hk
  by_cases h : ∀ s, 2/3*ϱ < ‖x-Γ s (c*τ)‖
  · have ht := FarResidual.mul_mem hc hτ
    obtain ⟨O,hO,hp,hSep⟩ := TubeCutoff.separated_neighborhood hL hΓ hPer (p := (x,c*τ)) ht h
    have hgerm : E =ᶠ[𝓝[S] (x,c*τ)] (0 : (ℝ³ × ℝ) → ℂ) := by
      have ho : O ∈ 𝓝[S] (x,c*τ) := nhdsWithin_le_nhds (hO.mem_nhds hp)
      filter_upwards [ho,self_mem_nhdsWithin] with q hq hqS
      have hqτ := Cycle.physical_mem hc hqS.2
      have he : c*(q.2/c) = q.2 := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
      have hcut := (hExterior q.1 _ hqτ (fun s ↦ by
        rw [he]
        exact (hSep q ⟨hqS,hq⟩ s).le)).1
      rw [he] at hcut
      simp [E,hcut]
    refine ⟨(hFar x τ hτ h k hk).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩
    rw [(hgerm.iteratedFDerivWithin (𝕜 := ℝ) (n := k)).eq_of_nhdsWithin
      (show (x,c*τ) ∈ S from ⟨mem_univ _,ht⟩)]
    have H := (JetBound.const (N := k) (S := S) (0:ℂ)).bound k le_rfl (x,c*τ) ⟨mem_univ _,ht⟩
    exact H.trans (by rw [norm_zero]; positivity)
  · push Not at h
    obtain ⟨s,hs⟩ := h
    have hdist (s : ℝ) : ‖x-γ s τ‖ ≤ ‖x-Γ s (c*τ)‖+‖γ s τ-Γ s (c*τ)‖ := by
      rw [norm_sub_rev (γ s τ) (Γ s (c*τ))]
      simpa only [sub_add_sub_cancel] using norm_add_le (x-Γ s (c*τ)) (Γ s (c*τ)-γ s τ)
    obtain ⟨hU,hR⟩ := hTube x τ hτ ⟨s,by linarith only [hdist s,hs,hNear s τ hτ,hϱ]⟩ k hk
    exact ⟨hU.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),hR⟩

/-- The lower modulus bound off the cutoff-one region makes the exterior drift uniform. -/
theorem stage_values {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) {M : ℕ → ℝ} {S : StageSetting} {b : ℝ → Background} {X : StageData}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {G B : ℝ}
    (hε : 0 < S.ε) (hc : 0 < S.c) (hϱ : 0 < S.ϱ)
    (hG₀ : 0 ≤ S.ε*G) (hG : S.ε*G ≤ 1) (hB : B ≤ 1)
    (hβ : HasSlabBound S.T 0 B X.β) :
    let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
    let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
    let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
    let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
    IsTubeFamily L 2 M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ →
    (∀ τ ∈ Icc 0 S.T, IsTubeRadius L (γ · τ) (S.ε*S.R)) →
    (∀ s τ, τ ∈ Icc 0 S.T → ‖γ s τ-Γ s (S.c*τ)‖ ≤ S.ϱ/32) →
    IsExteriorField L S.T S.c (2/3*S.ϱ) Γ γ X.α X.β X.χ X.U →
    IsStageField hw L b S X Φ βₐ X.U →
    (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T, ∀ y ∈ ball 0 S.R,
      X.χ (stagePoint L b S X v y) (S.c*v.2) = matchingCutoff 8 y) →
    IsSmallBackground w 0 G S.ε (Icc 0 S.T) S.R (stageExponent w L b S X Φ βₐ)
      (stageCorrection hw L b S X) →
    ∀ x t, t ∈ Icc 0 (S.c*S.T) →
      ‖X.U x t‖ ≤ 2*Real.exp 2 ∧
        (‖X.U x t‖^2 < (w 2*Real.exp (-2))^2 → X.χ x t = 1) := by
  intro Γ γ e₁ e₂ hF hRad hNear hOutside hField hCut hBg x t ht
  let τ := t/S.c
  have hτ : τ ∈ Icc 0 S.T := GPFilament.Cycle.physical_mem hc ht
  have htime : S.c*τ = t := by dsimp [τ]; rw [mul_comm,div_mul_cancel₀ _ hc.ne']
  by_cases h : ∀ s, 2/3*S.ϱ ≤ ‖x-Γ s (S.c*τ)‖
  · have hh := (hOutside x τ hτ h).2
    have havoid (s : ℝ) : x ≠ γ s τ := by
      intro he
      have hh' := h s
      rw [he] at hh'
      linarith only [hh',hNear s τ hτ,hϱ]
    have hγ := MotionTaylor.slice_smooth hF.curve.smooth hτ
    have hPhase : ‖loopPhase L (γ · τ) x‖ = 1 :=
      ((SolidAngle.phase_curve_local hL hγ (hF.periodic τ hτ).1).2 x
        (fun ⟨s,hs⟩ ↦ havoid s hs.symm)).1
    rw [htime] at hh
    have hnorm : ‖X.U x t‖ = Real.exp (-(X.β x τ)) := by
      rw [hh,norm_mul,hPhase,one_mul,Complex.norm_exp]
      simp [Complex.mul_re]
    have hβ' := hβ.2 0 le_rfl x τ hτ
    rw [norm_iteratedFDerivWithin_zero] at hβ'
    have hβ₁ : |X.β x τ| ≤ 1 := hβ'.trans hB
    have hm : w 2*Real.exp (-2) ≤ ‖X.U x t‖ := by
      rw [hnorm]
      have hW : w 2 ≤ 1 := (hw.lt_one (by norm_num)).le
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hW).trans
        (Real.exp_le_exp.mpr (by linarith [le_abs_self (X.β x τ)]))
    rw [hnorm]
    refine ⟨(Real.exp_le_exp.mpr (by linarith [neg_abs_le (X.β x τ)])).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num)),?_⟩
    intro hx
    rw [← hnorm] at hx
    exact False.elim ((not_lt_of_ge (pow_le_pow_left₀ (by positivity [hw.pos (show (0:ℝ) < 2 by norm_num)]) hm 2)) hx)
  · push Not at h
    obtain ⟨s,hs⟩ := h
    have heR : S.ε*S.R = 5*S.ϱ/4 := by unfold StageSetting.R; field_simp [hε.ne']
    have hdist : ‖x-γ s τ‖ < S.ε*S.R := by
      rw [heR]
      have H := norm_add_le (x-Γ s (S.c*τ)) (Γ s (S.c*τ)-γ s τ)
      rw [sub_add_sub_cancel,norm_sub_rev (Γ s _) (γ s τ)] at H
      linarith only [H,hs,hNear s τ hτ,hϱ]
    obtain ⟨u,z,hz,hxy⟩ := covered_by_tube hL (hF.framed τ hτ) (hF.periodic τ hτ).1
      (hRad τ hτ) ⟨s,hdist⟩
    let y : ℝ² := S.ε⁻¹ • z
    have hyp : S.ε • y = z := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    have hy : y ∈ ball 0 S.R := by
      rw [mem_ball_zero_iff,show ‖y‖ = ‖z‖/S.ε by dsimp [y]; rw
        [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul],div_lt_iff₀ hε]
      simpa only [mul_comm] using mem_ball_zero_iff.mp hz
    have hpt : stagePoint L b S X (u,τ) y = x := by
      change tubePoint (γ · τ) (e₁ · τ) (e₂ · τ) u (S.ε • y) = x
      rw [hyp,hxy]
    have hv : (u,τ) ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T := ⟨mem_univ _,hτ⟩
    have hU := hField (u,τ) hv y hy
    rw [hpt,htime] at hU
    obtain ⟨hUpper,hLower⟩ := small_background_modulus hw hG hG₀ hBg hv hy
    refine ⟨by rw [hU]; exact hUpper,?_⟩
    intro hx
    have hlt : ‖y‖ < 2 := by
      by_contra! hge
      rw [hU] at hx
      exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity [hw.pos (show (0:ℝ) < 2 by norm_num)])
        (hLower hge) 2)) hx
    have hh := hCut (u,τ) hv y hy
    rw [hpt,htime] at hh
    exact hh.trans (Matching.cutoff_one (by norm_num) (by linarith [hlt]))

end GPFilament.StageResidual
