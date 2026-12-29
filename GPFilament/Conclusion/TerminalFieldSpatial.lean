/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
public import GPFilament.Conclusion.TerminalFieldBounds
public import GPFilament.Conclusion.TerminalFieldCore
import GPFilament.Conclusion.TerminalFieldAnnulus
import GPFilament.Conclusion.TerminalFieldExterior
import GPFilament.Conclusion.TerminalFieldCoordinates
import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Approximation.StageResidualLocal

/-! # The spatial bounds across the core, tube annulus and exterior -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.TerminalField

open PhaseKernel ProfileUpdate SymbolCalculus TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fibre" => ℝ × ℝ²

set_option maxHeartbeats 2500000 in
theorem stage_spatial_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∃ C ≥ 0, ∀ {S : StageSetting} {b : ℝ → Background} {X : StageData}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {H P : ℝ},
      0 < S.T → 0 < S.c → 0 < S.ε → S.ε ≤ 1 → 20 ≤ S.R → 0 < S.ϱ →
      S.ε*S.R = 5*S.ϱ/4 → S.ε*S.R ≤ d → 1 ≤ H → S.ε*H ≤ 1 → 0 ≤ P →
      ∀ {ρ : ℝ}, S.ε*S.R ≤ ρ →
      let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
      let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
      let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
      let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
      IsTubeFamily L 2 M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ →
      ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (S.c*S.T)) →
      (∀ t ∈ Icc 0 (S.c*S.T), Periodic (Γ · t) L) →
      (∀ s τ, τ ∈ Icc 0 S.T → ‖γ s τ-Γ s (S.c*τ)‖ ≤ S.ϱ/32) →
      IsExteriorField L S.T S.c (2/3*S.ϱ) Γ γ X.α X.β X.χ X.U →
      IsRelativePhase L ρ (Icc 0 S.T) γ e₁ e₂ Φ β →
      IsStageField hw L b S X Φ β X.U →
      IsSmallBackground w 0 H S.ε (Icc 0 S.T) S.R (stageExponent w L b S X Φ β)
        (stageCorrection hw L b S X) →
      IsFieldSymbol w 1 (S.ε*H) 0 (-1) (univ ×ˢ Icc 0 S.T) S.R (stageCorrection hw L b S X) →
      ContDiffOn ℝ ∞ (uncurry X.U) (univ ×ˢ Icc 0 (S.c*S.T)) →
      ContDiffOn ℝ ∞ (ambientExponent X) (univ ×ˢ Icc 0 S.T) →
      (∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
        ‖iteratedFDerivWithin ℝ 1 (ambientExponent X) (univ ×ˢ Icc 0 S.T) p‖ ≤ S.ε*H) →
      (∀ x τ, τ ∈ Icc 0 S.T → |X.β x τ| ≤ S.ε*H) →
      (∀ x τ, τ ∈ Icc 0 S.T → (∃ s, ‖x-γ s τ‖ < S.ε*S.R) →
        ‖fderiv ℝ (X.U · (S.c*τ)) x‖ ≤ P/S.ε) →
      ∀ τ ∈ Icc 0 S.T, ∀ x,
        (w (infDist x (range (γ · τ))/S.ε)/2-C*H*S.ε ≤ ‖X.U x (S.c*τ)‖) ∧
        ∀ r ∈ Ioc (0:ℝ) 1, r ≤ infDist x (range (γ · τ)) →
          |‖X.U x (S.c*τ)‖-1| + ‖fieldError L (γ · τ) (X.U · (S.c*τ)) x‖ ≤
            C*(H+P)*S.ε/r^3 := by
  obtain ⟨d₁,hd₁,hRadius⟩ := TubeCutoff.uniform_radius (P := ℝ) hL hm₀ M
  obtain ⟨d₂,hd₂,hd₂₁,D,hJac⟩ := tube_deriv_invertible (P := ℝ) hL hm₀ M
  obtain ⟨_,_,hSm⟩ := tubeMap_jet (P := ℝ) 2 M hd₂₁
  obtain ⟨K,hK,hLower⟩ := tube_modulus_lower hw
  obtain ⟨J,hJ,Q,hQ,hAnn⟩ := annulus_data hw
  let d := min d₁ d₂
  let B := 2*Real.exp 2
  let A := |M 1|
  let E := 8*(B+1)+2*B*(L/2*‖Field.cross‖*A)+8
  let F := Real.exp (1+J+Q)*((1+J+Q)+(1+|D| *(2*J+2*Q)))
  let C := K+1+E+F+2*Real.exp 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E,A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨d,lt_min hd₁ hd₂,C,by dsimp [C]; positivity,?_⟩
  intro S b X Φ β H P hT hc he he₁ hR hϱ hεR hSmall hH hεH hP ρ hρ γ e₁ e₂ Γ hTube hΓ hΓPer hNear
    hOuter hPhase hField hBg hΨ hU hO hOD hβ hTubeD τ hτ x
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hHP : 1 ≤ H+P := hH.trans (le_add_of_nonneg_right hP)
  have heH : 0 ≤ S.ε*H := by positivity
  have hεR₀ : 0 < S.ε*S.R := mul_pos he (by linarith)
  have hRadius' := hRadius (by norm_num : 2 ≤ 2) (uniqueDiffOn_Icc hT) hTube τ hτ _
    ⟨hεR₀,hSmall.trans (min_le_left _ _)⟩
  have ht := FarResidual.mul_mem hc hτ
  let u := (X.U · (S.c*τ))
  let f (z : ℝ³) := ambientExponent X (z,τ)
  have hUSm : ContDiff ℝ ∞ u := contDiffOn_univ.mp
    (hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ ⟨hz,ht⟩))
  have hDiffU (z : ℝ³) : DifferentiableAt ℝ u z := hUSm.differentiable (by simp) z
  have hDiffF (z : ℝ³) := spatial_first hT
    (f := fun z τ ↦ ambientExponent X (z,τ)) hO hOD hτ z
  have hfRe (z : ℝ³) : |(f z).re| ≤ S.ε*H := by
    simpa [f,ambientExponent,Complex.mul_re] using hβ z τ hτ
  have hγ := MotionTaylor.slice_smooth hTube.curve.smooth hτ
  have hp := hTube.periodic τ hτ
  have hα := hTube.framed τ hτ
  have hwLe (z : ℝ³) : w (infDist z (range (γ · τ))/S.ε) ≤ 1 := by
    have h : 0 ≤ infDist z (range (γ · τ))/S.ε := div_nonneg infDist_nonneg he.le
    rcases eq_or_lt_of_le h with h | h
    · rw [← h,hw.apply_zero]; norm_num
    · exact (hw.lt_one h).le
  by_cases hFar : ∀ s, 2/3*S.ϱ < ‖x-Γ s (S.c*τ)‖
  · have hnot : x ∉ range (γ · τ) := by
      rintro ⟨s,hs⟩
      have hh := hFar s
      rw [← hs] at hh
      linarith only [hh,hNear s τ hτ,hϱ]
    obtain ⟨O,hOpen,hxO,hSep⟩ := TubeCutoff.separated_neighborhood hL hΓ hΓPer (p := (x,S.c*τ)) ht hFar
    have Hopen : IsOpen {z : ℝ³ | (z,S.c*τ) ∈ O} :=
      hOpen.preimage (continuous_id.prodMk continuous_const)
    have hEq : u =ᶠ[𝓝 x] fun z ↦ loopPhase L (γ · τ) z*Complex.exp (f z) := by
      filter_upwards [Hopen.mem_nhds hxO] with z hz
      exact (hOuter z τ hτ (fun s ↦ (hSep (z,S.c*τ) ⟨⟨mem_univ _,ht⟩,hz⟩ s).le)).2
    have hnorm := (congrArg norm hEq.eq_of_nhds).trans (carrier_norm hL hγ hp.1 hnot (f x))
    have hRe : -(S.ε*H) ≤ (f x).re := neg_le_of_abs_le (hfRe x)
    refine ⟨?_,?_⟩
    · rw [hnorm]
      have hC : 1 ≤ C := by dsimp [C]; linarith [Real.exp_nonneg (1:ℝ)]
      have h := mul_le_mul_of_nonneg_right hC heH
      have h' := (Real.add_one_le_exp (f x).re)
      linarith only [hRe,h',h,hwLe x]
    · intro r hr _
      have hErr := carrier_split_bound (Z := id) (p := x) (g := fun _ ↦ (0:ℂ))
        (γ := (γ · τ)) (U := u) (F := f) hL hγ hp.1 hnot
        (hDiffU x) (hDiffF x).1 differentiableAt_id (differentiableAt_const (0:ℂ))
        (e := ContinuousLinearEquiv.refl ℝ ℝ³) (fderiv_id (𝕜 := ℝ) (x := x))
        (by simpa only [Function.comp_id,id,add_zero] using hEq)
      have hU₀ : ‖u x‖ ≤ Real.exp 1 := hnorm.le.trans (Real.exp_le_exp.mpr
        ((le_abs_self _).trans ((hfRe x).trans hεH)))
      have hE' : ‖fieldError L (γ · τ) u x‖ ≤ Real.exp 1*(S.ε*H) := by
        have h : ‖fieldError L (γ · τ) u x‖ ≤ ‖u x‖*‖fderiv ℝ f x‖ := by
          simpa only [id, fderiv_const_apply, norm_zero, zero_mul, add_zero] using hErr
        exact h.trans (mul_le_mul hU₀ (hDiffF x).2 (norm_nonneg _) (Real.exp_nonneg _))
      have hM : |‖u x‖-1| ≤ Real.exp 1*(S.ε*H) := by
        rw [hnorm,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp]
        refine (norm_exp_sub_one_strip ((f x).re : ℂ) (B := 1) (by norm_num) (by
          simpa using (le_abs_self _).trans ((hfRe x).trans hεH))).trans ?_
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hfRe x) (Real.exp_nonneg _)
      have hC : 2*Real.exp 1 ≤ C := by dsimp [C]; linarith only [hK,hE,hF]
      have hr3 : r^3 ≤ 1 := pow_le_one₀ hr.1.le hr.2
      calc
        _ ≤ 2*Real.exp 1*(S.ε*H) := (add_le_add hM hE').trans_eq (by ring)
        _ ≤ C*(H+P)*S.ε := by
          have HH := mul_le_mul hC (le_add_of_nonneg_right hP : H ≤ H+P) hH₀
            (show 0 ≤ C by dsimp [C]; positivity)
          nlinarith only [mul_le_mul_of_nonneg_right HH he.le]
        _ ≤ _ := (le_div_iff₀ (pow_pos hr.1 3)).mpr
          (mul_le_of_le_one_right (by dsimp [C]; positivity) hr3)
  · push Not at hFar
    obtain ⟨s₀,hs₀⟩ := hFar
    have hn : ∃ s, ‖x-γ s τ‖ < S.ε*S.R := by
      refine ⟨s₀,(norm_sub_le_norm_sub_add_norm_sub x (Γ s₀ (S.c*τ)) (γ s₀ τ)).trans_lt ?_⟩
      rw [norm_sub_rev (Γ s₀ (S.c*τ))]
      linarith only [hs₀,hNear s₀ τ hτ,hϱ,hεR]
    obtain ⟨s,z,hz,hxz⟩ := StageResidual.covered_by_tube hL hα hp.1 hRadius' hn
    let y : ℝ² := S.ε⁻¹ • z
    have hyz : S.ε • y = z := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
    have hyNorm : S.ε*‖y‖ = ‖z‖ := by
      calc
        _ = ‖S.ε • y‖ := by
          have hh := norm_smul S.ε y
          rw [Real.norm_of_nonneg he.le] at hh
          exact hh.symm
        _ = _ := congrArg norm hyz
    have hy : y ∈ ball (0:ℝ²) S.R := mem_ball_zero_iff.mpr (lt_of_mul_lt_mul_left
      (hyNorm.symm ▸ mem_ball_zero_iff.mp hz) he.le)
    have hx : stagePoint L b S X (s,τ) y = x := by
      change tubePoint (γ · τ) (e₁ · τ) (e₂ · τ) s (S.ε • y) = x
      rwa [hyz]
    have hDist : infDist x (range (γ · τ)) = S.ε*‖y‖ := by
      rw [← hxz,TubeCutoff.chart_distance hL hα hp hRadius' s (mem_ball_zero_iff.mp hz),hyNorm]
    have hField' := hField (s,τ) ⟨mem_univ _,hτ⟩ y hy
    change X.U (stagePoint L b S X (s,τ) y) (S.c*τ) = _ at hField'
    rw [hx] at hField'
    have hUB : ‖u x‖ ≤ B := by
      change ‖X.U x (S.c*τ)‖ ≤ B
      rw [hField']
      exact (StageResidual.small_background_modulus hw hεH heH hBg ⟨mem_univ _,hτ⟩ hy).1
    refine ⟨?_,?_⟩
    · rw [hDist,mul_comm S.ε, mul_div_cancel_right₀ _ he.ne',hField']
      have h := hLower hT (by linarith) heH hεH hBg (s,τ) ⟨mem_univ _,hτ⟩ y hy
      have hKC : K ≤ C := by dsimp [C]; linarith [Real.exp_nonneg (1:ℝ)]
      have hw₀ : 0 ≤ w ‖y‖ := by
        rcases eq_or_lt_of_le (norm_nonneg y) with hh | hh
        · rw [← hh,hw.apply_zero]
        · exact (hw.pos hh).le
      linarith only [h,hw₀,mul_le_mul_of_nonneg_right hKC heH]
    · intro r hr hrx
      have hrεy : r ≤ S.ε*‖y‖ := hrx.trans_eq hDist
      by_cases hy₂ : ‖y‖ ≤ 2
      · have htγ (s : ℝ) (_ : s ∈ Icc 0 L) : ‖deriv (γ · τ) s‖ ≤ A := by
          have H := slice_bound (uniqueDiffOn_Icc hT) hTube.curve hτ (show 1 ≤ 2 by norm_num) s
          rw [iteratedDeriv_one] at H
          exact H.trans (le_abs_self _)
        have h := core_error hL he he₁ hr.1 (hrεy.trans (by nlinarith only [mul_le_mul_of_nonneg_left hy₂ he.le]))
          htγ hrx hUB (hTubeD x τ hτ hn)
        have hConst : 8*(B+1+P)+2*B*(L/2*‖Field.cross‖*A) ≤ C*(H+P) := by
          have hE8 : 8 ≤ E := by
            dsimp only [E]
            linarith only [show 0 ≤ 8*(B+1) by positivity,
              show 0 ≤ 2*B*(L/2*‖Field.cross‖*A) by dsimp [A]; positivity]
          have H₂ := mul_le_mul_of_nonneg_left hE8 hP
          have H₃ : E*(H+P) ≤ C*(H+P) := mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [Real.exp_nonneg (1:ℝ)]) (by positivity)
          dsimp [E] at H₂ H₃ ⊢
          have H₄ := le_mul_of_one_le_right hE hH
          dsimp [E] at H₄
          nlinarith only [H₂,H₃,H₄,hP,hE]
        exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hConst he.le) (pow_nonneg hr.1.le 3))
      · have hya : y ∈ puncturedDisc S.R := ⟨lt_of_not_ge hy₂,mem_ball_zero_iff.mp hy⟩
        have hScale : S.ε*scale y ≤ 2 := by
          dsimp [scale]
          have h := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le he.le
          rw [hεR] at h
          have hδ := hSmall.trans ((min_le_right _ _ : d ≤ d₂).trans hd₂₁)
          rw [hεR] at hδ
          nlinarith only [h,hδ,he₁]
        have hActual : x ∉ range (γ · τ) := by
          intro h
          have HH := infDist_zero_of_mem h
          linarith only [hrx,hr.1,HH]
        let Ξ := stageCorrection hw L b S X
        let Z (z : Fibre) := tubePoint (γ · τ) (e₁ · τ) (e₂ · τ) z.1 z.2
        let V (z : Fibre) := tubeModulusExponent w S.R (S.ε⁻¹ • z.2) + tubeQuotient w Ξ (z.1,τ) (S.ε⁻¹ • z.2)
        let q₀ : Fibre := (s,S.ε • y)
        have hZx : Z q₀ = x := hx
        have hq : q₀ ∈ tubeDomain d₂ := ⟨mem_univ _,mem_ball_zero_iff.mpr (by
          change ‖S.ε • y‖ < d₂
          rw [hyz]
          exact (mem_ball_zero_iff.mp hz).trans_le (hSmall.trans (min_le_right _ _)))⟩
        obtain ⟨e,heq,heB⟩ := hJac (by norm_num : 1 ≤ 2) (uniqueDiffOn_Icc hT) hTube (q₀,τ) ⟨hq,hτ⟩
        have hZ : HasFDerivAt Z (e : Fibre →L[ℝ] ℝ³) q₀ := by
          have H := fibre_for_stage (hSm (uniqueDiffOn_Icc hT) hTube).smooth hτ hq
          rwa [heq] at H
        have hEq : u ∘ Z =ᶠ[𝓝 q₀] fun q ↦ loopPhase L (γ · τ) (Z q) * Complex.exp (f (Z q)+V q) := by
          let O : Set Fibre := {q | S.ε⁻¹ • q.2 ∈ puncturedDisc S.R}
          have hO : IsOpen O := (puncturedDisc_open _).preimage (by fun_prop)
          have hO₀ : q₀ ∈ O := by
            change S.ε⁻¹ • (S.ε • y) ∈ puncturedDisc S.R
            rwa [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
          filter_upwards [hO.mem_nhds hO₀] with q hq'
          let z' := S.ε⁻¹ • q.2
          have hz' : z' ∈ puncturedDisc S.R := hq'
          have hpt : stagePoint L b S X (q.1,τ) z' = Z q := by
            change tubePoint (γ · τ) (e₁ · τ) (e₂ · τ) q.1 (S.ε • z') = _
            dsimp [z']
            rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
          have hu := hField (q.1,τ) ⟨mem_univ _,hτ⟩ z' (mem_ball_zero_iff.mpr hz'.2)
          have hρ' := (mul_lt_mul_of_pos_left hz'.2 he).trans_le hρ
          have H' := tube_factorization (R := S.R) (Ξ := Ξ) (s := q.1) hw he hPhase hτ hz'.1.le hρ' (f (Z q))
          change X.U (Z q) (S.c*τ) = _
          rw [← hpt] at H' ⊢
          rw [hu]
          change Complex.exp (innerExponent w S.ε S.R Φ β (q.1,τ) z' +
              f (stagePoint L b S X (q.1,τ) z')) * innerFactor w (Ξ (q.1,τ)) z' =
            loopPhase L (γ · τ) (tubePoint (γ · τ) (e₁ · τ) (e₂ · τ) q.1 (S.ε • z')) *
              Complex.exp (f (stagePoint L b S X (q.1,τ) z') +
                (tubeModulusExponent w S.R z' + tubeQuotient w Ξ (q.1,τ) z'))
          rwa [← add_assoc]
        obtain ⟨hM,hQ'⟩ := hAnn hT hR heH hΨ
        have hxZ : Z q₀ ∉ range (γ · τ) := by rwa [hZx]
        have h := annulus_error (γ := γ) (e₁ := e₁) (e₂ := e₂) (Ξ := Ξ) (U := u) (F := f)
          hL he he₁ hr.1 hr.2 hT hH hεH hJ hQ (abs_nonneg D) hτ hya hScale hrεy
          hM hQ' hγ hp.1 (heB.trans (le_abs_self _)) hxZ hZ
          (hDiffU _) ((hDiffF _).1) ((hDiffF _).2) (hfRe _) hEq
        change |‖u (Z q₀)‖-1| + ‖fieldError L (γ · τ) u (Z q₀)‖ ≤ F*H*S.ε/r^3 at h
        rw [hZx] at h
        have hFC : F ≤ C := by dsimp [C]; linarith [Real.exp_nonneg (1:ℝ)]
        exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hFC (le_add_of_nonneg_right hP) hH₀ (by dsimp [C]; positivity)) he.le) (pow_nonneg hr.1.le 3))

end GPFilament.TerminalField
