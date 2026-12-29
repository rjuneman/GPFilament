/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalFieldCoordinates
import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Approximation.StageResidualSymbols
import GPFilament.Approximation.UpdateResidual

/-! # The stage profile with its complete axis phase removed -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.TerminalField

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Joint" => (ℝ × ℝ) × ℝ²
local notation "Fibre" => ℝ × ℝ²

def ambientExponent (X : StageData) (p : ℝ³ × ℝ) : ℂ :=
  Complex.I * (X.α p.1 p.2 : ℂ) - (X.β p.1 p.2 : ℂ)

def phaseRemainder (S : StageSetting) (Φ : ℝ → ℝ → ℝ² → ℝ) (β : ℝ → ℝ → ℝ)
    (v : ℝ × ℝ) (y : ℝ²) : ℝ := phaseCutoff y*(Φ v.1 v.2 (S.ε • y)-β v.1 v.2)

def centredExponent (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData)
    (Φ : ℝ → ℝ → ℝ² → ℝ) (β : ℝ → ℝ → ℝ) (p : Joint) : ℂ :=
  Complex.I * (phaseRemainder S Φ β p.1 p.2 : ℂ) +
    ambientExponent X (stagePoint L b S X p.1 p.2,p.1.2) -
    Complex.I * (X.α (stageGeometry L b S X p.1.1 p.1.2).1 p.1.2 : ℂ)

theorem stagePoint_zero (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (v : ℝ × ℝ) :
    stagePoint L b S X v 0 = (stageGeometry L b S X v.1 v.2).1 := by
  simp [stagePoint,tubePoint]

theorem stageCorrection_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {L : ℝ}
    {b : ℝ → Background} {S : StageSetting} {X : StageData} (hR₁ : 8 ≤ S.δ/S.ε)
    (hΘ : ∀ v, X.Θ v 0 = 0) (v : ℝ × ℝ) :
    stageCorrection hw L b S X v 0 = 0 := by
  simp only [stageCorrection,cutProfile,innerCorrection,(firstCorrection_equation hw hR₁).2.1,hΘ,
    mul_zero,add_zero]

theorem centred_identity {w : ℝ → ℝ} (hw : IsVortexProfile w) {L : ℝ}
    {b : ℝ → Background} {S : StageSetting} {X : StageData} {Φ : ℝ → ℝ → ℝ² → ℝ}
    {β : ℝ → ℝ → ℝ} (hc : 0 < S.c) (hR : 0 < S.R)
    (hField : IsStageField hw L b S X Φ β X.U)
    {t s : ℝ} {y : ℝ²} (ht : t/S.c ∈ Icc 0 S.T) (hy : ‖y‖ < S.R/4) :
    (stageTerminal L b S X β).profile S.ε s t y =
      Complex.exp (centredExponent L b S X Φ β ((s,t/S.c),y)) *
        innerFactor w (stageCorrection hw L b S X (s,t/S.c)) y := by
  let τ := t/S.c
  let D := stageTerminal L b S X β
  have hτt : S.c*τ = t := mul_div_cancel₀ _ hc.ne'
  have h := hField (s,τ) ⟨mem_univ _,ht⟩ y (mem_ball_zero_iff.mpr (hy.trans (by linarith)))
  have hCut := Matching.cutoff_one (show 0 < S.R/2 by positivity)
    (show ‖y‖ ≤ 7/8*(S.R/2) by linarith)
  change Complex.exp (-(Complex.I * (D.β s t : ℂ))) *
    X.U (stagePoint L b S X (s,τ) y) t = _
  rw [hτt] at h
  rw [h,← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [centredExponent,phaseRemainder,stageExponent,innerExponent,hCut,sub_self,zero_mul,Complex.ofReal_zero,
    sub_zero,ambientExponent]
  change -(Complex.I * ((β s τ + X.α (stageGeometry L b S X s τ).1 τ : ℝ) : ℂ)) + _ = _
  push_cast
  ring

set_option maxHeartbeats 1300000 in
theorem centred_profile_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S : StageSetting} {X : StageData} {b : ℝ → Background}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {G H : ℝ},
      0 < S.T → 0 < S.c → 0 < S.ε → S.ε ≤ 1 → 20 ≤ S.R → S.ε*S.R ≤ 1 →
      S.ε*(1+S.R) ≤ G → 1 ≤ G → 1 ≤ H → S.ε*H ≤ 1 →
      let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
      let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
      let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
      IsTubeFamily L (max 1 n) M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ →
      IsStageField hw L b S X Φ β X.U →
      IsSmallBackground w n H S.ε (Icc 0 S.T) S.R
        (stageExponent w L b S X Φ β) (stageCorrection hw L b S X) →
      IsSymbol n (S.ε*H) 1 (univ ×ˢ Icc 0 S.T) (ball 0 S.R) (phaseRemainder S Φ β) →
      ContDiffOn ℝ ∞ (ambientExponent X) (univ ×ˢ Icc 0 S.T) →
      (∀ j, 1 ≤ j → j ≤ max 1 n → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
        ‖iteratedFDerivWithin ℝ j (ambientExponent X) (univ ×ˢ Icc 0 S.T) p‖ ≤ S.ε*H) →
      (∀ x τ, τ ∈ Icc 0 S.T → |X.β x τ| ≤ S.ε*H) →
      ∀ k ≤ n, ∀ t, t/S.c ∈ Icc 0 S.T → ∀ s y, ‖y‖ < S.R/4 →
        ‖iteratedFDeriv ℝ k (fun p : Fibre ↦
          (stageTerminal L b S X β).profile S.ε p.1 t p.2 - GLSolvability.vortex w p.2) (s,y)‖ ≤
          C*(H*G)^n*H*S.ε*(1+‖y‖) := by
  obtain ⟨P,hP,hProfile⟩ := profile_difference hw n
  obtain ⟨J,hJ,hMat⟩ := material_jet (L := L) (m₀ := m₀) M (max 1 n)
  let W := (max 1 n).factorial*(J^(max 1 n))
  let C := 2*P*(3+2*W)^(n+1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro S X b Φ β G H hT hc he he₁ hR hεR hεG hG hH hHε γ e₁ e₂ hTube hField hBg hPhase hOut hOutD hβ
    k hk t ht s y hy
  let τ := t/S.c
  let r := min (S.R/4) (‖y‖+1)
  let V : Set Joint := (univ ×ˢ Icc 0 S.T) ×ˢ ball 0 r
  let U : Set (ℝ × ℝ) := univ ×ˢ Icc 0 S.T
  let XSet : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 S.T
  let O := ambientExponent X
  let μ := O ∘ material S.ε γ e₁ e₂
  let J₀ : Joint →L[ℝ] Joint := (fst ℝ (ℝ × ℝ) ℝ²).prod 0
  let μ₀ := μ ∘ J₀
  let I₀ : ℂ →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp Complex.imCLM
  let I₁ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hI₀ : ‖I₀‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I * (z.im : ℂ)‖ ≤ 1*‖z‖
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hI₁ : ‖I₁‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I * (z : ℂ)‖ ≤ 1*‖z‖
    simp
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hrR : r ≤ S.R := (min_le_left _ _).trans (by linarith)
  have hyV : y ∈ ball (0:ℝ²) r := mem_ball_zero_iff.mpr (lt_min hy (by linarith))
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hV : UniqueDiffOn ℝ V := hU.prod isOpen_ball.uniqueDiffOn
  have hXSet : UniqueDiffOn ℝ XSet := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hJ₀ : ‖J₀‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖(z.1,(0:ℝ²))‖ ≤ 1*‖z‖
    rw [one_mul,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact norm_fst_le z
  have hm₀ : MapsTo J₀ V V := fun p hp ↦ ⟨hp.1,mem_ball_self hr⟩
  have hX : MapsTo (material S.ε γ e₁ e₂) V XSet := fun p hp ↦ ⟨mem_univ _,hp.1.2⟩
  have ⟨hMatSm,hMatB⟩ := hMat hT he he₁ ((mul_le_mul_of_nonneg_left hrR he.le).trans hεR) hTube
  have hμ : ContDiffOn ℝ ∞ μ V := hOut.comp hMatSm hX
  have hμ₀ : ContDiffOn ℝ ∞ μ₀ V := hμ.comp J₀.contDiff.contDiffOn hm₀
  have hA₀ : 0 ≤ S.ε*H := mul_nonneg he.le (zero_le_one.trans hH)
  have hPos (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (p : Joint) (hp : p ∈ V) :
      ‖iteratedFDerivWithin ℝ i μ V p‖ ≤ W*(S.ε*H) := by
    have H' := positive_comp hV hXSet hX hA₀ hJ hMatSm hMatB hOut hOutD hi
      (hin.trans (le_max_right _ _)) hp
    exact H'.trans_eq (by dsimp [W]; ring)
  have hPos₀ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (p : Joint) (hp : p ∈ V) :
      ‖iteratedFDerivWithin ℝ i μ₀ V p‖ ≤ W*(S.ε*H) := by
    have H' := affine_iterated_bound J₀.toContinuousAffineMap hV hV hm₀ hp (hμ.of_le (by simp : (i : ℕ∞ω) ≤ ∞))
    refine (H'.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)).trans (hPos i hi hin _ (hm₀ hp))
    exact pow_le_one₀ (norm_nonneg _) hJ₀
  have hPh := restrict_normal hPhase isOpen_ball (ball_subset_ball hrR)
  have hPh' : IsSymbol n (S.ε*H*(1+r)) 0 U (ball 0 r) (phaseRemainder S Φ β) := by
    have H' := hPh.weaken (p' := 0) hA₀ hr.le Subset.rfl
    simpa only [sub_zero,max_eq_left zero_le_one,Real.rpow_one] using H'
  have hPhaseJ := (StageResidual.symbol_jet le_rfl (by positivity) hU isOpen_ball hPh').clm I₁ hV
  let E := centredExponent L b S X Φ β
  have hEeq : E = fun p ↦ (I₁ ∘ uncurry (phaseRemainder S Φ β)) p +
      (μ p - (I₀ ∘ μ₀) p) := by
    funext p
    have h0 := stagePoint_zero L b S X p.1
    change Complex.I * (phaseRemainder S Φ β p.1 p.2 : ℂ) +
        ambientExponent X (stagePoint L b S X p.1 p.2,p.1.2) -
        Complex.I * (X.α (stageGeometry L b S X p.1.1 p.1.2).1 p.1.2 : ℂ) =
      Complex.I * (phaseRemainder S Φ β p.1 p.2 : ℂ) +
        (ambientExponent X (stagePoint L b S X p.1 p.2,p.1.2) -
        Complex.I * ((ambientExponent X (stagePoint L b S X p.1 0,p.1.2)).im : ℂ))
    rw [h0]
    simp only [ambientExponent,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add,sub_zero]
    abel
  have hIμ := I₀.contDiff.comp_contDiffOn hμ₀
  have hRest := hμ.sub hIμ
  let A := (3+2*W)*(S.ε*H)*(1+r)
  let D := (3+2*W)*H*G
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by dsimp [W]; linarith only [hW]) hH) hG
  have hAD : A ≤ D := by
    have H' := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (add_le_add_right hrR 1) he.le).trans hεG)
      (show 0 ≤ (3+2*W)*H by positivity)
    dsimp [A,D]
    nlinarith only [H']
  have hHA : S.ε*H ≤ A := by
    have hC : 1 ≤ 3+2*W := by linarith only [hW]
    exact ((le_mul_of_one_le_left hA₀ hC).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ (3+2*W)*(S.ε*H)) (by linarith only [hr.le])))
  have hJ : JetBound n V E A := by
    rw [hEeq]
    refine ⟨hA,hPhaseJ.smooth.add hRest,?_⟩
    intro i hi p hp
    have hPhBound := (hPhaseJ.bound i hi p hp).trans
      (mul_le_of_le_one_left (by positivity) hI₁)
    rw [fun_iteratedFDerivWithin_add_apply (hPhaseJ.smooth p hp |>.of_le (by simp))
      (hRest p hp |>.of_le (by simp)) hV hp]
    have hRB : ‖iteratedFDerivWithin ℝ i (fun p ↦ μ p - (I₀ ∘ μ₀) p) V p‖ ≤
        (2+2*W)*(S.ε*H)*(1+r) := by
      rcases eq_or_ne i 0 with rfl | hi₀
      · rw [norm_iteratedFDerivWithin_zero]
        have hDiff := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ (spatial_first hT (f := fun x τ ↦ O (x,τ)) hOut
            (fun p hp ↦ hOutD 1 le_rfl (le_max_left _ _) p hp) hp.1.2 x).1)
          (fun x _ ↦ (spatial_first hT (f := fun x τ ↦ O (x,τ)) hOut
            (fun p hp ↦ hOutD 1 le_rfl (le_max_left _ _) p hp) hp.1.2 x).2)
          convex_univ (mem_univ ((material S.ε γ e₁ e₂ (J₀ p)).1))
          (mem_univ ((material S.ε γ e₁ e₂ p).1))
        have hd : ‖(material S.ε γ e₁ e₂ p).1 - (material S.ε γ e₁ e₂ (J₀ p)).1‖ = S.ε*‖p.2‖ := by
          have hM0 : (material S.ε γ e₁ e₂ (J₀ p)).1 = γ p.1.1 p.1.2 := by simp [J₀,tubePoint]
          rw [hM0]
          change ‖tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (S.ε • p.2) -
            γ p.1.1 p.1.2‖ = _
          rw [show tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (S.ε • p.2) -
              γ p.1.1 p.1.2 = (S.ε • p.2) 0 • e₁ p.1.1 p.1.2 + (S.ε • p.2) 1 • e₂ p.1.1 p.1.2 by
            unfold tubePoint; abel,
            (hTube.framed _ hp.1.2).normal_norm,norm_smul,Real.norm_of_nonneg he.le]
        rw [hd] at hDiff
        have hμDiff : ‖μ p-μ₀ p‖ ≤ S.ε*H*(S.ε*‖p.2‖) := hDiff
        have hμβ : ‖μ₀ p - (I₀ ∘ μ₀) p‖ ≤ S.ε*H := by
          let x := (material S.ε γ e₁ e₂ (J₀ p)).1
          have hEq : μ₀ p - (I₀ ∘ μ₀) p = -(X.β x p.1.2 : ℂ) := by
            apply Complex.ext <;> simp [μ₀,μ,O,I₀,x,ambientExponent,Complex.mul_im,J₀]
          rw [hEq,norm_neg,Complex.norm_real,Real.norm_eq_abs]
          exact hβ x p.1.2 hp.1.2
        rw [show μ p - (I₀ ∘ μ₀) p = (μ p-μ₀ p) + (μ₀ p-(I₀ ∘ μ₀) p) by abel]
        refine (norm_add_le ..).trans ((add_le_add hμDiff hμβ).trans ?_)
        have hpr := (mem_ball_zero_iff.mp hp.2).le
        have h0 : S.ε*‖p.2‖ ≤ r :=
          (mul_le_of_le_one_left (norm_nonneg _) he₁).trans hpr
        exact (by nlinarith only [
          mul_le_mul_of_nonneg_left h0 hA₀,
          show 0 ≤ W*(S.ε*H)*(1+r) by positivity,
          show 0 ≤ S.ε*H*(1+r) by positivity])
      · have hb := hPos i (Nat.one_le_iff_ne_zero.mpr hi₀) hi p hp
        have hc' := hPos₀ i (Nat.one_le_iff_ne_zero.mpr hi₀) hi p hp
        have hcc := (I₀.norm_iteratedFDerivWithin_comp_left (hμ₀ p hp) hV hp
          (by simp : (i:ℕ∞ω) ≤ ∞)).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hI₀).trans hc')
        rw [fun_iteratedFDerivWithin_sub_apply ((hμ p hp).of_le (by simp))
          ((hIμ p hp).of_le (by simp)) hV hp]
        refine (norm_sub_le ..).trans ((add_le_add hb hcc).trans ?_)
        nlinarith only [show 0 ≤ W*(S.ε*H)*r by positivity,
          show 0 ≤ S.ε*H*(1+r) by positivity]
    exact (norm_add_le ..).trans ((add_le_add hPhBound hRB).trans_eq (by dsimp [A]; ring))
  have hRe (p : Joint) (hp : p ∈ V) : |(E p).re| ≤ 1 := by
    rw [hEeq]
    have hμr : (μ p).re = -X.β (material S.ε γ e₁ e₂ p).1 p.1.2 := by
      simp [μ,O,ambientExponent,Complex.mul_re]
    have hEre : (E p).re = (μ p).re := by
      rw [hEeq]
      simp [I₁,I₀,Complex.mul_re]
    rw [← hEeq,hEre,hμr,abs_neg]
    exact (hβ _ _ hp.1.2).trans hHε
  have hJ' := hProfile hT (show 5 ≤ S.R by linarith) hrR hA₀ hHε hHA hAD hD hJ hRe hBg.correction
  have h := fibre_jet hT hJ' ht hyV s hk
  let F (z : Fibre) := (stageTerminal L b S X β).profile S.ε z.1 t z.2 - GLSolvability.vortex w z.2
  have hEq : F =ᶠ[𝓝 (s,y)] fun z ↦
      Complex.exp (E ((z.1,τ),z.2)) * innerFactor w (stageCorrection hw L b S X (z.1,τ)) z.2 -
        GLSolvability.vortex w z.2 := by
    have hO : IsOpen {z : Fibre | ‖z.2‖ < S.R/4} := isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [hO.mem_nhds (show (s,y) ∈ {z : Fibre | ‖z.2‖ < S.R/4} from hy)] with z hz
    dsimp [F,E]
    rw [centred_identity hw hc (by linarith) hField ht hz]
  change ‖iteratedFDeriv ℝ k F (s,y)‖ ≤ _
  rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
  refine h.trans ?_
  have hrr : 1+r ≤ 2*(1+‖y‖) := by linarith only [min_le_right (S.R/4) (‖y‖+1),norm_nonneg y]
  have hNon : 0 ≤ P*(3+2*W)^(n+1)*(H*G)^n*H*S.ε := by positivity
  calc
    _ = (P*(3+2*W)^(n+1)*(H*G)^n*H*S.ε)*(1+r) := by
      rw [show D = (3+2*W)*(H*G) by dsimp [D]; ring,mul_pow,pow_succ]
      dsimp [A]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrr hNon).trans_eq (by dsimp [C]; ring)

end GPFilament.TerminalField
