/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalStageFamilyCoordinates
public import GPFilament.Conclusion.TerminalStageFamilyProfileJets
import GPFilament.Conclusion.TerminalFieldCoordinates
import GPFilament.Approximation.StageResidualSymbols

/-! # The complete axis phase removed from the joint family profile -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Joint" => (ℝ × Q) × ℝ²

def axisImaginary : ℂ →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp Complex.imCLM

def centredExponent (ε : ℝ) (γ e₁ e₂ : ℝ → Q → ℝ³)
    (Θ : ℝ × Q → ℝ² → ℝ) (O : ℝ³ × Q → ℂ) (p : Joint) : ℂ :=
  Complex.I * (Θ p.1 p.2 : ℂ) +
    (O (material ε γ e₁ e₂ p) - axisImaginary (O (material ε γ e₁ e₂ (p.1,0))))

set_option maxHeartbeats 1500000 in
theorem centred_profile_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε R r G H : ℝ} {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³}
      {Θ : ℝ × Q → ℝ² → ℝ} {Ξ : ℝ × Q → ℝ² → ℂ} {O : ℝ³ × Q → ℂ},
      UniqueDiffOn ℝ K → Convex ℝ K → 0 < ε → ε ≤ 1 → 20 ≤ R → ε*R ≤ 1 →
      ε*(1+R) ≤ G → 1 ≤ G → 1 ≤ H → ε*H ≤ 1 → 0 < r → r ≤ R →
      IsTubeFamily L (max 1 n) M m₀ K lam γ e₁ e₂ →
      IsFieldSymbol w n (ε*H) 0 (-1) (univ ×ˢ K) R Ξ →
      IsSymbol n (ε*H) 1 (univ ×ˢ K) (ball 0 R) Θ →
      ContDiffOn ℝ ∞ O (univ ×ˢ K) →
      (∀ j, 1 ≤ j → j ≤ max 1 n → ∀ p ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j O (univ ×ˢ K) p‖ ≤ ε*H) →
      (∀ p ∈ (univ : Set ℝ³) ×ˢ K, |(O p).re| ≤ ε*H) →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 r)
        (fun p ↦ Complex.exp (centredExponent ε γ e₁ e₂ Θ O p)*innerFactor w (Ξ p.1) p.2 -
          GLSolvability.vortex w p.2) (C*(H*G)^n*H*ε*(1+r)) := by
  obtain ⟨P,hP,hProfile⟩ := profile_difference (Q := Q) hw n
  obtain ⟨J,hJ,hMat⟩ := material_jet (Q := Q) (L := L) (m₀ := m₀) M (max 1 n)
  let W := (max 1 n).factorial*(J^(max 1 n))
  let C := P*(3+2*W)^(n+1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε R r G H K lam γ e₁ e₂ Θ Ξ O hK hKc he he₁ hR hεR hεG hG hH hHε hr hrR
    hTube hBg hPhase hOut hOutD hβ
  let V : Set Joint := (univ ×ˢ K) ×ˢ ball 0 r
  let U : Set (ℝ × Q) := univ ×ˢ K
  let XSet : Set (ℝ³ × Q) := univ ×ˢ K
  let μ := O ∘ material ε γ e₁ e₂
  let J₀ : Joint →L[ℝ] Joint := (fst ℝ (ℝ × Q) ℝ²).prod 0
  let μ₀ := μ ∘ J₀
  let I₀ := axisImaginary
  let I₁ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hI₀ : ‖I₀‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I * (z.im : ℂ)‖ ≤ 1*‖z‖
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hI₁ : ‖I₁‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I * (z : ℂ)‖ ≤ 1*‖z‖
    simp
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hK
  have hV : UniqueDiffOn ℝ V := hU.prod isOpen_ball.uniqueDiffOn
  have hXSet : UniqueDiffOn ℝ XSet := uniqueDiffOn_univ.prod hK
  have hJ₀ : ‖J₀‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖(z.1,(0:ℝ²))‖ ≤ 1*‖z‖
    rw [one_mul,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact norm_fst_le z
  have hm₀ : MapsTo J₀ V V := fun p hp ↦ ⟨hp.1,mem_ball_self hr⟩
  have hX : MapsTo (material ε γ e₁ e₂) V XSet := fun p hp ↦ ⟨mem_univ _,hp.1.2⟩
  have ⟨hMatSm,hMatB⟩ := hMat hK he he₁ ((mul_le_mul_of_nonneg_left hrR he.le).trans hεR) hTube
  have hμ : ContDiffOn ℝ ∞ μ V := hOut.comp hMatSm hX
  have hμ₀ : ContDiffOn ℝ ∞ μ₀ V := hμ.comp J₀.contDiff.contDiffOn hm₀
  have hA₀ : 0 ≤ ε*H := mul_nonneg he.le (zero_le_one.trans hH)
  have hPos (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (p : Joint) (hp : p ∈ V) :
      ‖iteratedFDerivWithin ℝ i μ V p‖ ≤ W*(ε*H) := by
    have H' := TerminalField.positive_comp hV hXSet hX hA₀ hJ hMatSm hMatB hOut hOutD hi
      (hin.trans (le_max_right _ _)) hp
    exact H'.trans_eq (by dsimp [W]; ring)
  have hPos₀ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (p : Joint) (hp : p ∈ V) :
      ‖iteratedFDerivWithin ℝ i μ₀ V p‖ ≤ W*(ε*H) := by
    have H' := affine_iterated_bound J₀.toContinuousAffineMap hV hV hm₀ hp (hμ.of_le (by simp : (i : ℕ∞ω) ≤ ∞))
    refine (H'.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)).trans (hPos i hi hin _ (hm₀ hp))
    exact pow_le_one₀ (norm_nonneg _) hJ₀
  have hPh := restrict_normal hPhase isOpen_ball (ball_subset_ball hrR)
  have hPh' : IsSymbol n (ε*H*(1+r)) 0 U (ball 0 r) (Θ) := by
    have H' := hPh.weaken (p' := 0) hA₀ hr.le Subset.rfl
    simpa only [sub_zero,max_eq_left zero_le_one,Real.rpow_one] using H'
  have hPhaseJ := (StageResidual.symbol_jet le_rfl (by positivity) hU isOpen_ball hPh').clm I₁ hV
  let E := centredExponent ε γ e₁ e₂ Θ O
  have hEeq : E = fun p ↦ (I₁ ∘ uncurry Θ) p + (μ p - (I₀ ∘ μ₀) p) := rfl
  have hIμ := I₀.contDiff.comp_contDiffOn hμ₀
  have hRest := hμ.sub hIμ
  let A := (3+2*W)*(ε*H)*(1+r)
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
  have hHA : ε*H ≤ A := by
    have hC : 1 ≤ 3+2*W := by linarith only [hW]
    exact ((le_mul_of_one_le_left hA₀ hC).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ (3+2*W)*(ε*H)) (by linarith only [hr.le])))
  have hJ : JetBound n V E A := by
    rw [hEeq]
    refine ⟨hA,hPhaseJ.smooth.add hRest,?_⟩
    intro i hi p hp
    have hPhBound := (hPhaseJ.bound i hi p hp).trans
      (mul_le_of_le_one_left (by positivity) hI₁)
    rw [fun_iteratedFDerivWithin_add_apply (hPhaseJ.smooth p hp |>.of_le (by simp))
      (hRest p hp |>.of_le (by simp)) hV hp]
    have hRB : ‖iteratedFDerivWithin ℝ i (fun p ↦ μ p - (I₀ ∘ μ₀) p) V p‖ ≤
        (2+2*W)*(ε*H)*(1+r) := by
      rcases eq_or_ne i 0 with rfl | hi₀
      · rw [norm_iteratedFDerivWithin_zero]
        have hDeriv (z : ℝ³ × Q) (hz : z ∈ XSet) :
            ‖fderivWithin ℝ O XSet z‖ ≤ ε*H := by
          have HH := hOutD 1 le_rfl (le_max_left _ _) z hz
          rwa [norm_iteratedFDerivWithin_one _ (hXSet z hz)] at HH
        have hDiff := Convex.norm_image_sub_le_of_norm_fderivWithin_le
          (hOut.differentiableOn (by simp)) hDeriv (convex_univ.prod hKc)
          (hX (hm₀ hp)) (hX hp)
        have hd : ‖(material ε γ e₁ e₂ p).1 - (material ε γ e₁ e₂ (J₀ p)).1‖ = ε*‖p.2‖ := by
          have hM0 : (material ε γ e₁ e₂ (J₀ p)).1 = γ p.1.1 p.1.2 := by simp [J₀,tubePoint]
          rw [hM0]
          change ‖tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (ε • p.2) -
            γ p.1.1 p.1.2‖ = _
          rw [show tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (ε • p.2) -
              γ p.1.1 p.1.2 = (ε • p.2) 0 • e₁ p.1.1 p.1.2 + (ε • p.2) 1 • e₂ p.1.1 p.1.2 by
            unfold tubePoint; abel,
            (hTube.framed _ hp.1.2).normal_norm,norm_smul,Real.norm_of_nonneg he.le]
        change ‖μ p - μ₀ p‖ ≤ ε*H *
          max ‖(material ε γ e₁ e₂ p).1 - (material ε γ e₁ e₂ (J₀ p)).1‖
            ‖p.1.2 - p.1.2‖ at hDiff
        rw [hd,sub_self,norm_zero,max_eq_left (by positivity)] at hDiff
        have hμDiff : ‖μ p-μ₀ p‖ ≤ ε*H*(ε*‖p.2‖) := hDiff
        have hμβ : ‖μ₀ p - (I₀ ∘ μ₀) p‖ ≤ ε*H := by
          have hEq : μ₀ p - (I₀ ∘ μ₀) p = ((μ₀ p).re : ℂ) := by
            apply Complex.ext <;> simp [I₀,axisImaginary,Complex.mul_im]
          rw [hEq,Complex.norm_real,Real.norm_eq_abs]
          exact hβ _ (hX (hm₀ hp))
        rw [show μ p - (I₀ ∘ μ₀) p = (μ p-μ₀ p) + (μ₀ p-(I₀ ∘ μ₀) p) by abel]
        refine (norm_add_le ..).trans ((add_le_add hμDiff hμβ).trans ?_)
        have hpr := (mem_ball_zero_iff.mp hp.2).le
        have h0 : ε*‖p.2‖ ≤ r :=
          (mul_le_of_le_one_left (norm_nonneg _) he₁).trans hpr
        exact (by nlinarith only [
          mul_le_mul_of_nonneg_left h0 hA₀,
          show 0 ≤ W*(ε*H)*(1+r) by positivity,
          show 0 ≤ ε*H*(1+r) by positivity])
      · have hb := hPos i (Nat.one_le_iff_ne_zero.mpr hi₀) hi p hp
        have hc' := hPos₀ i (Nat.one_le_iff_ne_zero.mpr hi₀) hi p hp
        have hcc := (I₀.norm_iteratedFDerivWithin_comp_left (hμ₀ p hp) hV hp
          (by simp : (i:ℕ∞ω) ≤ ∞)).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hI₀).trans hc')
        rw [fun_iteratedFDerivWithin_sub_apply ((hμ p hp).of_le (by simp))
          ((hIμ p hp).of_le (by simp)) hV hp]
        refine (norm_sub_le ..).trans ((add_le_add hb hcc).trans ?_)
        nlinarith only [show 0 ≤ W*(ε*H)*r by positivity,
          show 0 ≤ ε*H*(1+r) by positivity]
    exact (norm_add_le ..).trans ((add_le_add hPhBound hRB).trans_eq (by dsimp [A]; ring))
  have hRe (p : Joint) (hp : p ∈ V) : |(E p).re| ≤ 1 := by
    have hEre : (E p).re = (μ p).re := by
      rw [hEeq]
      simp [I₁,I₀,axisImaginary,Complex.mul_re]
    rw [hEre]
    exact (hβ _ (hX hp)).trans hHε
  have hJ' := hProfile hK (show 5 ≤ R by linarith) hrR hA₀ hHε hHA hAD hD hJ hRe hBg
  refine hJ'.mono (le_of_eq ?_)
  dsimp [A,D,C]
  rw [show (3+2*W)*H*G = (3+2*W)*(H*G) by ring,mul_pow,pow_succ]
  ring

end GPFilament.TerminalStageFamily

end
