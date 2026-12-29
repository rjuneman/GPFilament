/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualSymbols
public import GPFilament.Approximation.StageResidualExponent

/-! # Bounds for the assembled inner profile and its exponential multiplier -/

@[expose] public noncomputable section

open Set Metric Function GLSolvability
open scoped ContDiff

namespace GPFilament.StageResidual

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ProfilePoint" => (ℝ × ℝ) × ℝ²

/-- Smooth assembly of the inner profile. The unrestricted axis phase disappears from the estimates. -/
theorem profile_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {T R A D : ℝ} {κ Ξ : (ℝ × ℝ) → ℝ² → ℂ},
      0 < T → 5 ≤ R → 0 ≤ A → A ≤ 1 → 1 ≤ D →
      let S : Set ProfilePoint := (univ ×ˢ Icc 0 T) ×ˢ ball 0 R
      IsSymbol n A 0 (univ ×ˢ Icc 0 T) (ball 0 R) Ξ →
      ContDiffOn ℝ ∞ (uncurry κ) S →
      (∀ q ∈ S, |(κ q.1 q.2).re| ≤ B) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k (uncurry κ) S q‖ ≤ D) →
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2 + logPart w (Ξ q.1) q.2))
        (C * D^n) ∧
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2)
        (C * D^n) := by
  obtain ⟨V,hV,hVortex⟩ := InnerField.vortex_family_symbol (P := ℝ) hw n
  obtain ⟨J,hJ,hCorrection⟩ := InnerField.correction_parts_symbol (P := ℝ) hw n
  obtain ⟨E,hE,hExp⟩ := exponent_jet (E := ProfilePoint) n (show 0 ≤ B+J by positivity)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let C₀ := E*(1+J)^n
  let C₁ := ‖L‖*(2:ℝ)^n*(V+J)*C₀
  refine ⟨max C₀ C₁,(by positivity : 0 ≤ C₀).trans (le_max_left _ _),?_⟩
  intro T R A D κ Ξ hT hR hA hA₁ hD S hΞ hκ hRe hDeriv
  have hK := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  have hjA : J*A ≤ J := mul_le_of_le_one_right hJ hA₁
  obtain ⟨hCut,hLog⟩ := hCorrection hK hR hA hΞ
  have hCutJ := (symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball hCut).mono hjA
  have hLogJ := (symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball hLog).mono hjA
  have hVJ := symbol_jet le_rfl hV (uniqueDiffOn_univ.prod hK) isOpen_ball (hVortex (R := R) hK)
  let g (q : ProfilePoint) := κ q.1 q.2 + logPart w (Ξ q.1) q.2
  have hg : ContDiffOn ℝ ∞ g S := hκ.add hLogJ.smooth
  have hgRe (q : ProfilePoint) (hq : q ∈ S) : |(g q).re| ≤ B+J := by
    have H := hLogJ.bound 0 (Nat.zero_le _) q hq
    rw [norm_iteratedFDerivWithin_zero] at H
    exact (abs_add_le ..).trans (add_le_add (hRe q hq)
      ((Complex.abs_re_le_norm _).trans H))
  have hgDeriv (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (q : ProfilePoint) (hq : q ∈ S) :
      ‖iteratedFDerivWithin ℝ k g S q‖ ≤ D*(1+J) := by
    change ‖iteratedFDerivWithin ℝ k (fun q ↦ uncurry κ q + uncurry (logFamily w Ξ) q) S q‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply ((hκ q hq).of_le (by simp))
      ((hLogJ.smooth q hq).of_le (by simp)) hS hq]
    exact (norm_add_le _ _).trans ((add_le_add (hDeriv k hk hkn q hq)
      (hLogJ.bound k hkn q hq)).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hJ]))
  have hExpJ := hExp (D := D*(1+J))
    (one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right hJ)) hS hg hgRe hgDeriv
  have hExpJ' : JetBound n S (Complex.exp ∘ g) (C₀*D^n) := by
    convert hExpJ using 1
    dsimp [C₀]
    rw [mul_pow]
    ring
  have hField := (hVJ.add hCutJ hS).bilinear L hExpJ' hS
  have hField' : JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2) (C₁*D^n) := by
    apply (hField.mono (show ‖L‖*(2:ℝ)^n*(V+J)*(C₀*D^n) ≤ C₁*D^n by dsimp [C₁]; ring_nf; exact le_rfl)).congr
    intro q _
    change Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2 =
      (GLSolvability.vortex w q.2 + coreCut q.2 * Ξ q.1 q.2) * Complex.exp (g q)
    rw [innerFactor,show g q = κ q.1 q.2 + logPart w (Ξ q.1) q.2 from rfl,Complex.exp_add]
    ring
  exact ⟨hExpJ'.mono (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
    hField'.mono (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

def profileCoordinate (i : Fin 4) : ProfilePoint →L[ℝ] ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ²),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ²),
    (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ²),
    (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ²)] i

def profileVector (i : Fin 4) : ProfilePoint :=
  ![((1,0),0),((0,1),0),((0,0),EuclideanSpace.single 0 1),((0,0),EuclideanSpace.single 1 1)] i

private theorem profileVector_sum (z : ProfilePoint) :
    ∑ i, profileCoordinate i z • profileVector i = z := by
  rw [Fin.sum_univ_four]
  change z.1.1 • (((1:ℝ),0),0) + z.1.2 • ((0,1),0) +
    z.2 0 • ((0,0),EuclideanSpace.single (0:Fin 2) 1) +
    z.2 1 • ((0,0),EuclideanSpace.single (1:Fin 2) 1) = z
  apply Prod.ext
  · apply Prod.ext <;> simp [Prod.smul_mk]
  · change z.1.1 • (0:ℝ²) + z.1.2 • 0 +
      z.2 0 • EuclideanSpace.single (0:Fin 2) 1 +
      z.2 1 • EuclideanSpace.single (1:Fin 2) 1 = z.2
    ext j
    fin_cases j <;> simp [PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single]

/-- Recover positive-order joint bounds from the four coordinate derivatives in the tube. -/
theorem profile_positive_jets (n : ℕ) {S : Set ProfilePoint} (hS : UniqueDiffOn ℝ S)
    {f : ProfilePoint → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (_hf : ContDiffOn ℝ ∞ f S)
    (h : ∀ i, JetBound n S (fun q ↦ fderivWithin ℝ f S q (profileVector i)) B) :
    ∀ k, 1 ≤ k → k ≤ n+1 → ∀ q ∈ S,
      ‖iteratedFDerivWithin ℝ k f S q‖ ≤
        (∑ i, ‖(ContinuousLinearMap.smulRightL ℝ ℝ ℝ ProfilePoint ℂ) (profileCoordinate i)‖)*B := by
  let L (i : Fin 4) := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ProfilePoint ℂ) (profileCoordinate i)
  let g (i : Fin 4) (q : ProfilePoint) := L i (fderivWithin ℝ f S q (profileVector i))
  have hg (i : Fin 4) : JetBound n S (g i) (‖L i‖*B) := (h i).clm (L i) hS
  have he : EqOn (fderivWithin ℝ f S) (fun x ↦ g 0 x + g 1 x + g 2 x + g 3 x) S := by
    intro x _
    apply ContinuousLinearMap.ext
    intro z
    have H := congrArg (fderivWithin ℝ f S x) (profileVector_sum z)
    rw [map_sum,Fin.sum_univ_four] at H
    change fderivWithin ℝ f S x z =
      profileCoordinate 0 z • fderivWithin ℝ f S x (profileVector 0) +
        profileCoordinate 1 z • fderivWithin ℝ f S x (profileVector 1) +
        profileCoordinate 2 z • fderivWithin ℝ f S x (profileVector 2) +
        profileCoordinate 3 z • fderivWithin ℝ f S x (profileVector 3)
    simpa only [map_smul] using H.symm
  have hj := (((hg 0).add (hg 1) hS).add (hg 2) hS).add (hg 3) hS
  intro k hk hkn q hq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [← norm_iteratedFDerivWithin_fderivWithin hS hq,he.iteratedFDerivWithin j hq,Fin.sum_univ_four]
  exact (hj.bound j (by omega) q hq).trans_eq (by simp only [L]; ring)

private theorem profile_direction_eq {T R : ℝ} (hT : 0 < T)
    {f : Family ℝ} (hf : Smooth (Icc 0 T) (ball 0 R) f)
    {q : ProfilePoint} (hq : q ∈ (univ ×ˢ Icc 0 T) ×ˢ ball 0 R) (i : Fin 4) :
    fderivWithin ℝ (uncurry f) ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R) q (profileVector i) =
      (![alongDeriv f, paramDeriv (Icc 0 T) 1 f, normalDeriv 0 f, normalDeriv 1 f] i) q.1 q.2 := by
  let K := (univ : Set ℝ) ×ˢ Icc 0 T
  let U := ball (0:ℝ²) R
  let S := K ×ˢ U
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hU : IsOpen U := isOpen_ball
  have hd := (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have h₁ (x : ℝ × ℝ) :
      fderivWithin ℝ (uncurry f) S q (x,0) = SymbolCalculus.paramOp K x f q.1 q.2 := by
    let A : (ℝ × ℝ) →ᴬ[ℝ] ProfilePoint := freezeRight q.2
    have hm : MapsTo A K S := fun p hp ↦ ⟨hp,hq.2⟩
    exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L x)
      ((hd.comp q.1 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hK q.1 hq.1))).symm
  have h₂ (x : ℝ²) : fderivWithin ℝ (uncurry f) S q (0,x) = fderiv ℝ (f q.1) q.2 x := by
    let A : ℝ² →ᴬ[ℝ] ProfilePoint := freezeLeft q.1
    have hm : MapsTo A U S := fun p hp ↦ ⟨hq.1,hp⟩
    have H := (hd.comp q.2 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
      (hU.uniqueDiffWithinAt hq.2)
    rw [fderivWithin_of_isOpen hU hq.2] at H
    exact (congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L x) H).symm
  fin_cases i
  · exact (h₁ (1,0)).trans
      (along_eq_paramOp (uniqueDiffOn_Icc hT) hU hf hq.1 hq.2).symm
  · exact (h₁ (0,1)).trans
      (time_eq_paramOp (uniqueDiffOn_Icc hT) hU hf hq.1 hq.2 1).symm
  · exact h₂ (EuclideanSpace.single 0 1)
  · exact h₂ (EuclideanSpace.single 1 1)

/-- A sufficiently small dressed background gives uniform coefficient and carrier values and all the requested core jets. -/
theorem small_background_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε G R T : ℝ} {κ Ξ : Family ℝ}, 0 < T → 0 < ε → ε ≤ 1 → 5 ≤ R →
      1 ≤ G → ε*(C*G) ≤ 1 → IsSmallBackground w n G ε (Icc 0 T) R κ Ξ →
      let S : Set ProfilePoint := (univ ×ˢ Icc 0 T) ×ˢ ball 0 R
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2 + logPart w (Ξ q.1) q.2)) (C*G^n) ∧
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2) (C*G^n) := by
  obtain ⟨A,hA,hField⟩ := InnerField.complex_field_symbol (P := ℝ) hw n
  obtain ⟨B,hB,hProfile⟩ := profile_jet hw n (show (0:ℝ) ≤ 1 by norm_num)
  let D := max 1 (∑ i, ‖(ContinuousLinearMap.smulRightL ℝ ℝ ℝ ProfilePoint ℂ) (profileCoordinate i)‖)
  let C := (1+A) + B*D^n
  have hD : 1 ≤ D := le_max_left _ _
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ B*D^n by positivity]
  refine ⟨C,hC,?_⟩
  intro ε G R T κ Ξ hT hε hε₁ hR hG hGate hb S
  have hK := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  have hG₀ : 0 ≤ G := one_pos.le.trans hG
  have hεG : ε*G ≤ 1 := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG₀ hC) hε.le).trans hGate
  have hAεG : A*(ε*G) ≤ 1 := by
    have he : A ≤ C := by dsimp [C]; nlinarith [show 0 ≤ B*D^n by positivity]
    have H := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hG₀) hε.le).trans hGate
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H
  have hΞ := hField hK hR (by positivity : 0 ≤ ε*G) hb.correction
  have hRe := symbol_jet (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
    (uniqueDiffOn_univ.prod hK) isOpen_ball hb.modulus
  have hRe' (x : ProfilePoint) (hx : x ∈ S) : |(κ x.1 x.2).re| ≤ 1 := by
    have H := hRe.bound 0 (Nat.zero_le _) x hx
    rw [norm_iteratedFDerivWithin_zero] at H
    exact H.trans hεG
  have hcoord (i : Fin 4) :
      JetBound n S (fun x ↦ fderivWithin ℝ (uncurry κ) S x (profileVector i)) G := by
    fin_cases i
    · exact (symbol_jet le_rfl hG₀ (uniqueDiffOn_univ.prod hK) isOpen_ball hb.along).congr
        (fun x hx ↦ profile_direction_eq hT hb.smooth hx 0)
    · exact (symbol_jet le_rfl hG₀ (uniqueDiffOn_univ.prod hK) isOpen_ball (hb.param 1 (by simp))).congr
        (fun x hx ↦ profile_direction_eq hT hb.smooth hx 1)
    · exact ((symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball (hb.normal 0)).mono
        (mul_le_of_le_one_left hG₀ hε₁)).congr (fun x hx ↦ profile_direction_eq hT hb.smooth hx 2)
    · exact ((symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball (hb.normal 1)).mono
        (mul_le_of_le_one_left hG₀ hε₁)).congr (fun x hx ↦ profile_direction_eq hT hb.smooth hx 3)
  have hDeriv (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : ProfilePoint) (hx : x ∈ S) :
      ‖iteratedFDerivWithin ℝ k (uncurry κ) S x‖ ≤ D*G := (profile_positive_jets n hS hG₀ hb.smooth hcoord k hk
    (by omega : k ≤ n+1) x hx).trans (mul_le_mul_of_nonneg_right (show _ ≤ D from le_max_right _ _) hG₀)
  obtain ⟨hExp,hVal⟩ := hProfile hT hR (by positivity) hAεG
    (one_le_mul_of_one_le_of_one_le hD hG) hΞ hb.smooth hRe' hDeriv
  have he : B*(D*G)^n ≤ C*G^n := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  exact ⟨hExp.mono he,hVal.mono he⟩

/-- The tube carrier remains uniformly bounded, and it has a uniform lower bound once the additive core cutoff has vanished. -/
theorem small_background_modulus {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {ε G R T : ℝ} {κ Ξ : Family ℝ} (hεG : ε*G ≤ 1) (hG : 0 ≤ ε*G)
    (hb : IsSmallBackground w 0 G ε (Icc 0 T) R κ Ξ)
    {v : ℝ × ℝ} {y : ℝ²} (hv : v ∈ univ ×ˢ Icc 0 T) (hy : y ∈ ball 0 R) :
    let U := Complex.exp (κ v y) * innerFactor w (Ξ v) y
    ‖U‖ ≤ 2*Real.exp 2 ∧ (2 ≤ ‖y‖ → w 2*Real.exp (-2) ≤ ‖U‖) := by
  let μ := κ v y + logPart w (Ξ v) y
  have hκ : |(κ v y).re| ≤ 1 := by
    have H := SymbolCalculus.symbol_bound hb.modulus hv hy le_rfl
    rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,SymbolCalculus.rescale_zero] at H
    change |(κ v y).re| ≤ ε*G * SymbolCalculus.scale y ^ (-1:ℝ) at H
    rw [Real.rpow_neg_one] at H
    exact H.trans ((mul_le_of_le_one_right hG
      (inv_le_one_of_one_le₀ (SymbolCalculus.one_le_scale y))).trans hεG)
  have hc : 0 ≤ coreCut y ∧ coreCut y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hlog : |(logPart w (Ξ v) y).re| ≤ 1 := by
    by_cases h : ‖y‖ ≤ 1
    · simp [logPart,coreCut_one h]
    · have hY : y ∈ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
        ⟨lt_of_not_ge h,mem_ball_zero_iff.mp hy⟩
      have hp := SymbolCalculus.symbol_bound hb.correction.amplitude hv hY le_rfl
      rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,SymbolCalculus.rescale_zero,Real.rpow_neg_one] at hp
      have hp' : |(GLSolvability.psi w (Ξ v) y).im| ≤ 1 :=
        hp.trans ((mul_le_of_le_one_right hG
          (inv_le_one_of_one_le₀ (SymbolCalculus.one_le_scale y))).trans hεG)
      have he : logPart w (Ξ v) y = ((1-coreCut y : ℝ) : ℂ) * Complex.I *
          GLSolvability.psi w (Ξ v) y := by
        unfold logPart GLSolvability.psi
        have hW := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (by linarith : 0 < ‖y‖))
        field_simp [hW,Complex.I_ne_zero]
      rw [he]
      have hRe : (((1-coreCut y : ℝ) : ℂ)*Complex.I*GLSolvability.psi w (Ξ v) y).re =
          -(1-coreCut y)*(GLSolvability.psi w (Ξ v) y).im := by
        simp [Complex.mul_re,Complex.mul_im]
        ring
      rw [hRe,abs_mul,abs_neg,abs_of_nonneg (by linarith [hc.2] : 0 ≤ 1-coreCut y)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hc.1])).trans hp'
  have hμ : |μ.re| ≤ 2 := (abs_add_le ..).trans (by linarith [hκ,hlog])
  have hCut : ‖(coreCut y : ℂ)*Ξ v y‖ ≤ 1 := by
    by_cases h : ‖y‖ < 2
    · have H := SymbolCalculus.symbol_bound hb.correction.core hv
        (mem_ball_zero_iff.mpr (h.trans (by norm_num))) le_rfl
      rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,SymbolCalculus.rescale_zero,Real.rpow_zero,mul_one] at H
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans (H.trans hεG)
    · simp [coreCut_zero (le_of_not_gt h)]
  have he (y) : ‖GLSolvability.vortex w y‖ ≤ 1 := vortex_norm_le_one hw y
  have hU :
      Complex.exp (κ v y) * innerFactor w (Ξ v) y =
        (GLSolvability.vortex w y + coreCut y * Ξ v y) * Complex.exp μ := by
    rw [innerFactor,show μ = κ v y + logPart w (Ξ v) y from rfl,Complex.exp_add]
    ring
  dsimp only
  rw [hU,norm_mul,Complex.norm_exp]
  constructor
  · exact mul_le_mul ((norm_add_le ..).trans (by linarith [he y,hCut]))
      (Real.exp_le_exp.mpr (le_abs_self μ.re |>.trans hμ)) (Real.exp_pos _).le (by norm_num)
  · intro h
    rw [coreCut_zero h,Complex.ofReal_zero,zero_mul,add_zero,hw.toGL.norm_vortex_eq (norm_pos_iff.mp (by linarith : 0 < ‖y‖))]
    exact mul_le_mul (hw.toGL.strictMonoOn.monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (norm_nonneg y)) h)
      (Real.exp_le_exp.mpr (by linarith [neg_abs_le μ.re,hμ])) (Real.exp_pos _).le ((hw.pos (by linarith : 0 < ‖y‖)).le)

end GPFilament.StageResidual
