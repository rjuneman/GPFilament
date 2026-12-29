/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Update
import GPFilament.Approximation.DressedResidualAssembly

/-! # The stage residual after an exponent and profile update -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open SymbolCalculus ProfileUpdate DressedResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1200000 in
/-- A7: the residual in the tube after an outer factor `e^μ` and a further correction `Θ` of size `ε²`. The change is the planar operator of `Θ`, up to terms of size `ε²`. These depend on the
parameters with the same bounds, so along a path of curves of length `A` they change by `ε² A` only. -/
theorem dressed_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R : ℝ} {𝒯 : TubeCoefficients P} {κ Ξ μ Θ : ℝ × P → ℝ² → ℂ},
      IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → IsSmallOperator m' G ε K R 𝒯 → IsSmallBackground w m' G ε K R κ Ξ → ContDiffOn ℝ ∞ (uncurry μ) ((univ ×ˢ K) ×ˢ Metric.ball 0 R) →
      IsSymbol m' (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (fun v y ↦ (μ v y).re) → (∀ j, IsSymbol m' (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (normalDeriv j μ)) →
      IsSymbol m' (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (alongDeriv μ) → (∀ u, ‖u‖ ≤ 1 → IsSymbol m' (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (paramDeriv K u μ)) →
      IsFieldSymbol w m' (ε ^ 2 * G) 0 0 (univ ×ˢ K) R Θ →
      IsFieldSymbol w m (C * G ^ q * ε ^ 2) (-1) 0 (univ ×ˢ K) R (fun v y ↦
        stageResidual w 𝒯 K (fun v y ↦ κ v y + μ v y) (fun v y ↦ Ξ v y + Θ v y) v y - stageResidual w 𝒯 K κ Ξ v y - GLSolvability.linearizedOp w (Θ v) y) := by
  obtain ⟨Ce,hCe,hexp⟩ := exp_bound hw m
  obtain ⟨n,q,Cf,hupdate⟩ := profile_update hw 0 0 0 0 m
  let N := max n (m+1)
  let Q := max 6 (2*q+2)
  let C := 2 + Ce + max Cf 0 * (2:ℝ)^q
  have hC : 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ max Cf 0 * (2:ℝ)^q by positivity]
  refine ⟨N,Q,C,?_⟩
  intro P _ _ K G ε R T κ Ξ μ Θ hscale hsmall hop hbg hμ hr hn hs ht hΘ
  let G' := 2*G^2
  have hG := hscale.scales.1
  have hε := hscale.scales.2.1
  have hGG : G ≤ G' := by
    have H := le_self_pow₀ hG (by decide : 2 ≠ 0)
    dsimp [G']; linarith
  have hG' : 1 ≤ G' := hG.trans hGG
  have hε' : ε*G' ≤ 1 := by
    calc
      _ = 2*G^2*ε := by dsimp [G']; ring
      _ ≤ C*G^Q*ε := mul_le_mul_of_nonneg_right
        (mul_le_mul hC (pow_le_pow_right₀ hG (show 2 ≤ Q from (by decide : 2 ≤ 6).trans (le_max_left _ _)))
          (by positivity) (by linarith)) hε.le
      _ ≤ 1 := hsmall
  have hsc' : IsStageScale G' ε R K := by
    have H := hscale.scales
    have hεR : 0 ≤ ε*R := mul_nonneg hε.le (by linarith [H.2.2.2.1])
    refine ⟨hscale.convex,hscale.unique,hG',hε,hε',H.2.2.2.1,H.2.2.2.2.1.trans hGG,?_,H.2.2.2.2.2.2.trans hGG⟩
    exact H.2.2.2.2.2.1.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hGG hεR)
  have hε₁ : ε ≤ 1 := (le_mul_of_one_le_right hε.le hG).trans hscale.scales.2.2.1
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hscale.unique
  have hnN : n ≤ N := le_max_left _ _
  have hmN : m+1 ≤ N := le_max_right _ _
  let S := (univ : Set ℝ) ×ˢ K
  let D := ball (0:ℝ²) R
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVD : V ⊆ D := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  have hR : 0 ≤ R := by linarith [hscale.scales.2.2.2.1]
  have hεGR : ε^2*G*(1+R) ≤ ε*G^2 := by
    have H := mul_le_mul_of_nonneg_left hscale.scales.2.2.2.2.1 (mul_nonneg hε.le (zero_le_one.trans hG))
    nlinarith
  have hNormal : ε*G + ε^2*G ≤ ε*G' := by
    have H := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hε.le (zero_le_one.trans hG))
    have hGG' := mul_le_mul_of_nonneg_left (le_self_pow₀ hG (by decide : 2 ≠ 0)) hε.le
    dsimp [G']
    nlinarith
  have hParam : G + ε*G ≤ G' := by
    have H := mul_le_mul_of_nonneg_right hε₁ (zero_le_one.trans hG)
    dsimp [G']
    nlinarith [le_self_pow₀ hG (by decide : 2 ≠ 0)]
  have hop' : IsSmallOperator n G' ε K R T :=
    ⟨hop.time,hop.along.mono hnN (mul_le_mul_of_nonneg_left hGG (sq_nonneg _)),
      fun j ↦ (hop.mixed j).mono hnN (mul_le_mul_of_nonneg_left hGG (sq_nonneg _)),
      fun j k ↦ (hop.normal j k).mono hnN (mul_le_mul_of_nonneg_left hGG (sq_nonneg _)),
      fun j ↦ (hop.params j).mono hnN (mul_le_mul_of_nonneg_left hGG (sq_nonneg _)),
      fun j ↦ (hop.drift j).mono hnN (mul_le_mul_of_nonneg_left hGG hε.le)⟩
  have hwμ : Smooth K D (κ+μ) := hbg.smooth.add hμ
  have hmod : IsSymbol n (ε*G') (-1) S D (fun v y ↦ ((κ+μ) v y).re) := by
    have H := hr.weaken (p' := -1) (by positivity) hR (subset_rfl : D ⊆ ball 0 R)
    have H := H.mono hnN (show ε^2*G*(1+R)^max ((0:ℝ)-(-1)) 0 ≤ ε*G^2 by
      simpa only [sub_neg_eq_add,zero_add,max_eq_left zero_le_one,Real.rpow_one] using hεGR)
    have H := (hbg.modulus.mono hnN le_rfl).add hS isOpen_ball H
    have hle : ε*G + ε*G^2 ≤ ε*G' := by
      have hh := mul_le_mul_of_nonneg_left (le_self_pow₀ hG (by decide : 2 ≠ 0)) hε.le
      dsimp [G']
      nlinarith
    exact symbol_congr (H.mono le_rfl hle) (fun z hz ↦ (Complex.add_re _ _).symm)
  have hbg' : IsSmallBackground w n G' ε K R (κ+μ) Ξ := by
    refine ⟨hwμ,hmod,?_,?_,?_,?_⟩
    · intro j
      refine symbol_congr (((hbg.normal j).mono hnN le_rfl).add hS isOpen_ball
        ((hn j).mono hnN le_rfl) |>.mono le_rfl hNormal) (fun z hz ↦ ?_)
      exact (D_add hscale.unique isOpen_ball hbg.smooth hμ hz.1 hz.2 T.τ (.normal j)).symm
    · refine symbol_congr ((hbg.along.mono hnN le_rfl).add hS isOpen_ball
        (hs.mono hnN le_rfl) |>.mono le_rfl hParam) (fun z hz ↦ ?_)
      exact (D_add hscale.unique isOpen_ball hbg.smooth hμ hz.1 hz.2 T.τ .along).symm
    · intro u hu
      refine symbol_congr (((hbg.param u hu).mono hnN le_rfl).add hS isOpen_ball
        ((ht u hu).mono hnN le_rfl) |>.mono le_rfl hParam) (fun z hz ↦ ?_)
      exact (D_add hscale.unique isOpen_ball hbg.smooth hμ hz.1 hz.2 u .time).symm
    · exact ⟨hbg.correction.core.mono hnN (mul_le_mul_of_nonneg_left hGG hε.le),
        hbg.correction.phase.mono hnN (mul_le_mul_of_nonneg_left hGG hε.le),
        hbg.correction.amplitude.mono hnN (mul_le_mul_of_nonneg_left hGG hε.le)⟩
  have hΘ₀ : IsFieldSymbol w n (ε^2*G) 0 0 S R Θ :=
    ⟨hΘ.core.mono hnN le_rfl,hΘ.phase.mono hnN le_rfl,hΘ.amplitude.mono hnN le_rfl⟩
  have hΘ' : IsFieldSymbol w n (ε*G') 0 (-1) S R Θ :=
    ⟨hΘ₀.core.mono le_rfl ((le_add_of_nonneg_left (mul_nonneg hε.le (zero_le_one.trans hG))).trans hNormal),
      hΘ₀.phase.mono le_rfl ((le_add_of_nonneg_left (mul_nonneg hε.le (zero_le_one.trans hG))).trans hNormal),
      (hΘ₀.amplitude.weaken (p' := -1) (by positivity) hR hVD).mono le_rfl (by
        simp only [sub_neg_eq_add,zero_add,max_eq_left zero_le_one,Real.rpow_one]
        exact hεGR.trans (by
          dsimp [G']
          nlinarith [show 0 ≤ ε * G^2 by positivity]))⟩
  have hf := hupdate hsc' hop' hbg' (by positivity : 0 ≤ ε^2*G) hΘ' hΘ₀
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl⟩)
  let d : Input := ⟨P,K,G,ε,R,0,T,κ,Ξ,μ,hscale,le_rfl⟩
  have zero_sym {p : ℝ} {D : Set ℝ²} {B : ℝ} (hB : 0 ≤ B) :
      IsSymbol (m+1) B p S D (fun _ _ ↦ (0:ℂ)) := by
    refine ⟨contDiffOn_const,fun v hv y hy j hj ↦ ?_⟩
    by_cases h : j = 0
    · subst j
      simpa only [norm_iteratedFDerivWithin_zero,norm_zero,scale] using
        mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le p)
    · rw [iteratedFDerivWithin_const_of_ne h,Pi.zero_apply,norm_zero]
      exact mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le p)
  have zero_real {p : ℝ} {D : Set ℝ²} {B : ℝ} (hB : 0 ≤ B) :
      IsSymbol (m+1) B p S D (fun _ _ ↦ (0:ℝ)) := by
    refine ⟨contDiffOn_const,fun v hv y hy j hj ↦ ?_⟩
    by_cases h : j = 0
    · subst j
      simpa only [norm_iteratedFDerivWithin_zero,norm_zero,scale] using
        mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le p)
    · rw [iteratedFDerivWithin_const_of_ne h,Pi.zero_apply,norm_zero]
      exact mul_nonneg hB (Real.rpow_nonneg (scale_pos y).le p)
  have hz (B a b : ℝ) (hB : 0 ≤ B) : IsFieldSymbol w (m+1) B a b S R 0 := by
    refine ⟨zero_sym hB,?_,?_⟩
    · simpa [GLSolvability.psi] using (zero_real (p := a) (D := V) hB)
    · simpa [GLSolvability.psi] using (zero_real (p := b) (D := V) hB)
  have hd : Valid w (m+1) d :=
    ⟨⟨⟨hop.time,hop.along.mono hmN le_rfl,fun j ↦ (hop.mixed j).mono hmN le_rfl,
        fun j k ↦ (hop.normal j k).mono hmN le_rfl,fun j ↦ (hop.params j).mono hmN le_rfl,
        fun j ↦ (hop.drift j).mono hmN le_rfl⟩,
      ⟨hbg.smooth,hbg.modulus.mono hmN le_rfl,fun j ↦ (hbg.normal j).mono hmN le_rfl,
        hbg.along.mono hmN le_rfl,fun u hu ↦ (hbg.param u hu).mono hmN le_rfl,
        ⟨hbg.correction.core.mono hmN le_rfl,hbg.correction.phase.mono hmN le_rfl,
          hbg.correction.amplitude.mono hmN le_rfl⟩⟩,
      hz (ε*G) 0 (-1) (mul_nonneg hε.le (zero_le_one.trans hG)),hz 0 0 0 le_rfl⟩,
      hμ,hr.mono hmN le_rfl,fun j ↦ (hn j).mono hmN le_rfl,hs.mono hmN le_rfl,
      fun u hu ↦ (ht u hu).mono hmN le_rfl⟩
  have he := hexp d hd
  let Bf := max Cf 0 * (2:ℝ)^q * G^(2*q+2) * ε^2
  have hscaleF : Cf * G'^q * ε * (ε^2*G) * (1+R) ≤ Bf := by
    have hq : G'^q = (2:ℝ)^q * G^(2*q) := by dsimp [G']; rw [mul_pow, pow_mul]
    rw [hq]
    calc
      _ ≤ max Cf 0 * ((2:ℝ)^q * G^(2*q) * ε * (ε^2*G) * (1+R)) := by
        rw [show Cf * ((2:ℝ)^q * G^(2*q)) * ε * (ε^2*G) * (1+R) =
          Cf * ((2:ℝ)^q * G^(2*q) * ε * (ε^2*G) * (1+R)) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = (max Cf 0 * (2:ℝ)^q * G^(2*q+1) * ε^2) * (ε*(1+R)) := by rw [pow_add,pow_one]; ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left hscale.scales.2.2.2.2.1
          (show 0 ≤ max Cf 0 * (2:ℝ)^q * G^(2*q+1) * ε^2 by positivity)
        exact H.trans_eq (by dsimp [Bf]; rw [show 2*q+2 = (2*q+1)+1 by omega,pow_succ]; ring)
  have hscaleF' : Cf * G'^q * ε * (ε^2*G) ≤ Bf := by
    by_cases h : 0 ≤ Cf
    · exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans hscaleF
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)) hε.le) (by positivity)).trans (by positivity)
  have hBf : 0 ≤ max Cf 0 * (2:ℝ)^q := by positivity
  have hSum : Ce*target d + Bf ≤ C*G^Q*ε^2 := by
    change Ce*(ε^2*G^6) + Bf ≤ _
    have H₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hG (le_max_left 6 (2*q+2))) hCe) (sq_nonneg ε)
    have H₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hG (le_max_right 6 (2*q+2))) hBf) (sq_nonneg ε)
    have H := add_le_add H₁ H₂
    dsimp [Bf]
    rw [show Ce*(ε^2*G^6) = Ce*G^6*ε^2 by ring]
    exact H.trans (by dsimp [C]; nlinarith [show 0 ≤ G^Q*ε^2 by positivity])
  let B₀ := max Cf 0 * G'^q * ε * (ε^2*G)
  have hf' := hf.phase.mono le_rfl (show Cf * G'^q * ε * (ε^2*G) ≤ B₀ from
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hε.le) (by positivity))
  have H := hf'.weaken (p' := -1) (show 0 ≤ B₀ by positivity) hR hVD
  have hB₀ : B₀ * (1+R)^max ((0:ℝ)-(-1)) 0 ≤ Bf := by
    simp only [sub_neg_eq_add,zero_add,max_eq_left zero_le_one,Real.rpow_one]
    dsimp [B₀,Bf,G']
    rw [mul_pow,← pow_mul]
    have H := mul_le_mul_of_nonneg_left hscale.scales.2.2.2.2.1
      (show 0 ≤ max Cf 0 * (2:ℝ)^q * G^(2*q+1) * ε^2 by positivity)
    rw [show 2*q+2 = (2*q+1)+1 by omega,pow_succ G (2*q+1)]
    rw [pow_succ G (2*q)] at H
    rw [pow_succ G (2*q)]
    convert H using 1 <;> ring
  have hfp := H.mono le_rfl hB₀
  let f (v : ℝ × P) (y : ℝ²) := stageResidual w T K (κ+μ) (fun v y ↦ Ξ v y + Θ v y) v y -
    stageResidual w T K (κ+μ) Ξ v y - GLSolvability.linearizedOp w (Θ v) y
  let g (v : ℝ × P) (y : ℝ²) := stageResidual w T K (fun v y ↦ κ v y + μ v y)
    (fun v y ↦ Ξ v y + Θ v y) v y - stageResidual w T K κ Ξ v y - GLSolvability.linearizedOp w (Θ v) y
  have heq (v : ℝ × P) (y : ℝ²) : changeExponent w d v y + f v y = g v y := by
    change (stageResidual w T K (κ+μ) Ξ v y - stageResidual w T K κ Ξ v y) +
      (stageResidual w T K (κ+μ) (fun v y ↦ Ξ v y + Θ v y) v y - stageResidual w T K (κ+μ) Ξ v y -
        GLSolvability.linearizedOp w (Θ v) y) =
      stageResidual w T K (κ+μ) (fun v y ↦ Ξ v y + Θ v y) v y - stageResidual w T K κ Ξ v y -
        GLSolvability.linearizedOp w (Θ v) y
    ring
  change IsFieldSymbol w m (C*G^Q*ε^2) (-1) 0 S R g
  refine ⟨?_,?_,?_⟩
  · have H := (he.core.add hS isOpen_ball (hf.core.mono le_rfl hscaleF')).mono le_rfl hSum
    exact symbol_congr H (fun z hz ↦ heq z.1 z.2)
  · have H := (he.phase.add hS hV hfp).mono le_rfl hSum
    refine symbol_congr H (fun z hz ↦ ?_)
    let W := Complex.I * GLSolvability.vortex w z.2
    change (changeExponent w d z.1 z.2 / W).re + (f z.1 z.2 / W).re = (g z.1 z.2 / W).re
    rw [← Complex.add_re,← add_div,heq]
  · have H := (he.amplitude.add hS hV (hf.amplitude.mono le_rfl hscaleF')).mono le_rfl hSum
    refine symbol_congr H (fun z hz ↦ ?_)
    let W := Complex.I * GLSolvability.vortex w z.2
    change (changeExponent w d z.1 z.2 / W).im + (f z.1 z.2 / W).im = (g z.1 z.2 / W).im
    rw [← Complex.add_im,← add_div,heq]

end GPFilament

end
