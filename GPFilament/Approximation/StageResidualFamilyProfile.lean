/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualProfile
public import GPFilament.Approximation.StageResidualFamilyTransfer

/-! # Joint tube-profile and exponent bounds -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap GLSolvability
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel ProfileUpdate
open StageResidual (exponent_jet symbol_jet)
open SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
local notation "ProfilePoint" => (ℝ × Q) × ℝ²

/-- Smooth assembly of the inner profile. The unrestricted axis phase disappears from the estimates. -/
theorem profile_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {R A D : ℝ} {K : Set Q} {κ Ξ : (ℝ × Q) → ℝ² → ℂ},
      UniqueDiffOn ℝ K → 5 ≤ R → 0 ≤ A → A ≤ 1 → 1 ≤ D →
      let S : Set ProfilePoint := (univ ×ˢ K) ×ˢ ball 0 R
      IsSymbol n A 0 (univ ×ˢ K) (ball 0 R) Ξ →
      ContDiffOn ℝ ∞ (uncurry κ) S →
      (∀ q ∈ S, |(κ q.1 q.2).re| ≤ B) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k (uncurry κ) S q‖ ≤ D) →
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2 + logPart w (Ξ q.1) q.2))
        (C * D^n) ∧
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2)
        (C * D^n) := by
  obtain ⟨V,hV,hVortex⟩ := InnerField.vortex_family_symbol (P := Q) hw n
  obtain ⟨J,hJ,hCorrection⟩ := InnerField.correction_parts_symbol (P := Q) hw n
  obtain ⟨E,hE,hExp⟩ := exponent_jet (E := ProfilePoint) n (show 0 ≤ B+J by positivity)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let C₀ := E*(1+J)^n
  let C₁ := ‖L‖*(2:ℝ)^n*(V+J)*C₀
  refine ⟨max C₀ C₁,(by positivity : 0 ≤ C₀).trans (le_max_left _ _),?_⟩
  intro R A D K κ Ξ hK hR hA hA₁ hD S hΞ hκ hRe hDeriv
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

private theorem profile_direction_eq {K : Set Q} (hK : UniqueDiffOn ℝ K) {R : ℝ}
    {f : Family Q} (hf : ContDiffOn ℝ ∞ (uncurry f) ((univ ×ˢ K) ×ˢ ball 0 R))
    {q : ProfilePoint} (hq : q ∈ (univ ×ˢ K) ×ˢ ball 0 R) (u : ProfilePoint) :
    fderivWithin ℝ (uncurry f) ((univ ×ˢ K) ×ˢ ball 0 R) q u =
      u.1.1 • alongDeriv f q.1 q.2 + paramDeriv K u.1.2 f q.1 q.2 +
        (u.2 0 • normalDeriv 0 f q.1 q.2 + u.2 1 • normalDeriv 1 f q.1 q.2) := by
  let S : Set ProfilePoint := (univ ×ˢ K) ×ˢ ball (0:ℝ²) R
  let K' : Set (ℝ × Q) := univ ×ˢ K
  let U := ball (0:ℝ²) R
  have hK' : UniqueDiffOn ℝ K' := uniqueDiffOn_univ.prod hK
  have hU : IsOpen U := isOpen_ball
  let D := fderivWithin ℝ (uncurry f) S q
  have hd := (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have h₁ (x : ℝ × Q) : D (x,0) = SymbolCalculus.paramOp K' x f q.1 q.2 := by
    let A : (ℝ × Q) →ᴬ[ℝ] ProfilePoint := freezeRight q.2
    have hm : MapsTo A K' S := fun p hp ↦ ⟨hp,hq.2⟩
    exact (congrArg (fun L : (ℝ × Q) →L[ℝ] ℂ ↦ L x)
      ((hd.comp q.1 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hK' q.1 hq.1))).symm
  have h₂ (x : ℝ²) : D (0,x) = fderiv ℝ (f q.1) q.2 x := by
    let A : ℝ² →ᴬ[ℝ] ProfilePoint := freezeLeft q.1
    have hm : MapsTo A U S := fun p hp ↦ ⟨hq.1,hp⟩
    have H := (hd.comp q.2 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
      (hU.uniqueDiffWithinAt hq.2)
    rw [fderivWithin_of_isOpen hU hq.2] at H
    exact (congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L x) H).symm
  have h₃ : u.2 = u.2 0 • EuclideanSpace.single 0 1 + u.2 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  change D u = _
  calc
    D u = D (u.1.1 • (((1:ℝ),0),0) + (((0:ℝ),u.1.2),0)) + D (0,u.2) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    _ = _ := by
      rw [map_add,map_smul,h₁,h₁,h₂,
        ← along_eq_paramOp hK hU hf hq.1 hq.2,
        ← time_eq_paramOp hK hU hf hq.1 hq.2]
      conv_lhs => rw [h₃, map_add, map_smul, map_smul]
      rfl

theorem small_background_family_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε G R : ℝ} {K : Set Q} {κ Ξ : Family Q}, UniqueDiffOn ℝ K →
      0 < ε → ε ≤ 1 → 5 ≤ R → 1 ≤ G → ε*(C*G) ≤ 1 →
      IsSmallBackground w n G ε K R κ Ξ →
      let S : Set ProfilePoint := (univ ×ˢ K) ×ˢ ball 0 R
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2 + logPart w (Ξ q.1) q.2)) (C*G^n) ∧
      JetBound n S (fun q ↦ Complex.exp (κ q.1 q.2) * innerFactor w (Ξ q.1) q.2) (C*G^n) := by
  obtain ⟨A,hA,hField⟩ := InnerField.complex_field_symbol (P := Q) hw n
  obtain ⟨B,hB,hProfile⟩ := profile_jet (Q := Q) hw n (show (0:ℝ) ≤ 1 by norm_num)
  let C := 1+A+B*4^n
  have hBG : 0 ≤ B*4^n := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro ε G R K κ Ξ hK hε hε₁ hR hG hGate hb S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  have hG₀ : 0 ≤ G := one_pos.le.trans hG
  have hεG : ε*G ≤ 1 := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG₀ hC) hε.le).trans hGate
  have hAεG : A*(ε*G) ≤ 1 := by
    have he : A ≤ C := by dsimp [C]; linarith
    have H := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hG₀) hε.le).trans hGate
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H
  have hΞ := hField hK hR (by positivity : 0 ≤ ε*G) hb.correction
  have hRe := symbol_jet (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
    (uniqueDiffOn_univ.prod hK) isOpen_ball hb.modulus
  have hRe' (x : ProfilePoint) (hx : x ∈ S) : |(κ x.1 x.2).re| ≤ 1 := by
    have H := hRe.bound 0 (Nat.zero_le _) x hx
    rw [norm_iteratedFDerivWithin_zero] at H
    exact H.trans hεG
  have hD : JetBound n S (fderivWithin ℝ (uncurry κ) S) (4*G) := by
    apply operator_jet_of_unit hS (by positivity) (hb.smooth.fderivWithin hS (by simp))
    intro u hu
    have hu₀ : ‖u.1.1‖ ≤ 1 := (norm_fst_le u.1).trans ((norm_fst_le u).trans hu)
    have hu₁ : ‖u.1.2‖ ≤ 1 := (norm_snd_le u.1).trans ((norm_fst_le u).trans hu)
    have hu₂ (i : Fin 2) : ‖u.2 i‖ ≤ 1 :=
      (PiLp.norm_apply_le u.2 i).trans ((norm_snd_le u).trans hu)
    let L (a : ℝ) := a • ContinuousLinearMap.id ℝ ℂ
    have hL (a : ℝ) (ha : ‖a‖ ≤ 1) : ‖L a‖ ≤ 1 := by
      unfold L
      exact ((norm_smul_le a (ContinuousLinearMap.id ℝ ℂ)).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)).trans ha
    have h₀ := symbol_jet le_rfl hG₀ (uniqueDiffOn_univ.prod hK) isOpen_ball hb.along
    have h₀' := (h₀.clm (L u.1.1) hS).mono (mul_le_of_le_one_left hG₀ (hL _ hu₀))
    have h₁ := symbol_jet le_rfl hG₀ (uniqueDiffOn_univ.prod hK) isOpen_ball (hb.param u.1.2 hu₁)
    have h₂ (i : Fin 2) :=
      (symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball (hb.normal i)).mono
        (mul_le_of_le_one_left hG₀ hε₁)
    have h₂' (i : Fin 2) := ((h₂ i).clm (L (u.2 i)) hS).mono (mul_le_of_le_one_left hG₀ (hL _ (hu₂ i)))
    exact (((h₀'.add h₁ hS).add ((h₂' 0).add (h₂' 1) hS) hS).mono (by linarith)).congr
      (fun z hz ↦ profile_direction_eq hK hb.smooth hz u)
  have hDeriv (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : ProfilePoint) (hx : x ∈ S) :
      ‖iteratedFDerivWithin ℝ k (uncurry κ) S x‖ ≤ 4*G := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hx]
    exact hD.bound j (by omega) x hx
  obtain ⟨hExp,hVal⟩ := hProfile hK hR (by positivity) hAεG
    (by linarith : 1 ≤ 4*G) hΞ hb.smooth hRe' hDeriv
  have he : B*(4*G)^n ≤ C*G^n := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  exact ⟨hExp.mono he,hVal.mono he⟩

/-- The tube residual has an amplitude of order zero. One factor of the tube radius converts it to the complex profile bound. -/
theorem family_residual_symbol_jet {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {R B : ℝ} {K : Set Q} {f : (ℝ × Q) → ℝ² → ℂ},
      UniqueDiffOn ℝ K → 5 ≤ R → 0 ≤ B →
      IsFieldSymbol w n B (-1) 0 (univ ×ˢ K) R f →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 R) (uncurry f) (C*(B*(1+R))) := by
  obtain ⟨C,hC,hField⟩ := InnerField.complex_field_symbol (P := Q) hw n
  refine ⟨C,hC,?_⟩
  intro R B K f hK hR hB hf
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hdisc : V ⊆ ball (0:ℝ²) R := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  have hR₀ : 0 ≤ R := by linarith
  have hBR : B ≤ B*(1+R) := le_mul_of_one_le_right hB (le_add_of_nonneg_right hR₀)
  have hphase := hf.phase.weaken (p' := 0) hB hR₀ hdisc
  have hamp := hf.amplitude.weaken (p' := -1) hB hR₀ hdisc
  have h : IsFieldSymbol w n (B*(1+R)) 0 (-1) (univ ×ˢ K) R f := by
    refine ⟨hf.core.mono le_rfl hBR,?_,?_⟩
    · have hphase₀ : IsSymbol n B 0 (univ ×ˢ K) V
        (fun v y ↦ (GLSolvability.psi w (f v) y).re) := by
        simpa only [sub_zero,max_eq_right (by norm_num : (-1:ℝ) ≤ 0),Real.rpow_zero,mul_one] using hphase
      exact hphase₀.mono le_rfl hBR
    · simpa only [zero_sub,neg_neg,max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one] using hamp
  exact symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball
    (hField hK hR (by positivity) h)

end GPFilament.StageResidualFamily

end
