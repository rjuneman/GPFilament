/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldFrameBounds
public import GPFilament.Approximation.InnerResidualLeadingTail
public import GPFilament.Approximation.InnerResidualDerivative
public import GPFilament.Approximation.InnerFieldGlobalSymbols

/-! # Jets of the planar curve defect -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.InnerField

open PhaseKernel WaveResidual SymbolCalculus LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem normalComponents_jetBound (n : ℕ) {S : Set P} {X e₁ e₂ : P → ℝ³}
    {B : ℝ} (hS : UniqueDiffOn ℝ S) (hX : JetBound n S X B)
    (h₁ : JetBound n S e₁ B) (h₂ : JetBound n S e₂ B) :
    let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
    let A : ℝ × ℝ →L[ℝ] ℝ² :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
        (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap
    JetBound n S (fun v ↦ (!₂[⟪X v,e₁ v⟫_ℝ,⟪X v,e₂ v⟫_ℝ] : ℝ²))
      (‖A‖*‖I‖*(2:ℝ)^n*B^2) := by
  dsimp only
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let A : ℝ × ℝ →L[ℝ] ℝ² :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
      (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap
  have H := (((hX.bilinear I h₁ hS).pair (hX.bilinear I h₂ hS) hS).clm A hS)
  refine (H.congr (fun v hv ↦ rfl)).mono ?_
  rw [max_self]
  change ‖A‖*(‖I‖*(2:ℝ)^n*B*B) ≤ ‖A‖*‖I‖*(2:ℝ)^n*B^2
  ring_nf
  rfl

theorem curveDefect_jetBound {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ}
    [Fact (0 < L)] (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³} {ε R₁ G : ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      IsBoundedFamily (n+4) M K X → 0 < ε → 8 ≤ R₁ → 1 ≤ G → |Real.log ε| ≤ G →
      JetBound n (univ ×ˢ K) (fun v ↦
        curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1)
        (B*G) := by
  obtain ⟨A,hA,hJet⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (n+4) M
  obtain ⟨J,hJ,hFrame⟩ := frame_bounds (P := P) (L := L) hm n M
  obtain ⟨E,hE⟩ := coreConstant_bounded hw
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let N : ℝ × ℝ →L[ℝ] ℝ² :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
      (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap
  let D := ‖N‖*‖I‖*(2:ℝ)^n*A^2
  let B := D+(max 0 E)*‖rotation‖*J+J
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K lam γ e₁ e₂ X ε R₁ G hK hKu hTube hX hε hR hG hLog
  let S : Set (ℝ × P) := univ ×ˢ K
  let k := frameCurvature lam γ e₁ e₂
  let b := frameDrift L ε lam γ e₁ e₂
  let vX (v : ℝ × P) := normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1 v.2)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hd {f : ℝ → P → ℝ³} (hf : IsBoundedFamily (n+4) M K f) :=
    (hJet hf).of_le_order (show n ≤ n+4 by omega)
  have hV : JetBound n S vX D := normalComponents_jetBound n hS (hd hX)
    (hd hTube.fst) (hd hTube.snd)
  obtain ⟨hk,hb⟩ := hFrame hK hKu hTube hε hG hLog
  let V : ℝ² →L[ℝ] ℝ² := (-|Real.log ε|) • ContinuousLinearMap.id ℝ ℝ²
  let U : ℝ² →L[ℝ] ℝ² := coreConstant w R₁ • rotation
  have hV' := hV.clm V hS
  have hk' := hk.clm U hS
  have hVU := (hV'.add hk' hS).add hb hS
  refine (hVU.congr ?_).mono ?_
  · intro v hv
    symm
    change (-|Real.log ε|) • vX v + coreConstant w R₁ • rotation (k v) + b v = _
    dsimp only [vX,k,b,frameDrift,curveDefect,frameCurvature]
    rw [show rotation (normalCurvature (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1) =
        rotPlane (normalCurvature (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1) from rfl,add_smul]
    abel
  · have hE' := (hE R₁ (by linarith)).trans (le_max_right 0 E)
    simp only [V,U,norm_smul,norm_neg,Real.norm_eq_abs,abs_abs,ContinuousLinearMap.norm_id,mul_one]
    calc
      _ ≤ G*D+((max 0 E)*‖rotation‖)*J*G+J*G := by
        refine add_le_add ?_ le_rfl
        exact add_le_add (mul_le_mul_of_nonneg_right hLog hD)
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE' (norm_nonneg _)) hJ).trans
            (le_mul_of_one_le_right (by positivity) hG))
      _ = _ := by unfold B; ring

theorem vortex_direction_family {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {R A : ℝ} {X : ℝ × P → ℝ²}, UniqueDiffOn ℝ K →
      JetBound n (univ ×ˢ K) X A →
      IsSymbol n (B*A) (-1) (univ ×ˢ K) (ball 0 R)
        (fun v y ↦ fderiv ℝ (vortex w) y (X v)) := by
  obtain ⟨C,hC,hW⟩ := vortex_family_symbol (P := P) hw (n+1)
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let B := 2*‖L‖*(2:ℝ)^n*C
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K R A X hK hX
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := ball (0:ℝ²) R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  have hProj (i : Fin 2) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa using (PiLp.norm_apply_le x i)
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  let N (i : Fin 2) := ContinuousLinearMap.apply ℝ ℂ (e i)
  have he (i : Fin 2) : ‖N i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    exact (f.le_opNorm _).trans_eq (by rw [EuclideanSpace.orthonormal_single.1 i,mul_one,one_mul])
  have h := (hW hK).fderiv_normal hS hV
  have H := Envelope.sum Finset.univ hS hV (fun (i : Fin 2) _ ↦
    Envelope.bilinear hS hV L
      (parameter_envelope hS hV ((hX.clm (EuclideanSpace.proj (𝕜 := ℝ) i) hS).mono
        (mul_le_of_le_one_left hX.nonneg (hProj i))))
      (Envelope.ofSymbol ((SymbolCalculus.linear (N i) hS hV h).mono le_rfl
        (mul_le_of_le_one_left hC (he i)))))
  refine Envelope.toSymbol ((H.congr (by
    intro z hz
    change ∑ i : Fin 2, X z.1 i • fderiv ℝ (GLSolvability.vortex w) z.2 (e i) =
      fderiv ℝ (vortex w) z.2 (X z.1)
    rw [vortex_eq,TubeOperator.fderiv_coordinates])).mono ?_)
  intro y hy
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,zero_sub]
  unfold B
  ring_nf
  rfl

end GPFilament.InnerField
