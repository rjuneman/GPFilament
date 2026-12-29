/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldBackground
public import GPFilament.Inner.PhaseRate

/-! # The rate of the axis phase from the relative phase at a fixed normal point -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem symbol_fixed_normal {S : Set P} {D : Set ℝ²} {A p : ℝ} {n : ℕ}
    {f : P → ℝ² → F} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (hA : 0 ≤ A)
    (hf : IsSymbol n A p S D f) {y : ℝ²} (hy : y ∈ D) :
    JetBound n S (f · y) (A * scale y ^ p) := by
  refine ⟨mul_nonneg hA (by positivity [scale_pos y]),?_ ,?_⟩
  · exact hf.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ show (z,y) ∈ S ×ˢ D from ⟨hz,hy⟩)
  · intro j hj v hv
    have H := mixed_bound (j := j) (k := 0) hS hD hf (by omega) hv hy
    simp_rw [iteratedFDeriv_zero_eq_comp] at H
    let L := (continuousMultilinearCurryFin0 ℝ ℝ² F).symm
    change ‖iteratedFDerivWithin ℝ j (L ∘ (f · y)) S v‖ ≤ _ at H
    rw [L.norm_iteratedFDerivWithin_comp_left _ hS hv] at H
    simpa [scale] using H

theorem physical_axis_rate {K : Set P} {ρ R ε G a A C : ℝ} {n : ℕ}
    {u : P} (hu : ‖u‖ ≤ 1) (hK : UniqueDiffOn ℝ K)
    (hε : 0 < ε) (hR : 20 ≤ R) (hρ : ε*R ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hlog : |Real.log ε| ≤ G) (hG : 1 ≤ G) (ha : 0 < a) (hεa : ε*a⁻¹ ≤ 4)
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ} {H : ℝ × P → ℝ² → ℝ}
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ K))
    (hH : IsSymbol (n+1) (ε*A*G) 1 (univ ×ˢ K) (ball 0 R) H)
    (hA : 0 ≤ A)
    (he : ∀ s v, v ∈ K → ∀ y : ℝ², 2 ≤ ‖y‖ → ‖y‖ < R →
      Φ s v (ε • y) = β s v + H (s,v) y)
    (hRate : IsTubeSymbol n C ρ 0 1 K
      (fun s v z ↦ a⁻¹ * fderivWithin ℝ (Φ s · z) K v u)) :
    JetBound n (univ ×ˢ K) (fun v ↦ a⁻¹ * fderivWithin ℝ (β v.1) K v.2 u)
      (((6:ℝ)^n*max 0 C*3 + 12*A)*G) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  let y₀ : ℝ² := EuclideanSpace.single 0 2
  have hn : ‖y₀‖ = 2 := by simp [y₀,EuclideanSpace.single,PiLp.norm_single]
  have hs₀ : scale y₀ = 3 := by unfold scale; rw [hn]; norm_num
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hy₀ : y₀ ∈ V := ⟨by rw [hn]; norm_num,by rw [hn]; linarith⟩
  have hy₀' : y₀ ∈ ball 0 R := mem_ball_zero_iff.mpr hy₀.2
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hθ (y : ℝ²) (hy : y ∈ V) : ε*‖y‖ < ρ :=
    (mul_lt_mul_of_pos_left hy.2 hε).trans_le hρ
  let f (v : ℝ × P) (y : ℝ²) := a⁻¹ * fderivWithin ℝ (Φ v.1 · (ε • y)) K v.2 u
  let B := (6:ℝ)^n*max 0 C*3
  have hB : 0 ≤ B := by unfold B; positivity
  have HF : IsSymbol n (B*G) 0 S V f := Envelope.toSymbol
    ((scaled_tube_envelope (D := V) hK hV hε
      (fun y hy ↦ (by norm_num : (1:ℝ)/2 ≤ 1).trans hy.1.le) hθ hRate).mono (by
        intro y hy
        have hY := scaled_log_bound hε hG hlog ((by norm_num : (1:ℝ)/2 ≤ 1).trans hy.1.le)
          ((hθ y hy).le.trans hρ₁)
        rw [Real.rpow_zero,mul_one,norm_smul,Real.norm_of_nonneg hε.le,zpow_zero,mul_one,pow_one]
        calc
          _ ≤ (6:ℝ)^n*(max 0 C*(3*G)) := by gcongr; exact le_max_right _ _
          _ = _ := by unfold B; ring))
  have JF := symbol_fixed_normal hS hV (mul_nonneg hB (by linarith)) HF hy₀
  let U : ℝ × P := (0,u)
  let E := ContinuousLinearMap.apply ℝ ℝ U
  have hE : ‖E‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    have hU : ‖U‖ ≤ 1 := by simpa [U,Prod.norm_def] using hu
    exact (T.le_opNorm U).trans ((mul_le_mul_of_nonneg_left hU (norm_nonneg _)).trans_eq (by ring))
  have HD := ((SymbolCalculus.linear E hS isOpen_ball (hH.fderiv_param hS isOpen_ball)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) hE))
  have JD := symbol_fixed_normal hS isOpen_ball (show 0 ≤ ε*A*G by positivity) HD hy₀'
  let K' : ℝ →L[ℝ] ℝ := a⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hK' : ‖K'‖ = a⁻¹ := by simp [K',norm_smul,Real.norm_eq_abs,ha.le]
  have JF' := (JF.mono (show B*G*scale y₀^0 ≤ B*G by simp))
  have JD' := ((JD.clm K' hS).mono (show ‖K'‖*(ε*A*G*scale y₀^1) ≤ 12*A*G from by
    rw [hK',Real.rpow_one,hs₀]
    calc
      _ = (ε*a⁻¹)*(3*A*G) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hεa (show 0 ≤ 3*A*G by positivity)).trans_eq (by ring)))
  have JD'' := JD'.clm (-(ContinuousLinearMap.id ℝ ℝ)) hS
  have hSum := JF'.add JD'' hS
  refine (hSum.congr ?_).mono ?_
  · intro v hv
    have Hs := hH.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ show (q,y₀) ∈ S ×ˢ ball 0 R from ⟨hq,hy₀'⟩)
    let L := ContinuousLinearMap.inr ℝ ℝ P
    let g (q : P) := (v.1,q)
    have hg : HasFDerivAt g L v.2 := (L.hasFDerivAt.const_add (v.1,0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun q ↦ by change (v.1,q) = (v.1,0)+(0,q); simp))
    have hm : MapsTo g K S := fun q hq ↦ ⟨mem_univ _,hq⟩
    have hd := ((Hs.differentiableOn (by simp)) v hv).hasFDerivWithinAt.comp v.2 hg.hasFDerivWithinAt hm
    have hβ' := ((hβ.differentiableOn (by simp)) v hv).hasFDerivWithinAt.comp v.2 hg.hasFDerivWithinAt hm
    have hF : EqOn (Φ v.1 · (ε • y₀)) (fun q ↦ β v.1 q + H (v.1,q) y₀) K :=
      fun q hq ↦ he v.1 q hq y₀ hn.ge (mem_ball_zero_iff.mp hy₀')
    have hD₂ := ((hβ'.add hd).fderivWithin (hK v.2 hv.2))
    have hD₃ := hβ'.fderivWithin (hK v.2 hv.2)
    change fderivWithin ℝ (fun q ↦ β v.1 q + H (v.1,q) y₀) K v.2 = _ at hD₂
    change fderivWithin ℝ (β v.1) K v.2 = _ at hD₃
    change a⁻¹ * fderivWithin ℝ (β v.1) K v.2 u =
      f v y₀ + -(a⁻¹ * fderivWithin ℝ (H · y₀) S v U)
    unfold f
    rw [fderivWithin_congr hF (hF hv.2),hD₂,hD₃]
    simp only [add_apply,ContinuousLinearMap.comp_apply]
    change a⁻¹ * (fderivWithin ℝ (uncurry β) S v U) =
      a⁻¹ * (fderivWithin ℝ (uncurry β) S v U + fderivWithin ℝ (H · y₀) S v U) +
      -(a⁻¹ * fderivWithin ℝ (H · y₀) S v U)
    ring
  · simp only [norm_neg,ContinuousLinearMap.norm_id,one_mul]
    unfold B
    ring_nf
    rfl

end GPFilament.InnerField
