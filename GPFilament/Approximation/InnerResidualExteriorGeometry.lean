/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualExteriorAssembly
public import GPFilament.Approximation.InnerResidualExteriorCutoff
public import GPFilament.Approximation.InnerResidualBiotSavart
public import GPFilament.Approximation.InnerResidualRadialTail
public import GPFilament.Approximation.InnerResidualModulusStage

/-! # The exterior estimate for a family of curves and the stage operator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.InnerField

open LeadingProfile WaveResidual ProfileUpdate SymbolCalculus PhaseKernel TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1000000 in
theorem corrected_exterior_geometry {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ}
    (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∀ A : ℝ, ∃ B ≥ 0, ∃ p : ℕ,
      ∀ {ε a R R₁ T G H ρ F : ℝ} {K : Set P} {lam : ℝ × P → ℝ}
        {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ},
      0 < T → Convex ℝ K → UniqueDiffOn ℝ K → 0 < a → 0 < ε → ε ≤ 1/2 →
      20 ≤ R → R ≤ R₁ → ε*R₁ ≤ d → ε*R ≤ ρ → 1 ≤ G → G ≤ H →
      |Real.log ε| ≤ G → Real.log R ≤ G → 1 ≤ G*ε*R →
      let S := Icc 0 T ×ˢ K
      let U := uSet S
      let V := exteriorDisc R
      let u := sample a S γ e₁ e₂
      let T₀ := coefficients ε a u
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      let X := timeVelocity a S γ
      IsTubeFamily L (n+5) M m S lam γ e₁ e₂ → IsBoundedFamily (n+5) M S X →
      IsRelativePhase L ρ S γ e₁ e₂ Φ β →
      JetBound n U u A → (∀ v ∈ U, m ≤ ‖tangent (u v)‖) →
      (∀ v ∈ U, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u v) (ε • y)) →
      IsCurveOperator ε a R T K γ e₁ e₂ T₀ → IsSmallOperator n H ε S R T₀ →
      IsSmallBackground w n H ε S R κ Ξ →
      let δ : Family (ℝ × P) := fun v y ↦ stageResidual w T₀ S κ Ξ v y -
        stageResidual w T₀ S κ 0 v y - GLSolvability.linearizedOp w (Ξ v) y
      IsSymbol n F (-2) U V (fun v y ↦ (GLSolvability.psi w (δ v) y).re) →
      IsSymbol n F 0 U V (fun v y ↦ (GLSolvability.psi w (δ v) y).im) →
      let e : Family (ℝ × P) := fun v y ↦ stageResidual w T₀ S κ Ξ v y -
        Complex.I * ε * fderiv ℝ (vortex w) y
          (curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1)
      IsSymbol n (F+B*ε^2*H^p) (-2) U V (fun v y ↦ (GLSolvability.psi w (e v) y).re) ∧
        IsSymbol n (F+B*ε^2*H^p) 0 U V (fun v y ↦ (GLSolvability.psi w (e v) y).im) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  obtain ⟨d₁,hd₁,hBios⟩ := biotSavart_remainder_residual_symbols (P := ℝ × P) hw hL hm M
  obtain ⟨d₂,hd₂,hSpatial⟩ := spatial_regular_square_bound (P := ℝ × P) hL hm M
  obtain ⟨d₃,hd₃,hRate⟩ := stage_relativeRate_exterior_symbol (P := P) hL hm M
  obtain ⟨d₄,hd₄,hAvoid⟩ := tubeFamily_avoids_curve (P := ℝ × P) hL hm M
  let d := min 1 (min d₁ (min d₂ (min d₃ d₄)))
  have hd : 0 < d := lt_min zero_lt_one (lt_min hd₁ (lt_min hd₂ (lt_min hd₃ hd₄)))
  have h₁ : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : d ≤ d₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ : d ≤ d₃ := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ : d ≤ d₄ := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro n A
  obtain ⟨A₀,hA₀,hFrame⟩ := frame_bounds (P := ℝ × P) (L := L) hm (n+1) M
  obtain ⟨C,hC,p,hCut⟩ := exterior_cutoff_correction_symbol (P := ℝ × P) hw n hA₀
  obtain ⟨J,hJ,hMod⟩ := matching_modulus_stage_bound (P := ℝ × P) hw n
  obtain ⟨E,hE,hRadial⟩ := radial_tail_symbol (P := P) (L := L) hw (A := A) hm n M
  obtain ⟨C₁,hC₁,hBios⟩ := hBios n
  obtain ⟨C₂,hC₂,hSpatial⟩ := hSpatial n
  obtain ⟨C₃,hC₃,hRate⟩ := hRate n
  let B := J+C+C₁+(C₃+C₂+E)
  let q := max (2*n+6) (max p 2)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,q,?_⟩
  intro ε a R R₁ T G H ρ F K lam γ e₁ e₂ Φ β hT hK hKu ha hε hε' hR hRR₁ hεR₁ hρ hG hGH hLog hLogR hAnn
  dsimp only
  intro hTube hX hΦ hu hSpeed hFactor hOp hSmall hBg hDiff₁ hDiff₂
  let S := Icc 0 T ×ˢ K
  let U := uSet S
  let V := exteriorDisc R
  let u := sample a S γ e₁ e₂
  let T₀ := coefficients ε a u
  let κ := innerExponent w ε R Φ β
  let κ₀ := uncutExponent ε Φ β
  let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
  let X := timeVelocity a S γ
  let k := frameCurvature lam γ e₁ e₂
  let b := frameDrift L ε lam γ e₁ e₂
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod hKu
  have hcS : Convex ℝ S := (convex_Icc 0 T).prod hK
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hS
  have hV := exteriorDisc_open R
  have hε₁ : ε ≤ 1 := by linarith
  have hεR := (mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hεR₁
  have hεR' : ε*R ≤ 1 := hεR.trans (min_le_left _ _)
  have hεR₁' : ε*R₁ ≤ 1 := hεR₁.trans (min_le_left _ _)
  have hH : 1 ≤ H := hG.trans hGH
  have hLogR₁ : Real.log R₁ ≤ G := by
    have H := Real.log_nonpos (mul_nonneg hε.le (by linarith : 0 ≤ R₁)) hεR₁'
    rw [Real.log_mul hε.ne' (by linarith : R₁ ≠ 0)] at H
    linarith [neg_le_abs (Real.log ε)]
  have hκ₀ : Smooth S (ball 0 R) κ₀ := uncut_exponent_smooth hBg.smooth
  obtain ⟨hk,hb⟩ := hFrame hcS hS hTube hε hG hLog
  have hCut' := hCut hS hε hR hRR₁ hG hAnn hLogR hLogR₁ hk hb
  have hMod' := hMod hS hR hε hε₁ hεR' hG hAnn hH hGH hSmall hBg
  have hBios' := hBios hcS hS hε (hεR.trans h₁) hG hLog hTube
  let f₁ (v : ℝ × (ℝ × P)) (y : ℝ²) :=
    let c : ℝ → ℝ³ := fun s ↦ γ s v.2
    let n₁ : ℝ → ℝ³ := fun s ↦ e₁ s v.2
    let n₂ : ℝ → ℝ³ := fun s ↦ e₂ s v.2
    let B := loopBiotSavart L c (tubePoint c n₁ n₂ v.1 (ε • y))
    ε^2*(|Real.log ε| *relativeRate L c n₁ n₂ (X · v.2) v.1 (ε • y) +
      ‖normalComponents n₁ n₂ v.1 B - polarField (ε • y)‖^2 +
      ⟪B,(lam v.2)⁻¹ • deriv c v.1⟫_ℝ^2)
  let f₂ (v : ℝ × (ℝ × P)) (y : ℝ²) :=
    ε*deriv w ‖y‖*((tubeFactor (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y))⁻¹-1)*
      ⟪k v,y⟫_ℝ / ‖y‖
  have hSp := hSpatial hcS hS hTube hε (hεR.trans h₂) hG hLog
  have hTime := hRate hcS hS hTube hX hε (hεR.trans h₃) hG hLog
  let mul : ℝ →L[ℝ] ℝ := |Real.log ε| • ContinuousLinearMap.id ℝ ℝ
  have hmul : ‖mul‖ = |Real.log ε| := by simp [mul,norm_smul]
  have hTime' := SymbolCalculus.linear mul hU hV hTime
  have hAbs : IsSymbol n ((C₃+C₂)*G^2) 0 U V (fun v y ↦ |Real.log ε| *
      relativeRate L (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1 (ε • y) +
      (‖normalComponents (e₁ · v.2) (e₂ · v.2) v.1
        (loopBiotSavart L (γ · v.2) (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y))) -
          polarField (ε • y)‖^2 +
      ⟪loopBiotSavart L (γ · v.2) (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)),
        (lam v.2)⁻¹ • deriv (γ · v.2) v.1⟫_ℝ^2)) := by
    refine symbol_congr ((hTime'.add hU hV hSp).mono le_rfl ?_) (fun _ _ ↦ rfl)
    rw [hmul]
    calc
      _ ≤ G*(C₃*G)+C₂*G^2 := add_le_add (mul_le_mul_of_nonneg_right hLog (by positivity)) le_rfl
      _ = _ := by ring
  have hf₁ : IsSymbol n (ε^2*((C₃+C₂)*G^2)) 0 U V f₁ := symbol_congr
    (TubeOperator.symbol_scale hU hV hAbs (sq_nonneg ε)) (fun v hv ↦ by
      change _ = f₁ v.1 v.2
      unfold f₁
      simp only [uncurry,smul_eq_mul,← add_assoc])
  have hRad := hRadial hcS hS hTube (show n+4 ≤ n+5 by omega) hε hε' hεR' hR hG hLog hLogR hu hSpeed hFactor
  have hf₂ : IsSymbol n (E*ε^2) 0 U V (fun v y ↦ f₂ v y / w ‖y‖) := by
    refine symbol_congr (symbol_nonpositive_order (by positivity) (by norm_num : (-2:ℝ) ≤ 0) hRad) ?_
    intro z hz
    simp only [uncurry,real_inner_smul_right,f₂,div_eq_mul_inv]
    ring
  have hAmp := exterior_amplitude_symbol hw hU hV
    (fun y hy ↦ norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3).trans hy.1)) (by positivity) (by positivity) hf₁ hf₂
  have hSum := exterior_projection_add hU hV
    (exterior_projection_add hU hV (exterior_projection_add hU hV
      (exterior_projection_add hU hV ⟨hDiff₁,hDiff₂⟩ hMod') hCut') hBios') hAmp
  refine exterior_projection_congr ?_ ⟨hSum.1.mono le_rfl ?_,hSum.2.mono le_rfl ?_⟩
  · intro z hz
    have hy : 2 < ‖z.2‖ := (by norm_num : (2:ℝ) < 3).trans hz.2.1
    have hRy : ‖z.2‖ < R := hz.2.2
    have hH₀ : 0 < tubeFactor (lam z.1.2) (γ · z.1.2) (e₁ · z.1.2) (e₂ · z.1.2) z.1.1 (ε • z.2) := by
      have hk := (sample_frame_drift (a := a) hTube hz.1).1
      change !₂[TubeOperator.curvature (u z.1) 0,TubeOperator.curvature (u z.1) 1] = k z.1 at hk
      change 0 < 1 - ⟪k z.1,ε • z.2⟫_ℝ
      rw [← hk,residual_inner_plane]
      exact (by norm_num : (0:ℝ) < 1/2).trans_le (by
        simpa [factor,Fin.sum_univ_two] using hFactor z.1 hz.1 z.2 (exteriorDisc_subset R hz.2))
    have hx := hAvoid (show 2 ≤ n+5 by omega) hS hTube z.1.1 z.1.2 hz.1.2 (ε • z.2)
      (by rw [norm_smul,Real.norm_of_nonneg hε.le]; positivity [hz.2.1])
      (by rw [norm_smul,Real.norm_of_nonneg hε.le]
          exact (mul_lt_mul_of_pos_left hRy hε).trans_le (hεR.trans h₄))
    have H := corrected_exterior_split hw hL hm ha hT hε hR hRR₁ hρ hTube hΦ hκ₀ hOp z.1.1 hz.1.2 hy hRy hH₀ hx
    dsimp only at H
    change stageResidual w T₀ S κ Ξ z.1 z.2 - Complex.I*ε*fderiv ℝ (vortex w) z.2
      (curveDefect w L (lam z.1.2) ε R₁ (γ · z.1.2) (e₁ · z.1.2) (e₂ · z.1.2) (X · z.1.2) z.1.1) = _ at H
    simp only [uncurry,Pi.add_apply]
    rw [H]
    unfold f₁ f₂ X k timeVelocity S
    ring
  all_goals
    have hGq : G^2 ≤ H^q := (pow_le_pow_left₀ (by linarith) hGH _).trans
      (pow_le_pow_right₀ hH ((le_max_right p 2).trans (le_max_right _ _)))
    have hG₁q : G ≤ H^q := (le_self_pow₀ hG (by norm_num)).trans hGq
    have hpq : G^p ≤ H^q := (pow_le_pow_left₀ (by linarith) hGH _).trans
      (pow_le_pow_right₀ hH ((le_max_left p 2).trans (le_max_right _ _)))
    have hHq : H^(2*n+6) ≤ H^q := pow_le_pow_right₀ hH (le_max_left _ _)
    have h1q : 1 ≤ H^q := one_le_pow₀ hH
    calc
      _ ≤ F+J*ε^2*H^q+C*ε^2*H^q+C₁*ε^2*H^q+
          (ε^2*((C₃+C₂)*H^q)+E*ε^2*H^q) := by
        apply add_le_add
        · gcongr
        · exact add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) h1q)
      _ = _ := by unfold B; ring

end GPFilament.InnerField
