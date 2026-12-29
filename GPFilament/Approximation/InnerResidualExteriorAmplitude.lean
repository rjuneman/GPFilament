/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualSpatialField
public import GPFilament.Approximation.InnerResidualRelativeRate
public import GPFilament.Approximation.InnerResidualModulus

/-! # The purely radial and amplitude terms of the first residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel NormalKernel WaveResidual SymbolCalculus SolidAngle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem spatial_regular_projections {c e₁ e₂ : ℝ → ℝ³} {lam L : ℝ}
    (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) :
    let B := loopBiotSavart L c (tubePoint c e₁ e₂ s z)
    let R := B - columns (e₁ s) (e₂ s) (polarField z)
    normalComponents e₁ e₂ s B - polarField z = normalComponents e₁ e₂ s R ∧
      ⟪B,lam⁻¹ • deriv c s⟫_ℝ = ⟪R,lam⁻¹ • deriv c s⟫_ℝ := by
  dsimp only
  constructor
  · have H := hf.orthonormal s
    have h₁ : ‖e₁ s‖ = 1 := H.1 0
    have h₂ : ‖e₂ s‖ = 1 := H.1 1
    have H₁₂ : ⟪e₁ s,e₂ s⟫_ℝ = 0 := H.2 (by decide : (0:Fin 2) ≠ 1)
    have H₂₁ : ⟪e₂ s,e₁ s⟫_ℝ = 0 := H.2 (by decide : (1:Fin 2) ≠ 0)
    rw [columns_apply]
    ext i
    fin_cases i <;>
      simp [normalComponents,inner_sub_left,inner_add_left,real_inner_smul_left,h₁,h₂,H₁₂,H₂₁]
  · have h₁ : ⟪e₁ s,lam⁻¹ • deriv c s⟫_ℝ = 0 := by
      rw [← hf.cross_eq s]
      rw [real_inner_comm]
      exact inner_cross_self_left _ _
    have h₂ : ⟪e₂ s,lam⁻¹ • deriv c s⟫_ℝ = 0 := by
      rw [← hf.cross_eq s]
      rw [real_inner_comm]
      exact inner_cross_self_right _ _
    simp [columns_apply,inner_sub_left,inner_add_left,real_inner_smul_left,h₁,h₂]

theorem real_vortex_psi {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0) (a : ℝ) :
    (a : ℂ)*vortex w y / (Complex.I * GLSolvability.vortex w y) = -Complex.I * (a:ℂ) := by
  rw [vortex_eq,mul_comm Complex.I,div_eq_mul_inv,mul_inv,← mul_assoc,
    show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]
  field_simp [hw.toGL.vortex_ne_zero hy]

theorem radial_unit_psi {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0) (a : ℝ) :
    (a : ℂ)*residualUnit y / (Complex.I * GLSolvability.vortex w y) =
      -Complex.I * ((a / w ‖y‖ : ℝ) : ℂ) := by
  rw [← vortex_eq,residual_vortex_value w hy,residualAmplitude]
  push_cast
  field_simp [Complex.I_ne_zero,residual_unit_ne hy,show (w ‖y‖ : ℂ) ≠ 0 by
    exact_mod_cast (hw.pos (norm_pos_iff.mpr hy)).ne']
  simp [Complex.I_sq]

theorem phase_of_exterior_amplitude {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0)
    (a b : ℝ) :
    ((-(a : ℂ)*vortex w y - (b : ℂ)*residualUnit y) / (Complex.I * GLSolvability.vortex w y)).re = 0 := by
  rw [sub_div,neg_mul,neg_div,real_vortex_psi hw hy,radial_unit_psi hw hy]
  simp [Complex.mul_re]

theorem spatial_regular_square_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ {ε R G : ℝ} {K : Set P}
      {γ e₁ e₂ : ℝ → P → ℝ³} {lam : P → ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+5) M m K lam γ e₁ e₂ →
      0 < ε → ε*R ≤ d → 1 ≤ G → |Real.log ε| ≤ G →
      IsSymbol n (C*G^2) 0 (univ ×ˢ K) (exteriorDisc R)
        (fun (v : ℝ × P) (y : ℝ²) ↦
          let c : ℝ → ℝ³ := fun s ↦ γ s v.2
          let n₁ : ℝ → ℝ³ := fun s ↦ e₁ s v.2
          let n₂ : ℝ → ℝ³ := fun s ↦ e₂ s v.2
          let B := loopBiotSavart L c (tubePoint c n₁ n₂ v.1 (ε • y))
          ‖normalComponents n₁ n₂ v.1 B - polarField (ε • y)‖^2 +
            ⟪B,(lam v.2)⁻¹ • deriv c v.1⟫_ℝ^2) := by
  obtain ⟨d,hd,hd₁,hField⟩ := spatial_regular_field (P := P) hL hm M
  refine ⟨d,hd,?_⟩
  intro n
  obtain ⟨C,hField⟩ := hField n
  obtain ⟨A,hA,hJet⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (n+5) M
  let c := (6:ℝ)^n*max 0 C*3
  let r := (2:ℝ)^n*‖(innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)‖*c*A
  let t := (2:ℝ)^n*‖(innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)‖*c*
    ((2:ℝ)^n*‖Field.cross‖*A*A)
  let D := (2:ℝ)^n*(r*r+r*r+t*t)
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨D,by unfold D; positivity,?_⟩
  intro ε R G K γ e₁ e₂ lam hK hKu hTube hε hR hG hlog
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := exteriorDisc R
  let J (v : ℝ × P) (y : ℝ²) :=
    loopBiotSavart L (γ · v.2) (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) -
      columns (e₁ v.1 v.2) (e₂ v.1 v.2) (polarField (ε • y))
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hV := exteriorDisc_open R
  have hJ : IsSymbol n (c*G) 0 S V J := by
    simpa [c,J] using exterior_tube_symbol hKu hε hR hd₁ hG hlog (hField hK hKu hTube)
  have he₁ := parameter_envelope hS hV ((hJet hTube.fst).of_le_order (show n ≤ n+5 by omega))
  have he₂ := parameter_envelope hS hV ((hJet hTube.snd).of_le_order (show n ≤ n+5 by omega))
  have hT := Envelope.bilinear hS hV Field.cross he₁ he₂
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  have h₁ := Envelope.bilinear hS hV I (Envelope.ofSymbol hJ) he₁
  have h₂ := Envelope.bilinear hS hV I (Envelope.ofSymbol hJ) he₂
  have h₃ := Envelope.bilinear hS hV I (Envelope.ofSymbol hJ) hT
  let mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have H := ((Envelope.bilinear hS hV mul h₁ h₁).add hS hV
    (Envelope.bilinear hS hV mul h₂ h₂)).add hS hV (Envelope.bilinear hS hV mul h₃ h₃)
  refine Envelope.toSymbol ((H.congr ?_).mono ?_)
  · intro z hz
    dsimp only [uncurry]
    rw [(spatial_regular_projections (hTube.framed z.1.2 hz.1.2) z.1.1 (ε • z.2)).1,
      (spatial_regular_projections (hTube.framed z.1.2 hz.1.2) z.1.1 (ε • z.2)).2,
      ← (hTube.framed z.1.2 hz.1.2).cross_eq z.1.1, residual_norm_plane]
    simp only [normalComponents,Matrix.cons_val_zero,Matrix.cons_val_one]
    let u₁ := I (J z.1 z.2) (e₁ z.1.1 z.1.2)
    let u₂ := I (J z.1 z.2) (e₂ z.1.1 z.1.2)
    let u₃ := I (J z.1 z.2) (Field.cross (e₁ z.1.1 z.1.2) (e₂ z.1.1 z.1.2))
    change u₁*u₁ + u₂*u₂ + u₃*u₃ = u₁^2 + u₂^2 + u₃^2
    ring

  · intro y hy
    simp only [Real.rpow_zero,mul_one]
    have hm : ‖mul‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    calc
      _ = ‖mul‖*(D*G^2) := by unfold D r t I; ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold D; positivity) hm

theorem exterior_amplitude_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {S : Set Q} {V : Set ℝ²} {A B : ℝ} {a b : Q → ℝ² → ℝ} {n : ℕ}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V) (hne : ∀ y ∈ V, y ≠ 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : IsSymbol n A 0 S V a) (hb : IsSymbol n B 0 S V (fun v y ↦ b v y / w ‖y‖)) :
    let F (v : Q) (y : ℝ²) := -(a v y : ℂ)*vortex w y - (b v y : ℂ)*residualUnit y
    IsSymbol n (A+B) (-2) S V (fun v y ↦ (GLSolvability.psi w (F v) y).re) ∧
      IsSymbol n (A+B) 0 S V (fun v y ↦ (GLSolvability.psi w (F v) y).im) := by
  dsimp only
  let F (v : Q) (y : ℝ²) := -(a v y : ℂ)*vortex w y - (b v y : ℂ)*residualUnit y
  have he (v : Q) (y : ℝ²) (hy : y ∈ V) :
      GLSolvability.psi w (F v) y = Complex.I * ((a v y + b v y / w ‖y‖ : ℝ) : ℂ) := by
    change (-(a v y : ℂ)*vortex w y - (b v y : ℂ)*residualUnit y) /
      (Complex.I * GLSolvability.vortex w y) = _
    rw [sub_div,neg_mul,neg_div,real_vortex_psi hw (hne y hy),radial_unit_psi hw (hne y hy),
      Complex.ofReal_add]
    ring
  refine ⟨Envelope.toSymbol (((Envelope.const (Q := Q) (m := n) (S := S) (D := V) (0:ℝ)).congr ?_).mono ?_),
    Envelope.toSymbol ((Envelope.ofSymbol (ha.add hS hV hb)).congr ?_)⟩
  · intro z hz
    change (0:ℝ) = (GLSolvability.psi w (F z.1) z.2).re
    rw [he _ _ hz.2]
    simp [Complex.mul_re]
  · intro y hy
    simp only [norm_zero]
    positivity [scale_pos y]
  · intro z hz
    change a z.1 z.2 + b z.1 z.2 / w ‖z.2‖ = (GLSolvability.psi w (F z.1) z.2).im
    rw [he _ _ hz.2]
    simp [Complex.mul_im]

end GPFilament.InnerField
