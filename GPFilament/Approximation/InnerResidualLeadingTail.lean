/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualSource
public import GPFilament.Approximation.InnerFieldExteriorSymbol
public import GPFilament.Approximation.InnerFieldFrameBounds
public import GPFilament.Approximation.WaveResidualVortex
public import GPFilament.Inner.LeadingProfileTailJets
public import GPFilament.Inner.PhaseRateNormal

/-! # Phase and amplitude of the leading source away from the core -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.InnerField

open LeadingProfile WaveResidual PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem leadingSource_psi_outer {w : ℝ → ℝ} (hw : IsVortexProfile w) (R₁ : ℝ) (k b : ℝ²)
    {y : ℝ²} (hy : 2 < ‖y‖) :
    let r := ‖y‖
    GLSolvability.psi w (leadingSource w R₁ k b) y =
      (- (deriv w r / w r) * (Real.log r+1+coreConstant w R₁) * (⟪rotPlane k,y⟫_ℝ/r) : ℝ) +
      Complex.I * ((-(Real.log r+coreConstant w R₁)/r + deriv w r / w r) * (⟪k,y⟫_ℝ/r) : ℝ) := by
  dsimp only
  have he : leadingSource w R₁ k b y = leadingSource w R₁ k 0 y := by
    rw [leadingSource_outer_eq hw R₁ k b hy,leadingSource_outer_eq hw R₁ k 0 hy]
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (by linarith)
  unfold GLSolvability.psi
  rw [he]
  obtain ⟨r,θ,hr,rfl⟩ := EuclideanSpace.exists_polar_of_ne_zero hy₀
  let y := EuclideanSpace.polar r θ
  have hn : ‖y‖ = r := EuclideanSpace.norm_polar_of_pos hr θ
  have hyr : 2 < r := hn ▸ hy
  have hY : y = r • er θ := by ext j; fin_cases j <;> rfl
  have hi (a : ℝ²) : ⟪a,y⟫_ℝ / r = angularMode a θ := by
    rw [hY,real_inner_smul_right,angularInner]
    field_simp [hr.ne']
  change leadingSource w R₁ k 0 y / (Complex.I * GLSolvability.vortex w y) = _
  rw [leading_source_polar hw R₁ k hyr θ]
  simp only [vortex_eq]
  rw [mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy₀))]
  change _ = (-(deriv w ‖y‖ / w ‖y‖) * (Real.log ‖y‖+1+coreConstant w R₁) * (⟪rotPlane k,y⟫_ℝ/‖y‖) : ℝ) +
      Complex.I * ((-(Real.log ‖y‖+coreConstant w R₁)/‖y‖ + deriv w ‖y‖ / w ‖y‖) * (⟪k,y⟫_ℝ/‖y‖) : ℝ)
  rw [hn,hi,hi]

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem logNorm_exterior_symbol (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set Q} {R G : ℝ}, UniqueDiffOn ℝ S → 1 ≤ G → Real.log R ≤ G →
      IsSymbol n (B*G) 0 S (exteriorDisc R) (fun _ y ↦ Real.log ‖y‖) := by
  obtain ⟨C,hC,h⟩ := logNorm_order n
  let B := C*2*(2:ℝ)^n
  refine ⟨B,by unfold B; positivity,?_⟩
  intro S R G hS hG hLog
  have hV := exteriorDisc_open R
  let f (y : ℝ²) := Real.log ‖y‖
  have hf : ContDiffOn ℝ ∞ f (exteriorDisc R) := by
    have H : ContDiffOn ℝ ∞ (norm : ℝ² → ℝ) (exteriorDisc R) :=
      contDiffOn_id.norm ℝ fun y hy ↦ norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3).trans hy.1)
    exact H.log (fun y hy ↦ ne_of_gt ((by norm_num : (0:ℝ) < 3).trans hy.1))
  refine Envelope.toSymbol ((normal_envelope (B := fun _ ↦ B*G) hS hV hf (fun i hi y hy ↦ ?_)).mono
    (fun y hy ↦ by rw [Real.rpow_zero,mul_one]))
  have hr : 1 ≤ ‖y‖ := (by norm_num : (1:ℝ) ≤ 3).trans hy.1.le
  have hr₀ : 0 < ‖y‖ := zero_lt_one.trans_le hr
  have hl := Real.log_le_log hr₀ hy.2.le
  have H := h i hi y hr
  have hP : (scale y / ‖y‖)^i ≤ (2:ℝ)^n := by
    have h' : scale y / ‖y‖ ≤ 2 := (div_le_iff₀ hr₀).mpr (by unfold scale; linarith)
    exact (pow_le_pow_left₀ (by positivity [scale_pos y]) h' i).trans (pow_le_pow_right₀ (by norm_num) hi)
  calc
    _ ≤ C*(1+Real.log ‖y‖)*‖y‖^(0-(i:ℝ))*scale y^i :=
      mul_le_mul_of_nonneg_right H (by positivity [scale_pos y])
    _ = C*(1+Real.log ‖y‖)*(scale y / ‖y‖)^i := by
      rw [zero_sub,Real.rpow_neg hr₀.le,Real.rpow_natCast,div_pow,div_eq_mul_inv]
      ring
    _ ≤ C*(2*G)*(2:ℝ)^n := by
      have h' : 1+Real.log ‖y‖ ≤ 2*G := by linarith
      have h₀ := Real.log_nonneg hr
      gcongr
      positivity [scale_pos y]
    _ = _ := by unfold B; ring

theorem unitNormal_exterior_symbol (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set Q} {R G : ℝ}, UniqueDiffOn ℝ S → 20 ≤ R → 1 ≤ G → Real.log R ≤ G →
      IsSymbol n B 0 ((univ : Set ℝ) ×ˢ S) (exteriorDisc R) (fun _ y ↦ ‖y‖⁻¹ • y) := by
  let f (z : ℝ²) := ‖z‖⁻¹ • z
  have hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set ℝ²) := by
    have H := (contDiffOn_id.norm ℝ (fun z hz ↦ hz) :
      ContDiffOn ℝ ∞ (norm : ℝ² → ℝ) ({0}ᶜ : Set ℝ²))
    exact (H.inv (fun p hp ↦ norm_ne_zero_iff.mpr hp)).smul contDiffOn_id
  obtain ⟨C,h⟩ := PhaseRate.normal_symbol (Q := Q) n (ρ := 1) le_rfl 0 0 hf (g := fun _ ↦ 0)
    (fun r hr z hz ↦ by
      unfold f
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_inv,smul_smul,zpow_zero,one_smul,add_zero]
      rw [mul_right_comm,inv_mul_cancel₀ hr.ne',one_mul])
    (fun r hr hR ↦ by simp [PhaseRate.weight])
  refine ⟨(6:ℝ)^n*max 0 C,by positivity,?_⟩
  intro S R G hS hR hG hLog
  have hR₀ : 0 < R := by linarith
  have hε : 0 < R⁻¹ := inv_pos.mpr hR₀
  have hεR : R⁻¹*R ≤ 1 := (inv_mul_cancel₀ hR₀.ne').le
  have hLog' : |Real.log R⁻¹| ≤ G := by
    rw [Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact hLog
  have H := exterior_tube_symbol hS hε hεR le_rfl hG hLog' (h (K := S))
  refine ProfileUpdate.symbol_congr (by simpa using H) ?_
  intro z hz
  change f (R⁻¹ • z.2) = f z.2
  unfold f
  rw [norm_smul,Real.norm_of_nonneg hε.le,mul_inv,smul_smul,inv_inv]
  congr 1
  field_simp [hR₀.ne']

theorem leadingSource_exterior_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set Q} {R R₁ G A : ℝ} {k b : Q → ℝ²},
      UniqueDiffOn ℝ S → 20 ≤ R → 8 ≤ R₁ → 1 ≤ G → Real.log R ≤ G → 0 ≤ A →
      JetBound n S k A →
      IsSymbol n (B*A*G) (-3) S (exteriorDisc R)
        (fun v y ↦ (GLSolvability.psi w (leadingSource w R₁ (k v) (b v)) y).re) ∧
      IsSymbol n (B*A*G) (-1) S (exteriorDisc R)
        (fun v y ↦ (GLSolvability.psi w (leadingSource w R₁ (k v) (b v)) y).im) := by
  obtain ⟨C,hC,hLog⟩ := logNorm_exterior_symbol (Q := Q) n
  obtain ⟨P₀,hP,hDeriv⟩ := radial_fixed (Q := Q) (m := n) (p := -3)
    (by norm_num) (profile_deriv_ratio_order hw n).1 (profile_deriv_ratio_order hw n)
  obtain ⟨D,hD,hInv⟩ := radial_fixed (Q := Q) (m := n) (p := -(1:ℕ)) (by norm_num)
    (inv_nat_pow_order n 1).1 (inv_nat_pow_order n 1)
  obtain ⟨J,hJ,hUnit⟩ := unitNormal_exterior_symbol (Q := Q) n
  obtain ⟨E,hE⟩ := coreConstant_bounded hw
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let I : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ := innerSL ℝ
  let t := ‖L‖*(2:ℝ)^n
  let u := ‖I‖*(2:ℝ)^n*J
  let B₀ := t^2*P₀*(C+max 0 E+1)*u*‖rotation‖
  let B₁ := t*(t*(C+max 0 E+1)*D+P₀)*u
  let B := max B₀ B₁
  have hB₀ : 0 ≤ B₀ := by unfold B₀ t u; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁ t u; positivity
  have hB : 0 ≤ B := hB₀.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro S R R₁ G A k b hS hR hR₁ hG hLogR hA hk
  let V := exteriorDisc R
  have hV := exteriorDisc_open R
  have hr (y : ℝ²) (hy : y ∈ V) : 1 ≤ ‖y‖ := (by norm_num : (1:ℝ) ≤ 3).trans hy.1.le
  let c := coreConstant w R₁
  have hE' : |c| ≤ max 0 E := (hE R₁ (by linarith)).trans (le_max_right _ _)
  let Y (y : ℝ²) := ‖y‖⁻¹ • y
  have hUnit' : IsSymbol n J 0 S V (fun _ y ↦ Y y) := by
    have h := hUnit (S := S) hS hR hG hLogR
    have hf : ContDiffOn ℝ ∞ Y V := by
      have hn : ContDiffOn ℝ ∞ (norm : ℝ² → ℝ) V := contDiffOn_id.norm ℝ fun y hy ↦
        norm_pos_iff.mp (zero_lt_one.trans_le (hr y hy))
      exact (hn.inv fun y hy ↦ (zero_lt_one.trans_le (hr y hy)).ne').smul contDiffOn_id
    by_cases hne : S.Nonempty
    · obtain ⟨v,hv⟩ := hne
      have hK : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ S) := uniqueDiffOn_univ.prod hS
      refine Envelope.toSymbol ((normal_envelope (B := fun _ ↦ J) hS hV hf (fun i hi y hy ↦ ?_)).mono
        (by intro y hy; simp))
      have hB := mixed_bound (j := 0) (k := i) hK hV h (by omega)
        (show ((0:ℝ),v) ∈ univ ×ˢ S from ⟨mem_univ _,hv⟩) hy
      rw [norm_iteratedFDerivWithin_zero,zero_sub] at hB
      change ‖iteratedFDeriv ℝ i Y y‖ ≤ J * scale y^(-(i:ℝ)) at hB
      exact (mul_le_mul_of_nonneg_right hB (by positivity [scale_pos y])).trans_eq (by
        rw [Real.rpow_neg (scale_pos y).le,Real.rpow_natCast,mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (scale_pos y).ne'),mul_one])
    · exact ⟨hf.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2),
        fun v hv _ _ _ _ ↦ False.elim (hne ⟨v,hv⟩)⟩
  have hk₀ := parameter_envelope hS hV hk
  have hk₁ := parameter_envelope hS hV (hk.clm rotation hS)
  have hm₀ := Envelope.bilinear hS hV I hk₀ (Envelope.ofSymbol hUnit')
  have hm₁ := Envelope.bilinear hS hV I hk₁ (Envelope.ofSymbol hUnit')
  have hLog' := hLog hS hG hLogR
  have hj (d : ℝ) (hd : |d| ≤ max 0 E+1) :
      Envelope n S V (fun _ y ↦ Real.log ‖y‖ + d) (fun _ ↦ (C+max 0 E+1)*G) := by
    refine ((Envelope.ofSymbol hLog').add hS hV (Envelope.const (Q := Q) d)).mono ?_
    intro y hy
    rw [Real.rpow_zero,mul_one,Real.norm_eq_abs]
    have hD₀ : 0 ≤ max 0 E+1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hG hD₀]
  have hc : |c| ≤ max 0 E+1 := hE'.trans (le_add_of_nonneg_right zero_le_one)
  have hc' : |1+c| ≤ max 0 E+1 := (abs_add_le ..).trans (by rw [abs_one]; linarith)
  have hDerivative := Envelope.ofSymbol (hDeriv hS hV hr)
  have hInv' : Envelope n S V (fun _ y ↦ ‖y‖⁻¹) (fun y ↦ D*scale y^(-1:ℝ)) := by
    simpa [Real.rpow_neg_one] using Envelope.ofSymbol (hInv hS hV hr)
  let N : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  have hN : ‖N‖ = 1 := by simp [N]
  have hReal := Envelope.bilinear hS hV L
    (Envelope.bilinear hS hV L (hDerivative.linear hS hV N) (hj (1+c) hc')) hm₁
  have hImag₀ := (Envelope.bilinear hS hV L ((hj c hc).linear hS hV N) hInv').add hS hV
    (hDerivative.mono (fun y hy ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (show (-3:ℝ) ≤ -1 by norm_num)) hP))
  have hImag := Envelope.bilinear hS hV L hImag₀ hm₀
  constructor
  · refine Envelope.toSymbol ((hReal.congr (by
      intro z hz
      change ((-(deriv w ‖z.2‖ / w ‖z.2‖)) * (Real.log ‖z.2‖ + (1+c))) *
        ⟪rotation (k z.1),Y z.2⟫_ℝ = (GLSolvability.psi w (leadingSource w R₁ (k z.1) (b z.1)) z.2).re
      rw [leadingSource_psi_outer hw R₁ _ _ ((by norm_num : (2:ℝ) < 3).trans hz.2.1)]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      unfold Y c
      rw [real_inner_smul_right]
      change _ = -(deriv w ‖z.2‖ / w ‖z.2‖) * _ * (⟪rotation (k z.1),z.2⟫_ℝ / ‖z.2‖)
      rw [div_eq_mul_inv]
      ring)).mono (by
      intro y hy
      simp only [hN,one_mul,Real.rpow_zero,mul_one]
      calc
        _ = B₀*A*G*scale y^(-3:ℝ) := by unfold B₀ t u; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) (by linarith)) (by positivity [scale_pos y])))
  · refine Envelope.toSymbol ((hImag.congr (by
      intro z hz
      change ((-(Real.log ‖z.2‖+c))*‖z.2‖⁻¹ + deriv w ‖z.2‖ / w ‖z.2‖) *
        ⟪k z.1,Y z.2⟫_ℝ = (GLSolvability.psi w (leadingSource w R₁ (k z.1) (b z.1)) z.2).im
      rw [leadingSource_psi_outer hw R₁ _ _ ((by norm_num : (2:ℝ) < 3).trans hz.2.1)]
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,mul_zero,one_mul,zero_add]
      unfold Y c
      rw [real_inner_smul_right]
      rw [div_eq_mul_inv]
      ring)).mono (by
      intro y hy
      simp only [hN,one_mul,Real.rpow_zero,mul_one]
      calc
        _ ≤ (B₁*A*G)*scale y^(-1:ℝ) := by
          unfold B₁ t u
          rw [show (‖L‖*2^n*(‖L‖*2^n*((C+max 0 E+1)*G)*(D*scale y^(-1:ℝ))+
              P₀*scale y^(-1:ℝ))*(‖I‖*2^n*A*J)) =
              ‖L‖*2^n*(‖L‖*2^n*(C+max 0 E+1)*D*G+P₀)*(‖I‖*2^n*J)*A*scale y^(-1:ℝ) by ring]
          have hp : P₀ ≤ P₀*G := le_mul_of_one_le_right hP hG
          have hps : 0 ≤ scale y^(-1:ℝ) := Real.rpow_nonneg (scale_pos y).le _
          calc
            _ ≤ ‖L‖*2^n*(‖L‖*2^n*(C+max 0 E+1)*D*G+P₀*G)*(‖I‖*2^n*J)*A*scale y^(-1:ℝ) := by gcongr
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) (by linarith)) (by positivity [scale_pos y])))

end GPFilament.InnerField
