/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalFieldExterior
import GPFilament.Approximation.InnerFieldModulus
public import GPFilament.Approximation.TransferSymbolTube

/-! # The bound for the field after removal of the loop phase in the tube -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.TerminalField

open PhaseKernel ProfileUpdate SymbolCalculus TransferSymbol WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fibre" => ℝ × ℝ²
local notation "Joint" => (ℝ × ℝ) × ℝ²

def puncturedDisc (R : ℝ) : Set ℝ² := {y | 2 < ‖y‖ ∧ ‖y‖ < R}

theorem puncturedDisc_open (R : ℝ) : IsOpen (puncturedDisc R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def tubeModulusExponent (w : ℝ → ℝ) (R : ℝ) (y : ℝ²) : ℂ :=
  (matchingCutoff (R/2) y * Real.log (w ‖y‖) : ℝ)

def tubeQuotient (w : ℝ → ℝ) (Ξ : (ℝ × ℝ) → ℝ² → ℂ) (v : ℝ × ℝ) (y : ℝ²) : ℂ :=
  Ξ v y / GLSolvability.vortex w y

set_option maxHeartbeats 1000000 in
theorem annulus_data {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ J ≥ 0, ∃ K ≥ 0,
    ∀ {T R H : ℝ} {Ξ : (ℝ × ℝ) → ℝ² → ℂ}, 0 < T → 20 ≤ R → 0 ≤ H →
      IsFieldSymbol w 1 H 0 (-1) ((univ : Set ℝ) ×ˢ Icc 0 T) R Ξ →
      IsSymbol 1 J (-2) ((univ : Set ℝ) ×ˢ Icc 0 T) (puncturedDisc R) (fun _ y ↦ tubeModulusExponent w R y) ∧
        IsSymbol 1 (K*H) 0 ((univ : Set ℝ) ×ˢ Icc 0 T) (puncturedDisc R) (tubeQuotient w Ξ) := by
  obtain ⟨B,hB,hLog⟩ := WaveResidual.radial_fixed (Q := ℝ × ℝ) (by norm_num : (-2:ℝ) ≤ 0)
    (InnerField.profile_log_order hw 1).1 (InnerField.profile_log_order hw 1)
  obtain ⟨D,hD,hCut⟩ := InnerField.matching_envelope (Q := ℝ × ℝ) 1
  let L := ContinuousLinearMap.mul ℝ ℝ
  let C := ‖Complex.ofRealCLM‖
  let J := C*‖L‖*(2:ℝ)^1*D*B
  let K := C*(C+C)
  refine ⟨J,by dsimp [J,C]; positivity,K,by dsimp [K,C]; positivity,?_⟩
  intro T R H Ξ hT hR hH hΞ
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  let V := puncturedDisc R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hV := puncturedDisc_open R
  have hLog' := hLog hS hV (fun (y : ℝ²) (hy : y ∈ V) ↦ (by norm_num : (1:ℝ) ≤ 2).trans hy.1.le)
  have hCut' := hCut hR hS hV (fun (y : ℝ²) (hy : y ∈ V) ↦ mem_ball_zero_iff.mpr hy.2)
  have hL := hCut'.bilinear hS hV L (Envelope.ofSymbol hLog')
  refine ⟨?_,?_⟩
  · exact Envelope.toSymbol ((hL.linear hS hV Complex.ofRealCLM).mono (by
      intro y _
      dsimp [J,C]
      ring_nf
      exact le_rfl))
  · have hs : V ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
      fun _ hy ↦ ⟨(by norm_num : (1:ℝ) < 2).trans hy.1,hy.2⟩
    have hRe := restrict_normal hΞ.phase hV hs
    have hIm := restrict_normal hΞ.amplitude hV hs
    have hIm' : IsSymbol 1 H 0 S V _ := Envelope.toSymbol ((Envelope.ofSymbol hIm).mono
      (fun y _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num)) hH))
    let Li := Complex.I • Complex.ofRealCLM
    have hLi : ‖Li‖ = C := by dsimp [Li,C]; simp [norm_smul]
    have hΨ := (SymbolCalculus.linear Complex.ofRealCLM hS hV hRe).add hS hV
      (SymbolCalculus.linear Li hS hV hIm')
    have hΨ' : IsSymbol 1 ((C+C)*H) 0 S V (fun v y ↦ GLSolvability.psi w (Ξ v) y) := by
      refine symbol_congr (hΨ.mono le_rfl ?_) ?_
      · rw [hLi,add_mul]
      · intro p _
        change ((GLSolvability.psi w (Ξ p.1) p.2).re : ℂ) +
          Complex.I * ((GLSolvability.psi w (Ξ p.1) p.2).im : ℂ) = _
        rw [mul_comm Complex.I]
        exact Complex.re_add_im _
    let Lᵢ : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
    have hLᵢ : ‖Lᵢ‖ = 1 := by simp [Lᵢ,norm_smul]
    have hC : 1 ≤ C := by
      have h := Complex.ofRealCLM.le_opNorm (1:ℝ)
      simpa only [C,Complex.ofRealCLM_apply,Complex.ofReal_one,norm_one,mul_one] using h
    refine symbol_congr ((SymbolCalculus.linear Lᵢ hS hV hΨ').mono le_rfl ?_) ?_
    · rw [hLᵢ,one_mul]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by dsimp [C]; positivity) hC) hH
    · intro p hp
      change Complex.I * (Ξ p.1 p.2 / (Complex.I * GLSolvability.vortex w p.2)) =
        Ξ p.1 p.2 / GLSolvability.vortex w p.2
      have hW := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (by linarith [hp.2.1] : 0 < ‖p.2‖))
      field_simp [hW,Complex.I_ne_zero]

/-- The normal directions cost the reciprocal physical scale, while the axial direction has unit cost. -/
theorem physical_slice_symbol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T ε B p : ℝ} {D : Set ℝ²} {f : (ℝ × ℝ) → ℝ² → E}
    (hT : 0 < T) (he : 0 < ε) (hD : IsOpen D) (hf : IsSymbol 1 B p ((univ : Set ℝ) ×ˢ Icc 0 T) D f)
    {t s : ℝ} {y : ℝ²} (ht : t ∈ Icc 0 T) (hy : y ∈ D) (hScale : ε*scale y ≤ 2) :
    let g (q : Fibre) := f (q.1,t) (ε⁻¹ • q.2)
    DifferentiableAt ℝ g (s,ε • y) ∧
      ‖fderiv ℝ g (s,ε • y)‖ ≤ 2*(B*scale y^p)/(ε*scale y) := by
  dsimp only
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  let V : Set Fibre := (univ : Set ℝ) ×ˢ ((fun z : ℝ² ↦ ε⁻¹ • z) ⁻¹' D)
  let W := domain S D y
  let a := (ε*scale y)⁻¹
  let A (q : Fibre) : Joint := ((q.1,t), a • (q.2-ε • y))
  let L : Fibre →L[ℝ] Joint := ((fst ℝ ℝ ℝ²).prod 0).prod (a • snd ℝ ℝ ℝ²)
  let q₀ : Fibre := (s,ε • y)
  have hScale₀ : 0 < ε*scale y := mul_pos he (scale_pos y)
  have ha : 0 ≤ a := inv_nonneg.mpr hScale₀.le
  have hInv (z : ℝ²) : y+scale y • (a • (z-ε • y)) = ε⁻¹ • z := by
    have hcoef : scale y*a = ε⁻¹ := by dsimp [a]; field_simp [he.ne',(scale_pos y).ne']
    rw [smul_smul,hcoef,smul_sub,smul_smul,inv_mul_cancel₀ he.ne',one_smul,add_sub_cancel]
  have hV : IsOpen V := isOpen_univ.prod (hD.preimage (by fun_prop))
  have hq : q₀ ∈ V := ⟨mem_univ _,by
    change ε⁻¹ • (ε • y) ∈ D
    rwa [smul_smul,inv_mul_cancel₀ he.ne',one_smul]⟩
  have hA₀ : A q₀ = ((s,t),0) := by simp [q₀,A]
  have hm : MapsTo A V W := fun z hz ↦ by
    refine ⟨⟨mem_univ _,ht⟩,?_⟩
    change y+scale y • (a • (z.2-ε • y)) ∈ D
    rw [hInv]
    exact hz.2
  have hA : HasFDerivAt A L q₀ := by
    have h₁ := ((fst ℝ ℝ ℝ²).hasFDerivAt.prodMk (hasFDerivAt_const t q₀))
    have h₂ := ((snd ℝ ℝ ℝ²).hasFDerivAt.sub (hasFDerivAt_const (ε • y) q₀)).const_smul a
    change HasFDerivAt (fun q : Fibre ↦ a • (q.2-ε • y)) (a • (snd ℝ ℝ ℝ² - 0)) q₀ at h₂
    rw [sub_zero] at h₂
    exact h₁.prodMk h₂
  let F := uncurry f ∘ rescale y
  have hF := smooth_rescale hf.smooth y
  have hF' := (hF.differentiableOn (by simp) _ (hm hq)).hasFDerivWithinAt
  have hG := (hF'.comp q₀ hA.hasFDerivWithinAt hm).hasFDerivAt (hV.mem_nhds hq)
  have hEq : F ∘ A = fun q ↦ f (q.1,t) (ε⁻¹ • q.2) := by
    funext q
    change f (q.1,t) (y+scale y • (a • (q.2-ε • y))) = _
    rw [hInv]
  rw [hEq] at hG
  refine ⟨hG.differentiableAt,?_⟩
  rw [show (s,ε • y) = q₀ from rfl,hG.fderiv,hA₀]
  have hB := symbol_bound hf (show (s,t) ∈ S from ⟨mem_univ _,ht⟩) hy le_rfl
  rw [norm_iteratedFDerivWithin_one F
    (domain_uniqueDiff (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD y _ (hA₀ ▸ hm hq))] at hB
  have hL : ‖L‖ ≤ 2*a := by
    refine opNorm_le_bound _ (by positivity) fun q ↦ ?_
    change ‖((q.1,(0:ℝ)),a • q.2)‖ ≤ 2*a*‖q‖
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_of_nonneg ha]
    have h1 : 1 ≤ 2*a := by
      dsimp [a]
      rw [← div_eq_mul_inv,le_div_iff₀ hScale₀,one_mul]
      exact hScale
    exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) h1))
      (mul_le_mul ((le_mul_of_one_le_left ha (by norm_num))) (le_max_right _ _) (norm_nonneg _) (by positivity))
  exact ((opNorm_comp_le _ _).trans (mul_le_mul hB hL (norm_nonneg _) ((norm_nonneg _).trans hB))).trans_eq
    (by dsimp [a]; ring)

theorem fibre_for_stage {T d : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (hSm : ContDiffOn ℝ ∞ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) {p : Fibre} (hp : p ∈ tubeDomain d) :
    let Z (z : Fibre) := tubePoint (γ · t) (e₁ · t) (e₂ · t) z.1 z.2
    HasFDerivAt Z (fiberDeriv (tubeMap γ e₁ e₂) (tubeDomain d) (Icc 0 T) (p,t)) p := by
  have hA : HasFDerivAt (fun z : Fibre ↦ (z,t)) (inl ℝ Fibre ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  have hm : MapsTo (fun z : Fibre ↦ (z,t)) (tubeDomain d) (tubeDomain d ×ˢ Icc 0 T) :=
    fun _ hz ↦ ⟨hz,ht⟩
  exact (((hSm.differentiableOn (by simp) (p,t) ⟨hp,ht⟩).hasFDerivWithinAt.comp p
    hA.hasFDerivWithinAt hm)).hasFDerivAt ((isOpen_univ.prod isOpen_ball).mem_nhds hp)

theorem tube_factorization {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε R ρ L : ℝ}
    (he : 0 < ε) {T : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {Φ : ℝ → ℝ → ℝ² → ℝ}
    {β : ℝ → ℝ → ℝ} {Ξ : (ℝ × ℝ) → ℝ² → ℂ} (hΦ : IsRelativePhase L ρ (Icc 0 T) γ e₁ e₂ Φ β)
    {t s : ℝ} {y : ℝ²} (ht : t ∈ Icc 0 T) (hy : 2 ≤ ‖y‖) (hρ : ε*‖y‖ < ρ) (F : ℂ) :
    Complex.exp (innerExponent w ε R Φ β (s,t) y + F) * innerFactor w (Ξ (s,t)) y =
      loopPhase L (γ · t) (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)) *
        Complex.exp (F + tubeModulusExponent w R y + tubeQuotient w Ξ (s,t) y) := by
  have hy₀ : 0 < ‖y‖ := (by norm_num : (0:ℝ) < 2).trans_le hy
  have hsz : ‖ε • y‖ = ε*‖y‖ := by rw [norm_smul,Real.norm_of_nonneg he.le]
  have hp := hΦ.phase t ht s (ε • y) (by rw [hsz]; exact mul_pos he hy₀)
    (by rwa [hsz])
  have hw₀ := hw.pos hy₀
  have hκ : innerExponent w ε R Φ β (s,t) y =
      Complex.I * (Φ s t (ε • y) : ℂ) + tubeModulusExponent w R y - (Real.log (w ‖y‖) : ℂ) := by
    unfold innerExponent tubeModulusExponent
    rw [LeadingProfile.cutoff_one hy]
    simp only [one_mul,add_sub_cancel]
    push_cast
    ring
  have hp' : loopPhase L (γ · t) (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)) =
      Complex.exp (Complex.I * (Φ s t (ε • y) : ℂ) - (Real.log (w ‖y‖) : ℂ)) *
        GLSolvability.vortex w y := by
    rw [hp,hsz,GLSolvability.vortex,ite_eq_right (norm_pos_iff.mp hy₀),Complex.exp_sub,
      ← Complex.ofReal_exp,Real.exp_log hw₀]
    simp only [PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr he.ne',Complex.ofReal_ne_zero.mpr hy₀.ne',
      Complex.ofReal_ne_zero.mpr hw₀.ne']
  rw [hκ,innerFactor,logPart,coreCut_zero hy,Complex.ofReal_zero,zero_mul,add_zero,sub_zero,
    Complex.ofReal_one,one_mul,hp']
  unfold tubeQuotient
  rw [mul_comm (GLSolvability.vortex w y), ← mul_assoc, ← Complex.exp_add]
  rw [show (Complex.I * (Φ s t (ε • y) : ℂ) + tubeModulusExponent w R y -
      (Real.log (w ‖y‖) : ℂ) + F) +
      Ξ (s,t) y / GLSolvability.vortex w y =
      (Complex.I * (Φ s t (ε • y) : ℂ) - (Real.log (w ‖y‖) : ℂ)) +
      (F + tubeModulusExponent w R y + Ξ (s,t) y / GLSolvability.vortex w y) by ring]
  rw [Complex.exp_add]
  ring

end GPFilament.TerminalField
