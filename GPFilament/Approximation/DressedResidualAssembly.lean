/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.DressedResidualExponent

/-! # Core and exterior estimates for the exponent change -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.DressedResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

theorem time_phase {w : ℝ → ℝ} {m N : ℕ} (hm : m+1 ≤ N) :
    Estimate (Valid w N) m outer target (-1) (fun d v y ↦ (J .time added d v y).re * d.T.σ) := by
  have hr := (Estimate.of_symbol (fun d (hd : Valid w N d) ↦ hd.re.mono hm le_rfl)).restrict outer_open outer_full
  obtain ⟨B,hB,hR⟩ := hr
  have hdt : Estimate (Valid w N) m outer eps2 0 (fun d v y ↦ (J .time added d v y).re) := by
    refine ⟨B,hB,fun d hd ↦ ?_⟩
    let L : ((ℝ × d.P) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,d.T.τ)
    have ht : ‖((0:ℝ),d.T.τ)‖ ≤ 1 := by simpa [Prod.norm_def] using tau d hd
    have hL : ‖L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦
        (B.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg B) ht).trans_eq (one_mul _).symm)
    have H := (SymbolCalculus.linear L d.unique (outer_open d)
      ((hR d hd).fderiv_param d.unique (outer_open d))).mono le_rfl
      (mul_le_of_le_one_left (mul_nonneg hB (mul_nonneg (sq_nonneg _) d.G_pos.le)) hL)
    refine symbol_congr H (fun z hz ↦ ?_)
    have hs : Smooth d.K (outer d) d.φ := hd.smooth.mono (prod_mono_right (outer_full d))
    have h := ((smooth_section_right (f := d.φ) hs hz.2).differentiableOn (by simp)) z.1 hz.1
    have he := congrArg (fun B : (ℝ × d.P) →L[ℝ] ℝ ↦ B (0,d.T.τ))
      ((Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z.1 h.hasFDerivWithinAt).fderivWithin (d.unique z.1 hz.1))
    change _ = (paramDeriv d.K d.T.τ d.φ z.1 z.2).re
    rw [time_eq_paramOp d.scale.unique (outer_open d) hs hz.1 hz.2 d.T.τ]
    exact he
  have hσ := (lift (good_sigma (w := w) (a := 0) (b := 0) (N := N) (m := m) outer_open)).linear
    outer_open Complex.reCLM
  have H := (Estimate.mul_real outer_open hdt hσ).reindex
    (B := fun d ↦ d.ε^1*(d.ε^2*d.G)) (fun d _ ↦ by dsimp [eps2,background]; ring) (show (0:ℝ)+0=0 by norm_num)
  have H := (H.trade outer_full).reindex (B := fun d ↦ d.ε^2*d.G^2)
    (fun d _ ↦ by ring) (show (0:ℝ)-(1:ℕ) = -1 by norm_num)
  exact (finish H le_rfl (fun d _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun d _ ↦ size_mono d (by decide : 2 ≤ 6))).congr
      (fun d _ z _ ↦ by simp [uncurry,background])

def potScalar (w : ℝ → ℝ) : Fields ℝ := fun d v y ↦
  -(Real.exp (2*(exponent w d v y).re) * (Real.exp (2*(d.φ v y).re)-1) * ‖baseField w d v y‖^2)

def normalizedSpatial (w : ℝ → ℝ) : Fields ℂ := fun d v y ↦
  spatial w d v y * (-Complex.I * (GLSolvability.vortex w y)⁻¹)

theorem outer_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {N : ℕ} (d : Input)
    (hd : Valid w N d) {z : (ℝ × d.P) × ℝ²} (hz : z ∈ uSet d.K ×ˢ outer d) :
    GLSolvability.psi w (changeExponent w d z.1) z.2 =
      normalizedSpatial w d z.1 z.2 + (-Complex.I) * timeField d z.1 z.2 +
        (-Complex.I) * (potScalar w d z.1 z.2 : ℂ) := by
  have hw₀ := hw.toGL.vortex_ne_zero (show z.2 ≠ 0 from norm_ne_zero_iff.mp
    (by linarith [hz.2.1] : ‖z.2‖ ≠ 0))
  have hB : baseField w d z.1 z.2 = GLSolvability.vortex w z.2 := by
    change GLSolvability.vortex w z.2 + coreCut z.2 * d.Ξ z.1 z.2 = _
    rw [coreCut_zero (by linarith [hz.2.1])]
    simp
  rw [GLSolvability.psi,eq_change hw d hd hz.1 (outer_full d hz.2)]
  have hpot : potentialChange w d z.1 z.2 = (potScalar w d z.1 z.2 : ℂ) * baseField w d z.1 z.2 := by
    simp [potentialChange,potScalar]
  rw [hpot,hB,add_div,add_div]
  have cancel (t : ℂ) :
      t * GLSolvability.vortex w z.2 / (Complex.I * GLSolvability.vortex w z.2) = -Complex.I*t := by
    rw [div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]
    calc
      _ = (-Complex.I*t) * (GLSolvability.vortex w z.2 * (GLSolvability.vortex w z.2)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hw₀,mul_one]
  rw [cancel,cancel]
  simp only [normalizedSpatial,div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]

theorem exp_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C ≥ 0, ∀ d, Valid w (m+1) d →
      IsFieldSymbol w m (C*target d) (-1) 0 (uSet d.K) d.R (changeExponent w d) := by
  let S := Valid w (m+1)
  have okT (d : Input) (_ : S d) : 0 ≤ target d := mul_nonneg (sq_nonneg _) (pow_nonneg d.G_pos.le _)
  have okE (d : Input) (_ : S d) : 0 ≤ eps2 d := mul_nonneg (sq_nonneg _) d.G_pos.le
  have cE (d : Input) (_ : S d) : eps2 d ≤ target d := by
    simpa only [eps2,pow_one,target] using size_mono d (by decide : 1 ≤ 6)
  have coreH := core_h (w := w) hw (show m+1 ≤ m+1 from le_rfl)
  have outerH := outer_h (N := m+1) (m := m+1) hw
  have coreH' := coreH.mono (Nat.le_succ m) le_rfl (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  have outerH' := outerH.mono (Nat.le_succ m) le_rfl (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  have cS := (spatial_bound core_open core_full le_rfl coreH (exponent_core hw le_rfl)).order
    (by norm_num : (-1:ℝ) ≤ 0) okT
  have cTi := (Estimate.mul core_open (time_term (w := w) core_open core_full le_rfl) coreH').reindex
    (fun _ _ ↦ mul_one _) (show (0:ℝ)+0=0 by norm_num)
  have cP := potential_factor core_open core_full (Nat.le_succ m) (p := 0) le_rfl coreH'
    (lift (exponent_re_core hw (Nat.le_succ m)))
  have cP := (Estimate.mul core_open (cP.linear core_open Complex.ofRealCLM) coreH').reindex
    (fun _ _ ↦ mul_one _) (show (0:ℝ)+0=0 by norm_num)
  have c := ((cS.add core_open (finish cTi le_rfl okE cE)).add core_open
    (finish cP le_rfl okE cE)).congr (g := changeExponent w)
      (fun d hd z hz ↦ by
        have hpot : potentialChange w d z.1 z.2 = (potScalar w d z.1 z.2 : ℂ) * baseField w d z.1 z.2 := by
          simp [potentialChange,potScalar]
        change spatial w d z.1 z.2 + timeField d z.1 z.2 * baseField w d z.1 z.2 +
          (potScalar w d z.1 z.2 : ℂ) * baseField w d z.1 z.2 = _
        rw [← hpot]
        exact (eq_change hw d hd hz.1 (core_full d hz.2)).symm)
  have oS := spatial_bound outer_open outer_full le_rfl outerH (exponent_outer hw le_rfl)
  have oSn : Estimate S m outer target (-1) (normalizedSpatial w) :=
    (Estimate.mul outer_open oS ((outerWinv_bound (S := S) (m := m) hw).scalar outer_open (-Complex.I))).reindex
      (fun _ _ ↦ mul_one _) (show (-1:ℝ)+0 = -1 by norm_num)
  have oP := potential_factor outer_open outer_full (Nat.le_succ m) (p := -1) (by norm_num) outerH'
    (lift (exponent_re_outer (Nat.le_succ m)))
  have oTi := (time_term (w := w) (m := m) outer_open outer_full (show m+1 ≤ m+1 from le_rfl)).scalar outer_open (-Complex.I)
  have pr := (oSn.linear outer_open Complex.reCLM).add outer_open (time_phase (w := w) (m := m) le_rfl)
  have pa := (((oSn.linear outer_open Complex.imCLM).order (by norm_num : (-1:ℝ) ≤ 0) okT).add outer_open
    (finish (oTi.linear outer_open Complex.imCLM) le_rfl okE cE)).add outer_open
    (finish (oP.linear outer_open (-ContinuousLinearMap.id ℝ ℝ)) le_rfl okE cE)
  have hr := pr.congr (g := fun d v y ↦ (GLSolvability.psi w (changeExponent w d v) y).re)
    (fun d hd z hz ↦ by
      change _ = (GLSolvability.psi w (changeExponent w d z.1) z.2).re
      rw [outer_eq hw d hd hz]
      simp only [uncurry,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,neg_zero,zero_mul,mul_zero,
        zero_sub,sub_zero,Complex.reCLM_apply,timeField,Complex.mul_im,Complex.ofReal_re,add_zero]
      ring)
  have ha := pa.congr (g := fun d v y ↦ (GLSolvability.psi w (changeExponent w d v) y).im)
    (fun d hd z hz ↦ by
      change _ = (GLSolvability.psi w (changeExponent w d z.1) z.2).im
      rw [outer_eq hw d hd hz]
      change (normalizedSpatial w d z.1 z.2).im + ((-Complex.I) * timeField d z.1 z.2).im -
        potScalar w d z.1 z.2 = _
      simp only [Complex.add_im,Complex.mul_im,Complex.neg_im,Complex.neg_re,Complex.I_re,
        Complex.I_im,neg_zero,zero_mul,Complex.ofReal_re,zero_add,neg_one_mul,sub_eq_add_neg])
  obtain ⟨Cc,hCc,hc⟩ := c
  obtain ⟨Cr,hCr,hr⟩ := hr
  obtain ⟨Ca,hCa,ha⟩ := ha
  let W : Region := fun _ ↦ {y | 1 < ‖y‖ ∧ ‖y‖ < 5}
  have hwOpen (d : Input) : IsOpen (W d) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have overlap (p : ℝ) (A : ℂ →L[ℝ] ℝ) :
      Estimate S m W target p (fun d v y ↦ A (GLSolvability.psi w (changeExponent w d v) y)) := by
    have hc₀ : 0 < w 1 := hw.pos zero_lt_one
    have hCoeff : ContDiff ℝ ∞ (fun y : ℝ² ↦ -Complex.I*reciprocal (w 1) (GLSolvability.vortex w y)) :=
      contDiff_const.mul ((reciprocal_smooth hc₀).comp hw.toGL.contDiff_vortex)
    have h := (Estimate.mul core_open (show Estimate S m core target 0 (changeExponent w) from ⟨Cc,hCc,hc⟩)
      (core_fixed (S := S) (m := m) hCoeff)).reindex (fun _ _ ↦ mul_one _) (zero_add _)
    have H := (h.lower_core p okT).restrict hwOpen (fun d y hy ↦ mem_ball_zero_iff.mpr hy.2)
    refine (H.congr (g := fun d v y ↦ GLSolvability.psi w (changeExponent w d v) y) (fun d _ z hz ↦ ?_)).linear hwOpen A
    have h0 := norm_ne_zero_iff.mp (by linarith [hz.2.1] : ‖z.2‖ ≠ 0)
    have hW : w 1 ≤ ‖GLSolvability.vortex w z.2‖ := by
      rw [hw.toGL.norm_vortex_eq h0]
      exact hw.toGL.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one)
        (mem_Ici.mpr (zero_le_one.trans hz.2.1.le)) hz.2.1.le
    change changeExponent w d z.1 z.2 * (-Complex.I * reciprocal (w 1) (GLSolvability.vortex w z.2)) =
      changeExponent w d z.1 z.2 / (Complex.I * GLSolvability.vortex w z.2)
    rw [reciprocal_eq hc₀ hW,div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I]
  obtain ⟨Dr,hDr,hdr⟩ := overlap (-1) Complex.reCLM
  obtain ⟨Da,hDa,hda⟩ := overlap 0 Complex.imCLM
  let C₀ := max Cc (max (max Dr Cr) (max Da Ca))
  have hC₀ : 0 ≤ C₀ := hCc.trans (le_max_left _ _)
  have cover (d : Input) : W d ∪ outer d = {y | 1 < ‖y‖ ∧ ‖y‖ < d.R} := by
    ext y
    have hR := d.scale.scales.2.2.2.1
    constructor
    · rintro (hy | hy)
      · exact ⟨hy.1,by linarith [hy.2]⟩
      · exact ⟨by linarith [hy.1],hy.2⟩
    · intro hy
      by_cases h : ‖y‖ < 5
      · exact Or.inl ⟨hy.1,h⟩
      · exact Or.inr ⟨by linarith [le_of_not_gt h],hy.2⟩
  have widen (d : Input) (hd : S d) {x y : ℝ} (h : x ≤ y) : x*target d ≤ y*target d :=
    mul_le_mul_of_nonneg_right h (okT d hd)
  refine ⟨C₀,hC₀,fun d hd ↦ ⟨(hc d hd).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (okT d hd)),?_,?_⟩⟩
  · rw [← cover d]
    exact union_normal ((hdr d hd).mono le_rfl (widen d hd ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _))))) ((hr d hd).mono le_rfl
        (widen d hd ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))))
      (hwOpen d) (outer_open d)
  · rw [← cover d]
    exact union_normal ((hda d hd).mono le_rfl (widen d hd ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))) ((ha d hd).mono le_rfl
        (widen d hd ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      (hwOpen d) (outer_open d)

end GPFilament.DressedResidual

end
