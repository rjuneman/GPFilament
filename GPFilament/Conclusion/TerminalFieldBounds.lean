/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
public import GPFilament.Conclusion.TerminalFieldAnnulus
public import GPFilament.Conclusion.TerminalFieldExterior
import GPFilament.Conclusion.TerminalFieldCoordinates
import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Approximation.StageResidualProfile
import GPFilament.Approximation.TubeCutoffGeometry

/-! # Pointwise modulus and exterior derivative estimates -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.TerminalField

open PhaseKernel ProfileUpdate SymbolCalculus TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fibre" => ℝ × ℝ²

set_option maxHeartbeats 1000000 in
theorem carrier_split_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ) (hPer : Periodic γ L)
    {U F : ℝ³ → ℂ} {Z : E → ℝ³} {g : E → ℂ} {p : E} (hx : Z p ∉ range γ)
    (hU : DifferentiableAt ℝ U (Z p)) (hF : DifferentiableAt ℝ F (Z p))
    (hZ : DifferentiableAt ℝ Z p) (hg : DifferentiableAt ℝ g p)
    {e : E ≃L[ℝ] ℝ³} (he : fderiv ℝ Z p = (e : E →L[ℝ] ℝ³))
    (hEq : (U ∘ Z) =ᶠ[𝓝 p] (fun q ↦ loopPhase L γ (Z q) * Complex.exp (F (Z q)+g q))) :
    ‖fieldError L γ U (Z p)‖ ≤ ‖U (Z p)‖ *
      (‖fderiv ℝ F (Z p)‖ + ‖fderiv ℝ g p‖ * ‖(e.symm : ℝ³ →L[ℝ] E)‖) := by
  let G (q : E) := F (Z q)+g q
  let Lf := fderiv ℝ F (Z p)
  let Lg := fderiv ℝ g p
  let Lz := fderiv ℝ Z p
  let Li : ℝ³ →L[ℝ] E := e.symm
  let Ld := fieldError L γ U (Z p)
  let u := U (Z p)
  have hD : HasFDerivAt G (Lf.comp Lz+Lg) p :=
    ((hF.hasFDerivAt.comp p hZ.hasFDerivAt).add hg.hasFDerivAt)
  have H := carrier_pullback hL hγ hPer hx hU hZ hD.differentiableAt hEq
  have hEqL : Ld.comp Lz = u • (Lf.comp Lz+Lg) := by
    change Ld.comp Lz = u • fderiv ℝ G p at H
    exact H.trans (congrArg (u • ·) hD.fderiv)
  have hC : 0 ≤ ‖u‖*(‖Lf‖+‖Lg‖*‖Li‖) := by positivity
  change ‖Ld‖ ≤ ‖u‖*(‖Lf‖+‖Lg‖*‖Li‖)
  refine opNorm_le_bound Ld hC fun z ↦ ?_
  have hInv : Lz (Li z) = z := by
    change fderiv ℝ Z p (e.symm z) = z
    rw [he]
    exact e.apply_symm_apply z
  have h := DFunLike.congr_fun hEqL (Li z)
  change Ld (Lz (Li z)) = u*(Lf (Lz (Li z))+Lg (Li z)) at h
  rw [hInv] at h
  rw [h,norm_mul]
  have hG := (Lg.le_opNorm (Li z)).trans (mul_le_mul_of_nonneg_left (Li.le_opNorm z) (norm_nonneg Lg))
  calc
    _ ≤ ‖u‖ *(‖Lf‖*‖z‖+‖Lg‖*(‖Li‖*‖z‖)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (Lf.le_opNorm z) hG)) (norm_nonneg u)
    _ = _ := by ring


/-- The modulus uses only the real exponent and the compact correction. -/
theorem tube_modulus_lower {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {T R H ε : ℝ} {κ Ξ : (ℝ × ℝ) → ℝ² → ℂ},
      0 < T → 5 ≤ R → 0 ≤ ε*H → ε*H ≤ 1 →
      IsSmallBackground w 0 H ε (Icc 0 T) R κ Ξ →
      ∀ p ∈ (univ : Set ℝ) ×ˢ Icc 0 T, ∀ y ∈ ball 0 R,
        w ‖y‖ - C*(ε*H) ≤ ‖Complex.exp (κ p y)*innerFactor w (Ξ p) y‖ := by
  obtain ⟨B,hB,hΞ⟩ := InnerField.complex_field_symbol (P := ℝ) hw 0
  obtain ⟨J,hJ,hParts⟩ := InnerField.correction_parts_symbol (P := ℝ) hw 0
  let K := J*B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K+(1+K)^2,by positivity,?_⟩
  intro T R H ε κ Ξ hT hR hH hH₁ hBg p hp y hy
  have ht := uniqueDiffOn_Icc hT
  have hx := hΞ ht hR hH hBg.correction
  obtain ⟨hCut,hLog⟩ := hParts ht hR (mul_nonneg hB hH) hx
  have hCutB := symbol_bound hCut hp hy le_rfl
  have hLogB := symbol_bound hLog hp hy (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,rescale_zero,Real.rpow_zero,mul_one] at hCutB hLogB
  change ‖(coreCut y : ℂ)*Ξ p y‖ ≤ J*(B*(ε*H)) at hCutB
  change ‖logPart w (Ξ p) y‖ ≤ J*(B*(ε*H)) at hLogB
  have hκ := symbol_bound hBg.modulus hp hy (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,rescale_zero,Real.rpow_neg_one] at hκ
  have hκ' : |(κ p y).re| ≤ ε*H := hκ.trans
    (mul_le_of_le_one_right hH (inv_le_one_of_one_le₀ (one_le_scale y)))
  let z := κ p y+logPart w (Ξ p) y
  let V := GLSolvability.vortex w y+(coreCut y : ℂ)*Ξ p y
  have hV : ‖V‖ ≤ 1+K := by
    refine (norm_add_le ..).trans (add_le_add (ProfileUpdate.vortex_norm_le_one hw y) ?_)
    exact hCutB.trans (by dsimp [K]; nlinarith only [mul_le_mul_of_nonneg_left hH₁ hK])
  have hwV : w ‖y‖ ≤ ‖V‖ + K*(ε*H) := by
    have h := norm_sub_le V ((coreCut y : ℂ)*Ξ p y)
    rw [show V-(coreCut y : ℂ)*Ξ p y = GLSolvability.vortex w y by dsimp [V]; abel,
      ← vortex_eq,hw.norm_vortex] at h
    exact h.trans (add_le_add_right (hCutB.trans_eq (by dsimp [K]; rw [mul_assoc])) _)
  have hz : -(1+K)*(ε*H) ≤ z.re := by
    have h := (Complex.abs_re_le_norm _).trans hLogB
    dsimp [z,K]
    linarith only [neg_le_of_abs_le h,neg_le_of_abs_le hκ']
  have he : 1-(1+K)*(ε*H) ≤ Real.exp z.re :=
    (show 1-(1+K)*(ε*H) ≤ z.re+1 by linarith only [hz]).trans (Real.add_one_le_exp _)
  have hU : Complex.exp (κ p y)*innerFactor w (Ξ p) y = V*Complex.exp z := by
    unfold innerFactor z V
    rw [Complex.exp_add]
    ring
  rw [hU,norm_mul,Complex.norm_exp]
  have h₁ := mul_le_mul_of_nonneg_left he (norm_nonneg V)
  have h₂ := mul_le_mul_of_nonneg_right hV (mul_nonneg (by positivity : 0 ≤ 1+K) hH)
  nlinarith only [h₁,h₂,hwV]

set_option maxHeartbeats 1500000 in
theorem annulus_error {L ε r : ℝ} (hL : 0 < L) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hr : 0 < r) (hr₁ : r ≤ 1) {T R H J K D : ℝ}
    (hT : 0 < T) (hH : 1 ≤ H) (hHε : ε*H ≤ 1) (hJ : 0 ≤ J) (hK : 0 ≤ K) (_hD : 0 ≤ D)
    {γ e₁ e₂ : ℝ → ℝ → ℝ³} {t s : ℝ} {y : ℝ²} (ht : t ∈ Icc 0 T)
    (hy : y ∈ puncturedDisc R) (hεy : ε*scale y ≤ 2) (hry : r ≤ ε*‖y‖)
    {Ξ : (ℝ × ℝ) → ℝ² → ℂ} {w : ℝ → ℝ}
    (hM : IsSymbol 1 J (-2) ((univ : Set ℝ) ×ˢ Icc 0 T) (puncturedDisc R) (fun _ z ↦ tubeModulusExponent w R z))
    (hQ : IsSymbol 1 (K*(ε*H)) 0 (univ ×ˢ Icc 0 T) (puncturedDisc R) (tubeQuotient w Ξ))
    {U F : ℝ³ → ℂ}
    (hγ : ContDiff ℝ ∞ (γ · t)) (hPer : Periodic (γ · t) L)
    {e : Fibre ≃L[ℝ] ℝ³} (hInv : ‖(e.symm : ℝ³ →L[ℝ] Fibre)‖ ≤ D) :
    let Z (z : Fibre) := tubePoint (γ · t) (e₁ · t) (e₂ · t) z.1 z.2
    let p : Fibre := (s,ε • y)
    let x := Z p
    let g (q : Fibre) := tubeModulusExponent w R (ε⁻¹ • q.2) + tubeQuotient w Ξ (q.1,t) (ε⁻¹ • q.2)
    x ∉ range (γ · t) → HasFDerivAt Z (e : Fibre →L[ℝ] ℝ³) p →
    DifferentiableAt ℝ U x → DifferentiableAt ℝ F x →
    ‖fderiv ℝ F x‖ ≤ ε*H → |(F x).re| ≤ ε*H →
    (U ∘ Z) =ᶠ[𝓝 p] (fun q ↦ loopPhase L (γ · t) (Z q) * Complex.exp (F (Z q)+g q)) →
    |‖U x‖-1| + ‖fieldError L (γ · t) U x‖ ≤
      Real.exp (1+J+K) * ((1+J+K)+(1+D*(2*J+2*K))) * H*ε/r^3 := by
  intro Z p x g hx hZ hU hF hFD hF₀ hEq
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  obtain ⟨hMd,hMdB⟩ := physical_slice_symbol hT he (puncturedDisc_open R) hM ht hy hεy (s := s)
  obtain ⟨hQd,hQdB⟩ := physical_slice_symbol hT he (puncturedDisc_open R) hQ ht hy hεy (s := s)
  have hgd : DifferentiableAt ℝ g p := hMd.add hQd
  have hy₀ : 0 < scale y := scale_pos y
  have hrs : r ≤ ε*scale y := hry.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) he.le)
  have hM₀ := symbol_bound hM (show (s,t) ∈ (univ : Set ℝ) ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩) hy (Nat.zero_le _)
  have hQ₀ := symbol_bound hQ (show (s,t) ∈ (univ : Set ℝ) ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩) hy (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,rescale_zero] at hM₀ hQ₀
  rw [Real.rpow_neg (scale_pos y).le,Real.rpow_two] at hM₀ hMdB
  rw [Real.rpow_zero,mul_one] at hQ₀ hQdB
  have hgs : g p = tubeModulusExponent w R y + tubeQuotient w Ξ (s,t) y := by
    dsimp [p,g]
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hs₁ : 1 ≤ scale y := one_le_scale y
  have hS₀ : J*(scale y^2)⁻¹ ≤ J := mul_le_of_le_one_right hJ
    (inv_le_one_of_one_le₀ (one_le_pow₀ hs₁))
  have hg₀ : ‖g p‖ ≤ J*(scale y^2)⁻¹ + K*(ε*H) := by
    rw [hgs]
    exact (norm_add_le ..).trans (add_le_add hM₀ hQ₀)
  let a := 1+J+K
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hA : |(F x+g p).re| ≤ a := by
    refine (abs_add_le ..).trans ((add_le_add hF₀ ((Complex.abs_re_le_norm _).trans hg₀)).trans ?_)
    dsimp [a]
    linarith only [hHε,hS₀,mul_le_of_le_one_right hK hHε]
  have hRe : (F x+g p).re ≤ a := (le_abs_self _).trans hA
  have hUn : ‖U x‖ = Real.exp (F x+g p).re :=
    (congrArg norm hEq.eq_of_nhds).trans (carrier_norm hL hγ hPer hx _)
  have hUv : ‖U x‖ ≤ Real.exp a := hUn.le.trans (Real.exp_le_exp.mpr hRe)
  have hR3 : r^3 ≤ 1 := pow_le_one₀ hr.le hr₁
  have he2 : ε^2 ≤ ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have heH : ε ≤ ε*H := le_mul_of_one_le_right he.le hH
  have hBase : ε*H ≤ H*ε/r^3 := by
    rw [mul_comm ε H]
    exact (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (by positivity) hR3)
  have hLogV : J*(scale y^2)⁻¹ ≤ J*(H*ε/r^3) := by
    have hh : r^2 ≤ (ε*scale y)^2 := pow_le_pow_left₀ hr.le hrs 2
    apply mul_le_mul_of_nonneg_left _ hJ
    rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
    calc
      _ = r^3/(scale y^2) := by ring
      _ ≤ ((ε*scale y)^2*r)/(scale y^2) := div_le_div_of_nonneg_right
        (by simpa only [show (3:ℕ) = 2+1 by rfl,pow_succ] using mul_le_mul_of_nonneg_right hh hr.le)
        (by positivity)
      _ = ε^2*r := by field_simp [hy₀.ne']
      _ ≤ H*ε := (mul_le_of_le_one_right (by positivity) hr₁).trans (he2.trans (by simpa only [mul_comm] using heH))
  have hLogD : 2*(J*(scale y^2)⁻¹)/(ε*scale y) ≤ 2*J*(H*ε/r^3) := by
    have hh : r^3 ≤ (ε*scale y)^3 := pow_le_pow_left₀ hr.le hrs 3
    rw [← mul_div_assoc (2*J) (H*ε)]
    apply (le_div_iff₀ (by positivity : 0 < r^3)).mpr
    calc
      _ ≤ (2*(J*(scale y^2)⁻¹)/(ε*scale y))*(ε*scale y)^3 :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2*J*ε^2 := by field_simp [he.ne',hy₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (he2.trans (by simpa only [mul_comm] using heH)) (by positivity)
  have hQD : 2*(K*(ε*H))/(ε*scale y) ≤ 2*K*(H*ε/r^3) := by
    rw [← mul_div_assoc (2*K) (H*ε)]
    apply (le_div_iff₀ (by positivity : 0 < r^3)).mpr
    calc
      _ = 2*K*(H*ε)*(r^3/(ε*scale y)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_iff₀ (by positivity)).mpr (by
          rw [one_mul]
          have hh : r^3 ≤ r := by
            rw [show (3:ℕ) = 2+1 by rfl,pow_succ]
            exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hr₁)
          exact hh.trans hrs))
  have hGd : ‖fderiv ℝ g p‖ ≤ (2*J+2*K)*(H*ε/r^3) := by
    rw [show fderiv ℝ g p = _ from (hMd.hasFDerivAt.add hQd.hasFDerivAt).fderiv]
    exact ((norm_add_le ..).trans (add_le_add (hMdB.trans hLogD) (hQdB.trans hQD))).trans_eq (by ring)
  have hE := carrier_split_bound (Z := Z) (p := p) (e := e) hL hγ hPer hx hU hF hZ.differentiableAt hgd hZ.fderiv hEq
  have hE' : ‖fieldError L (γ · t) U x‖ ≤
      Real.exp a*((1+D*(2*J+2*K))*(H*ε/r^3)) := by
    refine hE.trans (mul_le_mul hUv ?_ (by positivity) (Real.exp_pos _).le)
    calc
      _ ≤ H*ε/r^3 + ((2*J+2*K)*(H*ε/r^3))*D :=
        add_le_add (hFD.trans hBase) (mul_le_mul hGd hInv (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hV : |‖U x‖-1| ≤ Real.exp a*(a*(H*ε/r^3)) := by
    rw [hUn,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp]
    refine (norm_exp_sub_one_strip ((F x+g p).re : ℂ) ha (by simpa using hRe)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_add_le ..).trans ((add_le_add (hF₀.trans hBase)
      ((Complex.abs_re_le_norm _).trans (hg₀.trans
        (add_le_add hLogV (mul_le_mul_of_nonneg_left hBase hK))))).trans_eq (by dsimp [a]; ring))
  exact (add_le_add hV hE').trans_eq (by dsimp [a]; ring)

end GPFilament.TerminalField
