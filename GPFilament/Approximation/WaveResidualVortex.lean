/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualEnvelope
public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Inner.LeadingProfileRadialBounds
public import GPFilament.Planar.RadialWeights

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.WaveResidual

open SymbolCalculus PhaseKernel LeadingProfile ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fixed_weighted {m : ℕ} {B p : ℝ} {D : Set ℝ²} {f : ℝ² → E}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (h : ∀ i ≤ m, ∀ y ∈ D, ‖iteratedFDeriv ℝ i f y‖ ≤ B*scale y^(p-(i:ℝ)))
    {K : Set Q} (hK : UniqueDiffOn ℝ K) :
    IsSymbol m B p K D (fun _ y ↦ f y) := by
  refine ⟨hf.comp contDiff_snd.contDiffOn (fun z hz ↦ hz.2),fun v hv y hy i hi ↦ ?_⟩
  let L := ContinuousLinearMap.snd ℝ Q ℝ²
  let A := (dilateAt (scale y) y).comp L.toContinuousAffineMap
  have hA : MapsTo A (domain K D y) D := fun z hz ↦ hz.2
  have hx : (v,0) ∈ domain K D y := center_mem hv hy
  have he : A (v,0) = y := by change y + scale y • (0:ℝ²) = y; simp
  have hl : ‖A.contLinear‖ ≤ scale y := by
    change ‖(scale y • ContinuousLinearMap.id ℝ ℝ²).comp L‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (scale_pos y).le,ContinuousLinearMap.norm_id,mul_one]
    exact mul_le_of_le_one_right (scale_pos y).le (ContinuousLinearMap.norm_snd_le _ _ _)
  have H := affine_iterated_bound A hD.uniqueDiffOn (domain_uniqueDiff hK hD y) hA hx
    (hf.of_le (by simp : (i:ℕ∞ω) ≤ ∞))
  rw [he,iteratedFDerivWithin_of_isOpen _ hD hy] at H
  refine H.trans ((mul_le_mul (h i hi y hy) (pow_le_pow_left₀ (norm_nonneg _) hl _)
    (by positivity) ((norm_nonneg _).trans (h i hi y hy))).trans_eq ?_)
  rw [← Real.rpow_natCast (scale y) i,mul_assoc,← Real.rpow_add (scale_pos y)]
  rw [sub_add_cancel]
  rfl

theorem radial_fixed {m : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hs : p ≤ 0) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hr : RadialBound m p f) :
    ∃ B ≥ 0, ∀ {K : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      (∀ y ∈ D, 1 ≤ ‖y‖) → IsSymbol m B p K D (fun _ y ↦ f ‖y‖) := by
  obtain ⟨_,A,hA,hA'⟩ := hr
  choose C hC hC' using exists_radial_to_cartesian_bound
  let J := ∑ i ∈ Finset.range (m+1), C i
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ ↦ hC i
  let B := J*A*2^((m:ℝ)-p)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro K D hK hD hD'
  refine fixed_weighted hD (hf.comp (norm_smooth_off_zero.mono ?_) (fun y hy ↦ ?_))
    (fun i hi y hy ↦ ?_) hK
  · intro y hy
    exact norm_pos_iff.mp (zero_lt_one.trans_le (hD' y hy))
  · exact zero_lt_one.trans_le (hD' y hy)
  · have H := hC' i hf (fun j hj r hr ↦ hA' j (hj.trans hi) r hr) y (hD' y hy)
    have hCi : C i ≤ J := Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_range_succ_iff.mpr hi)
    have hr₀ : 0 < ‖y‖ := zero_lt_one.trans_le (hD' y hy)
    have hr' : scale y ≤ 2*‖y‖ := by dsimp [scale]; linarith [hD' y hy]
    have hExp : p-(i:ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hp : (scale y)^(p-(i:ℝ)) * 2^((m:ℝ)-p) ≥ ‖y‖^(p-(i:ℝ)) := by
      have hh := Real.rpow_le_rpow_of_nonpos (scale_pos y) hr' hExp
      rw [Real.mul_rpow (by norm_num) hr₀.le] at hh
      have H' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2^((i:ℝ)-p) from by positivity)
      rw [mul_comm ((2:ℝ)^(p-(i:ℝ))),mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        show p-(i:ℝ)+((i:ℝ)-p)=0 by ring,Real.rpow_zero,mul_one] at H'
      refine H'.trans ?_
      have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (sub_le_sub_right hi' p)) (Real.rpow_nonneg (scale_pos y).le _)
    refine H.trans ?_
    dsimp [B]
    calc
      _ ≤ J*A*‖y‖^(p-(i:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi hA) (Real.rpow_nonneg hr₀.le _)
      _ ≤ J*A*((scale y)^(p-(i:ℝ))*2^((m:ℝ)-p)) := mul_le_mul_of_nonneg_left hp (mul_nonneg hJ hA)
      _ = _ := by ring

theorem vortex_defect_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      (∀ y ∈ D, 1 ≤ ‖y‖) → IsSymbol m B (-2) K D (fun _ y ↦ 1-w ‖y‖^2) :=
  radial_fixed (by norm_num) (contDiffOn_const.sub (hw.contDiffOn_infty.pow 2)) (profile_sq_defect_order hw m)

theorem vortex_weighted_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      (∀ y ∈ D, 3 < ‖y‖) → IsSymbol m B 0 K D (fun _ y ↦ GLSolvability.vortex w y) := by
  obtain ⟨B,hB,h⟩ := vortex_jets hw m
  refine ⟨B,hB,fun hK hD hD' ↦ fixed_weighted hD hw.toGL.contDiff_vortex.contDiffOn ?_ hK⟩
  exact fun n hn y hy ↦ h n hn y (hD' y hy)

def vortexLogDerivative (w : ℝ → ℝ) (i : Fin 2) (y : ℝ²) : ℂ :=
  fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single i 1) / GLSolvability.vortex w y

theorem vortex_jets_eq {w : ℝ → ℝ} (K : Set Q) (τ : Q) (v : ℝ × Q) (y : ℝ²) :
    D K τ .along (vortexFamily w) v y = 0 ∧
      ∀ j, D K τ (.normal j) (vortexFamily w) v y =
        fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1) := by
  exact ⟨by simp [D,alongDeriv,vortexFamily],fun _ ↦ rfl⟩

theorem vortexLogDerivative_re {w : ℝ → ℝ} (hw : IsVortexProfile w) (i : Fin 2)
    {y : ℝ²} (hy : y ≠ 0) :
    (vortexLogDerivative w i y).re =
      -(fderiv ℝ (fun z : ℝ² ↦ 1-w ‖z‖^2) y (EuclideanSpace.single i 1))*(w ‖y‖)⁻¹^2/2 := by
  let W := GLSolvability.vortex w
  have hd := ((hw.toGL.contDiff_vortex.differentiable (by simp) y).hasFDerivAt.norm_sq.const_sub 1).fderiv
  have he : (fun z : ℝ² ↦ 1-w ‖z‖^2) =ᶠ[𝓝 y] fun z ↦ 1-‖W z‖^2 := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show y ∈ ({0}ᶜ : Set ℝ²) from hy)] with z hz
    rw [hw.toGL.norm_vortex_eq (mem_compl_singleton_iff.mp hz)]
  rw [he.fderiv_eq,hd,vortexLogDerivative]
  let a := fderiv ℝ W y (EuclideanSpace.single i 1)
  have hc : ‖W y‖ = w ‖y‖ := hw.toGL.norm_vortex_eq hy
  simp [innerSL_apply_apply]
  change (a/W y).re = (2*(a.re*(W y).re)+2*(a.im*(W y).im))*(w ‖y‖^2)⁻¹/2
  rw [Complex.div_re,Complex.normSq_eq_norm_sq,hc]
  ring


theorem core_vortex_defect_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set Q}, UniqueDiffOn ℝ K →
      IsSymbol m B (-2) K (ball 0 5) (fun _ y ↦ 1-w ‖y‖^2) := by
  let f : ℝ² → ℝ := fun y ↦ 1-‖GLSolvability.vortex w y‖^2
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp hw.toGL.contDiff_vortex)
  obtain ⟨J,hJ,h⟩ := compact_model_bound isOpen_univ (isCompact_closedBall (0:ℝ²) 5)
    (subset_univ _) hf.contDiffOn m
  have he (y : ℝ²) : f y = 1-w ‖y‖^2 := by
    by_cases hy : y = 0
    · simp [f,hy,GLSolvability.vortex,hw.toGL.apply_zero]
    · simp [f,hw.toGL.norm_vortex_eq hy]
  have H (n : ℕ) (hn : n ≤ m) (y : ℝ²) (hy : y ∈ ball (0:ℝ²) 5) :
      ‖iteratedFDeriv ℝ n f y‖ ≤ (J*(6:ℝ)^(m+2))*scale y^((-2:ℝ)-n) := by
    have H := h n hn y (ball_subset_closedBall hy)
    rw [iteratedFDerivWithin_univ] at H
    refine H.trans ?_
    have hr : scale y ≤ 6 := by dsimp [scale]; linarith [mem_ball_zero_iff.mp hy]
    have hn' : scale y^(n+2) ≤ (6:ℝ)^(m+2) :=
      (pow_le_pow_left₀ (scale_pos y).le hr _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [show (-2:ℝ)-n = -((n+2:ℕ):ℝ) by push_cast; ring,Real.rpow_neg (scale_pos y).le,
      Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (pow_pos (scale_pos y) _)]
    exact mul_le_mul_of_nonneg_left hn' hJ
  refine ⟨J*(6:ℝ)^(m+2),by positivity,fun hK ↦ ?_⟩
  exact symbol_congr (fixed_weighted isOpen_ball hf.contDiffOn H hK) (fun z hz ↦ he z.2)

theorem vortex_log_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      (∀ y ∈ D, 3 < ‖y‖) → ∀ i : Fin 2,
      IsSymbol m B (-1) K D (fun _ y ↦ vortexLogDerivative w i y) ∧
        IsSymbol m B (-3) K D (fun _ y ↦ ((vortexLogDerivative w i y).re : ℂ)) := by
  obtain ⟨J,hJ,hW⟩ := vortex_weighted_symbol (Q := Q) hw (m+1)
  obtain ⟨R,hR,hR'⟩ := radial_fixed (Q := Q) (m := m) (p := 0)
    (f := fun s ↦ (w s)⁻¹) le_rfl (profile_inv_order hw m).1 (profile_inv_order hw m)
  obtain ⟨B,hB,hB'⟩ := vortex_defect_symbol (Q := Q) hw (m+1)
  let C := (2:ℝ)^m*((2:ℝ)^m*J*(‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖*J))*((2:ℝ)^m*R*R) +
    ‖(-1/2 : ℂ)‖*((2:ℝ)^m*B*((2:ℝ)^m*R*R))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro K D hK hD hD' i
  have hw' := hW hK hD hD'
  have hr' := hR' hK hD (fun y hy ↦ (by norm_num : (1:ℝ) ≤ 3).trans (hD' y hy).le)
  have hd' := hB' hK hD (fun y hy ↦ (by norm_num : (1:ℝ) ≤ 3).trans (hD' y hy).le)
  let A := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1 : ℝ²)
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f (EuclideanSpace.single i 1)‖ ≤ _
    exact (f.le_opNorm _).trans_eq (by rw [EuclideanSpace.orthonormal_single.1 i,mul_one,one_mul])
  let A' := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1 : ℝ²)
  have hA' : ‖A'‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f (EuclideanSpace.single i 1)‖ ≤ _
    exact (f.le_opNorm _).trans_eq (by rw [EuclideanSpace.orthonormal_single.1 i,mul_one,one_mul])
  have hNorm : IsSymbol m J (-1) K D (fun _ y ↦ fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single i 1)) := by
    have H := SymbolCalculus.linear A hK hD (hw'.fderiv_normal hK hD)
    have H' := H.mono le_rfl (mul_le_of_le_one_left hJ hA)
    rw [zero_sub] at H'
    exact symbol_congr H' (fun _ _ ↦ rfl)
  have hDef : IsSymbol m B (-3) K D (fun _ y ↦ fderiv ℝ (fun z : ℝ² ↦ 1-w ‖z‖^2) y (EuclideanSpace.single i 1)) := by
    have H := SymbolCalculus.linear A' hK hD (hd'.fderiv_normal hK hD)
    have H' := H.mono le_rfl (mul_le_of_le_one_left hB hA')
    rw [show (-2:ℝ)-1 = -3 by norm_num] at H'
    exact symbol_congr H' (fun _ _ ↦ rfl)
  have hR₀ := Envelope.ofSymbol hr'
  have hR₁ := hR₀.ofReal hK hD
  have hR₂ := hR₁.mul hK hD hR₁
  have hWc := ((Envelope.ofSymbol (hw'.mono (Nat.le_succ m) le_rfl)).linear hK hD
    (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  have hLog := ((Envelope.ofSymbol hNorm).mul hK hD hWc).mul hK hD hR₂
  have hReal := (((Envelope.ofSymbol hDef).ofReal hK hD).mul hK hD hR₂).scalar hK hD (-1/2)
  refine ⟨Envelope.toSymbol ((hLog.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)),
    Envelope.toSymbol ((hReal.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_))⟩
  · have hy : z.2 ≠ 0 := by intro e; have H := hD' z.2 hz.2; norm_num [e] at H
    let W := GLSolvability.vortex w z.2
    have hW₀ : W ≠ 0 := hw.toGL.vortex_ne_zero hy
    have hEq : ‖W‖ = w ‖z.2‖ := hw.toGL.norm_vortex_eq hy
    change (fderiv ℝ (GLSolvability.vortex w) z.2 (EuclideanSpace.single i 1)* (starRingEnd ℂ) W)*
      ((((w ‖z.2‖)⁻¹:ℝ):ℂ)*(((w ‖z.2‖)⁻¹:ℝ):ℂ)) = _
    change _ = _ / W
    apply (eq_div_iff hW₀).mpr
    have H : W*(starRingEnd ℂ) W = ((w ‖z.2‖)^2 : ℝ) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hEq]
    have hn : (w ‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [← hEq]; exact norm_ne_zero_iff.mpr hW₀)
    push_cast at H ⊢
    rw [show ∀ z a b : ℂ, z*a*(b*b)*W = z*(W*a)*b^2 from fun z a b ↦ by ring, H]
    field_simp [hn]
  · simp only [Real.rpow_zero,mul_one]
    dsimp [C]
    calc
      _ = ((2:ℝ)^m*((2:ℝ)^m*J*(‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖*J))*
        ((2:ℝ)^m*R*R))*scale y^(-1:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg (scale_pos y).le _)
  · have hy : z.2 ≠ 0 := by intro e; have H := hD' z.2 hz.2; norm_num [e] at H
    rw [show uncurry (fun _ y ↦ ((vortexLogDerivative w i y).re : ℂ)) z =
      ((vortexLogDerivative w i z.2).re : ℂ) from rfl, vortexLogDerivative_re hw i hy]
    simp only [uncurry,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  · simp only [Real.rpow_zero,mul_one]
    dsimp [C]
    calc
      _ = (‖(-1/2 : ℂ)‖*((2:ℝ)^m*B*((2:ℝ)^m*R*R)))*scale y^(-3:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg (scale_pos y).le _)

end GPFilament.WaveResidual
