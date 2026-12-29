/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationExterior
import GPFilament.Approximation.FarPhaseDecay
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.FarResidualTime

/-! # The spatial Laplacian of the exterior phase rate -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace GPFilament.FirstApproximation

open PhaseKernel FarPhase SlowExterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem spatial_jet_of_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t μ A : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {W : Set ℝ³} (hW : IsOpen W)
    {f : ℝ³ × ℝ → E} {g : ℝ³ → E} {x : ℝ³} (hx : μ • x ∈ W) {k : ℕ}
    (hf : ContDiffOn ℝ ∞ f (W ×ˢ Icc 0 T))
    (hfJ : ‖iteratedFDerivWithin ℝ k f (W ×ˢ Icc 0 T) (μ • x,t)‖ ≤ A)
    (he : ∀ y, μ • y ∈ W → g y = f (μ • y,t)) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ A * |μ|^k := by
  let L : ℝ³ →L[ℝ] ℝ³ × ℝ :=
    (μ • ContinuousLinearMap.id ℝ ℝ³).prod 0
  let F := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ ℝ³ (0,t)
  have hF (y : ℝ³) : F y = (μ • y,t) := by
    change (μ • y + 0, (0:ℝ)+t) = _
    simp only [add_zero,zero_add]
  let V := (fun y : ℝ³ ↦ μ • y) ⁻¹' W
  have hV : IsOpen V := hW.preimage (continuous_id.const_smul μ)
  have hm : MapsTo F V (W ×ˢ Icc 0 T) := fun y hy ↦ by
    rw [hF]; exact ⟨hy,ht⟩
  have h x' (hx' : x' ∈ V) : g x' = (f ∘ F) x' := by
    rw [comp_apply,hF]; exact he _ hx'
  have hg : g =ᶠ[𝓝 x] f ∘ F := Filter.mem_of_superset (hV.mem_nhds hx) h
  have hL : ‖F.contLinear‖ ≤ |μ| := by
    change ‖L+0‖ ≤ _
    rw [add_zero]
    refine opNorm_le_bound _ (abs_nonneg _) fun y ↦ ?_
    change ‖(μ • y,(0:ℝ))‖ ≤ _
    rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,norm_zero,max_eq_left (by positivity)]
  have H := affine_iterated_bound F (hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) hV.uniqueDiffOn
    hm (show x ∈ V from hx) (hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  rw [hF, iteratedFDerivWithin_of_isOpen k hV (show x ∈ V from hx),
    ← (hg.iteratedFDeriv ℝ k).eq_of_nhds] at H
  exact H.trans (mul_le_mul hfJ (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity)
    ((norm_nonneg _).trans hfJ))

theorem laplacian_le_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (x : ℝ³) :
    ‖(Δ f) x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine (norm_sum_le (s := Finset.univ) (fun j : Fin 3 ↦ iteratedFDeriv ℝ 2 f x ![b j,b j])).trans ?_
  calc
    _ ≤ ∑ j : Fin 3, ‖iteratedFDeriv ℝ 2 f x‖ := by
      apply Finset.sum_le_sum
      intro j _
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hb : ‖b j‖ = 1 := b.orthonormal.1 j
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb, mul_one, le_refl]
    _ = _ := by simp

set_option maxHeartbeats 1300000 in
theorem phase_rate_laplacian {L ρ D : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 2 ≤ D) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ : ℝ → ℝ → ℝ³}, 0 < T →
      JetBound 3 (univ ×ˢ Icc 0 T) (uncurry γ) D →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      ∀ x t, t ∈ Icc 0 T →
        ‖(Δ (regularP ρ L γ (timeRate T γ) · t)) x‖ ≤ C * ((Wave.bracket x)^4)⁻¹ := by
  let R := 4*(D+ρ)
  have hD₁ : 1 ≤ D := by linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith
  obtain ⟨A,hA,hLoc⟩ := rateModel_regular_bounds hL hρ (by linarith : 1 ≤ R+1)
    (by linarith : 0 ≤ D) 2
  obtain ⟨B,hB,hFar⟩ := rateModel_tail_bounds hL hD₁ 2 shiftedKernel_smooth
    (uniform_shifted_jets D (by linarith) 2 (A := max (5/4) D) (by positivity))
  let C := 3 * (2*R)^4 * max A B
  have hAB : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hAB' : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hAB',?_⟩
  intro T γ hT hγ _hp x t ht
  let v := timeRate T γ
  have hv : JetBound 2 ((univ : Set ℝ) ×ˢ Icc 0 T) (uncurry v) D :=
    CurveStep.family_rate hT hγ
  let p := regularP ρ L γ v
  obtain ⟨_,hPs⟩ := regular_smooth hρ hL hT hγ.smooth hv.smooth
  by_cases hx : ‖x‖ ≤ R
  · have H := hLoc hT hγ hv
    have he : rateModel L (fun x c ↦ regularKernel ρ (x-c)) γ v = uncurry p := rfl
    rw [he] at H
    have hmem : (1:ℝ) • x ∈ ball (0:ℝ³) (R+1) :=
      mem_ball_zero_iff.mpr (by rw [one_smul]; linarith)
    have hjet := spatial_jet_of_affine hT ht isOpen_ball hmem H.smooth
      (H.bound 2 le_rfl _ ⟨hmem,ht⟩) (g := (p · t)) (fun y _ ↦ by simp)
    norm_num at hjet
    have hBr : Wave.bracket x ≤ 2*R := by
      unfold Wave.bracket
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg R]
    refine (laplacian_le_jet _ _).trans ((mul_le_mul_of_nonneg_left hjet (by norm_num)).trans ?_)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (Wave.bracket_pos x) 4)).mpr
    have hh := pow_le_pow_left₀ (Wave.bracket_pos x).le hBr 4
    dsimp [C]
    calc
      _ ≤ 3*A*(2*R)^4 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 3*(2*R)^4*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hr : R < ‖x‖ := lt_of_not_ge hx
    let r := ‖x‖
    have hr₀ : 0 < r := (by linarith : 0 < R).trans hr
    let μ := r⁻¹
    have hμ : 0 < μ := inv_pos.mpr hr₀
    have hμ' : μ ∈ Icc 0 ((4*D)⁻¹) :=
      ⟨hμ.le,inv_anti₀ (by linarith) (by dsimp [R] at hr; linarith)⟩
    let f := rateModel L (fun x c ↦ shiftedKernel (x,μ,c)) γ v
    have HF := hFar hT hμ' hγ hv
    have hxμ : μ • x ∈ scaledAnnulus := point_in_scaledAnnulus hr₀
    let g (y : ℝ³) := r^2 * p y t
    have he (y : ℝ³) (hy : μ • y ∈ scaledAnnulus) : g y = f (μ • y,t) := by
      have hsep (s : ℝ) : ρ ≤ ‖y-γ s t‖ := by
        have hLower := norm_lower_of_scaledAnnulus hr₀ hy
        have hγs := curve_value_bound hγ s ht
        have hTri := norm_sub_norm_le y (γ s t)
        dsimp only [R] at hr
        linarith
      change r^2 * rateRegular ρ L (γ · t) (v · t) y = _
      rw [rateRegular_eq hρ L _ _ _ hsep,rateModel_shifted hr₀ (y,t)]
      change r^2*((r^2)⁻¹ * f (μ • y,t)) = _
      rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr₀.ne'),one_mul]
    have hjet := spatial_jet_of_affine hT ht scaledAnnulus_open hxμ HF.smooth
      (HF.bound 2 le_rfl _ ⟨hxμ,ht⟩) he
    have hg : ContDiffAt ℝ 2 (p · t) x :=
      ((FarResidual.space_slice hPs ht).contDiffAt).of_le (by simp)
    have hLap := laplacian_smul (r^2) hg
    change (Δ g) x = _ at hLap
    have HL := (laplacian_le_jet g x).trans (mul_le_mul_of_nonneg_left hjet (by norm_num))
    rw [hLap,norm_smul,Real.norm_of_nonneg (sq_nonneg r),abs_of_pos hμ] at HL
    have H : ‖(Δ (p · t)) x‖ ≤ 3*B*(r^4)⁻¹ := by
      have hh := (le_div_iff₀ (pow_pos hr₀ 2)).mpr
        (show ‖(Δ (p · t)) x‖ * r^2 ≤ 3*(B*μ^2) by rwa [mul_comm])
      refine hh.trans_eq ?_
      dsimp [μ]
      field_simp
    have hBr : Wave.bracket x ≤ 2*r := by
      unfold Wave.bracket
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · change 1 + r^2 ≤ (2*r)^2
        nlinarith [show 1 ≤ r by linarith]
    refine H.trans ?_
    have hDen : (Wave.bracket x)^4 ≤ (2*r)^4 :=
      pow_le_pow_left₀ (Wave.bracket_pos x).le hBr 4
    have hRate : (r^4)⁻¹ ≤ 2^4 * ((Wave.bracket x)^4)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos hr₀ 4) (pow_pos (Wave.bracket_pos x) 4)).mpr
      rw [one_mul,← mul_pow]
      exact hDen
    calc
      _ ≤ 3*max A B*(2^4*((Wave.bracket x)^4)⁻¹) := by gcongr; exact le_max_right _ _
      _ = 3*2^4*max A B*((Wave.bracket x)^4)⁻¹ := by ring
      _ ≤ _ := by dsimp [C]; gcongr; linarith

end GPFilament.FirstApproximation
