/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticEnergyMatrix
import GPFilament.Phase.ParametricIntegral
import GPFilament.Curve.Coefficients
import GPFilament.Approximation.ModulationTime

/-! # The norm derivative and the time variation of the Gram coefficient -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament.SymplecticEnergy

open NormalKernel
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) (s : ℝ) :
    ContDiffOn ℝ ∞ (f s) (Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hr ↦ ⟨mem_univ _,hr⟩)

theorem spaceSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f · t) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ ↦ ⟨mem_univ _,ht⟩))

theorem time_integral {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0:ℝ)..L, f s r)
      (∫ s in (0:ℝ)..L, derivWithin (f s) (Icc 0 T) t) (Icc 0 T) t := by
  let S := Icc (0:ℝ) T
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hT
  have hu' : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hu
  have ht' : t ∈ S ∩ univ := ⟨ht,mem_univ _⟩
  let F (t s : ℝ) := f s t
  have hf' : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ univ) ×ˢ Icc 0 L) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,hp.1.1⟩)
  have H := PhaseKernel.interval_integral_contDiffOn (convex_Icc 0 T) isOpen_univ hu' hL hf'
  have HD := PhaseKernel.interval_integral_iterated (convex_Icc 0 T) isOpen_univ hu' hL
    (hf'.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)) ht'
  rw [inter_univ] at H HD
  let ev : (ℝ [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ 1)
  have he := congrArg (fun f ↦ ev f) HD
  have hi : IntervalIntegrable (fun s ↦ iteratedFDerivWithin ℝ 1 (F · s) S t) volume 0 L := by
    let B : ((ℝ × ℝ) [×1]→L[ℝ] ℝ) →L[ℝ] (ℝ [×1]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ)
    have hsu := hu.prod (uniqueDiffOn_Icc hL)
    rw [inter_univ] at hf'
    have hc := (B.continuous.comp_continuousOn (PhaseKernel.iterated_smooth hsu hf' 1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun s : ℝ ↦ (t,s)) (Icc 0 L) (S ×ˢ Icc 0 L) from fun _ hs ↦ ⟨ht,hs⟩)
    apply ContinuousOn.intervalIntegrable_of_Icc hL.le
    refine hc.congr ?_
    intro s hs
    change iteratedFDerivWithin ℝ 1 (F · s) S t =
      (iteratedFDerivWithin ℝ 1 (uncurry F) (S ×ˢ Icc 0 L) (t,s)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ)
    exact PhaseKernel.affine_iterated (PhaseKernel.freezeRight s) hsu hu
      (fun _ hx ↦ ⟨hx,hs⟩) ht (hf'.of_le (by simp))
  rw [← ev.intervalIntegral_comp_comm hi] at he
  have hD (f : ℝ → ℝ) : ev (iteratedFDerivWithin ℝ 1 f S t) = derivWithin f S t := by
    change iteratedFDerivWithin ℝ 1 f S t (fun _ ↦ 1) = derivWithin f S t
    rw [iteratedFDerivWithin_one_apply (hu t ht),derivWithin]
  change ev (iteratedFDerivWithin ℝ 1 _ S t) = ∫ s in 0..L, ev (iteratedFDerivWithin ℝ 1 (F · s) S t) at he
  simp only [hD] at he
  change HasDerivWithinAt (fun r ↦ ∫ s in (0:ℝ)..L, F r s) _ S t
  rw [← he]
  exact ((H.differentiableOn (by simp)) t ht).hasDerivWithinAt

theorem gram_time_identity {B : FilamentData} {K : ℝ} (HB : IsMovingTube K B)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev B.T h)
    {D : ℝ} (hD : 1 ≤ D)
    (hGram : ∀ t ∈ Icc 0 B.T, ∀ s,
      (∀ i j, B.liftGram t s i j = -B.liftGram t s j i) ∧
      B.liftGram t s 0 1 ∈ Icc D⁻¹ D ∧
      ∀ i j, |deriv (fun s ↦ B.liftGram t s i j) s| ≤ D ∧
        |derivWithin (fun t ↦ B.liftGram t s i j) (Icc 0 B.T) t| ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    let b := B.symplecticCoeff t (h · t)
    let a (s : ℝ) := (-(B.liftGram t s 0 1)⁻¹) • rotR (b s)
    ContDiff ℝ ∞ a ∧ Periodic a B.L ∧
      B.coeffSq a ≤ D^2 * B.coeffSq b ∧
      B.coeffSq (fun s ↦ B.ε • deriv a s) ≤
        2*D^2*B.coeffSq (fun s ↦ B.ε • deriv b s) + 2*D^6*B.ε^2*B.coeffSq b ∧
      ∃ V M : ℝ, |M| ≤ D^2*B.coeffSq b ∧
        HasDerivWithinAt (fun r ↦ B.coeffSq (B.symplecticCoeff r (h · r))) (2*V) (Icc 0 B.T) t ∧
        HasDerivWithinAt (fun r ↦ ∫ x, ⟪Complex.I*B.lift r a x,h x r⟫_ℝ) (V+M) (Icc 0 B.T) t := by
  intro b a
  obtain ⟨hp,hg,hPair⟩ := symplectic_pairing HB hh
  obtain ⟨hL,hT,hε,_⟩ := HB.positive
  let p (s r : ℝ) := B.symplecticMoment r (h · r) s
  let g (s r : ℝ) := B.liftGram r s 0 1
  let β (s r : ℝ) := B.symplecticCoeff r (h · r) s
  have hgp (s r : ℝ) (hr : r ∈ Icc 0 B.T) : 0 < g s r :=
    (inv_pos.mpr (zero_lt_one.trans_le hD)).trans_le (hGram r hr s).2.1.1
  have hgS : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 B.T) := hg 0 1
  have hβ (s r : ℝ) (hr : r ∈ Icc 0 B.T) : β s r = (g s r)⁻¹ • rotR (p s r) :=
    symplecticCoeff_scalar (hGram r hr s).1 (hgp s r hr).ne'
  have hβS : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ Icc 0 B.T) :=
    ((hgS.inv (fun p hp ↦ (hgp p.1 p.2 hp.2).ne')).smul
      (rotR.contDiff.comp_contDiffOn hp)).congr (fun q hq ↦ hβ q.1 q.2 hq.2)
  have hβt : ContDiff ℝ ∞ b := spaceSlice hβS ht
  have hgt := spaceSlice hgS ht
  obtain ⟨ha,hAa,hAd⟩ := adjoint_coeff_bounds hε hL.le hD hgt hβt
    (fun s ↦ (hGram t ht s).2.1.1) (fun s ↦ ((hGram t ht s).2.2 0 1).1)
  have haper : Periodic a B.L := by
    intro s
    have hg' : g (s+B.L) t = g s t := congrFun (congrFun ((hPair t ht).2.1 s) 0) 1
    change (-(g (s+B.L) t)⁻¹) • rotR (β (s+B.L) t) = (-(g s t)⁻¹) • rotR (β s t)
    have hp' : p (s+B.L) t = p s t := (hPair t ht).1 s
    rw [hβ _ _ ht,hβ _ _ ht,hg',hp']
  let db (s : ℝ) := derivWithin (β s) (Icc 0 B.T) t
  let dg (s : ℝ) := derivWithin (g s) (Icc 0 B.T) t
  let v (s : ℝ) := ⟪db s,b s⟫_ℝ
  let m (s : ℝ) := dg s*(g s t)⁻¹*‖b s‖^2
  let V := B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, v s
  let M := B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, m s
  have hv : Continuous v :=
    (spaceSlice (ModulationTime.smooth_rate hT hβS) ht).continuous.inner hβt.continuous
  have hm : Continuous m :=
    (((spaceSlice (ModulationTime.smooth_rate hT hgS) ht).continuous).mul
      (hgt.continuous.inv₀ (fun s ↦ (hgp s t ht).ne'))).mul (hβt.continuous.norm.pow 2)
  have hMg : |M| ≤ D^2*B.coeffSq b := by
    have hpoint (s : ℝ) : |m s| ≤ (D^2)*‖b s‖^2 := by
      have hinv : (g s t)⁻¹ ≤ D := by
        simpa only [inv_inv] using (inv_le_inv₀ (hgp s t ht)
          (inv_pos.mpr (zero_lt_one.trans_le hD))).mpr (hGram t ht s).2.1.1
      change |dg s*(g s t)⁻¹*‖b s‖^2| ≤ _
      rw [abs_mul (dg s*(g s t)⁻¹),abs_mul (dg s),abs_of_nonneg (inv_nonneg.mpr (hgp s t ht).le),
        abs_of_nonneg (sq_nonneg ‖b s‖),pow_two D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ((hGram t ht s).2.2 0 1).2 hinv
          (inv_nonneg.mpr (hgp s t ht).le) (zero_le_one.trans hD)) (sq_nonneg _)
    change |B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, m s)| ≤ _
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hε.le)]
    have hmI : IntervalIntegrable (fun s ↦ ‖m s‖) volume 0 B.L := hm.norm.intervalIntegrable _ _
    have hbI : IntervalIntegrable (fun s ↦ D^2*‖b s‖^2) volume 0 B.L :=
      ((hβt.continuous.norm.pow 2).const_mul _).intervalIntegrable _ _
    have H := (intervalIntegral.norm_integral_le_integral_norm hL.le (f := m) (μ := volume)).trans
      (intervalIntegral.integral_mono_on hL.le hmI hbI (fun s _ ↦ hpoint s))
    rw [intervalIntegral.integral_const_mul] at H
    simpa only [Real.norm_eq_abs,FilamentData.coeffSq,mul_left_comm B.ε⁻¹] using
      mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hε.le)
  have hDβ (s : ℝ) :
      HasDerivWithinAt (β s) (db s) (Icc 0 B.T) t :=
    (((timeSlice hβS s).differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hDg (s : ℝ) :
      HasDerivWithinAt (g s) (dg s) (Icc 0 B.T) t :=
    (((timeSlice hgS s).differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hV : HasDerivWithinAt (fun r ↦ B.coeffSq (B.symplecticCoeff r (h · r))) (2*V)
      (Icc 0 B.T) t := by
    have hq : ContDiffOn ℝ ∞ (uncurry fun s r ↦ ⟪β s r,β s r⟫_ℝ)
        (univ ×ˢ Icc 0 B.T) := hβS.inner ℝ hβS
    have H := (time_integral hT hL hq ht).const_mul B.ε⁻¹
    simp only [real_inner_self_eq_norm_sq] at H
    refine H.congr_deriv ?_
    have hpoint (s : ℝ) : derivWithin (fun r ↦ ‖β s r‖^2) (Icc 0 B.T) t = 2*v s := by
      simpa only [real_inner_self_eq_norm_sq,real_inner_comm (β s t),two_mul,v,b,β] using
        ((hDβ s).inner ℝ (hDβ s)).derivWithin (uniqueDiffOn_Icc hT _ ht)
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul]
    dsimp [V]
    ring
  have hq : ContDiffOn ℝ ∞ (uncurry fun s r ↦ ⟪a s,p s r⟫_ℝ) (univ ×ˢ Icc 0 B.T) :=
    ((ha.comp contDiff_fst).contDiffOn).inner ℝ hp
  have hd (s : ℝ) : derivWithin (fun r ↦ ⟪a s,p s r⟫_ℝ) (Icc 0 B.T) t = v s+m s := by
    have he (r : ℝ) (hr : r ∈ Icc 0 B.T) :
        p s r = (-(g s r)) • rotR (β s r) := by
      rw [hβ s r hr,rotR.map_smul,rotR_sq,smul_smul,neg_mul,
        mul_inv_cancel₀ (hgp s r hr).ne',neg_smul,one_smul,neg_neg]
    have hEq (r : ℝ) (hr : r ∈ Icc 0 B.T) :
        ⟪a s,p s r⟫_ℝ = (g s r)*(g s t)⁻¹*⟪b s,β s r⟫_ℝ := by
      rw [he r hr]
      change ⟪(-(g s t)⁻¹) • rotR (b s),(-(g s r)) • rotR (β s r)⟫_ℝ = _
      rw [real_inner_smul_left,real_inner_smul_right,rot_inner]
      ring
    have hinner := (hasDerivWithinAt_const t (Icc 0 B.T) (b s)).inner ℝ (hDβ s)
    have H := (((hDg s).mul_const (g s t)⁻¹).mul hinner).congr_of_mem hEq ht
    rw [H.derivWithin (uniqueDiffOn_Icc hT _ ht)]
    simp only [inner_zero_left,add_zero,real_inner_self_eq_norm_sq,mul_inv_cancel₀ (hgp s t ht).ne',
      one_mul,real_inner_comm (b s) (db s),v,m,b,β]
    ring
  have H := (time_integral hT hL hq ht).const_mul B.ε⁻¹
  simp_rw [hd,intervalIntegral.integral_add (hv.intervalIntegrable _ _) (hm.intervalIntegrable _ _),mul_add] at H
  refine ⟨ha,haper,hAa,hAd,V,M,hMg,hV,H.congr_of_mem ?_ ht⟩
  exact fun r hr ↦ (hPair r hr).2.2 a ha haper

end GPFilament.SymplecticEnergy

end
