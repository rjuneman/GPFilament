/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilySpeed

/-! # The displacement of the normalized arclength coordinate -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.InitialGraphFamily

open PhaseKernel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem mean_increment {L : ℝ} (hL : 0 < L) {v r : ℝ → ℝ} (hr : Continuous r) {ε : ℝ}
    (h : ∀ s, v s = 1+ε*r s) :
    circleMean L v = 1+ε*circleMean L r := by
  let : Fact (0 < L) := ⟨hL⟩
  rw [show v = fun s ↦ 1+ε*r s from funext h,
    ChartPrimitive.mean_add continuous_const (hr.const_mul ε),
    ChartPrimitive.mean_const, ChartPrimitive.mean_mul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem arc_increment {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} {r : ℝ → P → ℝ} {p : P}
    {ε : ℝ} (hr : Continuous (r · p)) (h : ∀ s, v s = 1+ε*r s p)
    (hm : circleMean L v ≠ 0) (s : ℝ) :
    arc L v s = s + ε * (centeredPrimitive L r s p / circleMean L v) := by
  have hmean := mean_increment hL hr h
  have he : v = fun t ↦ 1+ε*r t p := funext h
  change (∫ t in (0:ℝ)..s, v t) / circleMean L v =
    s + ε * ((∫ t in (0:ℝ)..s, r t p - circleMean L (r · p)) / circleMean L v)
  conv_lhs =>
    arg 1
    rw [he,intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((hr.const_mul ε).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, sub_zero,smul_eq_mul,mul_one]
  field_simp [hm]
  rw [hmean]
  ring

theorem normalized_bound {L : ℝ} (hL : 0 < L) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {V : Set P} {ε : ℝ} {r : ℝ → P → ℝ}, IsOpen V → Convex ℝ V →
      0 ≤ ε → ε ≤ 1 → (∀ p ∈ V, Periodic (r · p) L) →
      JetBound N (univ ×ˢ V) (uncurry r) B →
      (∀ p ∈ V, 1 + ε * circleMean L (r · p) ∈ Icc (1/2 : ℝ) (3/2)) →
      JetBound N (univ ×ˢ V)
        (fun x : ℝ × P ↦ centeredPrimitive L r x.1 x.2 / (1 + ε*circleMean L (r · x.2))) C := by
  obtain ⟨D,hD,h⟩ := primitive_local (P := P) N (B := L+1) (C := B+B) (by positivity) (by positivity)
  have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hs : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x⁻¹) ({0}ᶜ : Set ℝ) :=
    contDiffOn_id.inv (fun _ hx ↦ hx)
  obtain ⟨J,hJ,hj⟩ := compose_compact_model (H := ℝ × P) hopen
    (isCompact_Icc (a := (1/2:ℝ)) (b := 3/2))
    (fun x hx ↦ ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le hx.1)) hs N
    (show 0 ≤ 1+B by positivity)
  refine ⟨‖ContinuousLinearMap.mul ℝ ℝ‖*(2:ℝ)^N*D*J,by positivity,?_⟩
  intro V ε r hV hVc he he₁ hp hr hm
  let S : Set (ℝ × P) := univ ×ˢ V
  have hS : IsOpen S := isOpen_univ.prod hV
  have hu : UniqueDiffOn ℝ S := hS.uniqueDiffOn
  have hmean := mean_bound hL hV hVc hr
  have hOne : JetBound N S (fun _ ↦ (1:ℝ)) 1 := (JetBound.const _).mono (by simp)
  have harg := hOne.add
    ((scale_bound hmean hu ε).mono (D := B) (by rw [abs_of_nonneg he]; exact mul_le_of_le_one_left hB he₁)) hu
  have harg' : JetBound N S (fun x : ℝ × P ↦ 1+ε*circleMean L (r · x.2)) (1+B) :=
    harg.congr (fun _ _ ↦ rfl)
  have hinv := hj hu (fun x hx ↦ hm x.2 hx.2) harg'
  have hsub := hr.add ((scale_bound hmean hu (-1)).mono (D := B) (by simp)) hu
  have hc : JetBound N S (uncurry fun s p ↦ r s p - circleMean L (r · p)) (B+B) :=
    hsub.congr (fun _ _ ↦ by simp [Function.uncurry,sub_eq_add_neg])
  have hs₀ :
      JetBound N (Ioo ((0:ℝ)-1) (0+L+1) ×ˢ V) (uncurry (centeredPrimitive L r)) D := by
    -- Only the fixed neighborhood of the fundamental interval is needed for the estimate.
    let U := Ioo (-1:ℝ) (L+1)
    have hU (s : ℝ) (hs : s ∈ U) : ‖s‖ ≤ L+1 :=
      abs_le.mpr ⟨by linarith [hs.1],hs.2.le⟩
    rw [zero_sub,zero_add]
    exact h hV hVc isOpen_Ioo (convex_Ioo ..) hU hc
  have hcont : ContDiffOn ℝ ∞ (uncurry (centeredPrimitive L r)) S := by
    intro x hx
    -- A bound on any bounded spatial interval suffices for local smoothness.
    obtain ⟨_,_,hh⟩ := primitive_local (P := P) N (B := |x.1|+1) (C := B+B)
      (by positivity) (by positivity)
    let U := Ioo (-(|x.1|+1)) (|x.1|+1)
    have hU : x.1 ∈ U := ⟨by linarith [neg_abs_le x.1],by linarith [le_abs_self x.1]⟩
    have hh' := hh hV hVc (U := U) isOpen_Ioo (convex_Ioo ..)
      (fun s hs ↦ abs_le.mpr ⟨hs.1.le,hs.2.le⟩) hc
    exact (hh'.smooth x ⟨hU,hx.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.prod hV).mem_nhds ⟨hU,hx.2⟩))
  have hprim : JetBound N S (uncurry (centeredPrimitive L r)) D := by
    refine periodic_bound hL hV (fun p hp' ↦ centered_periodic hL
      (slice_smooth hr.smooth hp').continuous (hp p hp')) hD hcont ?_
    intro j hj s hs p hp'
    have hsu : (s,p) ∈ Ioo ((0:ℝ)-1) (0+L+1) ×ˢ V := ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hp'⟩
    have hh := hs₀.bound j hj _ hsu
    rw [iteratedFDerivWithin_of_isOpen j (isOpen_Ioo.prod hV) hsu] at hh
    have hx : (s,p) ∈ S := ⟨mem_univ _,hp'⟩
    rwa [iteratedFDerivWithin_of_isOpen (f := uncurry (centeredPrimitive L r)) j hS hx]
  refine (hprim.bilinear (ContinuousLinearMap.mul ℝ ℝ) hinv hu).congr ?_
  intro x _
  change centeredPrimitive L r x.1 x.2 / (1 + ε*circleMean L (r · x.2)) =
    centeredPrimitive L r x.1 x.2 * (1 + ε*circleMean L (r · x.2))⁻¹
  rw [div_eq_mul_inv]

end GPFilament.InitialGraphFamily

end
