/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilyCalculus
public import GPFilament.Approximation.InitialGraphFamilyArc

/-! # Bounds for a primitive with the mean removed -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.InitialGraphFamily

open PhaseKernel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem mean_bound {L : ℝ} (hL : 0 < L) {V : Set P} (hV : IsOpen V) (hVc : Convex ℝ V)
    {r : ℝ → P → ℝ} {N : ℕ} {C : ℝ}
    (hr : JetBound N (univ ×ˢ V) (uncurry r) C) :
    JetBound N (univ ×ˢ V) (fun x : ℝ × P ↦ circleMean L (r · x.2)) C := by
  let S : Set (ℝ × P) := univ ×ˢ V
  let I := Icc 0 L
  have hS : IsOpen S := isOpen_univ.prod hV
  let A : ((ℝ × P) × ℝ) →L[ℝ] (ℝ × P) :=
    (snd ℝ (ℝ × P) ℝ).prod ((snd ℝ ℝ P).comp (fst ℝ (ℝ × P) ℝ))
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change max ‖x.2‖ ‖x.1.2‖ ≤ 1 * max (max ‖x.1.1‖ ‖x.1.2‖) ‖x.2‖
    simp only [one_mul]
    exact max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  have hh := hr.affine A.toContinuousAffineMap hS.uniqueDiffOn
    (hS.uniqueDiffOn.prod (uniqueDiffOn_Icc hL)) (fun x hx ↦ ⟨mem_univ _,hx.1.2⟩) hA
  have hi := integral_bound hS (convex_univ.prod hVc) hL
    (hh.congr (g := uncurry fun x t ↦ r t x.2) (fun _ _ ↦ rfl))
  have hs := scale_bound hi hS.uniqueDiffOn L⁻¹
  have he : |L⁻¹| * ((L-0)*C) = C := by
    rw [abs_of_pos (inv_pos.mpr hL),sub_zero,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
  rw [he] at hs
  exact hs

/-- The periodic primitive starts at zero and subtracts the mean before integration. -/
def centeredPrimitive (L : ℝ) (r : ℝ → P → ℝ) (s : ℝ) (p : P) : ℝ :=
  ∫ t in (0 : ℝ)..s, r t p - circleMean L (r · p)

theorem slice_smooth {V : Set P} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → P → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ V)) {p : P} (hp : p ∈ V) :
    ContDiff ℝ ∞ (f · p) :=
  contDiffOn_univ.mp (hf.comp (s := univ) (f := fun s : ℝ ↦ (s,p)) (by fun_prop) (fun _ _ ↦ ⟨mem_univ _,hp⟩))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem centered_periodic {L : ℝ} (hL : 0 < L) {r : ℝ → P → ℝ} {p : P}
    (hs : Continuous (r · p)) (hp : Periodic (r · p) L) :
    Periodic (centeredPrimitive L r · p) L := by
  let f := fun t ↦ r t p - circleMean L (r · p)
  have hc : Continuous f := hs.sub continuous_const
  have hf : Periodic f L := fun t ↦ congrArg (· - circleMean L (r · p)) (hp t)
  have hzero : (∫ t in (0:ℝ)..L, f t) = 0 := by
    rw [intervalIntegral.integral_sub (hs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp [circleMean, hL.ne']
  intro s
  change (∫ t in (0:ℝ)..s+L, f t) = ∫ t in (0:ℝ)..s, f t
  rw [hf.intervalIntegral_add_eq_add 0 s (fun a b ↦ hc.intervalIntegrable a b),
    zero_add,hzero,add_zero]

/-- A primitive on a bounded spatial interval has controlled joint jets. -/
theorem primitive_local (N : ℕ) {B C : ℝ} (_hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D ≥ 0, ∀ {V : Set P} {U : Set ℝ} {F : ℝ → P → ℝ},
      IsOpen V → Convex ℝ V → IsOpen U → Convex ℝ U →
      (∀ s ∈ U, ‖s‖ ≤ B) →
      JetBound N (univ ×ˢ V) (uncurry F) C →
      JetBound N (U ×ˢ V) (uncurry fun s p ↦ ∫ t in (0:ℝ)..s, F t p) D := by
  let K := max 1 B
  let M := (2:ℝ)^N*K
  let D := N.factorial*C*(max 1 M)^N
  refine ⟨(2:ℝ)^N*K*D,by positivity,?_⟩
  intro V U F hV hVc hU hUc hb hf
  let S := U ×ˢ V
  let Q : Set ((ℝ × P) × ℝ) := S ×ˢ Icc 0 1
  have hS := hU.prod hV
  have hQ := hS.uniqueDiffOn.prod (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))
  let a := (fst ℝ ℝ P).comp (fst ℝ (ℝ × P) ℝ)
  let c := (snd ℝ ℝ P).comp (fst ℝ (ℝ × P) ℝ)
  let t := snd ℝ (ℝ × P) ℝ
  have ha : JetBound N Q a K := JetBound.linear a hQ
    ((opNorm_comp_le _ _).trans ((mul_le_mul (ContinuousLinearMap.norm_fst_le ..) (ContinuousLinearMap.norm_fst_le ..)
      (norm_nonneg _) zero_le_one).trans (by simpa only [one_mul] using le_max_left 1 B)))
    (fun x hx ↦ (hb _ hx.1.1).trans (le_max_right _ _))
  have ht : JetBound N Q t 1 := JetBound.linear t hQ (ContinuousLinearMap.norm_snd_le ..)
    (fun x hx ↦ abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.2.1,hx.2.2⟩)
  have hmul := ha.bilinear (ContinuousLinearMap.mul ℝ ℝ) ht hQ
  have hm : JetBound N Q (fun x ↦ a x * t x) M :=
    hmul.mono (by
      have hh := ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
      dsimp [M]
      rw [mul_one,← one_mul ((2:ℝ)^N*K),← mul_assoc]
      gcongr)
  let J : ((ℝ × P) × ℝ) → ℝ × P := fun x ↦ (a x * t x,c x)
  have hJ : ContDiffOn ℝ ∞ J Q := hm.smooth.prodMk c.contDiff.contDiffOn
  have hJm : MapsTo J Q (univ ×ˢ V) := fun x hx ↦ ⟨mem_univ _,hx.1.2⟩
  have hpos : ∀ j ≤ N, 1 ≤ j → ∀ x ∈ Q, ‖iteratedFDerivWithin ℝ j J Q x‖ ≤ max 1 M := by
    intro j hj hj' x hx
    rw [iteratedFDerivWithin_prodMk (hm.smooth x hx) (c.contDiff.contDiffOn x hx) hQ hx
      (by simp : (j : ℕ∞ω) ≤ ∞), ContinuousMultilinearMap.opNorm_prod]
    refine max_le ( (hm.bound j hj x hx).trans (le_max_right _ _)) ?_
    have hc : ‖c‖ ≤ 1 := (opNorm_comp_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_snd_le ..) (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) zero_le_one)
    obtain rfl | j := j
    · omega
    rw [← norm_iteratedFDerivWithin_fderivWithin hQ hx]
    have he : EqOn (fderivWithin ℝ c Q) (fun _ ↦ c) Q :=
      fun x hx ↦ c.hasFDerivWithinAt.fderivWithin (hQ x hx)
    rw [he.iteratedFDerivWithin j hx]
    exact ((JetBound.const (N := j) (S := Q) c).bound j le_rfl x hx).trans (hc.trans (le_max_left _ _))
  have hcomp := comp_bound hQ (uniqueDiffOn_univ.prod hV.uniqueDiffOn) hJ hf hJm
    (le_max_left 1 M) hpos
  have hi := integral_bound hS (hUc.prod hVc) (by norm_num : (0:ℝ) < 1)
    (hcomp.congr (g := uncurry fun x t ↦ F (x.1*t) x.2) (fun _ _ ↦ rfl))
  have hi' : JetBound N S (fun x ↦ ∫ t in (0:ℝ)..1, F (x.1*t) x.2) D := by
    convert hi using 1
    simp [D]
  have hs : JetBound N S (fst ℝ ℝ P) K := JetBound.linear _ hS.uniqueDiffOn
    ((ContinuousLinearMap.norm_fst_le ..).trans (le_max_left _ _)) (fun x hx ↦ (hb _ hx.1).trans (le_max_right _ _))
  refine ((hs.bilinear (ContinuousLinearMap.mul ℝ ℝ) hi' hS.uniqueDiffOn).mono ?_).congr ?_
  · have hh : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    calc
      _ ≤ 1*(2:ℝ)^N*K*D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
        (by positivity)
      _ = _ := by rw [one_mul]
  · intro x _hx
    change (∫ t in (0:ℝ)..x.1, F t x.2) = x.1*(∫ t in (0:ℝ)..1, F (x.1*t) x.2)
    simpa only [smul_eq_mul,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (F · x.2) x.1).symm

end GPFilament.InitialGraphFamily

end
