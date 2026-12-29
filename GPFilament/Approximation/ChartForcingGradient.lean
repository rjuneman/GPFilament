/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotion
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Phase gradients evaluated along families of curves -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.ChartForcing

open MotionTaylor PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {A : ℝ³ → P → ℝ} {a : ℝ}

abbrev phaseDomain (K : Set P) : Set (ℝ³ × P) := univ ×ˢ K

def spatialGradient (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ((ℝ³ × P) →L[ℝ] ℝ) →L[ℝ] ℝ³ :=
  (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ ℝ³ (ℝ³ × P) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ³ P)

theorem spatialGradient_norm : ‖spatialGradient P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro D
  change ‖(InnerProductSpace.toDual ℝ ℝ³).symm (D.comp (ContinuousLinearMap.inl ℝ ℝ³ P))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,one_mul]
  exact (D.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ..))

def phaseGradient (A : ℝ³ → P → ℝ) (K : Set P) (x : ℝ³ × P) : ℝ³ :=
  spatialGradient P (fderivWithin ℝ (uncurry A) (phaseDomain K) x)

theorem phaseGradient_eval (hA : ContDiffOn ℝ ∞ (uncurry A) (phaseDomain K))
    (x : ℝ³) {v : P} (hv : v ∈ K) : phaseGradient A K (x,v) = gradient (A · v) x := by
  have hx : HasFDerivAt (fun y : ℝ³ ↦ (y,v)) (ContinuousLinearMap.inl ℝ ℝ³ P) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have he := ((hA (x,v) ⟨mem_univ _,hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    |>.comp_hasFDerivAt x hx (.of_forall fun y ↦ show (y,v) ∈ phaseDomain K from ⟨mem_univ y,hv⟩)
  unfold gradient
  change _ = (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ (uncurry A ∘ fun y ↦ (y,v)) x)
  rw [he.fderiv]
  rfl

theorem phaseGradient_jet (hKu : UniqueDiffOn ℝ K) (ha : 0 ≤ a)
    (hA : ContDiffOn ℝ ∞ (uncurry A) (phaseDomain K)) {n : ℕ}
    (hAb : ∀ i, 1 ≤ i → i ≤ n+1 → ∀ x ∈ phaseDomain K,
      ‖iteratedFDerivWithin ℝ i (uncurry A) (phaseDomain K) x‖ ≤ a) :
    JetBound n (phaseDomain K) (phaseGradient A K) a := by
  have hD : UniqueDiffOn ℝ (phaseDomain K) := uniqueDiffOn_univ.prod hKu
  have h' : JetBound n (phaseDomain K) (fderivWithin ℝ (uncurry A) (phaseDomain K)) a := by
    refine ⟨ha,hA.fderivWithin hD (by simp),?_⟩
    intro i hi x hx
    rw [norm_iteratedFDerivWithin_fderivWithin hD hx]
    exact hAb (i+1) (by omega) (by omega) x hx
  exact jet_clm hD h' (spatialGradient P) spatialGradient_norm

theorem derivative_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set X} {G : X → Y}
    (hD : UniqueDiffOn ℝ D) {n : ℕ} {a : ℝ} (hG : JetBound (n+1) D G a) :
    JetBound n D (fderivWithin ℝ G D) a := by
  refine ⟨hG.nonneg,hG.smooth.fderivWithin hD (by simp),?_⟩
  intro i hi x hx
  rw [norm_iteratedFDerivWithin_fderivWithin hD hx]
  exact hG.bound (i+1) (by omega) x hx

def compositionBound (k : ℕ) (B : ℝ) : ℝ := k.factorial * (max 1 B)^k

theorem phaseComposition {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℝ³ × P → Y} {p : ℝ × P → ℝ³} {k : ℕ} {B : ℝ}
    (hKu : UniqueDiffOn ℝ K) (hG : JetBound k (phaseDomain K) G a)
    (hp : JetBound k (Domain K) p B) :
    JetBound k (Domain K) (fun x ↦ G (p x,x.2)) (compositionBound k B * a) := by
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  have hU : UniqueDiffOn ℝ (phaseDomain K) := uniqueDiffOn_univ.prod hKu
  let D := ContinuousLinearMap.snd ℝ ℝ P
  let q (x : ℝ × P) := (p x,x.2)
  have hq : ContDiffOn ℝ ∞ q (Domain K) := hp.smooth.prodMk D.contDiff.contDiffOn
  have hm : MapsTo q (Domain K) (phaseDomain K) := fun x hx ↦ ⟨mem_univ _,hx.2⟩
  have hpos : 1 ≤ max 1 B := le_max_left _ _
  refine ⟨mul_nonneg (by unfold compositionBound; positivity) hG.nonneg,hG.smooth.comp hq hm,?_⟩
  intro i hi x hx
  have hD : ∀ j, 1 ≤ j → j ≤ i →
      ‖iteratedFDerivWithin ℝ j q (Domain K) x‖ ≤ (max 1 B)^j := by
    intro j hj hji
    have h₁ : ‖iteratedFDerivWithin ℝ j D (Domain K) x‖ ≤ 1 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hd : EqOn (fderivWithin ℝ D (Domain K)) (fun _ ↦ D) (Domain K) :=
        fun _ hy ↦ D.hasFDerivWithinAt.fderivWithin (hZ _ hy)
      rw [← norm_iteratedFDerivWithin_fderivWithin hZ hx, hd.iteratedFDerivWithin l hx]
      exact ((JetBound.const (N := l) (S := Domain K) D).bound l le_rfl x hx).trans
        (ContinuousLinearMap.norm_snd_le ..)
    change ‖iteratedFDerivWithin ℝ j (fun x ↦ (p x,D x)) (Domain K) x‖ ≤ _
    rw [iteratedFDerivWithin_prodMk (hp.smooth x hx) (D.contDiff.contDiffWithinAt) hZ hx
      (by simp : (j : ℕ∞ω) ≤ ∞), ContinuousMultilinearMap.opNorm_prod]
    exact (max_le ( (hp.bound j (hji.trans hi) x hx).trans (le_max_right _ _))
      (h₁.trans hpos)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hpos hj)
  have H := norm_iteratedFDerivWithin_comp_le hG.smooth hq
    (by simp : (i : ℕ∞ω) ≤ ∞) hU hZ hm hx
    (fun j hj ↦ hG.bound j (hj.trans hi) _ (hm hx)) hD
  change ‖iteratedFDerivWithin ℝ i (G ∘ q) (Domain K) x‖ ≤ _
  apply H.trans
  rw [compositionBound, mul_right_comm]
  have ha := hG.nonneg
  gcongr

theorem phaseGradient_increment (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {G : ℝ³ × P → ℝ³} {p d : ℝ × P → ℝ³} {k : ℕ} {B D η : ℝ} (hη : η ≤ 1)
    (hG : JetBound (k+1) (phaseDomain K) G a) (hp : JetBound k (Domain K) p B)
    (hd : JetBound k (Domain K) d (D*η)) (hD : 0 ≤ D) :
    JetBound k (Domain K) (fun x ↦ G (p x+d x,x.2)-G (p x,x.2))
      (((2:ℝ)^k * compositionBound k (B+D) * D) * a * η) := by
  let Z := Domain K
  let T := phaseDomain K
  have hZ : UniqueDiffOn ℝ Z := uniqueDiffOn_univ.prod hKu
  have hZc : Convex ℝ Z := convex_univ.prod hK
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_univ.prod hKu
  let d₀ (x : ℝ × P) : ℝ³ × P := (d x,0)
  have hd₀ : JetBound k Z d₀ (D*η) := by
    have hz : JetBound k Z (fun _ ↦ (0:P)) 0 := by
      simpa only [norm_zero] using JetBound.const (N := k) (S := Z) (0:P)
    exact (hd.pair hz hZ).mono (max_le le_rfl hd.nonneg)
  let q (x : ℝ × P) (t : ℝ) : ℝ³ × P := (p x+t • d x,x.2)
  let g (x : ℝ × P) (t : ℝ) := fderivWithin ℝ G T (q x t) (d₀ x)
  have hG' := derivative_jet hT hG
  have hgt (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) :
      JetBound k Z (g · t) (((2:ℝ)^k * compositionBound k (B+D) * D) * a * η) := by
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have hq : JetBound k Z (fun x ↦ p x+t • d x) (B+D) :=
      (hp.add (jet_const_smul hd hZ ht') hZ).mono
        (add_le_add_right (mul_le_of_le_one_right hD hη) _)
    exact (jet_eval (phaseComposition hKu hG' hq) hd₀ hZ).mono (le_of_eq (by ring))
  have hs : ContDiffOn ℝ ∞ (uncurry g) (Z ×ˢ MotionTaylor.unitInterval) := by
    have hm : MapsTo (Prod.fst : (ℝ × P) × ℝ → ℝ × P) (Z ×ˢ MotionTaylor.unitInterval) Z :=
      fun _ hx ↦ hx.1
    have hp' := hp.smooth.comp contDiff_fst.contDiffOn hm
    have hd' := hd.smooth.comp contDiff_fst.contDiffOn hm
    have hs' : ContDiffOn ℝ ∞ (uncurry q) (Z ×ˢ MotionTaylor.unitInterval) :=
      (hp'.add (contDiff_snd.contDiffOn.smul hd')).prodMk contDiff_fst.snd.contDiffOn
    exact (hG'.smooth.comp hs' (fun _ hx ↦ ⟨mem_univ _,hx.1.2⟩)).clm_apply
      (hd₀.smooth.comp contDiff_fst.contDiffOn hm)
  refine (interval_jetBound hZc hZ hs hgt).congr ?_
  intro x hx
  have H (t : ℝ) : q x t ∈ T := ⟨mem_univ _,hx.2⟩
  have hq (t : ℝ) : HasDerivAt (q x) (d₀ x) t := by
    have hp' := ((hasDerivAt_id t).smul_const (d x)).const_add (p x)
    simpa only [q,d₀,id,one_smul] using hp'.prodMk (hasDerivAt_const t x.2)
  have hg (t : ℝ) : HasDerivAt (G ∘ q x) (g x t) t := by
    have H' : HasDerivWithinAt (G ∘ q x) (g x t) univ t :=
      ((hG.smooth (q x t) (H t)).differentiableWithinAt (by simp)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt t (hq t).hasDerivWithinAt (fun y _ ↦ H y)
    exact H'.hasDerivAt (by simp)
  have hqc : Continuous (q x) := Differentiable.continuous (fun t ↦ (hq t).differentiableAt)
  have hgc : Continuous (g x) := continuousOn_univ.mp
    ((hG'.smooth.continuousOn.comp hqc.continuousOn (fun t _ ↦ H t)).clm_apply continuousOn_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t) (hgc.intervalIntegrable 0 1)
  simpa only [q,Function.comp_apply,one_smul,zero_smul,add_zero] using he.symm

end GPFilament.ChartForcing
