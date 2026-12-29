/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularSlab
public import GPFilament.Analysis.SobolevJets
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Passing mixed slab bounds to the spatial Sobolev norm -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidual

open StageRegular PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

private theorem timeDirection_size {T : ℝ} (hT : 0 < T) {f : P → ℂ}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) {p : P} (hp : p ∈ domain univ T) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (direction univ T timeDir f) (domain univ T) p‖ ≤
      ‖iteratedFDerivWithin ℝ (k+1) f (domain univ T) p‖ := by
  have he : ‖ContinuousLinearMap.apply ℝ ℂ timeDir‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦
      (A.le_opNorm timeDir).trans_eq (by simp [timeDir, Prod.norm_def])
  exact (derivative_size (unique isOpen_univ hT) hf hp timeDir k).trans
    (mul_le_of_le_one_left (norm_nonneg _) he)

private theorem timeDirection_smooth {T : ℝ} (hT : 0 < T) {f : P → ℂ}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) :
    ContDiffOn ℝ ∞ (direction univ T timeDir f) (domain univ T) :=
  (ContinuousLinearMap.apply ℝ ℂ timeDir).contDiff.comp_contDiffOn
    (hf.fderivWithin (unique isOpen_univ hT) (by simp))

private theorem timeDirection_iterate {T : ℝ} (hT : 0 < T) {f : P → ℂ}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) (j : ℕ) :
    let D := direction (E := ℂ) univ T timeDir
    ContDiffOn ℝ ∞ (D^[j] f) (domain univ T) ∧
      (∀ k p, p ∈ domain univ T →
        ‖iteratedFDerivWithin ℝ k (D^[j] f) (domain univ T) p‖ ≤
          ‖iteratedFDerivWithin ℝ (k+j) f (domain univ T) p‖) ∧
      ∀ p ∈ domain univ T, D^[j] f p = iteratedDerivWithin j (fun t ↦ f (p.1,t)) (Icc 0 T) p.2 := by
  let D := direction (E := ℂ) univ T timeDir
  change ContDiffOn ℝ ∞ (D^[j] f) (domain univ T) ∧ _ ∧ _
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, iteratedDerivWithin_zero]
    exact ⟨hf,fun _ _ _ ↦ le_rfl,fun _ _ ↦ trivial⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨timeDirection_smooth hT ih.1, ?_, ?_⟩
    · intro k p hp
      exact (timeDirection_size hT ih.1 hp k).trans (by
        have eq : k+1+j = k+(j+1) := by omega
        rw [← eq]
        exact ih.2.1 (k+1) p hp)
    · intro p hp
      rw [show D (D^[j] f) p = derivWithin (fun t ↦ (D^[j] f) (p.1,t)) (Icc 0 T) p.2
        from time_direction hT hp ih.1, iteratedDerivWithin_succ]
      apply derivWithin_congr (fun t ht ↦ ih.2.2 (p.1,t) ⟨mem_univ _,ht⟩)
      exact ih.2.2 p hp

private theorem slice_jet_le {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {f : P → ℂ}
    (hf : ContDiffOn ℝ ∞ f (domain univ T)) (k : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f (y,t)) x‖ ≤
      ‖iteratedFDerivWithin ℝ k f (domain univ T) (x,t)‖ := by
  let A : ℝ³ →ᴬ[ℝ] P :=
    (ContinuousLinearMap.id ℝ ℝ³).toContinuousAffineMap.prod (ContinuousAffineMap.const ℝ ℝ³ t)
  have ha : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y ↦ by
    change ‖(y,(0:ℝ))‖ ≤ 1*‖y‖
    simp [Prod.norm_def])
  have hm : MapsTo A univ (domain univ T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
  have h := affine_iterated_bound A (unique isOpen_univ hT) uniqueDiffOn_univ
    hm (mem_univ x) (hf.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
  rw [iteratedFDerivWithin_univ] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha))

/-- A joint jet of order `k+j` controls the `k` spatial jets of the `j`-th within-time derivative, including at the endpoints. -/
theorem mixed_jet_le {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (domain univ T)) (j k : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k (fun y ↦ iteratedDerivWithin j (F y) (Icc 0 T) t) x‖ ≤
      ‖iteratedFDerivWithin ℝ (k+j) (uncurry F) (domain univ T) (x,t)‖ := by
  obtain ⟨hs,hb,he⟩ := timeDirection_iterate hT hF j
  have heq : (fun y ↦ iteratedDerivWithin j (F y) (Icc 0 T) t) =
      fun y ↦ ((direction (E := ℂ) univ T timeDir)^[j] (uncurry F)) (y,t) :=
    funext fun y ↦ (he (y,t) ⟨mem_univ _,ht⟩).symm
  rw [heq]
  exact (slice_jet_le hT ht hs k x).trans (hb k (x,t) ⟨mem_univ _,ht⟩)

/-- An integrable square majorant for the joint jets also bounds the spatial Sobolev norm of the time jet. -/
theorem hNorm_time_of_majorant {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {F : ℝ³ → ℝ → ℂ} (hF : ContDiffOn ℝ ∞ (uncurry F) (domain univ T))
    {n j : ℕ} {a : ℝ³ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable fun x ↦ a x ^ 2) (hI : ∫ x, a x ^ 2 ≤ B ^ 2)
    (ha : ∀ k ≤ n, ∀ x, ‖iteratedFDerivWithin ℝ (k+j) (uncurry F) (domain univ T) (x,t)‖ ≤ |a x|) :
    hNorm n (fun x ↦ iteratedDerivWithin j (F x) (Icc 0 T) t) ≤ (n+1)*B := by
  obtain ⟨hs,_,he⟩ := timeDirection_iterate hT hF j
  have hs' : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j (F x) (Icc 0 T) t) := by
    apply contDiffOn_univ.mp
    exact (hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ ↦ ⟨mem_univ x,ht⟩)).congr (fun x _ ↦ (he (x,t) ⟨mem_univ _,ht⟩).symm)
  apply Sobolev.hNorm_le_of_jets hB
  intro k hk
  apply le_trans _ hI
  refine (Sobolev.square_integral_comparison
    (hs'.continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable hi (fun x ↦ ?_)).2
  exact (pow_le_pow_left₀ (norm_nonneg _) ((mixed_jet_le hT ht hF j k x).trans (ha k hk x)) 2).trans_eq
    (sq_abs (a x))

/-- The diagonal spatial and time dilation through which the fast field is read in physical variables. -/
def physicalCoordinates (ε c : ℝ) : P →L[ℝ] P :=
  (ε⁻¹ • fst ℝ ℝ³ ℝ).prod (c⁻¹ • snd ℝ ℝ³ ℝ)

theorem physicalCoordinates_apply (ε c : ℝ) (p : P) :
    physicalCoordinates ε c p = (ε⁻¹ • p.1,p.2/c) := by
  simp [physicalCoordinates,div_eq_inv_mul]

theorem physicalCoordinates_norm {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (h : ε ≤ 2*c) :
    ‖physicalCoordinates ε c‖ ≤ 2/ε := by
  apply opNorm_le_bound _ (by positivity)
  intro p
  rw [physicalCoordinates_apply,Prod.norm_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have he : ε⁻¹ ≤ 2/ε := by rw [← one_div]; gcongr; norm_num
  have hc' : c⁻¹ ≤ 2/ε := by
    rw [← one_div,div_le_div_iff₀ hc hε,one_mul]
    exact h
  refine max_le ?_ ?_
  · exact mul_le_mul he (norm_fst_le p) (norm_nonneg _) (by positivity)
  · rw [div_eq_inv_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ c⁻¹)]
    exact mul_le_mul hc' (norm_snd_le p) (norm_nonneg _) (by positivity)

/-- Each derivative in physical space-time uses one factor of the inverse core scale. -/
theorem physical_jet_le {ε c T : ℝ} (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T)
    (h : ε ≤ 2*c) {f : P → ℂ} (hf : ContDiffOn ℝ ∞ f (domain univ T))
    {p : P} (hp : p ∈ domain univ (c*T)) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (f ∘ physicalCoordinates ε c) (domain univ (c*T)) p‖ ≤
      (2/ε)^k * ‖iteratedFDerivWithin ℝ k f (domain univ T) (physicalCoordinates ε c p)‖ := by
  let A := physicalCoordinates ε c
  have hm : MapsTo A (domain univ (c*T)) (domain univ T) := fun q hq ↦ by
    rw [physicalCoordinates_apply]
    exact ⟨mem_univ _,FarResidual.div_mem hc hq.2⟩
  have he := affine_iterated_bound A.toContinuousAffineMap (unique isOpen_univ hT)
    (unique isOpen_univ (mul_pos hc hT)) hm hp (hf.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
  rw [ContinuousLinearMap.toContinuousAffineMap_contLinear] at he
  refine he.trans ?_
  rw [mul_comm ((2/ε)^k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) (physicalCoordinates_norm hε hc h) k)
    (norm_nonneg _)

/-- A square majorant for the normalized residual jets yields the physical mixed Sobolev estimate.
The majorant is integrated against the physical spatial variable. -/
theorem physical_hNorm_of_majorant {ε c T t : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c)
    (hT : 0 < T) (hεc : ε ≤ 2*c) (ht : t ∈ Icc 0 (c*T))
    {f : P → ℂ} (hf : ContDiffOn ℝ ∞ f (domain univ T))
    {n j : ℕ} {a : ℝ³ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable fun x ↦ a x ^ 2) (hI : ∫ x, a x ^ 2 ≤ B ^ 2)
    (ha : ∀ k ≤ n+j, ∀ x, ‖iteratedFDerivWithin ℝ k f
      (domain univ T) (physicalCoordinates ε c (x,t))‖ ≤ |a x|) :
    hNorm n (fun x ↦ iteratedDerivWithin j (fun s ↦ f (physicalCoordinates ε c (x,s))) (Icc 0 (c*T)) t) ≤
      (n+1) * (2/ε)^(n+j) * B := by
  let A := physicalCoordinates ε c
  let J := (2/ε)^(n+j)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hm : MapsTo A (domain univ (c*T)) (domain univ T) := fun q hq ↦ by
    rw [show A q = (ε⁻¹ • q.1,q.2/c) from physicalCoordinates_apply ε c q]
    exact ⟨mem_univ _,FarResidual.div_mem hc hq.2⟩
  have hs : ContDiffOn ℝ ∞ (uncurry fun x s ↦ f (A (x,s))) (domain univ (c*T)) :=
    hf.comp A.contDiff.contDiffOn hm
  have hJε : 1 ≤ 2/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hmaj (k : ℕ) (hk : k ≤ n) (x : ℝ³) :
      ‖iteratedFDerivWithin ℝ (k+j) (uncurry fun y s ↦ f (A (y,s)))
        (domain univ (c*T)) (x,t)‖ ≤ |J*a x| := by
    rw [abs_mul,abs_of_nonneg hJ]
    exact (physical_jet_le hε hc hT hεc hf ⟨mem_univ _,ht⟩ (k+j)).trans
      (mul_le_mul (pow_le_pow_right₀ hJε (by omega)) (ha (k+j) (by omega) x) (norm_nonneg _) hJ)
  have hIg : Integrable (fun x ↦ (J*a x)^2) := by
    simpa only [mul_pow] using hi.const_mul (J^2)
  have hIg' : ∫ x, (J*a x)^2 ≤ (J*B)^2 := by
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI (sq_nonneg _)
  have h := hNorm_time_of_majorant (mul_pos hc hT) ht hs (mul_nonneg hJ hB) hIg hIg' hmaj
  exact h.trans_eq (by dsimp [J]; ring)

/-- A square bound in compressed coordinates gives the mixed physical estimate; the spatial change of variables gains volume. -/
theorem hNorm_of_compressed {ε c T t : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c)
    (hT : 0 < T) (hεc : ε ≤ 2*c) (ht : t ∈ Icc 0 (c*T))
    {F : ℝ³ → ℝ → ℂ} (hF : ContDiffOn ℝ ∞ (uncurry fun x τ ↦ F (ε • x) (c*τ)) (domain univ T))
    {n j : ℕ} {a : ℝ³ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable fun x ↦ a x ^ 2) (hI : ∫ x, a x ^ 2 ≤ B ^ 2)
    (ha : ∀ k ≤ n+j, ∀ x, ‖iteratedFDerivWithin ℝ k (uncurry fun y τ ↦ F (ε • y) (c*τ))
      (domain univ T) (x,t/c)‖ ≤ |a x|) :
    hNorm n (fun x ↦ iteratedDerivWithin j (F x) (Icc 0 (c*T)) t) ≤
      (n+1) * (2/ε)^(n+j) * B := by
  let f := uncurry fun x τ ↦ F (ε • x) (c*τ)
  let a' (x : ℝ³) := a (ε⁻¹ • x)
  have he : (fun x s ↦ f (physicalCoordinates ε c (x,s))) = F := by
    funext x s
    rw [physicalCoordinates_apply]
    change F (ε • (ε⁻¹ • x)) (c*(s/c)) = F x s
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul,mul_comm c,div_mul_cancel₀ _ hc.ne']
  have hi' : Integrable (fun x ↦ a' x ^ 2) := hi.comp_smul (inv_ne_zero hε.ne')
  have hI' : ∫ x, a' x ^ 2 ≤ B^2 := by
    change ∫ x, a (ε⁻¹ • x)^2 ≤ B^2
    rw [Measure.integral_comp_smul_of_nonneg volume (fun x ↦ a x ^ 2) ε⁻¹ (hR := by positivity),
      finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv]
    exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hε.le hε₁))
  have ha' (k : ℕ) (hk : k ≤ n+j) (x : ℝ³) :
      ‖iteratedFDerivWithin ℝ k f (domain univ T) (physicalCoordinates ε c (x,t))‖ ≤ |a' x| := by
    rw [physicalCoordinates_apply]
    exact ha k hk (ε⁻¹ • x)
  have H := physical_hNorm_of_majorant (f := f) hε hε₁ hc hT hεc ht hF hB hi' hI' ha'
  have he' (x : ℝ³) : (fun s ↦ f (physicalCoordinates ε c (x,s))) = F x :=
    congrFun he x
  simp_rw [he'] at H
  exact H

end GPFilament.StageResidual
