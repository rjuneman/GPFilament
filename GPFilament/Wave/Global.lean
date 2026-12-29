/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.GlobalCompact
import all GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.Energy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Wave estimates for sources with square-integrable jets -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

open Wave

private def cutoff : ContDiffBump (0 : ℝ³) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def spatialCutoff (R : ℝ) (p : P) : ℝ := cutoff (R⁻¹ • p.1)

private theorem spatialCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (spatialCutoff R) :=
  cutoff.contDiff.comp (contDiff_fst.const_smul _)

private theorem spatialCutoff_one {R : ℝ} (hR : 0 < R) {p : P} (hp : ‖p.1‖ < R) : spatialCutoff R p = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  change R⁻¹ * ‖p.1‖ ≤ 1
  exact (inv_mul_le_iff₀ hR).mpr (by simpa using hp.le)

private theorem spatialCutoff_zero {R : ℝ} (hR : 0 < R) {p : P} (hp : 2*R < ‖p.1‖) : spatialCutoff R p = 0 := by
  apply cutoff.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  change 2 ≤ R⁻¹ * ‖p.1‖
  exact (le_inv_mul_iff₀ hR).mpr (by linarith)

private theorem cutoff_bound (n : ℕ) : ∃ K ≥ (1 : ℝ), ∀ R ≥ 1, ∀ k ≤ n, ∀ p : P,
    ‖iteratedFDeriv ℝ k (spatialCutoff R) p‖ ≤ K := by
  obtain ⟨B,hB,h⟩ := cutoff.hasCompactSupport.exists_bound_iteratedFDeriv cutoff.contDiff n
  refine ⟨max 1 B, le_max_left _ _, fun R hR j hj p ↦ ?_⟩
  let A := R⁻¹ • ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hAn : ‖A‖ ≤ 1 := by
    rw [show A = R⁻¹ • ContinuousLinearMap.fst ℝ ℝ³ ℝ from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR))]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (zero_lt_one.trans_le hR)).mpr hR)
      |>.trans (ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ)
  change ‖iteratedFDeriv ℝ j ((cutoff : ℝ³ → ℝ) ∘ A) p‖ ≤ _
  refine (norm_comp_jet A cutoff.contDiff j p).trans ?_
  exact ((mul_le_mul (h j hj (A p)) (pow_le_one₀ (norm_nonneg _) hAn)
    (by positivity) hB).trans_eq (mul_one _)).trans (le_max_right _ _)

private def truncate (R : ℝ) (G : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  spatialCutoff R (x,t) * G x t

private theorem truncate_smooth (R : ℝ) {G : ℝ³ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) :
    ContDiff ℝ ∞ (uncurry (truncate R G)) := (spatialCutoff_smooth R).mul hG

private theorem cutoff_sobolev (n : ℕ) : ∃ K ≥ 1, ∀ R ≥ 1, ∀ {T A : ℝ} {F G : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiff ℝ ∞ (uncurry G) → EqOn (uncurry F) (uncurry G) (slab T) →
    HasSobolevBound T n A F → HasSobolevBound T n (K*A) (truncate R G) := by
  obtain ⟨B,hB,h⟩ := cutoff_bound n
  let D := (2:ℝ)^n * B
  let K := D*(n+1)
  have hD : 1 ≤ D := by
    have hh : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    simpa [D] using mul_le_mul hh hB zero_le_one (by positivity : 0 ≤ (2:ℝ)^n)
  have hK : 1 ≤ K := by
    dsimp [K]
    nlinarith
  refine ⟨K,hK, ?_⟩
  intro R hR T A F G hT hG heg hg
  refine ⟨mul_nonneg (zero_le_one.trans hK) hg.1, ?_⟩
  intro k hk t ht
  have he (x : ℝ³) := slab_jet_eq hT (f := uncurry (truncate R G)) (truncate_smooth R hG) (fun _ _ ↦ rfl) k (p := (x,t)) ⟨mem_univ _, ht⟩
  change Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry (truncate R G)) (slab T) (x,t)‖^2) ∧
    ∫ x, ‖iteratedFDerivWithin ℝ k (uncurry (truncate R G)) (slab T) (x,t)‖^2 ≤ (K*A)^2
  have heq : (fun x : ℝ³ ↦ ‖iteratedFDerivWithin ℝ k (uncurry (truncate R G)) (slab T) (x,t)‖^2) =
      (fun x : ℝ³ ↦ ‖iteratedFDeriv ℝ k (uncurry (truncate R G)) (x,t)‖^2) :=
    funext fun x ↦ congrArg (fun L ↦ ‖L‖^2) (he x)
  rw [heq]
  let S (x : ℝ³) := ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ j (uncurry G) (x,t)‖^2
  have hS (x : ℝ³) : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hGB (j : ℕ) (hj : j ≤ n) :
      Integrable (fun x ↦ ‖iteratedFDeriv ℝ j (uncurry G) (x,t)‖^2) ∧
        ∫ x, ‖iteratedFDeriv ℝ j (uncurry G) (x,t)‖^2 ≤ A^2 := by
    have he' (x : ℝ³) := slab_jet_eq hT hG heg j (p := (x,t)) ⟨mem_univ _,ht⟩
    have heq' : (fun x : ℝ³ ↦ ‖iteratedFDerivWithin ℝ j (uncurry F) (slab T) (x,t)‖^2) =
        (fun x : ℝ³ ↦ ‖iteratedFDeriv ℝ j (uncurry G) (x,t)‖^2) :=
      funext fun x ↦ congrArg (fun L ↦ ‖L‖^2) (he' x)
    rw [← heq']
    exact hg.2 j hj t ht
  have hi : Integrable S := integrable_finsetSum _ fun j hj ↦ (hGB j (by have hlt := Finset.mem_range.mp hj; omega)).1
  have hpoint (x : ℝ³) : ‖iteratedFDeriv ℝ k (uncurry (truncate R G)) (x,t)‖ ≤ D * √(S x) := by
    apply (norm_iteratedFDeriv_mul_le (spatialCutoff_smooth R) hG (x,t) (n := k) (by simp)).trans
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * B * √(S x) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ k := by have hlt := Finset.mem_range.mp hj; omega
        gcongr
        · exact h R hR j (hj'.trans hk) (x,t)
        · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt (hS x)]
          exact Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ l (uncurry G) (x,t)‖^2)
            (fun l _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
      _ = (2:ℝ)^k * B * √(S x) := by
        simp_rw [mul_assoc]
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
      _ ≤ _ := by dsimp [D]; gcongr; norm_num
  have hpoint₂ (x : ℝ³) : ‖iteratedFDeriv ℝ k (uncurry (truncate R G)) (x,t)‖^2 ≤ D^2 * S x :=
    (pow_le_pow_left₀ (norm_nonneg _) (hpoint x) 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (hS x)])
  have hcont : Continuous fun x ↦ ‖iteratedFDeriv ℝ k (uncurry (truncate R G)) (x,t)‖^2 :=
    (((truncate_smooth R hG).continuous_iteratedFDeriv (by simp)).norm.pow 2).comp
      (continuous_id.prodMk continuous_const)
  have hj := (hi.const_mul (D^2)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint₂ x)
  refine ⟨hj, (integral_mono hj (hi.const_mul (D^2)) hpoint₂).trans ?_⟩
  unfold S
  rw [integral_const_mul, integral_finsetSum _ (fun j hj ↦ (hGB j (by have hlt := Finset.mem_range.mp hj; omega)).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ (hGB j (by have hlt := Finset.mem_range.mp hj; omega)).2)
    (sq_nonneg D)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, K]
  have hN : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h' : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ D^2*A^2 by positivity)]

private theorem truncate_wave_local {R T : ℝ} (hR : 0 < R) {F G : ℝ³ → ℝ → ℝ}
    (hFG : EqOn (uncurry F) (uncurry G) (slab T)) (x : ℝ³) (hx : ‖x‖+T < R)
    (t : ℝ) (ht : t ∈ Icc 0 T) : kirchhoff F x t = kirchhoff (truncate R G) x t := by
  unfold kirchhoff
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  dsimp only
  apply congrArg (fun z : ℝ ↦ r * z)
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  have hz : ‖(z : ℝ³)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hxr : ‖x + r • (z : ℝ³)‖ < R := by
    have h := norm_add_le x (r • (z : ℝ³))
    rw [norm_smul, Real.norm_of_nonneg hr.1,hz,mul_one] at h
    linarith [hr.2,ht.2]
  have htime : t-r ∈ Icc 0 T := ⟨sub_nonneg.mpr hr.2,by linarith [hr.1,ht.2]⟩
  change F (x + r • (z : ℝ³)) (t-r) = truncate R G (x + r • (z : ℝ³)) (t-r)
  unfold truncate
  have hcut := spatialCutoff_one (p := (x + r • (z : ℝ³), t-r)) hR hxr
  rw [hcut, one_mul]
  exact hFG (x := (x + r • (z : ℝ³), t-r)) ⟨mem_univ _,htime⟩

private theorem truncate_wave_jet {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {F G : ℝ³ → ℝ → ℝ} (hFG : EqOn (uncurry F) (uncurry G) (slab T))
    (hG : ContDiff ℝ ∞ (uncurry G)) (k : ℕ) {x : ℝ³} {t : ℝ} (hx : ‖x‖+T < R) (ht : t ∈ Icc 0 T) :
    iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (slab T) (x,t) =
      iteratedFDeriv ℝ k (uncurry (kirchhoff (truncate R G))) (x,t) := by
  rw [← slab_jet_eq hT (f := uncurry (kirchhoff (truncate R G))) (smooth_kirchhoff (truncate_smooth R hG)) (fun _ _ ↦ rfl) k ⟨mem_univ _,ht⟩]
  have he : uncurry (kirchhoff F) =ᶠ[𝓝[slab T] (x,t)] uncurry (kirchhoff (truncate R G)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_fst.norm.add continuous_const) continuous_const).mem_nhds hx)]
      with p hp hpR using truncate_wave_local hR hFG p.1 hpR p.2 hp.2
  exact he.iteratedFDerivWithin_eq (truncate_wave_local hR hFG x hx t ht) k

private theorem slice_deriv {f : P → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (y v : ℝ³) :
    fderiv ℝ (fun x ↦ f (x,t)) y v = fderiv ℝ f (y,t) (v,0) := by
  have h := (hf (y,t)).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
  exact congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A v) h.fderiv

private theorem compact_pointwise {R B : ℝ} {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ConeSupport R f)
    {k : ℕ} (hB : 0 ≤ B) (K : ℝ) (hK : 0 ≤ K)
    (hemb : ∀ {h : ℝ³ → ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → ∀ x,
      |h x| ≤ K * (√(∫ y, ‖fderiv ℝ h y‖^2) + √(∫ y, ‖iteratedFDeriv ℝ 2 h y‖^2)))
    (t : ℝ) (hE : ∀ l ∈ ({k+1,k+2} : Finset ℕ), Integrable (fun x ↦ ‖iteratedFDeriv ℝ l f (x,t)‖^2) ∧
      ∫ x, ‖iteratedFDeriv ℝ l f (x,t)‖^2 ≤ B^2) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k f (x,t)‖ ≤ 2*K*B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  let g (p : P) := iteratedFDeriv ℝ k f p u
  let h (y : ℝ³) := g (y,t)
  let M := ∏ i, ‖u i‖
  have hM : 0 ≤ M := by positivity
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ u).contDiff.comp (hf.iteratedFDeriv_right (by simp))
  have hs' : HasCompactSupport h := ConeSupport.compact_slice (R := R) (w := g)
    (fun p hp ↦ by
      change iteratedFDeriv ℝ k f p u = 0
      rw [hs.jet k p hp]
      rfl) t
  have hh : ContDiff ℝ ∞ h := hg.comp (by fun_prop)
  have h₁ (y : ℝ³) : ‖fderiv ℝ h y‖ ≤ ‖iteratedFDeriv ℝ (k+1) f (y,t)‖ * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have he : fderiv ℝ h y v = iteratedFDeriv ℝ (k+1) f (y,t) (Fin.cons (v,0) u) := by
      rw [slice_deriv (hg.differentiable (by simp)) t, jet_step hf]
      simp [g]
    rw [he]
    refine ((iteratedFDeriv ℝ (k+1) f (y,t)).le_opNorm (Fin.cons (v,0) u)).trans_eq ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
    change _ * (‖v‖ * M) = _
    ring
  have h₂ (y : ℝ³) : ‖iteratedFDeriv ℝ 2 h y‖ ≤ ‖iteratedFDeriv ℝ (k+2) f (y,t)‖ * M := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    have he : iteratedFDeriv ℝ 2 h y v =
        iteratedFDeriv ℝ (k+2) f (y,t) (Fin.cons (v 0,0) (Fin.cons (v 1,0) u)) := by
      rw [jet_step hh]
      simp only [iteratedFDeriv_one_apply]
      have h' (z : ℝ³) : fderiv ℝ h z (Fin.tail v 0) = dir (v 1,0) g (z,t) :=
        slice_deriv (hg.differentiable (by simp)) t z (v 1)
      simp_rw [h']
      rw [slice_deriv ((dir_smooth hg _).differentiable (by simp)) t, jet_dir_eq hf, jet_step hf]
      simp
    rw [he]
    refine ((iteratedFDeriv ℝ (k+2) f (y,t)).le_opNorm (Fin.cons (v 0,0) (Fin.cons (v 1,0) u))).trans_eq ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_two]
    simp only [Fin.cons_zero, Fin.cons_succ, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    change _ * (‖v 0‖ * (‖v 1‖ * M)) = _
    ring
  have hbound {a b : ℝ³ → ℝ} (ha : Continuous a) (ha₀ : ∀ x, 0 ≤ a x)
      (hab : ∀ x, a x ≤ b x * M) (hb : Integrable (fun y ↦ b y^2) ∧ ∫ y, b y^2 ≤ B^2) :
      √(∫ y, a y^2) ≤ B*M := by
    have hle (y : ℝ³) : a y^2 ≤ M^2 * b y^2 :=
      (pow_le_pow_left₀ (ha₀ y) (hab y) 2).trans_eq (by ring)
    have hi := (hb.1.const_mul (M^2)).mono' (ha.pow 2).aestronglyMeasurable
      (.of_forall fun y ↦ by
        change ‖a y^2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle y)
    have hscaled : (∫ y, M^2 * b y^2) ≤ (B*M)^2 := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)).trans_eq (by ring)
    exact (Real.sqrt_le_sqrt ((integral_mono hi (hb.1.const_mul _) hle).trans hscaled)).trans_eq
      (Real.sqrt_sq (mul_nonneg hB hM))
  have hI₁ := hbound (hh.continuous_fderiv (by simp)).norm (fun _ ↦ norm_nonneg _) h₁ (hE _ (by simp))
  have hI₂ := hbound (hh.continuous_iteratedFDeriv (by simp)).norm (fun _ ↦ norm_nonneg _) h₂ (hE _ (by simp))
  change |h x| ≤ (2*K*B)*M
  exact (hemb hh hs' x).trans ((mul_le_mul_of_nonneg_left (add_le_add hI₁ hI₂) hK).trans_eq (by ring))

/-- The integral bound passes from spatially localized functions to their common limit on balls. -/
private theorem integral_of_local_bounds {f : ℝ³ → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : 0 ≤ b) (g : ℕ → ℝ³ → ℝ)
    (hg : ∀ n, Integrable (g n) ∧ (∫ x, g n x) ≤ b)
    (hg₀ : ∀ n x, 0 ≤ g n x) (he : ∀ n, EqOn f (g n) (ball 0 n)) :
    Integrable f ∧ (∫ x, f x) ≤ b := by
  let S (n : ℕ) := ball (0 : ℝ³) n
  have hS : Directed (· ⊆ ·) S := fun n m ↦ ⟨max n m, ball_subset_ball (by exact_mod_cast le_max_left n m),
    ball_subset_ball (by exact_mod_cast le_max_right n m)⟩
  have hcover : ⋃ n, S n = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n, mem_ball_zero_iff.mpr hn⟩
  have hbound : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ x in ⋃ n, S n, ENNReal.ofReal (f x) := by rw [hcover, Measure.restrict_univ]
      _ = ⨆ n, ∫⁻ x in S n, ENNReal.ofReal (f x) := setLIntegral_iUnion_of_directed _ hS
      _ ≤ _ := by
        refine iSup_le fun n ↦ ?_
        have hfg : EqOn (fun x ↦ ENNReal.ofReal (f x)) (fun x ↦ ENNReal.ofReal (g n x)) (S n) :=
          fun x hx ↦ congrArg ENNReal.ofReal (he n hx)
        rw [setLIntegral_congr_fun measurableSet_ball hfg]
        calc
          _ ≤ ∫⁻ x, ENNReal.ofReal (g n x) := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ENNReal.ofReal (∫ x, g n x) :=
            (ofReal_integral_eq_lintegral_ofReal (hg n).1 (.of_forall (hg₀ n))).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (hg n).2
  have hi : Integrable f := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hn (x : ℝ³) : ‖f x‖ = f x := Real.norm_of_nonneg (hf₀ x)
    simpa only [hn] using hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf₀) hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hb)

set_option maxHeartbeats 600000 in
/-- The uniform wave energy and pointwise bounds for the solution with zero initial data. -/
theorem global_wave_energy (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) → HasSobolevBound T (m + 3) A F →
      (∀ k, 1 ≤ k → k ≤ m + 1 → ∀ t ∈ Icc 0 T,
        Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
        ∫ x, ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤ (C * (1 + T) * A) ^ 2) ∧
      ∀ k, k + 2 ≤ m → ∀ x, ∀ t ∈ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ C * (1 + T) * A := by
  obtain ⟨J,hJ,hcut⟩ := cutoff_sobolev (m+3)
  obtain ⟨D,hD,hcompact⟩ := compact_wave_energy m
  obtain ⟨K₀,hK₀⟩ := sup_le_energy
  let K := max K₀ 1
  have hK : 0 ≤ K := zero_le_one.trans (le_max_right _ _)
  have hemb {h : ℝ³ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (x : ℝ³) :=
    (hK₀ hh hc x).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (by positivity))
  let C := (1+2*K)*D*J
  refine ⟨C, ?_⟩
  intro T A F hT hF hg
  obtain ⟨G,hG,hFG,hψFG⟩ := smooth_extension hT hF
  have hA := hg.1
  let R (n : ℕ) : ℝ := n + T + 1
  have hR (n : ℕ) : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let B := D*(1+T)*(J*A)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBC : B ≤ C * (1+T)*A := by
    dsimp [B,C]
    nlinarith only [show 0 ≤ 2*K*D*J*(1+T)*A by positivity]
  have hsupp (n : ℕ) (x : ℝ³) (s : ℝ) (hx : 2*R n < ‖x‖) : truncate (R n) G x s = 0 := by
    change spatialCutoff (R n) (x,s) * G x s = 0
    rw [spatialCutoff_zero (p := (x,s)) (zero_lt_one.trans_le (hR n)) hx, zero_mul]
  have hcomp (n k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m+1) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hcompact (R := 2*R n) (G := truncate (R n) G) hT (truncate_smooth (R n) hG) (hsupp n)
      (hcut (R n) (hR n) hT hG hFG hg) k hk hkm t ht
  have heq (n k : ℕ) {x : ℝ³} {t : ℝ} (hx : ‖x‖ < n) (ht : t ∈ Icc 0 T) :=
    truncate_wave_jet (R := R n) (x := x) (t := t) (zero_lt_one.trans_le (hR n)) hT hFG hG k
      (show ‖x‖+T < R n from by dsimp [R]; linarith) ht
  constructor
  · intro k hk hkm t ht
    let f (x : ℝ³) := ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (slab T) (x,t)‖^2
    have hcont : Continuous f := by
      have hh (x : ℝ³) := slab_jet_eq hT (smooth_kirchhoff hG) hψFG k (p := (x,t)) ⟨mem_univ _,ht⟩
      have hfun : f = (fun x : ℝ³ ↦ ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) (x,t)‖^2) :=
        funext fun x ↦ congrArg (fun L ↦ ‖L‖^2) (hh x)
      rw [hfun]
      exact (((smooth_kirchhoff hG).continuous_iteratedFDeriv (by simp)).norm.pow 2).comp
        (continuous_id.prodMk continuous_const)
    let g (n : ℕ) (x : ℝ³) :=
      ‖iteratedFDeriv ℝ k (uncurry (kirchhoff (truncate (R n) G))) (x,t)‖^2
    have hfg (n : ℕ) : EqOn f (g n) (ball 0 n) :=
      fun x hx ↦ congrArg (fun L ↦ ‖L‖^2) (heq n k (x := x) (mem_ball_zero_iff.mp hx) ht)
    obtain ⟨hi,hb⟩ := integral_of_local_bounds hcont (fun _ ↦ sq_nonneg _) (sq_nonneg B) g
      (fun n ↦ hcomp n k hk hkm t ht) (fun _ _ ↦ sq_nonneg _) hfg
    exact ⟨hi, hb.trans (pow_le_pow_left₀ hB hBC 2)⟩
  · intro k hk x t ht
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    change ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (slab T) (x,t)‖ ≤ _
    rw [heq n k (x := x) hn ht]
    have hcone := kirchhoff_cone_support (hsupp n)
    refine (compact_pointwise (smooth_kirchhoff (truncate_smooth (R n) hG)) hcone hB K hK hemb t
      (fun l hl ↦ ?_) x).trans ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      exact hcomp n l (by omega) (by omega) t ht
    · dsimp [C,B]
      nlinarith only [show 0 ≤ D*J*(1+T)*A by positivity]

end GPFilament

end
