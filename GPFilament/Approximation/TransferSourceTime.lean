/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbol
public import GPFilament.Wave.Cancellation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The fixed-position time derivative in the source transfer -/

@[expose] public noncomputable section

open Set Function Filter Metric ContinuousLinearMap
open scoped ContDiff Topology Real

namespace GPFilament.TransferSource

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev annulus (R : ℝ) : Set ℝ² := {y | 5 < ‖y‖ ∧ ‖y‖ < R}

theorem annulus_open (R : ℝ) : IsOpen (annulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev physical (c : ℝ) (H : P → ℝ³ → ℝ → ℝ) (x : ℝ³) (u : ℝ × P) : ℝ :=
  H u.2 x (c*u.1)

abbrev physicalSet (T : ℝ) (K : Set P) : Set (ℝ³ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)

abbrev timeDirection : ℝ³ × (ℝ × P) := (0,(1,0))

omit [NormedSpace ℝ P] in
theorem timeDirection_norm : ‖(timeDirection : ℝ³ × (ℝ × P))‖ = 1 := by
  simp [timeDirection,Prod.norm_def]

def materialTime (T : ℝ) (K : Set P) (F : ℝ³ → ℝ × P → ℝ) (p : ℝ³ × (ℝ × P)) : ℝ :=
  fderivWithin ℝ (uncurry F) (physicalSet T K) p timeDirection

theorem physicalTime_eq {c T ε : ℝ} (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε) {K : Set P}
    {H : P → ℝ³ → ℝ → ℝ} {p : ℝ³ × (ℝ × P)} (hp : p ∈ physicalSet T K)
    (hH : DifferentiableWithinAt ℝ (uncurry (physical c H)) (physicalSet T K) p) :
    fastDeriv ε (c*T) (H p.2.2) p.1 (c*p.2.1)/(√2*ε) =
      (|Real.log ε|/(2*c))*materialTime T K (physical c H) p := by
  let J (t : ℝ) : ℝ³ × (ℝ × P) := (p.1,(t/c,p.2.2))
  have hJ₀ : J (c*p.2.1) = p := by
    rcases p with ⟨x,τ,q⟩
    simp [J,hc.ne']
  have hJ : HasDerivAt J (c⁻¹ • (timeDirection : ℝ³ × (ℝ × P))) (c*p.2.1) := by
    unfold J timeDirection
    simpa [div_eq_mul_inv,Prod.smul_mk] using
      ((hasDerivAt_const (c*p.2.1) p.1).prodMk (((hasDerivAt_id (c*p.2.1)).div_const c).prodMk
        (hasDerivAt_const (c*p.2.1) p.2.2)))
  have hmap : MapsTo J (Icc 0 (c*T)) (physicalSet T K) := fun t ht ↦
    ⟨mem_univ _,⟨div_nonneg ht.1 hc.le,(div_le_iff₀ hc).2 (by simpa only [mul_comm] using ht.2)⟩,hp.2.2⟩
  have hh : HasDerivWithinAt J (c⁻¹ • timeDirection) (Icc 0 (c*T)) (c*p.2.1) := hJ.hasDerivWithinAt
  have hH' : HasFDerivWithinAt (uncurry (physical c H))
      (fderivWithin ℝ (uncurry (physical c H)) (physicalSet T K) p)
      (physicalSet T K) (J (c*p.2.1)) := by simpa only [hJ₀] using hH.hasFDerivWithinAt
  have he := (hH'.comp (c*p.2.1) hh.hasFDerivWithinAt hmap).hasDerivWithinAt
  have heq : uncurry (physical c H) ∘ J = H p.2.2 p.1 := by
    funext t
    change H p.2.2 p.1 (c*(t/c)) = H p.2.2 p.1 t
    rw [show c*(t/c) = t by field_simp [hc.ne']]
  rw [heq] at he
  have hmem : c*p.2.1 ∈ Icc 0 (c*T) := ⟨mul_nonneg hc.le hp.2.1.1,
    mul_le_mul_of_nonneg_left hp.2.1.2 hc.le⟩
  have hd := he.derivWithin ((uniqueDiffOn_Icc (mul_pos hc hT)) _ hmem)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at hd
  change derivWithin (H p.2.2 p.1) (Icc 0 (c*T)) (c*p.2.1) =
    fderivWithin ℝ (uncurry (physical c H)) (physicalSet T K) p (c⁻¹ • timeDirection) at hd
  rw [map_smul,smul_eq_mul] at hd
  unfold fastDeriv materialTime
  rw [hd]
  have htwo : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt : √(2:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hc.ne',hε.ne',hrt]
  rw [htwo]
  ring

theorem physicalTime_eventually {c T ε : ℝ} (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε) {K : Set P}
    {H : P → ℝ³ → ℝ → ℝ} {p : ℝ³ × (ℝ × P)} (hp : p ∈ physicalSet T K)
    (hH : ContDiffWithinAt ℝ ∞ (uncurry (physical c H)) (physicalSet T K) p) :
    (fun z : ℝ³ × (ℝ × P) ↦ fastDeriv ε (c*T) (H z.2.2) z.1 (c*z.2.1)/(√2*ε)) =ᶠ[𝓝[physicalSet T K] p]
      fun z ↦ (|Real.log ε|/(2*c))*materialTime T K (physical c H) z := by
  have hh := (hH.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  rw [insert_eq_of_mem hp] at hh
  filter_upwards [self_mem_nhdsWithin,hh] with z hz hz'
  exact physicalTime_eq hc hT hε hz (hz'.differentiableWithinAt (by simp))

theorem materialTime_smooth {T : ℝ} {K : Set P} {F : ℝ³ → ℝ × P → ℝ} {p : ℝ³ × (ℝ × P)}
    (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K)) (hp : p ∈ physicalSet T K)
    (hF : ContDiffWithinAt ℝ ∞ (uncurry F) (physicalSet T K) p) :
    ContDiffWithinAt ℝ ∞ (materialTime T K F) (physicalSet T K) p :=
  hF.fderivWithin_right_apply contDiffWithinAt_const (uniqueDiffOn_univ.prod hK) (by simp) hp

theorem materialTime_jet {T : ℝ} {K : Set P} {F : ℝ³ → ℝ × P → ℝ} {p : ℝ³ × (ℝ × P)}
    (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K)) (hp : p ∈ physicalSet T K)
    (hF : ContDiffWithinAt ℝ ∞ (uncurry F) (physicalSet T K) p) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (materialTime T K F) (physicalSet T K) p‖ ≤
      ‖iteratedFDerivWithin ℝ (n+1) (uncurry F) (physicalSet T K) p‖ := by
  let A := ContinuousLinearMap.apply ℝ ℝ (timeDirection : ℝ³ × (ℝ × P))
  have hA : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro f
    change ‖f timeDirection‖ ≤ 1*‖f‖
    simpa only [timeDirection_norm,mul_one,one_mul] using f.le_opNorm timeDirection
  have hu : UniqueDiffOn ℝ (physicalSet T K) := uniqueDiffOn_univ.prod hK
  have hd := hF.fderivWithin_right hu (show (∞:ℕ∞ω)+1 ≤ ∞ by simp) hp
  refine (A.norm_iteratedFDerivWithin_comp_left hd hu hp (by simp : (n:ℕ∞ω) ≤ ∞)).trans ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hu hp]
  exact mul_le_of_le_one_left (norm_nonneg _) hA

theorem scale_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x : E}
    {f : E → ℝ} (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) (hf : ContDiffWithinAt ℝ ∞ f S x)
    (c : ℝ) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ c*f x) S x‖ ≤ |c| * ‖iteratedFDerivWithin ℝ n f S x‖ := by
  let A := c • ContinuousLinearMap.id ℝ ℝ
  have hA : ‖A‖ ≤ |c| := by
    apply A.opNorm_le_bound (abs_nonneg _)
    intro r
    simp [A,Real.norm_eq_abs]
  exact (A.norm_iteratedFDerivWithin_comp_left hf hS hx (by simp : (n:ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

theorem sum_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x : E}
    {f g : E → ℝ} (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) (hf : ContDiffWithinAt ℝ ∞ f S x)
    (hg : ContDiffWithinAt ℝ ∞ g S x) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ f x+g x) S x‖ ≤
      ‖iteratedFDerivWithin ℝ n f S x‖+‖iteratedFDerivWithin ℝ n g S x‖ := by
  change ‖iteratedFDerivWithin ℝ n (f+g) S x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply (hf.of_le (by simp)) (hg.of_le (by simp)) hS hx]
  exact norm_add_le _ _

end GPFilament.TransferSource

end
