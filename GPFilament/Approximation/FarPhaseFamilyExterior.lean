/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilyBiot
public import GPFilament.Approximation.FarPhaseFamilyPhaseModel

/-! # Exterior model identities and scaling in space -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def rescale (μ : ℝ) : (ℝ³ × Q) →L[ℝ] (ℝ³ × Q) :=
  (μ • ContinuousLinearMap.fst ℝ ℝ³ Q).prod (ContinuousLinearMap.snd ℝ ℝ³ Q)

theorem rescale_norm_le {μ : ℝ} (hμ : |μ| ≤ 1) : ‖(FarPhaseFamily.rescale μ : (ℝ³ × Q) →L[ℝ] (ℝ³ × Q))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖(μ • z.1,z.2)‖ ≤ 1*‖z‖
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,one_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hμ).trans (le_max_left _ _)) (le_max_right _ _)

theorem Bounds.rescaleFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Q} {μ : ℝ} (hK : UniqueDiffOn ℝ K) (hμ : |μ| ≤ 1) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ × Q → E} {B : ℝ}
    (h : Bounds n (W ×ˢ K) f (fun _ ↦ B)) :
    Bounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K)
      (fun z ↦ f (μ • z.1,z.2)) (fun _ ↦ B) := by
  exact h.affine (FarPhaseFamily.rescale (Q := Q) μ).toContinuousAffineMap (hW.uniqueDiffOn.prod hK)
    ((hW.preimage ((continuous_const (y := μ)).smul continuous_id)).uniqueDiffOn.prod hK)
    (fun _ h ↦ ⟨h.1,h.2⟩) (FarPhaseFamily.rescale_norm_le hμ)

theorem direction_rescaleFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Q} {μ : ℝ} (hK : UniqueDiffOn ℝ K) {W : Set ℝ³} (hW : IsOpen W) {f : ℝ³ × Q → E}
    (hf : ContDiffOn ℝ ∞ f (W ×ˢ K)) {z : ℝ³ × Q}
    (hz : z ∈ ((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K) (u : ℝ³ × Q) :
    directionWithin (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K) u
      (fun z ↦ f (μ • z.1,z.2)) z =
      directionWithin (W ×ˢ K) (μ • u.1,u.2) f (μ • z.1,z.2) := by
  let A := FarPhaseFamily.rescale (Q := Q) μ
  have hW' := hW.preimage ((continuous_const (y := μ)).smul (continuous_id : Continuous (@id ℝ³)))
  have hd := (hf.differentiableOn (by simp) (μ • z.1,z.2) ⟨hz.1,hz.2⟩).hasFDerivWithinAt
  have hm : MapsTo A (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K) (W ×ˢ K) :=
    fun _ h ↦ ⟨h.1,h.2⟩
  have he := (hd.comp z A.hasFDerivWithinAt hm).fderivWithin ((hW'.uniqueDiffOn.prod (hK)) z hz)
  exact DFunLike.congr_fun he u

theorem Bounds.scaleFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ³ × Q)} {f : ℝ³ × Q → E} {B : ℝ} {n : ℕ}
    (h : Bounds n S f (fun _ ↦ B)) (hS : UniqueDiffOn ℝ S) (a : ℝ) :
    Bounds n S (fun z ↦ a • f z) (fun _ ↦ |a| * B) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hn : ‖L‖ ≤ |a| := by
    change ‖a • ContinuousLinearMap.id ℝ E‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact (h.clm L hS).mono (fun z hz ↦
    mul_le_mul_of_nonneg_right hn ((norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) z hz)))

theorem DirectionalBounds.rescaleFamily_time {u : Q} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Q} {μ : ℝ} (hK : UniqueDiffOn ℝ K) (hμ : |μ| ≤ 1) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ × Q → E} {B D : ℝ}
    (h : DirectionalBounds n (W ×ˢ K) (0,u) f (fun _ ↦ B) (fun _ ↦ D)) :
    DirectionalBounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K) (0,u)
      (fun z ↦ f (μ • z.1,z.2)) (fun _ ↦ B) (fun _ ↦ D) :=
  ⟨Bounds.rescaleFamily hK hμ hW h.value,(Bounds.rescaleFamily hK hμ hW h.directional).congr
    (fun z hz ↦ by simpa only [smul_zero] using direction_rescaleFamily hK hW h.value.smooth hz (0,u))⟩

theorem DirectionalBounds.rescaleFamily_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Q} {μ : ℝ} (hK : UniqueDiffOn ℝ K) (hμ : |μ| ≤ 1) {n : ℕ} {W : Set ℝ³}
    (hW : IsOpen W) {f : ℝ³ × Q → E} {B : ℝ}
    (h : Bounds (n+1) (W ×ˢ K) f (fun _ ↦ B)) (v : ℝ³) :
    Bounds n (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K)
      (directionWithin (((fun x : ℝ³ ↦ μ • x) ⁻¹' W) ×ˢ K) (v,0)
        (fun z ↦ f (μ • z.1,z.2))) (fun _ ↦ |μ| * ‖v‖*B) := by
  have H := h.dir (hW.uniqueDiffOn.prod (hK)) (μ • v,0)
  simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,max_eq_left (mul_nonneg (abs_nonneg μ) (norm_nonneg v))] using
    (Bounds.rescaleFamily hK hμ hW H).congr (fun z hz ↦ by
      simpa only [smul_zero] using direction_rescaleFamily hK hW h.smooth hz (v,0))

def annulusAt (r : ℝ) : Set ℝ³ := (fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus

set_option maxHeartbeats 600000 in
theorem annulusAt_open (r : ℝ) : IsOpen (annulusAt r) :=
  scaledAnnulus_open.preimage ((continuous_const (y := r⁻¹)).smul (continuous_id : Continuous (@id ℝ³)))

theorem tail_parameter {B r : ℝ} (hB : 2 ≤ B) (hr : 4*B < r) :
    r⁻¹ ∈ Icc 0 ((4*B)⁻¹) :=
  ⟨inv_nonneg.mpr (by linarith),inv_anti₀ (by linarith) hr.le⟩

theorem tail_scale {B r : ℝ} (hB : 2 ≤ B) (hr : 4*B < r) : |r⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < r))]
  exact inv_le_one_of_one_le₀ (by linarith)

theorem tail_separated {B r : ℝ} (hB : 2 ≤ B) (hr : 4*B < r) {x y : ℝ³}
    (hx : x ∈ annulusAt r) (hy : ‖y‖ ≤ B) : ‖r⁻¹ • y‖ < ‖r⁻¹ • x‖ := by
  have hμ := tail_parameter hB hr
  have hm : r⁻¹*B ≤ (1/4:ℝ) := calc
    _ ≤ (4*B)⁻¹*B := mul_le_mul_of_nonneg_right hμ.2 (by linarith)
    _ = _ := by field_simp [show B ≠ 0 by linarith]
  rw [norm_smul,Real.norm_of_nonneg hμ.1]
  exact ((mul_le_mul_of_nonneg_left hy hμ.1).trans hm).trans_lt
    ((by norm_num : (1/4:ℝ) ≤ 3/4).trans_lt hx.1)

theorem biot_tail_eq {L B r : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (hr : 4*B < r)
    {K : Set Q} {γ : ℝ → Q → ℝ³} {n : ℕ}
    (hγ : JetBound n (univ ×ˢ K) (uncurry γ) B)
    (hp : ∀ p ∈ K, Periodic (γ · p) L) {z : ℝ³ × Q} (hz : z ∈ annulusAt r ×ˢ K) :
    loopBiotSavart L (γ · z.2) z.1 =
      (r^3)⁻¹ • biotModel L (fun x c ↦ scaledTail (x,r⁻¹,c)) γ (r⁻¹ • z.1,z.2) := by
  rw [bs_exterior hL (by linarith : 0 < r) (curve_smooth_at hγ.smooth hz.2) (hp _ hz.2)
    (fun s _ ↦ tail_separated hB hr hz.1 (curve_value_bound hγ s hz.2))]
  rfl

theorem phase_tail_eq {L B r A : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (hr : 4*B < r) (hA : A ≤ 1)
    {K : Set Q} {γ g : ℝ → Q → ℝ³} {n : ℕ}
    (hγ : JetBound n (univ ×ˢ K) (uncurry γ) (B-1))
    (hg : JetBound n (univ ×ˢ K) (uncurry g) A)
    {z : ℝ³ × Q} (hz : z ∈ annulusAt r ×ˢ K) :
    phaseIncrement L (γ · z.2) (g · z.2) z.1 =
      (∑ j, (inverseSquare z.1) j * moment L (γ · z.2) (g · z.2) j) +
        (r^3)⁻¹ * FarPhaseFamily.phaseModel (Q := Q) L (fun x c ↦ scaledTail (x,r⁻¹,c)) γ g ((r⁻¹ : ℝ) • z.1,z.2) := by
  have hc := curve_smooth_at hγ.smooth hz.2
  have hg' := curve_smooth_at hg.smooth hz.2
  have htail σ (hσ : σ ∈ Icc (0:ℝ) 1) s (_hs : s ∈ Icc 0 L) :
      ‖r⁻¹ • (γ s z.2+σ • g s z.2)‖ < ‖r⁻¹ • z.1‖ := by
    apply tail_separated hB hr hz.1
    have H := norm_add_le (γ s z.2) (σ • g s z.2)
    rw [norm_smul,Real.norm_of_nonneg hσ.1] at H
    linarith [curve_value_bound hγ s hz.2,curve_value_bound hg s hz.2,
      mul_le_of_le_one_left (norm_nonneg (g s z.2)) hσ.2]
  rw [increment_exterior hL (by linarith : 0 < r) hc hg' htail,
    ← phaseModel_tail_eq (r⁻¹ • z.1,z.2) hc hg']
  simp [PiLp.inner_apply]

end GPFilament.FarPhaseFamily
