/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseSymbol
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PlaneRotation

/-! # The uniform estimates for an integer turn of the frame -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix Real ComplexConjugate

namespace GPFilament.RelativePhase

open PhaseKernel EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def turnFrequency (L : ℝ) (n : ℤ) := -(2 * Real.pi * n / L)

theorem turnAngle_shift {L : ℝ} (hL : 0 < L) (n : ℤ) (s : ℝ) :
    turnFrequency L n * (s+L) = turnFrequency L n*s - (n:ℝ)*(2*Real.pi) := by
  unfold turnFrequency
  rw [mul_add]
  simp only [neg_mul,div_mul_cancel₀ _ hL.ne']
  ring

theorem turnFrame_framed {L lam : ℝ} (n : ℤ) {c e₁ e₂ : ℝ → ℝ³}
    (h : IsFramedCurve lam c e₁ e₂) :
    IsFramedCurve lam c (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2 := by
  let q := turnFrequency L n
  have ha : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (q*s)) := (contDiff_const.mul contDiff_id).cos
  have hb : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.sin (q*s)) := (contDiff_const.mul contDiff_id).sin
  refine ⟨h.pos,h.smooth,(ha.smul h.smooth_fst).add (hb.smul h.smooth_snd),
    (hb.neg.smul h.smooth_fst).add (ha.smul h.smooth_snd),h.speed,?_,?_⟩
  · intro s
    let a := Real.cos (q*s)
    let b := Real.sin (q*s)
    have h₁ : ⟪e₁ s,e₁ s⟫_ℝ = 1 := by
      have hn : ‖e₁ s‖ = 1 := (h.orthonormal s).norm_eq_one 0
      rw [real_inner_self_eq_norm_sq,hn,one_pow]
    have h₂ : ⟪e₂ s,e₂ s⟫_ℝ = 1 := by
      have hn : ‖e₂ s‖ = 1 := (h.orthonormal s).norm_eq_one 1
      rw [real_inner_self_eq_norm_sq,hn,one_pow]
    have h₁₂ : ⟪e₁ s,e₂ s⟫_ℝ = 0 := (h.orthonormal s).inner_eq_zero (by decide : (0:Fin 2) ≠ 1)
    have h₂₁ : ⟪e₂ s,e₁ s⟫_ℝ = 0 := (real_inner_comm _ _).trans h₁₂
    have hab : b^2 + a^2 = 1 := Real.sin_sq_add_cos_sq _
    change Orthonormal ℝ ![a • e₁ s + b • e₂ s,-b • e₁ s + a • e₂ s]
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪a • e₁ s + b • e₂ s,a • e₁ s + b • e₂ s⟫_ℝ = 1
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₁₂,h₂₁]
      nlinarith
    · change ⟪a • e₁ s + b • e₂ s,-b • e₁ s + a • e₂ s⟫_ℝ = 0
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₁₂,h₂₁]
      ring
    · change ⟪-b • e₁ s + a • e₂ s,a • e₁ s + b • e₂ s⟫_ℝ = 0
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₁₂,h₂₁]
      ring
    · change ⟪-b • e₁ s + a • e₂ s,-b • e₁ s + a • e₂ s⟫_ℝ = 1
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₁₂,h₂₁]
      nlinarith
  · intro s
    let a := Real.cos (q*s)
    let b := Real.sin (q*s)
    change Field.cross (a • e₁ s + b • e₂ s) (-b • e₁ s + a • e₂ s) = _
    have hab : b*b+a*a = 1 := by simpa only [pow_two] using Real.sin_sq_add_cos_sq (q*s)
    have hbil (r t : ℝ) (u v w : ℝ³) :
        Field.cross (r • u + t • v) w = r • Field.cross u w + t • Field.cross v w :=
      DFunLike.congr_fun (by rw [map_add,map_smul,map_smul] :
        Field.cross (r • u + t • v) = r • Field.cross u + t • Field.cross v) w
    rw [hbil]
    simp only [map_add,map_smul,map_neg,Field.cross_self,smul_zero,add_zero,neg_zero,zero_add,
      Field.cross_flip (e₂ s) (e₁ s),smul_neg,smul_smul,neg_smul,neg_neg]
    rw [← add_smul,add_comm (a*a) (b*b),hab,one_smul]
    exact h.cross_eq s

theorem turnFrame_periodic {L : ℝ} (hL : 0 < L) (n : ℤ) {e₁ e₂ : ℝ → ℝ³}
    (h₁ : Periodic e₁ L) (h₂ : Periodic e₂ L) :
    Periodic (turnFrame L n e₁ e₂).1 L ∧ Periodic (turnFrame L n e₁ e₂).2 L := by
  let q := turnFrequency L n
  have ha (s : ℝ) : Real.cos (q*(s+L)) = Real.cos (q*s) := by
    rw [turnAngle_shift hL,Real.cos_sub_int_mul_two_pi]
  have hb (s : ℝ) : Real.sin (q*(s+L)) = Real.sin (q*s) := by
    rw [turnAngle_shift hL,Real.sin_sub_int_mul_two_pi]
  constructor <;> intro s
  · change Real.cos (q*(s+L)) • e₁ (s+L) + Real.sin (q*(s+L)) • e₂ (s+L) = _
    rw [ha,hb,h₁,h₂]
    rfl
  · change -Real.sin (q*(s+L)) • e₁ (s+L) + Real.cos (q*(s+L)) • e₂ (s+L) = _
    rw [ha,hb,h₁,h₂]
    rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem trig_jetBound {K : Set P} (hu : UniqueDiffOn ℝ K) {N : ℕ} {q D : ℝ}
    (hD : 1 ≤ D) (hq : |q| ≤ D) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ i x, |iteratedDeriv i f x| ≤ 1) :
    JetBound N (univ ×ˢ K) (fun p : ℝ × P ↦ f (q*p.1)) (D^N) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let A : (ℝ × P) →L[ℝ] ℝ := q • ContinuousLinearMap.fst ℝ ℝ P
  have hA : ‖A‖ ≤ D := by
    refine (norm_smul_le q (ContinuousLinearMap.fst ℝ ℝ P)).trans ?_
    have hh : ‖ContinuousLinearMap.fst ℝ ℝ P‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖x.1‖ ≤ 1 * ‖x‖
        simpa only [one_mul] using norm_fst_le x
    exact (mul_le_of_le_one_right (norm_nonneg q) hh).trans (by simpa only [Real.norm_eq_abs] using hq)
  change JetBound N S (f ∘ A) _
  refine ⟨pow_nonneg (by linarith) _,(hf.comp A.contDiff).contDiffOn,fun i hi p hp ↦ ?_⟩
  have hm : MapsTo (A.toContinuousAffineMap) S univ := fun _ _ ↦ mem_univ _
  have h := affine_iterated_bound A.toContinuousAffineMap uniqueDiffOn_univ
    (uniqueDiffOn_univ.prod hu) hm hp (hf.contDiffOn.of_le (by simp : (i:ℕ∞ω) ≤ ∞))
  refine h.trans ?_
  rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact ((mul_le_mul_of_nonneg_right (hb i _) (pow_nonneg (norm_nonneg _) _)).trans_eq (one_mul _)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hA _).trans (pow_le_pow_right₀ hD hi))

def turnedBounds (D : ℝ) (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  let A := ∑ i ∈ Finset.range (N+1), |M i|
  let T := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³)‖ * (2:ℝ)^N * D^N * A
  max (M N) (T+T)

theorem turn_tube_family {L m D : ℝ} (hL : 0 < L) (hD : 1 ≤ D) {n : ℤ}
    (hn : |turnFrequency L n| ≤ D) {K : Set P} (hu : UniqueDiffOn ℝ K)
    {N : ℕ} {M : ℕ → ℝ} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hf : IsTubeFamily L N M m K lam γ e₁ e₂) :
    IsTubeFamily L N (turnedBounds D M) m K lam γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let q := turnFrequency L n
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  refine ⟨fun v hv ↦ turnFrame_framed n (hf.framed v hv),fun v hv ↦
    ⟨(hf.periodic v hv).1,turnFrame_periodic hL n (hf.periodic v hv).2.1 (hf.periodic v hv).2.2⟩,
    hf.chord,⟨hf.curve.smooth,fun j hj p hp ↦ (hf.curve.bound j hj p hp).trans (le_max_left _ _)⟩,?_,?_⟩
  all_goals
    let A (j : ℕ) := ∑ i ∈ Finset.range (j+1), |M i|
    have hA (j : ℕ) : 0 ≤ A j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb (j : ℕ) (hj : j ≤ N) {e : ℝ → P → ℝ³} (he : IsBoundedFamily N M K e) :
        JetBound j S (uncurry e) (A j) :=
      ⟨hA j,he.smooth,fun i hi p hp ↦ ((he.bound i (hi.trans hj) p hp).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k)) (Finset.mem_range.mpr (by omega)))⟩
    have hcos (j : ℕ) : JetBound j S (fun p ↦ Real.cos (q*p.1)) (D^j) :=
      trig_jetBound hu hD hn Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    have hsin (j : ℕ) : JetBound j S (fun p ↦ Real.sin (q*p.1)) (D^j) :=
      trig_jetBound hu hD hn Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    have hnSin (j : ℕ) : JetBound j S (fun p ↦ -Real.sin (q*p.1)) (D^j) := by
      let F := -ContinuousLinearMap.id ℝ ℝ
      have hh := (hsin j).clm F hS
      have hF : ‖F‖ = 1 := by simp [F,ContinuousLinearMap.norm_id]
      rwa [hF,one_mul] at hh
  · have H (j : ℕ) (hj : j ≤ N) := ((hcos j).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hb j hj hf.fst) hS).add
      ((hsin j).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hb j hj hf.snd) hS) hS
    exact ⟨(H N le_rfl).smooth,fun j hj p hp ↦ ((H j hj).bound j le_rfl p hp).trans (le_max_right _ _)⟩
  · have H (j : ℕ) (hj : j ≤ N) := ((hnSin j).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hb j hj hf.fst) hS).add
      ((hcos j).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hb j hj hf.snd) hS) hS
    exact ⟨(H N le_rfl).smooth,fun j hj p hp ↦ ((H j hj).bound j le_rfl p hp).trans (le_max_right _ _)⟩

end GPFilament.RelativePhase

end
