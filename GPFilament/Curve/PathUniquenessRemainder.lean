/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapIncrements

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.PathUniqueness

open CurveMap

variable {L T : ℝ} [Fact (0 < L)]
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ E] in
theorem segment_integral_eq_remainder {U : Set C(AddCircle L,E)} (hU : IsOpen U)
    {G : C(AddCircle L,E) → C(AddCircle L,Y)} (hG : ContDiffOn ℝ ∞ G U)
    {X X' : C(AddCircle L,E)}
    (hseg : ∀ τ ∈ Icc (0:ℝ) 1, (1-τ) • X + τ • X' ∈ U) :
    (∫ τ in (0:ℝ)..1, (1-τ) • iteratedFDeriv ℝ 2 G ((1-τ) • X + τ • X')
      (fun _ ↦ X'-X)) = G X' - G X - fderiv ℝ G X (X'-X) := by
  let D := X'-X
  have he (τ : ℝ) : (1-τ) • X + τ • X' = X+τ • D := by dsimp [D]; module
  have hd : ∀ τ ∈ Icc (0:ℝ) 1, X+τ • D ∈ U := fun τ ht ↦ he τ ▸ hseg τ ht
  have h := along_second (q := 0) (w := Fin.elim0) hU hG hd
  have hv : (Fin.cons D (Fin.cons D (Fin.elim0 : Fin 0 → C(AddCircle L,E)))) = fun _ ↦ D := by
    funext i
    fin_cases i <;> rfl
  have hX : X + D = X' := by dsimp [D]; abel
  have h' : G X' - G X - iteratedFDeriv ℝ 1 G X (Fin.cons D Fin.elim0) =
      ∫ τ in (0:ℝ)..1, (1-τ) • iteratedFDeriv ℝ 2 G (X+τ • D) (fun _ ↦ D) := by
    simpa only [along,hv,one_smul,zero_smul,add_zero,hX,iteratedFDeriv_zero_apply] using h
  simpa only [he,iteratedFDeriv_one_apply,Fin.cons_zero,D] using h'.symm

/-- Taylor's remainder along a segment of smooth circle-valued paths is itself
the restriction of a smooth periodic path. -/
theorem smooth_remainder_on_segment (hT : 0 < T) {U F : Set C(AddCircle L,E)}
    (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ U)
    (hFt : ∀ a x, x ∈ F → translateCircle a x ∈ F)
    {G : C(AddCircle L,E) → C(AddCircle L,Y)} (hG : ContDiffOn ℝ ∞ G U)
    (hGt : TranslationEquivariant U G) (x x' : pathSpace L T E)
    (hseg : ∀ t ∈ Icc 0 T, ∀ τ ∈ Icc (0:ℝ) 1,
      (1-τ) • circleAt x t + τ • circleAt x' t ∈ F) :
    ∃ r : pathSpace L T Y, ∀ t ∈ Icc 0 T,
      circleAt r t = G (circleAt x' t) - G (circleAt x t) -
        fderiv ℝ G (circleAt x t) (circleAt x' t - circleAt x t) := by
  let v : Fin 4 → pathSpace L T E := Fin.cons x (Fin.cons x' (fun _ : Fin 2 ↦ x' - x))
  let p := fun t ↦ circleAt (packPath v) t
  have hp (t τ : ℝ) :
      segmentPoint (q := 2) (p t) τ = (1-τ) • circleAt x t + τ • circleAt x' t := by
    have h₁ : v 1 = x' := rfl
    simp only [p, segmentPoint, circlePackCoord_pack, v, Fin.cons_zero]
    change (1-τ) • circleAt x t + τ • circleAt (v 1) t = _
    rw [h₁]
  have hv (t : ℝ) :
      segmentDirections (q := 2) (p t) = fun _ ↦ circleAt x' t - circleAt x t := by
    funext j
    simp [p,segmentDirections,circlePackCoord_pack,v,circleAt_sub]
  let B := ∑ i, pathSeminorm Fact.out hT 2 (v i)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨_,_, H⟩ := segment_tame hT (q := 2) (m := 0) (by decide) hU hF hFU hFt hG hGt
    (show ContDiff ℝ ∞ (fun τ : ℝ ↦ 1-τ) from contDiff_const.sub contDiff_id) B hB
  obtain ⟨r,hr,_⟩ := H v le_rfl (fun t ht τ hτ ↦ by
    change segmentPoint (p t) τ ∈ F
    rw [hp]
    exact hseg t ht τ hτ)
  refine ⟨r,fun t ht ↦ ?_⟩
  let X := circleAt x t
  let D := circleAt x' t - X
  have he (τ : ℝ) : (1-τ) • circleAt x t + τ • circleAt x' t = X+τ • D := by
    dsimp [X,D]
    module
  have hd : ∀ τ ∈ Icc (0:ℝ) 1, X+τ • D ∈ U := by
    intro τ hτ
    rw [← he]
    exact hFU (hseg t ht τ hτ)
  have h := along_second (q := 0) (w := Fin.elim0) hU hG hd
  have hr' := hr t ht
  change circleAt r t = segmentMap 2 _ G (p t) at hr'
  rw [hr']
  unfold segmentMap
  simp only [hp,hv,he]
  have hv' : (Fin.cons D (Fin.cons D (Fin.elim0 : Fin 0 → C(AddCircle L,E)))) = fun _ ↦ D := by
    funext i
    fin_cases i <;> rfl
  have hX : X + D = circleAt x' t := by dsimp [D]; abel
  have h' : G (circleAt x' t) - G X -
        iteratedFDeriv ℝ 1 G X (Fin.cons D Fin.elim0) =
      ∫ τ in (0:ℝ)..1, (1-τ) • iteratedFDeriv ℝ 2 G (X+τ • D) (fun _ ↦ D) := by
    simpa only [along, hv', one_smul, zero_smul, add_zero, hX, iteratedFDeriv_zero_apply] using h
  simpa only [iteratedFDeriv_one_apply, Fin.cons_zero, D, X] using h'.symm

/-- The order-two seminorm of the segment integral is quadratic in the
order-four seminorm of the repeated direction, uniformly on bounded base paths. -/
theorem segment_quadratic_bound (hT : 0 < T) {U F : Set C(AddCircle L,E)}
    (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ U)
    (hFt : ∀ a x, x ∈ F → translateCircle a x ∈ F)
    {G : C(AddCircle L,E) → C(AddCircle L,Y)} (hG : ContDiffOn ℝ ∞ G U)
    (hGt : TranslationEquivariant U G) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ (x x' d : pathSpace L T E),
      pathSeminorm Fact.out hT 4 x + pathSeminorm Fact.out hT 4 x' ≤ B →
      (∀ t ∈ Icc 0 T, ∀ τ ∈ Icc (0:ℝ) 1, (1-τ) • circleAt x t + τ • circleAt x' t ∈ F) →
      ∃ r : pathSpace L T Y,
        (∀ t ∈ Icc 0 T, circleAt r t =
          ∫ τ in (0:ℝ)..1, (1-τ) • iteratedFDeriv ℝ 2 G
            ((1-τ) • circleAt x t + τ • circleAt x' t) (fun _ ↦ circleAt d t)) ∧
        pathSeminorm Fact.out hT 2 r ≤ C * pathSeminorm Fact.out hT 4 d ^ 2 := by
  obtain ⟨C,hC,H⟩ := segment_tame hT (q := 2) (m := 2) (by decide) hU hF hFU hFt hG hGt
    (show ContDiff ℝ ∞ (fun τ : ℝ ↦ 1-τ) from contDiff_const.sub contDiff_id) (B+2) (by positivity)
  refine ⟨C*(1+B+2),by positivity,?_⟩
  intro x x' d hbase hseg
  let N := pathSeminorm (E := E) (Fact.out : 0 < L) hT 4
  let a := N d
  have ha : 0 ≤ a := apply_nonneg N d
  by_cases ha₀ : a = 0
  · have hd : d = 0 := (isGraded_path (E := E) (Fact.out : 0 < L) hT).separated d
        (le_antisymm (((isGraded_path (E := E) (Fact.out : 0 < L) hT).mono (by decide : 0 ≤ 4) d).trans_eq ha₀)
          (apply_nonneg _ _))
    refine ⟨0,fun t ht ↦ ?_,by rw [show N d = a from rfl,ha₀]; simp⟩
    have hzero : circleAt (0 : pathSpace L T E) t = 0 := by
      apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s => rw [circleAt_apply]; rfl
    have hyzero : circleAt (0 : pathSpace L T Y) t = 0 := by
      apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s => rw [circleAt_apply]; rfl
    rw [hd,hzero,hyzero]
    change 0 = ∫ τ in (0:ℝ)..1, (1-τ) • iteratedFDeriv ℝ 2 G _ 0
    simp
  let d' := a⁻¹ • d
  have hd' : a • d' = d := by simp [d',smul_smul,mul_inv_cancel₀ ha₀]
  have hnorm : N d' = 1 := by
    rw [show d' = a⁻¹ • d from rfl,map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha)]
    exact inv_mul_cancel₀ ha₀
  let v : Fin 4 → pathSpace L T E := Fin.cons x (Fin.cons x' (fun _ : Fin 2 ↦ d'))
  have hsum : ∑ i, N (v i) ≤ B+2 := by
    rw [Fin.sum_univ_four]
    change N x + N x' + N d' + N d' ≤ B+2
    rw [hnorm]
    linarith only [hbase]
  have hsum₂ : ∑ i, pathSeminorm Fact.out hT 2 (v i) ≤ B+2 :=
    (Finset.sum_le_sum (fun i _ ↦ (isGraded_path (E := E) (Fact.out : 0 < L) hT).mono (by decide : 2 ≤ 4) (v i))).trans hsum
  let p := fun t ↦ circleAt (packPath v) t
  have hp (t τ : ℝ) :
      segmentPoint (q := 2) (p t) τ = (1-τ) • circleAt x t + τ • circleAt x' t := by
    simp only [p, segmentPoint, circlePackCoord_pack, v, Fin.cons_zero]
    rfl
  have hv (t : ℝ) : segmentDirections (q := 2) (p t) = fun _ ↦ circleAt d' t := by
    funext j
    simp [p,segmentDirections,circlePackCoord_pack,v]
  obtain ⟨r,hr,hrb⟩ := H v hsum₂ (fun t ht τ hτ ↦ by
    change segmentPoint (p t) τ ∈ F
    rw [hp]
    exact hseg t ht τ hτ)
  refine ⟨a^2 • r,?_ ,?_⟩
  · intro t ht
    rw [circleAt_smul,hr t ht]
    unfold segmentMap
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro τ _
    have hd'c : circleAt d t = a • circleAt d' t := by rw [← circleAt_smul,hd']
    dsimp only
    rw [show segmentPoint (p t) τ = _ from hp t τ,hv t,hd'c,
      ContinuousMultilinearMap.map_smul_univ, smul_comm (a^2) (1-τ)]
    simp
  · rw [map_smul_eq_mul,Real.norm_of_nonneg (sq_nonneg a)]
    calc
      _ ≤ a^2 * (C * (1+(B+2))) :=
        mul_le_mul_of_nonneg_left (hrb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsum 1) hC))
          (sq_nonneg a)
      _ = _ := by change _ = _ * a^2; ring

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
/-- A continuous linear constraint on the values of the field along the segment
also annihilates its directional derivative and Taylor remainder. -/
theorem remainder_in_ker {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set C(AddCircle L,E)} (hU : IsOpen U)
    {G : C(AddCircle L,E) → C(AddCircle L,Y)} (hG : ContDiffOn ℝ ∞ G U)
    {X D : C(AddCircle L,E)} (hX : X ∈ U) (A : C(AddCircle L,Y) →L[ℝ] Z)
    (hseg : ∀ τ ∈ Icc (0:ℝ) 1, A (G (X + τ • D)) = 0) :
    A (G (X+D) - G X - fderiv ℝ G X D) = 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ X + τ • D) D 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const D).const_add X
  have hF := ((hG X hX).contDiffAt (hU.mem_nhds hX)).differentiableAt (by simp)
  have hbase : HasFDerivAt G (fderiv ℝ G X) (X + (0:ℝ) • D) := by
    simpa only [zero_smul,add_zero] using hF.hasFDerivAt
  have hder := (A.hasFDerivAt.comp_hasDerivAt 0 (hbase.comp_hasDerivAt 0 hline)).hasDerivWithinAt
    (s := Icc (0:ℝ) 1)
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hconst := hder.congr_of_mem (fun τ hτ ↦ (hseg τ hτ).symm) h0
  have hdiff : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) 0 :=
    uniqueDiffOn_Icc (by norm_num) _ h0
  have ha := hconst.derivWithin hdiff
  rw [derivWithin_fun_const] at ha
  have hy₀ := hseg 0 h0
  have hy₁ := hseg 1 ⟨zero_le_one,le_rfl⟩
  simp only [zero_smul,add_zero] at hy₀
  simp only [one_smul] at hy₁
  rw [map_sub,map_sub,hy₀,hy₁,← ha,sub_zero,sub_zero]

end GPFilament.PathUniqueness
