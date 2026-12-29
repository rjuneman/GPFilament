/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapField

/-! # Uniform bounds of the segment operators on the graph grading -/

@[expose] public noncomputable section

open Set Filter Function BigOperators MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveMap

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

namespace Setup

variable (S : Setup (L := L) hT)

local notation "N" => graphSeminorm (L := L) Fact.out hT
local notation "P" => pathSeminorm (L := L) Fact.out hT (E := Input)

/-- The evaluated field and its polarized derivatives, before projecting the scalar component. -/
def fieldPath (q : ℕ) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ 2*S.r) (v : Fin q → graphSpace L T) :
    pathSpace L T StateValue :=
  S.derivativePath q (fun i ↦ directionPath hT (v i))
    (fun _t ht ↦ S.closed_subset (S.base_closed hδ h𝔠 hz ht))

theorem fieldPath_circle {q : ℕ} {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ 2*S.r) (v : Fin q → graphSpace L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleAt (S.fieldPath q hδ h𝔠 hz v) t =
      iteratedFDeriv ℝ q S.encoded (circleAt (S.basePath δ 𝔠 z) t)
        (fun i ↦ circleAt (directionPath hT (v i)) t) :=
  S.derivativePath_circle q _ _ ht

theorem fieldPath_zero_shape {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ 2*S.r) (v : Fin 0 → graphSpace L T) (s t : ℝ) :
    ((S.fieldPath 0 hδ h𝔠 hz v : ℝ → ℝ → StateValue) s t) 2 =
      ((S.fieldPath 0 hδ h𝔠 hz v : ℝ → ℝ → StateValue) 0 t) 2 := by
  by_cases ht : t ∈ Icc 0 T
  · have H := S.fieldPath_circle hδ h𝔠 hz v ht
    rw [iteratedFDeriv_zero_apply] at H
    simpa only [← H,circleAt_apply] using S.encoded_scalar hδ h𝔠 hz ht (s : AddCircle L) ((0:ℝ) : AddCircle L)
  · rw [pathSpace.zero_outside _ ht s,pathSpace.zero_outside _ ht 0]

theorem fieldPath_one_shape {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ S.r) (v : Fin 1 → graphSpace L T) (s t : ℝ) :
    ((S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) v : ℝ → ℝ → StateValue) s t) 2 =
      ((S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) v : ℝ → ℝ → StateValue) 0 t) 2 := by
  by_cases ht : t ∈ Icc 0 T
  · have H := S.fieldPath_circle hδ h𝔠 (hz.trans (by linarith [S.r_pos])) v ht
    rw [iteratedFDeriv_one_apply] at H
    simpa only [← H,circleAt_apply] using S.fderiv_scalar hδ h𝔠 hz (v 0) ht (s : AddCircle L) ((0:ℝ) : AddCircle L)
  · rw [pathSpace.zero_outside _ ht s,pathSpace.zero_outside _ ht 0]

def segmentPaths {q : ℕ} (δ 𝔠 : ℝ) (u z : graphSpace L T) (v : Fin q → graphSpace L T) :
    Fin (q+2) → pathSpace L T Input :=
  Fin.cons (S.basePath δ 𝔠 u) (Fin.cons (S.basePath δ 𝔠 z) (fun i ↦ directionPath hT (v i)))

theorem segmentPaths_point {q : ℕ} (δ 𝔠 : ℝ) (u z : graphSpace L T)
    (v : Fin q → graphSpace L T) (t τ : ℝ) :
    segmentPoint (circleAt (packPath (S.segmentPaths δ 𝔠 u z v)) t) τ =
      circleAt (S.basePath δ 𝔠 ((1-τ) • u + τ • z)) t := by
  have h₁ : S.segmentPaths δ 𝔠 u z v 1 = S.basePath δ 𝔠 z := by
    change S.segmentPaths δ 𝔠 u z v (0 : Fin (q+1)).succ = _
    simp only [segmentPaths,Fin.cons_succ,Fin.cons_zero]
  rw [segmentPoint,circlePackCoord_pack,circlePackCoord_pack,h₁]
  simp only [segmentPaths,Fin.cons_zero,← circleAt_smul,← circleAt_add,S.base_segment]

theorem segmentPaths_eval {q : ℕ} (δ 𝔠 : ℝ) (u z : graphSpace L T)
    (v : Fin q → graphSpace L T) (t : ℝ) (w : ℝ → ℝ) :
    segmentMap q w S.encoded (circleAt (packPath (S.segmentPaths δ 𝔠 u z v)) t) =
      ∫ τ in (0:ℝ)..1, w τ • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
        (circleAt (S.basePath δ 𝔠 z) t - circleAt (S.basePath δ 𝔠 u) t)
        (fun i ↦ circleAt (directionPath hT (v i)) t) τ := by
  have h₁ : S.segmentPaths δ 𝔠 u z v 1 = S.basePath δ 𝔠 z := by
    change S.segmentPaths δ 𝔠 u z v (0 : Fin (q+1)).succ = _
    simp only [segmentPaths,Fin.cons_succ,Fin.cons_zero]
  unfold segmentMap along segmentDirections segmentPoint
  simp only [circlePackCoord_pack]
  rw [h₁]
  simp only [segmentPaths,Fin.cons_zero,Fin.cons_succ]
  apply intervalIntegral.integral_congr
  intro τ _
  have H : (1-τ) • circleAt (S.basePath δ 𝔠 u) t + τ • circleAt (S.basePath δ 𝔠 z) t =
      circleAt (S.basePath δ 𝔠 u) t + τ • (circleAt (S.basePath δ 𝔠 z) t -
        circleAt (S.basePath δ 𝔠 u) t) := by module
  change w τ • _ = w τ • _
  rw [H]

theorem low_segment (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) (u z : graphSpace L T)
    (hu : N 0 u ≤ S.r) (hz : N 0 z ≤ S.r) :
    N 0 ((1-τ) • u + τ • z) ≤ S.r := by
  apply (map_add_le_add _ _ _).trans
  rw [map_smul_eq_mul,map_smul_eq_mul,Real.norm_of_nonneg (sub_nonneg.mpr hτ.2),
    Real.norm_of_nonneg hτ.1]
  have h := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hτ.2))
    (mul_le_mul_of_nonneg_left hz hτ.1)
  exact h.trans_eq (by ring)

/-- Tame estimate of a segment on the doubled low ball, with normalized directions. -/
theorem segment_normalized {q : ℕ} (n : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ S.c₀ →
      ∀ u z : graphSpace L T, N 0 u ≤ S.r → N 0 z ≤ S.r →
      ∀ v : Fin q → graphSpace L T, (∀ i, N 0 (v i) ≤ 1) →
      ∃ y : pathSpace L T StateValue,
        (∀ t ∈ Icc 0 T, circleAt y t =
          ∫ τ in (0:ℝ)..1, w τ • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
            (circleAt (S.basePath δ 𝔠 z) t - circleAt (S.basePath δ 𝔠 u) t)
            (fun i ↦ circleAt (directionPath hT (v i)) t) τ) ∧
        N n (graphProject y) ≤ C * (1 + N (n+1) u + N (n+1) z + ∑ i, N (n+1) (v i)) := by
  let m := order n + 2
  obtain ⟨A,hA,hbase⟩ := S.base_bound 2
  obtain ⟨D,hD,hdir⟩ := directionPath_bound (L := L) Fact.out hT 2
  let B := 4*A + q*D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨K,hK,hseg⟩ := segment_tame hT (m := m) (q := q)
    (show Even m from ⟨21+10*n,by dsimp [m,order]; omega⟩) S.domain_open S.closed_closed S.closed_subset S.closed_translate
    S.encoded_smooth S.encoded_equivariant hw B hB
  obtain ⟨A',hA',hbase'⟩ := S.base_bound (m+2)
  obtain ⟨D',hD',hdir'⟩ := directionPath_bound (L := L) Fact.out hT (m+2)
  obtain ⟨P₁,hP₁,hproj⟩ := graphProject_bound (L := L) Fact.out hT (order n)
  let M := 1+2*A'+D'
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨P₁*K*M,by positivity,fun δ hδ 𝔠 h𝔠 u z hu hz v hv ↦ ?_⟩
  let f := S.segmentPaths δ 𝔠 u z v
  have h2 (z : graphSpace L T) : pathSeminorm Fact.out hT (2+8) z.1 ≤ N 0 z :=
    (isGraded_path Fact.out hT).mono (by decide : 2+8 ≤ 40) z.1
  have hlow : ∑ i, P 2 (f i) ≤ B := by
    have H (a : graphSpace L T) (ha : N 0 a ≤ S.r) : P 2 (S.basePath δ 𝔠 a) ≤ 2*A := by
      have hh := (h2 a).trans (ha.trans S.r_le_one)
      have ha' : 1 + pathSeminorm Fact.out hT (2+8) a.1 ≤ 2 := by linarith only [hh]
      exact (hbase δ hδ 𝔠 h𝔠 a).trans
        ((mul_le_mul_of_nonneg_left ha' hA).trans_eq (mul_comm A 2))
    have J (i : Fin q) : P 2 (directionPath hT (v i)) ≤ D :=
      (hdir (v i)).trans ((mul_le_mul_of_nonneg_left ((h2 _).trans (hv i)) hD).trans_eq (mul_one _))
    simp only [f,segmentPaths,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have hsum : (∑ i : Fin q, P 2 (directionPath hT (v i))) ≤ ∑ _i : Fin q, D :=
      Finset.sum_le_sum fun i _ ↦ J i
    have K' := add_le_add (add_le_add (H u hu) (H z hz)) hsum
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at K'
    dsimp [B]
    linarith only [K']
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : circleAt (packPath f) t ∈ segmentDomain q S.closed := by
    intro τ hτ
    change segmentPoint (circleAt (packPath (S.segmentPaths δ 𝔠 u z v)) t) τ ∈ S.closed
    rw [S.segmentPaths_point]
    exact S.base_closed hδ h𝔠 ((S.low_segment τ hτ u z hu hz).trans (by linarith [S.r_pos])) ht
  obtain ⟨y,hy,hyb⟩ := hseg f hlow hf
  refine ⟨y,fun t ht ↦ (hy t ht).trans (S.segmentPaths_eval δ 𝔠 u z v t w),?_⟩
  let Z := 1 + N (n+1) u + N (n+1) z + ∑ i, N (n+1) (v i)
  have he (z : graphSpace L T) : pathSeminorm Fact.out hT (m+2+8) z.1 ≤ N (n+1) z :=
    (isGraded_path Fact.out hT).mono (by dsimp [m,order]; omega : m+2+8 ≤ order (n+1)) z.1
  have H (a : graphSpace L T) (ha : 1+N (n+1) a ≤ Z) :
      P (m+2) (S.basePath δ 𝔠 a) ≤ A'*Z :=
    (hbase' δ hδ 𝔠 h𝔠 a).trans (mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl (he a)).trans ha) hA')
  have hh (i : Fin q) : P (m+2) (directionPath hT (v i)) ≤ D' * N (n+1) (v i) :=
    (hdir' (v i)).trans (mul_le_mul_of_nonneg_left (he _) hD')
  have hZu : 1+N (n+1) u ≤ Z := by
    dsimp [Z]
    have hsum : 0 ≤ ∑ i, N (n+1) (v i) := by positivity
    linarith [apply_nonneg (N (n+1)) z]
  have hZz : 1+N (n+1) z ≤ Z := by
    dsimp [Z]
    have hsum : 0 ≤ ∑ i, N (n+1) (v i) := by positivity
    linarith [apply_nonneg (N (n+1)) u]
  have hhi : 1+∑ i, P (m+2) (f i) ≤ M*Z := by
    have hsum : (∑ i : Fin q, P (m+2) (directionPath hT (v i))) ≤ ∑ i : Fin q, D' * N (n+1) (v i) :=
      Finset.sum_le_sum fun i _ ↦ hh i
    have K' := add_le_add (add_le_add (H u hZu) (H z hZz)) hsum
    rw [← Finset.mul_sum] at K'
    simp only [f,segmentPaths,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc]
    have hZ₁ : 1 ≤ Z := by linarith [hZu,apply_nonneg (N (n+1)) u]
    have hZ₂ : (∑ i, N (n+1) (v i)) ≤ Z := by
      dsimp [Z]
      linarith [apply_nonneg (N (n+1)) u,apply_nonneg (N (n+1)) z]
    dsimp only [M]
    linarith only [K',hZ₁,mul_le_mul_of_nonneg_left hZ₂ hD']
  have hmono := (isGraded_path Fact.out hT).mono (show order n+1 ≤ m by dsimp [m]; omega) y
  exact (hproj y).trans ((mul_le_mul_of_nonneg_left
    (hmono.trans (hyb.trans (mul_le_mul_of_nonneg_left hhi hK))) hP₁).trans_eq (by ring))

/-- The segment estimate with arbitrary direction scales that dominate their lowest grades. -/
theorem segment_scaled {q : ℕ} (n : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ S.c₀ →
      ∀ u z : graphSpace L T, N 0 u ≤ S.r → N 0 z ≤ S.r →
      ∀ (v : Fin q → graphSpace L T) (a : Fin q → ℝ), (∀ i, N 0 (v i) ≤ a i) →
      ∃ y : pathSpace L T StateValue,
        (∀ t ∈ Icc 0 T, circleAt y t =
          ∫ τ in (0:ℝ)..1, w τ • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
            (circleAt (S.basePath δ 𝔠 z) t - circleAt (S.basePath δ 𝔠 u) t)
            (fun i ↦ circleAt (directionPath hT (v i)) t) τ) ∧
        N n (graphProject y) ≤
          C * ((∏ i, a i) * (1 + N (n+1) u + N (n+1) z + ∑ i, (a i)⁻¹ * N (n+1) (v i))) := by
  obtain ⟨C,hC,H⟩ := S.segment_normalized (q := q) n hw
  refine ⟨C,hC,fun δ hδ 𝔠 h𝔠 u z hu hz v a ha ↦ ?_⟩
  have ha₀ (i : Fin q) : 0 ≤ a i := (apply_nonneg _ _).trans (ha i)
  let v' (i : Fin q) := (a i)⁻¹ • v i
  have hv' (i : Fin q) : a i • v' i = v i := by
    by_cases h : a i = 0
    · have h₀ : N 0 (v i) = 0 := le_antisymm ((ha i).trans_eq h) (apply_nonneg _ _)
      rw [(graph_graded Fact.out hT).separated _ h₀]
      simp [v',h]
    · simp [v',smul_smul,mul_inv_cancel₀ h]
  have hv₀ (i : Fin q) : N 0 (v' i) ≤ 1 := by
    rw [show v' i = (a i)⁻¹ • v i from rfl,map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr (ha₀ i))]
    exact (mul_le_mul_of_nonneg_left (ha i) (inv_nonneg.mpr (ha₀ i))).trans (inv_mul_le_one (a := a i))
  obtain ⟨y,hy,hyb⟩ := H δ hδ 𝔠 h𝔠 u z hu hz v' hv₀
  let b := ∏ i, a i
  have hb : 0 ≤ b := Finset.prod_nonneg (fun i _ ↦ ha₀ i)
  refine ⟨b • y,?_ ,?_⟩
  · intro t ht
    rw [circleAt_smul,hy t ht,← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro τ _
    have H' (i : Fin q) : circleAt (directionPath hT (v i)) t =
        a i • circleAt (directionPath hT (v' i)) t := by
      rw [← circleAt_smul,← map_smul,hv' i]
    simp only [along,H',ContinuousMultilinearMap.map_smul_univ]
    rw [smul_comm b (w τ)]
  · rw [map_smul,map_smul_eq_mul,Real.norm_of_nonneg hb]
    apply (mul_le_mul_of_nonneg_left hyb hb).trans_eq
    simp only [v',map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr (ha₀ _))]
    ring

end Setup

end GPFilament.CurveMap

end
