/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledBasic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Time derivatives of the action of a matrix on a sequence -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace GPFilament.TimeScaled

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {T : ℝ}

/-- The time derivatives of a sequence, evaluated componentwise. -/
def seqJet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℝ) (V : ℝ → ℤ → G) (j : ℕ) (t : ℝ) (k : ℤ) : G :=
  iteratedDerivWithin j (V · k) (Icc 0 T) t

/-- The time derivatives of a matrix in its operator norm. -/
def matJet (T : ℝ) (B : ℝ → OpMatrix F) (j : ℕ) (t : ℝ) : OpMatrix F :=
  iteratedDerivWithin j B (Icc 0 T) t

@[simp]
theorem seqJet_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℝ) (V : ℝ → ℤ → G) (t : ℝ) : seqJet T V 0 t = V t := by
  funext k
  simp [seqJet]

omit [FiniteDimensional ℂ F] in
@[simp]
theorem matJet_zero (T : ℝ) (B : ℝ → OpMatrix F) (t : ℝ) : matJet T B 0 t = B t := by
  simp [matJet]

/-- Derivatives on the compact time interval commute with uniformly dominated series. -/
theorem hasDerivWithinAt_series {G ι : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (hT : 0 < T)
    {f g : ι → ℝ → G} {u v : ι → ℝ} (hu : Summable u) (hv : Summable v)
    (hf : ∀ i t, t ∈ Icc 0 T → HasDerivWithinAt (f i) (g i t) (Icc 0 T) t)
    (hg : ∀ i, ContinuousOn (g i) (Icc 0 T))
    (hfu : ∀ i t, t ∈ Icc 0 T → ‖f i t‖ ≤ u i)
    (hgv : ∀ i t, t ∈ Icc 0 T → ‖g i t‖ ≤ v i)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun x ↦ ∑' i, f i x) (∑' i, g i t) (Icc 0 T) t := by
  let U := Ioo (0:ℝ) T
  have hU : closure U = Icc 0 T := closure_Ioo hT.ne
  have Hf : ContinuousOn (fun x ↦ ∑' i, f i x) (Icc 0 T) :=
    (tendstoUniformlyOn_tsum hu hfu).continuousOn ((Eventually.of_forall fun s ↦
      continuousOn_finsetSum s fun i _ x hx ↦ (hf i x hx).continuousWithinAt).frequently)
  have Hg : ContinuousOn (fun x ↦ ∑' i, g i x) (Icc 0 T) :=
    (tendstoUniformlyOn_tsum hv hgv).continuousOn ((Eventually.of_forall fun s ↦
      continuousOn_finsetSum s fun i _ ↦ hg i).frequently)
  have Hd (x : ℝ) (hx : x ∈ U) :
      HasDerivAt (fun x ↦ ∑' i, f i x) (∑' i, g i x) x := by
    apply hasDerivAt_tsum_of_isPreconnected hv isOpen_Ioo (convex_Ioo (0:ℝ) T).isPreconnected
      (y₀ := x) _ _ hx _ hx
    · exact fun i z hz ↦ ((hf i z (Ioo_subset_Icc_self hz)).mono Ioo_subset_Icc_self).hasDerivAt
        (isOpen_Ioo.mem_nhds hz)
    · exact fun i z hz ↦ hgv i z (Ioo_subset_Icc_self hz)
    · exact (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ hfu i x (Ioo_subset_Icc_self hx)).of_norm
  rw [← hU,hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx ↦ (Hd x hx).differentiableAt.differentiableWithinAt) (convex_Ioo _ _) isOpen_Ioo
  · intro x hx
    rw [hU] at hx
    exact (Hf x hx).mono Ioo_subset_Icc_self
  · let A := StrongDual.smulRightL ℝ ℝ G 1
    have Hlim : Tendsto (fun x ↦ A (∑' i, g i x)) (𝓝[U] t) (𝓝 (A (∑' i, g i t))) :=
      A.continuous.continuousAt.tendsto.comp ((Hg t ht).mono Ioo_subset_Icc_self)
    apply Hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Hd x hx).hasFDerivAt.fderiv.symm

omit [FiniteDimensional ℂ F] in
theorem row_decay {B : ℝ → OpMatrix F} {R : ℝ}
    (hB : ∀ t ∈ Icc 0 T, IsRapid (fun l ↦ B t l) ∧ (B t).mass 2 ≤ R) :
    ∀ l t, t ∈ Icc 0 T → ‖B t l‖ ≤ R * freqWeight l ^ (-2 : ℝ) := by
  intro l t ht
  have h := ((hB t ht).1 2).le_tsum l (fun i _ ↦
    mul_nonneg (Real.rpow_nonneg (freqWeight_pos i).le _) (norm_nonneg _))
  have hl := (h.trans (hB t ht).2)
  rw [Real.rpow_neg (freqWeight_pos l).le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (freqWeight_pos l) _)]
  simpa only [div_eq_mul_inv,mul_comm (‖B t l‖)] using hl

omit [FiniteDimensional ℂ F] in
theorem action_majorant {B : ℝ → OpMatrix F} {V : ℝ → ℤ → F} {R P : ℝ}
    (hR : ∀ l t, t ∈ Icc 0 T → ‖B t l‖ ≤ R * freqWeight l ^ (-2 : ℝ))
    (hP : ∀ k t, t ∈ Icc 0 T → ‖V t k‖ ≤ P)
    (n l : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖B t l (n-l) (V t (n-l))‖ ≤ (R*P) * freqWeight l ^ (-2 : ℝ) := by
  calc
    _ ≤ ‖B t l (n-l)‖ * ‖V t (n-l)‖ := (B t l (n-l)).le_opNorm _
    _ ≤ (R * freqWeight l ^ (-2 : ℝ)) * P :=
      mul_le_mul ((OpMatrix.norm_entry_le (B t) l (n-l)).trans (hR l t ht)) (hP _ t ht)
        (norm_nonneg _) ((norm_nonneg _).trans (hR l t ht))
    _ = _ := by ring

/-- Continuity of each output mode follows from a uniform summable diagonal bound. -/
theorem action_continuous {B : ℝ → OpMatrix F} {V : ℝ → ℤ → F} {R P : ℝ}
    (hB : ContinuousOn B (Icc 0 T)) (hV : ∀ k, ContinuousOn (V · k) (Icc 0 T))
    (hR : ∀ l t, t ∈ Icc 0 T → ‖B t l‖ ≤ R * freqWeight l ^ (-2 : ℝ))
    (hP : ∀ k t, t ∈ Icc 0 T → ‖V t k‖ ≤ P) (n : ℤ) :
    ContinuousOn (fun t ↦ (B t).apply (V t) n) (Icc 0 T) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  apply (tendstoUniformlyOn_tsum (summable_freqWeight_neg_two.mul_left (R*P))
    (fun l t ht ↦ action_majorant hR hP n l t ht)).continuousOn
  apply Eventually.frequently
  apply Eventually.of_forall
  intro s
  refine continuousOn_finsetSum s (fun l _ ↦ ?_)
  let E := lp.evalCLM ℂ (fun _ : ℤ ↦ F →L[ℂ] F) ∞ (n-l) ∘L
    lp.evalCLM ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 l
  exact ((E.continuous.comp_continuousOn hB).clm_apply (hV (n-l)))

/-- The differentiated matrix action, including at the endpoints. -/
theorem action_hasDeriv {B B' : ℝ → OpMatrix F} {V V' : ℝ → ℤ → F} {R R' P P' : ℝ}
    (hT : 0 < T) (hB : ∀ t ∈ Icc 0 T, HasDerivWithinAt B (B' t) (Icc 0 T) t)
    (hV : ∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (V · k) (V' t k) (Icc 0 T) t)
    (hB' : ContinuousOn B' (Icc 0 T)) (hV' : ∀ k, ContinuousOn (V' · k) (Icc 0 T))
    (hR : ∀ l t, t ∈ Icc 0 T → ‖B t l‖ ≤ R * freqWeight l ^ (-2 : ℝ))
    (hR' : ∀ l t, t ∈ Icc 0 T → ‖B' t l‖ ≤ R' * freqWeight l ^ (-2 : ℝ))
    (hP : ∀ k t, t ∈ Icc 0 T → ‖V t k‖ ≤ P)
    (hP' : ∀ k t, t ∈ Icc 0 T → ‖V' t k‖ ≤ P') {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℤ) :
    HasDerivWithinAt (fun x ↦ (B x).apply (V x) n)
      ((B' t).apply (V t) n + (B t).apply (V' t) n) (Icc 0 T) t := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let f (l : ℤ) (x : ℝ) := B x l (n-l) (V x (n-l))
  let g (l : ℤ) (x : ℝ) := B' x l (n-l) (V x (n-l)) + B x l (n-l) (V' x (n-l))
  have H (l : ℤ) (x : ℝ) (hx : x ∈ Icc 0 T) : HasDerivWithinAt (f l) (g l x) (Icc 0 T) x := by
    let E := lp.evalCLM ℂ (fun _ : ℤ ↦ F →L[ℂ] F) ∞ (n-l) ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 l
    have hb := (E.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hB x hx)
    change HasDerivWithinAt (fun y ↦ (E (B y)).restrictScalars ℝ (V y (n-l))) (g l x) (Icc 0 T) x
    have hb' := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x hb
    exact hb'.clm_apply (hV (n-l) x hx)
  have hc (l : ℤ) : ContinuousOn (g l) (Icc 0 T) := by
    let E := lp.evalCLM ℂ (fun _ : ℤ ↦ F →L[ℂ] F) ∞ (n-l) ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 l
    exact ((E.continuous.comp_continuousOn hB').clm_apply
      (fun x hx ↦ (hV (n-l) x hx).continuousWithinAt)).add
      ((E.continuous.comp_continuousOn (fun x hx ↦ (hB x hx).continuousWithinAt)).clm_apply (hV' (n-l)))
  have hb (l : ℤ) (x : ℝ) (hx : x ∈ Icc 0 T) :
      ‖g l x‖ ≤ (R'*P+R*P') * freqWeight l ^ (-2 : ℝ) := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (action_majorant hR' hP n l x hx) (action_majorant hR hP' n l x hx))
  have h := hasDerivWithinAt_series hT (summable_freqWeight_neg_two.mul_left (R*P))
    (summable_freqWeight_neg_two.mul_left (R'*P+R*P')) H hc
    (fun l x hx ↦ action_majorant hR hP n l x hx) hb ht
  have hs₁ := ((summable_freqWeight_neg_two.mul_left (R'*P)).of_nonneg_of_le
    (fun l ↦ norm_nonneg (B' t l (n-l) (V t (n-l)))) (fun l ↦ action_majorant hR' hP n l t ht)).of_norm
  have hs₂ := ((summable_freqWeight_neg_two.mul_left (R*P')).of_nonneg_of_le
    (fun l ↦ norm_nonneg (B t l (n-l) (V' t (n-l)))) (fun l ↦ action_majorant hR hP' n l t ht)).of_norm
  unfold OpMatrix.apply
  rw [← hs₁.tsum_add hs₂]
  exact h

end GPFilament.TimeScaled

end
