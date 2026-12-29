/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseProjection
public import GPFilament.Curve.LinearInversePrincipalMatrix

/-! # Admissibility and uniform majorants for the chart system -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace GPFilament.LinearInverse

open TimeScaled

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

def matrixEntry (j k : ℤ) : OpMatrix ℂ³ →L[ℂ] ℂ³ →L[ℂ] ℂ³ :=
  lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ³ →L[ℂ] ℂ³) ∞ k ∘L
    lp.evalCLM ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ ℂ³ →L[ℂ] ℂ³) ∞) 1 j

@[simp] theorem matrixEntry_apply (j k : ℤ) (Q : OpMatrix ℂ³) : matrixEntry j k Q = Q j k := rfl

theorem principalBlock_skew (p q : ℝ) (x y : ℂ³) :
    ⟪principalBlock (p,q) x,y⟫_ℂ = -⟪x,principalBlock (p,q) y⟫_ℂ := by
  let a : ℝ := (p+q)/2
  let b : ℝ := (p-q)/2
  have hc (z : ℂ³) :
      principalBlock (p,q) z =
        WithLp.toLp 2 ![(a:ℂ) * -(z 1) + (b:ℂ) * Complex.I * z 0,
          (a:ℂ) * z 0 + (b:ℂ) * Complex.I * z 1,0] := by
    rw [principalBlock_apply]
    ext i
    fin_cases i
    · change (normalIncl (rotSymbol p q (normalProj z))) (0 : Fin 2).castSucc = _
      rw [normalIncl_apply_coord]
      simp [rotSymbol,rotC_apply_zero,a,b,smul_eq_mul]
    · change (normalIncl (rotSymbol p q (normalProj z))) (1 : Fin 2).castSucc = _
      rw [normalIncl_apply_coord]
      simp [rotSymbol,rotC_apply_one,a,b,smul_eq_mul]
    · exact normalIncl_last _
  rw [hc x,hc y]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,Complex.conj_I]
  ring

variable {L T : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
private theorem toCircle_real_conj (v : ℝ → ℝ) (x : AddCircle L) :
    conj (toCircle L (fun s ↦ (v s : ℂ)) x) = toCircle L (fun s ↦ (v s : ℂ)) x := by
  by_cases hv : Continuous (fun s ↦ (v s : ℂ)) ∧ Periodic (fun s ↦ (v s : ℂ)) L
  · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [toCircle_apply hv.1 hv.2]
    exact Complex.conj_ofReal _
  · rw [toCircle,dite_eq_right hv]
    simp

private theorem real_coeff_conj (v : ℝ → ℝ) (j : ℤ) :
    conj (AddCircle.fourierCoeff (toCircle L (fun s ↦ (v s : ℂ))) j) =
      AddCircle.fourierCoeff (toCircle L (fun s ↦ (v s : ℂ))) (-j) := by
  rw [AddCircle.fourierCoeff,AddCircle.fourierCoeff,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul,toCircle_real_conj]

private theorem transport_hermitian (v : ℝ → ℝ) (j : ℤ) (x y : ℂ³) :
    ⟪AddCircle.fourierCoeff (toCircle L (fun s ↦ (v s : ℂ))) j • (normalIncl ∘L normalProj) x,y⟫_ℂ =
    ⟪x,AddCircle.fourierCoeff (toCircle L (fun s ↦ (v s : ℂ))) (-j) • (normalIncl ∘L normalProj) y⟫_ℂ := by
  have H (z : ℂ³) : (normalIncl ∘L normalProj) z = WithLp.toLp 2 ![z 0,z 1,0] := by
    ext i
    fin_cases i
    · exact (normalIncl_apply_coord _ 0).trans (normalProj_apply_coord _ 0)
    · exact (normalIncl_apply_coord _ 1).trans (normalProj_apply_coord _ 1)
    · exact normalIncl_last _
  rw [inner_smul_left,inner_smul_right,show starRingEnd ℂ _ = conj (AddCircle.fourierCoeff
    (toCircle L (fun s ↦ (v s : ℂ))) j) from rfl,real_coeff_conj,H x,H y]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]

set_option maxHeartbeats 600000 in
/-- The compressed chart system is admissible. All times share the same rapidly
decreasing majorants, bounded in moment (q) by row masses of order (q+2). -/
theorem compressed_chart_admissible (hT : 0 < T) {δ c : ℝ} (b : ℝ → Background)
    (f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ)
    {A M Q P : ℝ → OpMatrix ℂ³}
    (hA : IsSmoothMatrix T A) (hM : IsSmoothMatrix T M)
    (hQ : IsSmoothMatrix T Q) (hP : IsSmoothMatrix T P)
    (hrows : ∀ t ∈ Icc 0 T, ∀ j k, A t j k = (chartSystem L δ c b f g lam Q).A t j ∧
      M t j k = (chartSystem L δ c b f g lam Q).M t j)
    (hprincipal : ∀ t ∈ Icc 0 T, ∀ n, (freqWeight n^3 : ℝ) • P t 0 n =
      (chartSystem L δ c b f g lam Q).P t n)
    {K B : ℝ}
    (hK : ∀ t ∈ Icc 0 T, (∑' j : ℤ, freqWeight j ^ (-2 : ℝ)) * (M t).mass 2 ≤ K)
    (hB : ∀ t ∈ Icc 0 T, (A t).mass 4 + (M t).mass 4 + (Q t).mass 4 ≤ B) :
    ∃ c' κ : ℤ → ℝ,
      (compressSystem (chartSystem L δ c b f g lam Q) Q).IsAdmissible T K
        ((∑' j : ℤ, freqWeight j ^ (-2 : ℝ)) * (B+B+B)) c' κ ∧
      ∀ q BA BM BQ : ℝ, (∀ t ∈ Icc 0 T, (A t).mass (q+2) ≤ BA ∧ (M t).mass (q+2) ≤ BM ∧
        (Q t).mass (q+2) ≤ BQ) →
        ∑' j, freqWeight j ^ q * c' j ≤ (∑' j : ℤ, freqWeight j ^ (-2 : ℝ)) * (BA+BM+BQ) := by
  let S := compressSystem (chartSystem L δ c b f g lam Q) Q
  obtain ⟨a,ha,hae,ham⟩ := rapid_majorant hT hA
  obtain ⟨m,hm,hme,hmm⟩ := rapid_majorant hT hM
  obtain ⟨q,hq,hqe,hqm⟩ := rapid_majorant hT hQ
  let C := a+m+q
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have ha₀ (j : ℤ) : 0 ≤ a j := (norm_nonneg _).trans (hae 0 h0 j)
  have hm₀ (j : ℤ) : 0 ≤ m j := (norm_nonneg _).trans (hme 0 h0 j)
  have hq₀ (j : ℤ) : 0 ≤ q j := (norm_nonneg _).trans (hqe 0 h0 j)
  have hsum (r BA BM BQ : ℝ) (h : ∀ t ∈ Icc 0 T,
      (A t).mass (r+2) ≤ BA ∧ (M t).mass (r+2) ≤ BM ∧ (Q t).mass (r+2) ≤ BQ) :
      ∑' j, freqWeight j ^ r * C j ≤ (∑' j : ℤ, freqWeight j ^ (-2 : ℝ)) * (BA+BM+BQ) := by
    have H (v : ℤ → ℝ) (hv : IsRapid v) (hv₀ : ∀ j, 0 ≤ v j) : Summable (fun j ↦ freqWeight j ^ r * v j) :=
      (hv r).congr fun j ↦ by rw [Real.norm_of_nonneg (hv₀ j)]
    have HE (j : ℤ) : freqWeight j ^ r * C j =
        (freqWeight j ^ r * a j + freqWeight j ^ r * m j) + freqWeight j ^ r * q j := by
      dsimp [C]; ring
    simp_rw [HE]
    rw [((H a ha ha₀).add (H m hm hm₀)).tsum_add (H q hq hq₀),(H a ha ha₀).tsum_add (H m hm hm₀),
      mul_add,mul_add]
    exact add_le_add (add_le_add (ham r BA (fun t ht ↦ (h t ht).1))
      (hmm r BM (fun t ht ↦ (h t ht).2.1))) (hqm r BQ (fun t ht ↦ (h t ht).2.2))
  refine ⟨C,m,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rapid_add (rapid_add ha hm) hq,?_,?_⟩,hsum⟩
  · intro n
    exact (((matrixEntry 0 n).continuous.comp_continuousOn hP.1.continuousOn).const_smul (freqWeight n^3 : ℝ)).congr
      (fun t ht ↦ (hprincipal t ht n).symm)
  · intro j
    exact ((matrixEntry j 0).continuous.comp_continuousOn hA.1.continuousOn).congr
      (fun t ht ↦ (hrows t ht j 0).1.symm)
  · intro j
    exact ((matrixEntry j 0).continuous.comp_continuousOn hM.1.continuousOn).congr
      (fun t ht ↦ (hrows t ht j 0).2.symm)
  · intro j k
    exact (matrixEntry j k).continuous.comp_continuousOn (compress.continuous.comp_continuousOn hQ.1.continuousOn)
  · intro t ht n x y
    simpa only [compressSystem,chartSystem,principalBlock_apply] using principalBlock_skew
      (principalSymbol (L*lam t) (L * frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1
        ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0) δ c n)
      (principalSymbol (L*lam t) (-(L * frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1
        ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0)) δ c n) x y
  · obtain ⟨p,hp⟩ := hP.2 0 0
    refine ⟨p,fun t ht n ↦ ?_⟩
    rw [show S.P t n = _ from (hprincipal t ht n).symm,norm_smul,
      Real.norm_of_nonneg (pow_nonneg (freqWeight_pos n).le _),mul_comm]
    have hn := (P t).norm_entry_le 0 n |>.trans (lp.norm_apply_le_norm one_ne_zero (P t) 0)
    have H := (hp t ht).2
    rw [iteratedDerivWithin_zero,mass_zero] at H
    exact mul_le_mul_of_nonneg_right (hn.trans H) (pow_nonneg (freqWeight_pos n).le _)
  · intro t ht j x y
    exact transport_hermitian _ j x y
  · intro t ht j
    rw [show S.A t j = _ from (hrows t ht j 0).1.symm]
    exact ((A t).norm_entry_le j 0).trans ((hae t ht j).trans (by dsimp [C]; linarith [hm₀ j,hq₀ j]))
  · intro t ht j
    rw [show S.M t j = _ from (hrows t ht j 0).2.symm]
    exact ((M t).norm_entry_le j 0).trans (hme t ht j)
  · intro t ht j k
    exact (((compress (Q t)).norm_entry_le j k).trans (compress_row_le _ j)).trans
      ((hqe t ht j).trans (by dsimp [C]; linarith [ha₀ j,hm₀ j]))
  · intro j
    dsimp [C]
    linarith [ha₀ j,hq₀ j]
  · let d := ∑' j : ℤ, freqWeight j ^ (-2 : ℝ)
    have hd : 0 < d := (Real.rpow_pos_of_pos (freqWeight_pos 0) (-2:ℝ)).trans_le
      (summable_freqWeight_neg_two.le_tsum 0 fun j _ ↦ Real.rpow_nonneg (freqWeight_pos j).le _)
    have H := hmm 0 (K/d) (fun t ht ↦ (le_div_iff₀ hd).mpr (by simpa [d,mul_comm] using hK t ht))
    simp only [Real.rpow_zero,one_mul] at H
    exact H.trans_eq (by change d * (K/d) = K; field_simp)
  · apply hsum
    intro t ht
    norm_num
    exact ⟨by linarith [hB t ht,mass_nonneg 4 (M t),mass_nonneg 4 (Q t)],
      by linarith [hB t ht,mass_nonneg 4 (A t),mass_nonneg 4 (Q t)],
      by linarith [hB t ht,mass_nonneg 4 (A t),mass_nonneg 4 (M t)]⟩

end GPFilament.LinearInverse

end
