/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseAdmissible
public import GPFilament.Curve.TimeScaled

/-! # The four time-scaled blocks of the chart system -/

@[expose] public noncomputable section

open Set Function
open scoped ENNReal ContDiff

namespace GPFilament.LinearInverse

open TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

def chartBlocks (P A M Q : ℝ → Mat) : Fin 4 → ℝ → Mat :=
  ![P,A,M,Q]

def chartOrders (α δ : ℝ) : Fin 4 → ℤ → ℂ :=
  ![fun n ↦ (freqWeight n^α : ℝ), fun n ↦ 2*Real.pi*Complex.I*n,
    fun n ↦ (δ*Real.log (freqWeight n) : ℝ), fun _ ↦ 1]

theorem chartOrders_le_max {α δ : ℝ} (hα : 2 < α) (hδ : |δ| ≤ 1) (i : Fin 4) (n : ℤ) :
    ‖chartOrders α δ i n‖ ≤ max 1 (α⁻¹) * freqWeight n ^ α := by
  let K := max 1 (α⁻¹)
  have hK : 1 ≤ K := le_max_left _ _
  have hα₀ : 0 < α := by linarith
  change ‖chartOrders α δ i n‖ ≤ K * freqWeight n ^ α
  have hw : 1 ≤ freqWeight n^α := Real.one_le_rpow (one_le_freqWeight n) hα₀.le
  have hnorm : ‖(2 * Real.pi * Complex.I * n : ℂ)‖ = |2*Real.pi*(n:ℝ)| := by
    calc
      _ = ‖((2 * Real.pi * n : ℝ) : ℂ) * Complex.I‖ := by push_cast; ring_nf
      _ = _ := by simp
  fin_cases i
  · change ‖((freqWeight n^α : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _)]
    exact le_mul_of_one_le_left (by positivity) hK
  · change ‖(2*Real.pi*Complex.I*n : ℂ)‖ ≤ _
    rw [hnorm]
    have hfreq : |2*Real.pi*(n:ℝ)| ≤ freqWeight n :=
      nonneg_le_nonneg_of_sq_le_sq (freqWeight_pos n).le (by
        simpa only [← pow_two,sq_abs,freqWeight_sq] using
          (le_add_of_nonneg_left (a := (2 * Real.pi * n) ^ 2) zero_le_one))
    exact (hfreq.trans (by
      conv_lhs => rw [← Real.rpow_one (freqWeight n)]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) (by linarith))).trans
      (le_mul_of_one_le_left (by positivity) hK)
  · change ‖((δ*Real.log (freqWeight n) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_nonneg (one_le_freqWeight n))]
    have hlog := Real.log_le_rpow_div (freqWeight_pos n).le hα₀
    exact (mul_le_of_le_one_left (Real.log_nonneg (one_le_freqWeight n)) hδ).trans
      (hlog.trans (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · change ‖(1:ℂ)‖ ≤ _
    rw [norm_one]
    exact hw.trans (le_mul_of_one_le_left (by positivity) hK)

theorem chartOrders_bound {α δ : ℝ} (hα : 2 < α) (hδ : |δ| ≤ 1) :
    ∃ K ≥ 0, ∀ i n, ‖chartOrders α δ i n‖ ≤ K * freqWeight n ^ α :=
  ⟨max 1 (α⁻¹), zero_le_one.trans (le_max_left _ _), chartOrders_le_max hα hδ⟩

theorem rapid_bounded {V : ℤ → ℂ³} (hV : IsRapid V) :
    ∃ B, ∀ n, ‖V n‖ ≤ B :=
  ⟨seqNorm 0 V,fun n ↦ by simpa using (hV.square 0).pointwise n⟩

private theorem action_summable (R : Mat) {V : ℤ → ℂ³} {B : ℝ} (hV : ∀ n, ‖V n‖ ≤ B) (n : ℤ) :
    Summable fun j ↦ R j (n-j) (V (n-j)) := by
  apply Summable.of_norm
  refine (R.summable_rows.mul_right B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  exact ((R j (n-j)).le_opNorm _).trans
    (mul_le_mul (R.norm_entry_le j (n-j)) (hV _) (norm_nonneg _) (norm_nonneg _))

theorem matrix_apply_add (R : Mat) {V W : ℤ → ℂ³} (hv : IsRapid V) (hw : IsRapid W) :
    R.apply (V+W) = R.apply V+R.apply W := by
  obtain ⟨BV,hV⟩ := rapid_bounded hv
  obtain ⟨BW,hW⟩ := rapid_bounded hw
  funext n
  unfold OpMatrix.apply
  simp only [Pi.add_apply,map_add]
  exact (action_summable R hV n).tsum_add (action_summable R hW n)

theorem matrix_apply_smul (R : Mat) (a : ℂ) (V : ℤ → ℂ³) :
    R.apply (a • V) = a • R.apply V := by
  funext n
  unfold OpMatrix.apply
  simp only [Pi.smul_apply,map_smul]
  exact tsum_const_smul'' _

theorem rapid_smul_complex (a : ℂ) {V : ℤ → ℂ³} (hV : IsRapid V) : IsRapid (a • V) := by
  intro q
  exact ((hV q).mul_left ‖a‖).congr fun n ↦ by simp [norm_smul]; ring

theorem compress_action (Q : Mat) {V : ℤ → ℂ³} (hV : IsRapid V) (hmean : HasMeanMode V) (n : ℤ) :
    (compress Q).apply V n = meanProjection n (Q.apply V n) := by
  obtain ⟨B,hB⟩ := rapid_bounded hV
  unfold OpMatrix.apply
  refine Eq.trans ?_ ((meanProjection n).map_tsum (action_summable Q hB n)).symm
  apply tsum_congr
  intro j
  rw [compress_entry,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,meanProjection_fixed hmean]
  congr 2
  ring

private theorem chartNormalLast {δ c : ℝ} {L : ℝ} [Fact (0 < L)] {b : ℝ → Background}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Q : ℝ → Mat}
    (t : ℝ) (j k : ℤ) (x : ℂ³) :
    (chartSystem L δ c b f g lam Q).P t k x 2 = 0 ∧
    (chartSystem L δ c b f g lam Q).A t j x 2 = 0 ∧
    (chartSystem L δ c b f g lam Q).M t j x 2 = 0 := by
  simp [chartSystem,smul_apply]

private theorem last_apply (S : CurveSystem ℂ³) (Λ t : ℝ) (V : ℤ → ℂ³) (n : ℤ)
    (hP : S.P t n (V n) 2 = 0)
    (hA : ∀ k, S.A t (n-k) ((2 * Real.pi * Complex.I * k) • V k) 2 = 0)
    (hM : ∀ k, S.M t (n-k) (V k) 2 = 0)
    (hQ : ∀ k, S.Q t (n-k) k (V k) 2 = 0) : S.apply Λ t V n 2 = 0 := by
  unfold CurveSystem.apply
  rw [PiLp.add_apply,hP,zero_add]
  let π : ℂ³ →L[ℂ] ℂ := EuclideanSpace.proj 2
  have he (k : ℤ) : π (S.A t (n-k) ((2*Real.pi*Complex.I*k) • V k) +
      (Λ⁻¹ * Real.log (freqWeight k)) • S.M t (n-k) (V k) + S.Q t (n-k) k (V k)) = 0 := by
    change (_ + _ + _ : ℂ³) 2 = 0
    rw [PiLp.add_apply,PiLp.add_apply,hA,PiLp.smul_apply,hM,hQ]
    simp
  -- The closed subspace where the last coordinate vanishes is closed under summation.
  exact tsum_mem (s := LinearMap.ker π.toLinearMap) π.isClosed_ker (fun k ↦ he k)

/-- A solution of the compressed chart system has mean mode when the data do. -/
theorem compressed_solution_mean_mode {L T δ c Λ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    {Q : ℝ → Mat} {H : ℝ → ℤ → ℂ³} {V₀ : ℤ → ℂ³} {V : ℝ → ℤ → ℂ³}
    (hV : (compressSystem (chartSystem L δ c b f g lam Q) Q).IsSolution Λ T H V₀ V)
    (h₀ : HasMeanMode V₀) (hH : ∀ t ∈ Icc 0 T, HasMeanMode (H t)) :
    ∀ t ∈ Icc 0 T, HasMeanMode (V t) := by
  intro t ht n hn
  let S := compressSystem (chartSystem L δ c b f g lam Q) Q
  let π : ℂ³ →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) 2).restrictScalars ℝ
  have hzero (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt (fun τ ↦ π (V τ n)) 0 (Icc 0 T) τ := by
    refine (π.hasFDerivAt.comp_hasDerivWithinAt τ (hV.equation τ hτ n)).congr_deriv ?_
    change (S.apply Λ τ (V τ) n + H τ n) 2 = 0
    rw [PiLp.add_apply,hH τ hτ n hn,add_zero]
    apply last_apply
    · exact (chartNormalLast (Q := Q) (b := b) (f := f) (g := g) (lam := lam) (δ := δ) (c := c) τ 0 n _).1
    · intro k
      exact (chartNormalLast (Q := Q) (b := b) (f := f) (g := g) (lam := lam) (δ := δ) (c := c) τ (n-k) n _).2.1
    · intro k
      exact (chartNormalLast (Q := Q) (b := b) (f := f) (g := g) (lam := lam) (δ := δ) (c := c) τ (n-k) n _).2.2
    · intro k
      change compress (Q τ) (n-k) k (V τ k) 2 = 0
      rw [compress_entry,ContinuousLinearMap.comp_apply,show k+(n-k) = n by ring]
      exact meanProjection_last hn _
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have he : π (V t n) = π (V 0 n) :=
    (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (fun τ hτ ↦ (hzero τ hτ).differentiableWithinAt) (fun τ hτ ↦ by
        rw [(hzero τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT τ hτ)]
        ext
        simp) ht h0
  rw [hV.initial] at he
  exact he.trans (h₀ n hn)

theorem chart_apply_blocks {α δ : ℝ} (hα : 2 < α) (hδ₁ : |δ| ≤ 1)
    {sys : CurveSystem ℂ³} {P A M Q : ℝ → Mat} {t : ℝ}
    (hP : ∀ j k, j ≠ 0 → P t j k = 0)
    (hP₀ : ∀ n, (freqWeight n^α : ℝ) • P t 0 n = sys.P t n)
    (hrow : ∀ j k, A t j k = sys.A t j ∧ M t j k = sys.M t j ∧ Q t j k = sys.Q t j k)
    {V : ℤ → ℂ³} (hV : IsRapid V) (n : ℤ) :
    sys.apply δ⁻¹ t V n =
      ∑ i, (chartBlocks P A M Q i t).apply (fun k ↦ chartOrders α δ i k • V k) n := by
  obtain ⟨K,hK,hD⟩ := chartOrders_bound hα hδ₁
  have hb (i : Fin 4) (n : ℤ) : ‖chartOrders α δ i n • V n‖ ≤ K * seqNorm α V := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hD i n) (norm_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hV.square α).pointwise n) hK)
  have he (B : Mat) (D : ℤ → ℂ) : B.apply (fun k ↦ D k • V k) n =
      ∑' k, B (n-k) k (D k • V k) := by
    rw [OpMatrix.apply,← (Equiv.subLeft n).tsum_eq]
    apply tsum_congr
    intro k
    simp
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change sys.apply δ⁻¹ t V n = (P t).apply (fun k ↦ ((freqWeight k^α : ℝ) : ℂ) • V k) n +
    ((A t).apply (fun k ↦ (2*Real.pi*Complex.I*k) • V k) n +
      ((M t).apply (fun k ↦ ((δ*Real.log (freqWeight k) : ℝ) : ℂ) • V k) n +
        (Q t).apply (fun k ↦ (1:ℂ) • V k) n))
  have hPd : (P t).apply (fun k ↦ ((freqWeight k^α : ℝ) : ℂ) • V k) n = sys.P t n (V n) := by
    unfold OpMatrix.apply
    rw [tsum_eq_single 0 (fun j hj ↦ by rw [hP j _ hj,zero_apply]),sub_zero]
    change P t 0 n ((freqWeight n^α : ℝ) • V n) = _
    exact ((P t 0 n).restrictScalars ℝ).map_smul (freqWeight n^α) (V n) |>.trans
      (congrArg (fun A : ℂ³ →L[ℂ] ℂ³ ↦ A (V n)) (hP₀ n))
  rw [hPd,he,he,he,CurveSystem.apply]
  congr 1
  have ha := action_summable (A t) (hb 1) n
  have hm := action_summable (M t) (hb 2) n
  have hq := action_summable (Q t) (hb 3) n
  have hAs : Summable (fun k ↦ A t (n-k) k ((2*Real.pi*Complex.I*k) • V k)) := by
    rw [← (Equiv.subLeft n).summable_iff]
    simpa [chartOrders,Function.comp_def] using ha
  have hMs : Summable (fun k ↦ M t (n-k) k ((δ*Real.log (freqWeight k) : ℝ) • V k)) := by
    rw [← (Equiv.subLeft n).summable_iff]
    simpa [chartOrders,Function.comp_def,RCLike.real_smul_eq_coe_smul (K := ℂ)] using hm
  have hQs : Summable (fun k ↦ Q t (n-k) k (V k)) := by
    rw [← (Equiv.subLeft n).summable_iff]
    simpa [chartOrders,Function.comp_def] using hq
  have he (k : ℤ) :
      sys.A t (n-k) ((2 * Real.pi * Complex.I * k) • V k) +
          ((δ⁻¹)⁻¹ * Real.log (freqWeight k)) • sys.M t (n-k) (V k) +
          sys.Q t (n-k) k (V k) =
        A t (n-k) k ((2*Real.pi*Complex.I*k) • V k) +
        M t (n-k) k ((δ*Real.log (freqWeight k) : ℝ) • V k) +
        Q t (n-k) k (V k) := by
    rw [inv_inv,(hrow (n-k) k).1,(hrow (n-k) k).2.1,(hrow (n-k) k).2.2]
    congr 1
    congr 1
    exact (((sys.M t (n-k)).restrictScalars ℝ).map_smul _ _).symm
  simp only [he,one_smul]
  change tsum (fun k : ℤ ↦ A t (n-k) k ((2*Real.pi*Complex.I*k) • V k) + M t (n-k) k ((δ*Real.log (freqWeight k) : ℝ) • V k) + Q t (n-k) k (V k)) = _
  rw [(hAs.add hMs).tsum_add hQs,hAs.tsum_add hMs,add_assoc]
  rfl

theorem compressed_apply_eq {δ : ℝ} (sys : CurveSystem ℂ³) {Q : ℝ → Mat}
    {t : ℝ} (hQ : ∀ j k, sys.Q t j k = Q t j k) {V : ℤ → ℂ³}
    (hV : IsRapid V) (hmean : HasMeanMode V) (hQmean : HasMeanMode ((Q t).apply V)) (n : ℤ) :
    (compressSystem sys Q).apply δ⁻¹ t V n = sys.apply δ⁻¹ t V n := by
  obtain ⟨BV,hVb⟩ := rapid_bounded hV
  let d (k : ℤ) := sys.A t (n-k) ((2 * Real.pi * Complex.I * k) • V k) +
    (δ * Real.log (freqWeight k)) • sys.M t (n-k) (V k)
  have he (k : ℤ) : compress (Q t) (n-k) k (V k) = meanProjection n (Q t (n-k) k (V k)) := by
    rw [compress_entry,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,meanProjection_fixed hmean]
    congr 2
    ring
  -- With a common summable majorant for the diagonal rows, the transport and
  -- logarithmic sums are summable. We use only the case along a chart below.
  have hq : Summable (fun k ↦ Q t (n-k) k (V k)) := by
    rw [← (Equiv.subLeft n).summable_iff]
    simpa [Function.comp_def] using action_summable (Q t) hVb n
  have hp : Summable (fun k ↦ compress (Q t) (n-k) k (V k)) := by
    simp_rw [he]
    exact (meanProjection n).summable hq
  have H (hs : Summable d) : (compressSystem sys Q).apply δ⁻¹ t V n = sys.apply δ⁻¹ t V n := by
    unfold CurveSystem.apply
    simp only [compressSystem,inv_inv]
    change sys.P t n (V n) + tsum (fun k : ℤ ↦ d k + compress (Q t) (n-k) k (V k)) =
      sys.P t n (V n) + tsum (fun k : ℤ ↦ d k + sys.Q t (n-k) k (V k))
    simp_rw [hQ]
    rw [hs.tsum_add hp,hs.tsum_add hq]
    have hfirst : ∑' k, compress (Q t) (n-k) k (V k) = (compress (Q t)).apply V n := by
      rw [OpMatrix.apply,← (Equiv.subLeft n).tsum_eq]
      simp
    have hsecond : ∑' k, Q t (n-k) k (V k) = (Q t).apply V n := by
      rw [OpMatrix.apply,← (Equiv.subLeft n).tsum_eq]
      simp
    rw [hfirst,hsecond,compress_action _ hV hmean,meanProjection_fixed hQmean]
  by_cases hs : Summable d
  · exact H hs
  · have hnot {a : ℤ → ℂ³} (ha : Summable a) : ¬ Summable (d+a) := by
      intro h
      apply hs
      simpa using h.sub ha
    unfold CurveSystem.apply
    simp only [compressSystem,inv_inv]
    change sys.P t n (V n) + (∑' k, (d + fun k ↦ compress (Q t) (n-k) k (V k)) k) =
      sys.P t n (V n) + (∑' k, (d + fun k ↦ sys.Q t (n-k) k (V k)) k)
    simp_rw [hQ]
    rw [tsum_eq_zero_of_not_summable (hnot hp),tsum_eq_zero_of_not_summable (hnot hq)]

theorem chart_apply_add_I {δ : ℝ} (hδ : |δ| ≤ 1) {sys : CurveSystem ℂ³}
    {P A M Q : ℝ → Mat} {t : ℝ}
    (hP : ∀ j k, j ≠ 0 → P t j k = 0)
    (hP₀ : ∀ n, (freqWeight n^3 : ℝ) • P t 0 n = sys.P t n)
    (hrow : ∀ j k, A t j k = sys.A t j ∧ M t j k = sys.M t j ∧ Q t j k = sys.Q t j k)
    {V W : ℤ → ℂ³} (hV : IsRapid V) (hW : IsRapid W) (n : ℤ) :
    sys.apply δ⁻¹ t (V+Complex.I • W) n =
      sys.apply δ⁻¹ t V n + Complex.I • sys.apply δ⁻¹ t W n := by
  have h3 : (2:ℝ) < 3 := by norm_num
  have h₀ (n : ℤ) : (freqWeight n ^ (3:ℝ) : ℝ) • P t 0 n = sys.P t n := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact hP₀ n
  have hVW := rapid_add hV (rapid_smul_complex Complex.I hW)
  rw [chart_apply_blocks h3 hδ hP h₀ hrow hVW,chart_apply_blocks h3 hδ hP h₀ hrow hV,
    chart_apply_blocks h3 hδ hP h₀ hrow hW,Finset.smul_sum,← Finset.sum_add_distrib]
  obtain ⟨K,hK,hD⟩ := chartOrders_bound h3 hδ
  apply Finset.sum_congr rfl
  intro i _
  let D := chartOrders 3 δ i
  have hdV : IsRapid (fun k ↦ D k • V k) := (diagonal_bound D (q := 0) hK (hD i) hV).1
  have hdW : IsRapid (fun k ↦ D k • W k) := (diagonal_bound D (q := 0) hK (hD i) hW).1
  have he : (fun k ↦ D k • (V+Complex.I • W) k) =
      (fun k ↦ D k • V k) + Complex.I • (fun k ↦ D k • W k) := by
    funext k
    simp [smul_add,smul_comm (D k) Complex.I]
  change ((chartBlocks P A M Q i t).apply (fun k ↦ D k • (V+Complex.I • W) k)) n = _
  rw [he,matrix_apply_add _ hdV (rapid_smul_complex Complex.I hdW),matrix_apply_smul]
  rfl

end GPFilament.LinearInverse

end
