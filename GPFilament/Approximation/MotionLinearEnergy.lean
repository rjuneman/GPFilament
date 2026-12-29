/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearSystem
public import GPFilament.Curve.LinearInverseMatrixBounds
public import GPFilament.Approximation.MotionLinearTime

/-! # Spatial energy for a prescribed chart solution and uniform coefficient bounds -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.MotionLinear

open LinearInverse TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ}

/-- The spatial energy estimate applies to a given solution by uniqueness. Only
the forcing and initial value at spatial order `s+1` enter the bound. -/
theorem curve_energy_for_solution (hT : 0 < T) {K B : ℝ} :
    ∃ C : ℕ → ℝ, (∀ s, 0 ≤ C s) ∧
      ∀ {Λ : ℝ} {sys : CurveSystem ℂ³} {c κ : ℤ → ℝ}
        {H W : ℝ → ℤ → ℂ³} {W₀ : ℤ → ℂ³},
        2 ≤ Λ → (K+1)*T ≤ Λ → sys.IsAdmissible T K B c κ →
        IsSmoothSeq T H → IsRapid W₀ → sys.IsSolution Λ T H W₀ W →
        ∀ s : ℕ, 1 ≤ s → ∀ {D M : ℝ}, 0 ≤ D → 0 ≤ M →
          seqNorm (s+1 : ℕ) W₀ ≤ D → (∀ t ∈ Icc 0 T, seqNorm (s+1 : ℕ) (H t) ≤ D) →
          (∑' k, freqWeight k ^ ((s : ℝ)+1) * c k) ≤ M →
          ∀ p ≤ s, ∀ t ∈ Icc 0 T, seqNorm p (W t) ≤ C s * (1+M) * D := by
  obtain ⟨C,hCE⟩ := linear_curve_energy (F := ℂ³) (K := K) (B := B) hT
  refine ⟨fun s ↦ |C s|,fun _ ↦ abs_nonneg _,?_⟩
  intro Λ sys c κ H W W₀ hΛ hKT hAd hH hW₀ hW s hs D M hD hM hD₀ hDF hMaj p hp t ht
  classical
  have hH₀ (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (H t) :=
    by simpa only [iteratedDerivWithin_zero] using uniformRapid (hH.2 0) ht
  let bound (k : ℕ) : ℝ :=
    if k ≤ s+1 then D else max (seqNorm k W₀) (Classical.choose (hH.2 0 k))
  have hbounds (k : ℕ) : seqNorm k W₀ ≤ bound k ∧ ∀ t ∈ Icc 0 T, seqNorm k (H t) ≤ bound k := by
    by_cases hk : k ≤ s+1
    · rw [show bound k = D from ite_eq_left hk]
      have hk' : (k : ℝ) ≤ ((s+1 : ℕ) : ℝ) := by exact_mod_cast hk
      exact ⟨((hW₀.square _).norm_mono hk').trans hD₀,
        fun t ht ↦ (((hH₀ t ht).square _).norm_mono hk').trans (hDF t ht)⟩
    · rw [show bound k = _ from ite_eq_right hk]
      refine ⟨le_max_left _ _,fun t ht ↦ ?_⟩
      have hh := (Classical.choose_spec (hH.2 0 k) t ht).2
      exact (by simpa only [iteratedDerivWithin_zero] using hh : seqNorm k (H t) ≤
        Classical.choose (hH.2 0 k)).trans (le_max_right _ _)
  obtain ⟨V,_,hUniq,hVE⟩ := hCE hΛ hKT hAd hW₀ hH₀
    (fun k ↦ (hH.1 k).continuousOn) hbounds
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hmaj₀ : 0 ≤ ∑' k, freqWeight k ^ ((s : ℝ)+1) * c k :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos k).le _) (hAd.nonneg_c h0 k)
  have hr := ((hW.bounded s).choose_spec t ht).2
  have hsp := (hVE s hs t ht)
  rw [← hUniq W hW t ht,show bound (s+1) = D from ite_eq_left le_rfl,
    show bound 2 = D from ite_eq_left (by omega)] at hsp
  calc
    _ ≤ seqNorm s (W t) := (hr.square _).norm_mono (by exact_mod_cast hp)
    _ ≤ _ := hsp
    _ ≤ |C s| * (D + M * D) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hMaj hD)) (abs_nonneg _))
    _ = _ := by ring

/-- An upper bound for a graph grade bounds every indicated matrix derivative. -/
theorem matrixJet_bound [Fact (0 < L)] (hT : 0 < T) (J s : ℕ)
    (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k) (N : ℝ) :
    ∃ M ≥ 0, ∀ {z : graphSpace L T} {B : ℝ → Mat}, MatrixPathBound hT z C B →
      pathSeminorm Fact.out hT (2*J+s+11) z.1 ≤ N → JetMassBound T J s M B := by
  let K := ∑ k ∈ Finset.range (2*J+s+2), C k
  let M := K * (1+|N|)
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ ↦ hC k
  refine ⟨M,by positivity,fun {z B} hB hz ↦ ⟨hB.1,?_⟩⟩
  intro j hj p hp t ht
  let k := evenCeil (2*j+p)
  have hk : k ≤ 2*J+s+1 := (evenCeil_le_add_one _).trans (by omega)
  have hCK : C k ≤ K :=
    Finset.single_le_sum (fun q _ ↦ hC q) (Finset.mem_range.mpr (by omega))
  have hz' : pathSeminorm Fact.out hT (k+10) z.1 ≤ |N| :=
    ((isGraded_path Fact.out hT).mono (by omega) z.1).trans (hz.trans (le_abs_self _))
  exact (matrixMass_int hB ht).trans (mul_le_mul hCK (add_le_add le_rfl hz')
    (by positivity) hK)

end GPFilament.MotionLinear

end
