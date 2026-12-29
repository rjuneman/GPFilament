/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledBasic

/-! # Rapid majorants for families of matrices -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

/-- C18: one rapidly decreasing majorant for all times. The loss is two in the weight. -/
theorem rapid_majorant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {T : ℝ} (hT : 0 < T) {B : ℝ → OpMatrix F}
    (hB : IsSmoothMatrix T B) : ∃ c : ℤ → ℝ, IsRapid c ∧ (∀ t ∈ Icc 0 T, ∀ l, ‖B t l‖ ≤ c l) ∧
      ∀ q R : ℝ, (∀ t ∈ Icc 0 T, (B t).mass (q + 2) ≤ R) → ∑' l, freqWeight l ^ q * c l ≤ (∑' l : ℤ, freqWeight l ^ (-2 : ℝ)) * R := by
  let c (l : ℤ) := ⨆ t : Icc (0:ℝ) T, ‖B t l‖
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
  let : Nonempty (Icc (0:ℝ) T) := ⟨t₀⟩
  have hmass (s : ℝ) : ∃ R, ∀ t ∈ Icc 0 T, IsRapid (fun l ↦ B t l) ∧ (B t).mass s ≤ R := by
    simpa only [iteratedDerivWithin_zero] using hB.2 0 s
  obtain ⟨R₀,hR₀⟩ := hmass 0
  have hp (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) (l : ℤ) :
      freqWeight l ^ s * ‖B t l‖ ≤ (B t).mass s :=
    ((hR₀ t ht).1 s).le_tsum l (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos k).le _) (norm_nonneg _))
  have hb (l : ℤ) : BddAbove (range fun t : Icc 0 T ↦ ‖B t l‖) := by
    refine ⟨R₀,?_⟩
    rintro _ ⟨t,rfl⟩
    simpa only [Real.rpow_zero,one_mul] using (hp 0 t t.2 l).trans (hR₀ t t.2).2
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) (l : ℤ) : ‖B t l‖ ≤ c l := le_ciSup (hb l) ⟨t,ht⟩
  have hc (l : ℤ) : 0 ≤ c l := (norm_nonneg (B t₀ l)).trans (hdom t₀ t₀.2 l)
  have hw (s R : ℝ) (hR : ∀ t ∈ Icc 0 T, (B t).mass s ≤ R) (l : ℤ) :
      freqWeight l ^ s * c l ≤ R := by
    have H := Real.rpow_pos_of_pos (freqWeight_pos l) s
    rw [mul_comm]
    apply (le_div_iff₀ H).mp
    exact ciSup_le fun t ↦ (le_div_iff₀ H).mpr
      (by rw [mul_comm]; exact (hp s t t.2 l).trans (hR t t.2))
  have hrapid : IsRapid c := isRapid_of_pointwise fun s ↦ by
    obtain ⟨R,hR⟩ := hmass s
    exact ⟨R,fun l ↦ by rw [Real.norm_of_nonneg (hc l)]; exact hw s R (fun t ht ↦ (hR t ht).2) l⟩
  refine ⟨c,hrapid,hdom,fun q R hR ↦ ?_⟩
  have hS : Summable (fun l ↦ freqWeight l ^ q * c l) := by
    exact (hrapid q).congr fun l ↦ by rw [Real.norm_of_nonneg (hc l)]
  rw [← summable_freqWeight_neg_two.tsum_mul_right R]
  refine hS.tsum_le_tsum (fun l ↦ ?_) (summable_freqWeight_neg_two.mul_right R)
  calc
    _ = freqWeight l ^ (-2 : ℝ) * (freqWeight l ^ (q+2) * c l) := by
      rw [← mul_assoc,← Real.rpow_add (freqWeight_pos l)]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw _ R hR l) (Real.rpow_nonneg (freqWeight_pos l).le _)

end GPFilament

end
