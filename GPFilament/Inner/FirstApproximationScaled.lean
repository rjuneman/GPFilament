/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularSlab
public import GPFilament.Approximation.FarSourceDerivatives
import GPFilament.Approximation.SlowSourceTime

/-! # Joint jets in coordinates scaled by the core radius -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel StageRegular

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint slow derivatives with a factor of the core radius per derivative. -/
def ScaledJet (ε T : ℝ) (n : ℕ) (f : P → E) (B : ℝ) : Prop :=
  JetBound n (domain univ (T/ε)) (fun p ↦ f (ε • p)) B

theorem scaled_jet_iff {ε T B : ℝ} (hε : 0 < ε) (hT : 0 < T) {n : ℕ} {f : P → E} :
    ScaledJet ε T n f B ↔
      0 ≤ B ∧ ContDiffOn ℝ ∞ f (domain univ T) ∧ ∀ k ≤ n, ∀ p ∈ domain univ T,
        ‖iteratedFDerivWithin ℝ k f (domain univ T) p‖ ≤ B / ε^k := by
  let A := (ε • ContinuousLinearMap.id ℝ P).toContinuousAffineMap
  let D := (ε⁻¹ • ContinuousLinearMap.id ℝ P).toContinuousAffineMap
  have hm : MapsTo A (domain univ (T/ε)) (domain univ T) :=
    fun p hp ↦ ⟨mem_univ _,SlowExterior.physical_mem hε hp.2⟩
  have hd : MapsTo D (domain univ T) (domain univ (T/ε)) := fun p hp ↦ by
    refine ⟨mem_univ _,?_⟩
    change ε⁻¹ * p.2 ∈ Icc 0 (T/ε)
    simpa only [← div_eq_inv_mul] using
      (show p.2 / ε ∈ Icc 0 (T/ε) from
        ⟨div_nonneg hp.2.1 hε.le,div_le_div_of_nonneg_right hp.2.2 hε.le⟩)
  have hAD (p : P) : A (D p) = p := by
    change ε • (ε⁻¹ • p) = p
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  have hEq {k : ℕ} {p : P} (hp : p ∈ domain univ (T/ε))
      (hs : ContDiffOn ℝ ∞ f (domain univ T)) :
      ‖iteratedFDerivWithin ℝ k (f ∘ A) (domain univ (T/ε)) p‖ =
        ε^k * ‖iteratedFDerivWithin ℝ k f (domain univ T) (A p)‖ := by
    rw [affine_iterated A (unique isOpen_univ hT) (unique isOpen_univ (div_pos hT hε)) hm hp
      (hs.of_le (by simp))]
    let J := iteratedFDerivWithin ℝ k f (domain univ T) (A p)
    have hJ : J.compContinuousLinearMap (fun _ ↦ A.contLinear) = ε^k • J := by
      ext z
      change J (fun i ↦ ε • z i) = (ε^k) • J z
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        J.map_smul_univ (fun _ ↦ ε) z
    rw [hJ,norm_smul,Real.norm_of_nonneg (pow_nonneg hε.le _)]
  constructor
  · intro h
    have hs : ContDiffOn ℝ ∞ f (domain univ T) := by
      have hh := h.smooth.comp D.contDiff.contDiffOn hd
      exact hh.congr (fun p hp ↦ (congrArg f (hAD p)).symm)
    refine ⟨h.nonneg,hs,?_⟩
    intro k hk p hp
    have hh := h.bound k hk (D p) (hd hp)
    change ‖iteratedFDerivWithin ℝ k (f ∘ A) _ (D p)‖ ≤ B at hh
    rw [hEq (hd hp) hs,hAD] at hh
    exact (le_div_iff₀ (pow_pos hε k)).mpr (by rwa [mul_comm])
  · rintro ⟨hB,hs,h⟩
    refine ⟨hB,hs.comp A.contDiff.contDiffOn hm,?_⟩
    intro k hk p hp
    change ‖iteratedFDerivWithin ℝ k (f ∘ A) _ p‖ ≤ B
    rw [hEq hp hs]
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hε k)).mp (h k hk _ (hm hp))

theorem ScaledJet.smooth {ε T B : ℝ} (hε : 0 < ε) (hT : 0 < T) {n : ℕ} {f : P → E}
    (h : ScaledJet ε T n f B) : ContDiffOn ℝ ∞ f (domain univ T) :=
  ((scaled_jet_iff hε hT).mp h).2.1

theorem ScaledJet.dir {ε T B : ℝ} (hε : 0 < ε) (hT : 0 < T) {n : ℕ} {f : P → E}
    (h : ScaledJet ε T (n+1) f B) (v : P) (hv : ‖v‖ ≤ 1) :
    ScaledJet ε T n (ε • direction univ T v f) B := by
  obtain ⟨hB,hs,hb⟩ := (scaled_jet_iff hε hT).mp h
  have hu := unique isOpen_univ hT
  have hd : ContDiffOn ℝ ∞ (direction univ T v f) (domain univ T) :=
    (ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn (hs.fderivWithin hu (by simp))
  refine (scaled_jet_iff hε hT).mpr ⟨hB,hd.const_smul _,?_⟩
  intro k hk p hp
  rw [iteratedFDerivWithin_const_smul_apply ((hd p hp).of_le (by simp)) hu hp,
    norm_smul,Real.norm_of_nonneg hε.le]
  have hL : ‖ContinuousLinearMap.apply ℝ E v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      change ‖A v‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact (A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg A) hv)
  calc
    _ ≤ ε * (B / ε^(k+1)) := mul_le_mul_of_nonneg_left
      ((derivative_size hu hs hp v k).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb _ (by omega) _ hp))) hε.le
    _ = _ := by rw [pow_succ]; field_simp

theorem ScaledJet.fast_to_slow {ε T c B : ℝ} (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T)
    (hε₁ : ε ≤ 1) (hεc : ε ≤ c) {n : ℕ} {f : ℝ³ → ℝ → ℝ}
    (h : FarSource.Bounded (T/c) n B f) :
    ScaledJet ε T n (uncurry fun x t ↦ f x (t/c)) B := by
  let A := ((ε • fst ℝ ℝ³ ℝ).prod ((ε/c) • snd ℝ ℝ³ ℝ)).toContinuousAffineMap
  have hA (p : P) : A p = (ε • p.1,(ε/c)*p.2) := rfl
  have hm : MapsTo A (domain univ (T/ε)) (domain univ (T/c)) := fun p hp ↦ by
    refine ⟨mem_univ _,?_⟩
    rw [hA,show (ε/c)*p.2 = (ε*p.2)/c by ring]
    have hp' := SlowExterior.physical_mem hε hp.2
    exact ⟨div_nonneg hp'.1 hc.le,div_le_div_of_nonneg_right hp'.2 hc.le⟩
  have hn : ‖A.contLinear‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun q ↦ ?_
    change ‖(ε • q.1,(ε/c)*q.2)‖ ≤ 1*‖q‖
    rw [Prod.norm_def,one_mul,norm_smul,Real.norm_of_nonneg hε.le,norm_mul,
      Real.norm_of_nonneg (div_nonneg hε.le hc.le)]
    have hc' : ε/c ≤ 1 := (div_le_one hc).mpr hεc
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hε₁)
      (mul_le_of_le_one_left (norm_nonneg _) hc')
  have H : JetBound n (domain univ (T/c)) (uncurry f) B :=
    ⟨h.2.1,h.1,fun k hk p hp ↦ by simpa only [Pi.one_apply,mul_one] using h.2.2 k hk p.1 p.2 hp.2⟩
  exact (H.affine A (unique isOpen_univ (div_pos hT hc)) (unique isOpen_univ (div_pos hT hε))
    hm hn).congr (fun p _ ↦ by
      rw [comp_apply,hA]
      change f (ε • p.1) (ε*p.2/c) = f (ε • p.1) ((ε/c)*p.2)
      congr 1
      ring)

end GPFilament.FirstApproximation
