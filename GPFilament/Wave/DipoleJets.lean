/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleBalance
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.Pointwise
import all GPFilament.Wave.Energy

/-! # Decay of the differentiated dipole data and waves on finite slabs -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff

noncomputable section

namespace GPFilament.Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

private def JetBound (s : Set P) (n : ℕ) (D : P → ℝ) (f : P → ℝ) : Prop :=
  ∀ k ≤ n, ∀ p ∈ s, ‖iteratedFDeriv ℝ k f p‖ ≤ D p

private theorem JetBound.mul {s : Set P} {n : ℕ} {D E f g : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hD : ∀ p ∈ s, 0 ≤ D p)
    (hE : ∀ p ∈ s, 0 ≤ E p) (h₁ : JetBound s n D f) (h₂ : JetBound s n E g) :
    JetBound s n (fun p ↦ (2:ℝ)^n * (D p * E p)) (f*g) := by
  intro k hk p hp
  refine (norm_iteratedFDeriv_mul_le hf hg p (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (D p * E p) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁ j (by omega) p hp) (h₂ (k-j) (by omega) p hp)
        (norm_nonneg _) (hD p hp)) (Nat.cast_nonneg _)
    _ = (2:ℝ)^k * (D p * E p) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg (hD p hp) (hE p hp))

private theorem JetBound.dir {s : Set P} {n : ℕ} {D f : P → ℝ}
    (hf : ContDiff ℝ ∞ f) {v : P} (hv : ‖v‖ ≤ 1) (h : JetBound s (n+1) D f) :
    JetBound s n D (dir v f) := by
  intro k hk p hp
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have hL : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun f ↦ (f.le_opNorm v).trans_eq (mul_comm _ _))
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hh := L.norm_iteratedFDeriv_comp_left (x := p) hs.contDiffAt (show (k : ℕ∞ω) ≤ ∞ by simp)
  change ‖iteratedFDeriv ℝ k (Wave.dir v f) p‖ ≤ _ at hh
  rw [norm_iteratedFDeriv_fderiv] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (hL.trans hv) (norm_nonneg _)).trans
    (by simpa only [one_mul] using h (k+1) (by omega) p hp))

private theorem potential_jet {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (k : ℕ) (u : Fin k → ℝ³) :
    (fun x ↦ iteratedFDeriv ℝ k (newtonPotential η) x u) =
      newtonPotential (fun x ↦ iteratedFDeriv ℝ k η x u) := by
  induction k with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    let g (x : ℝ³) := iteratedFDeriv ℝ k η x (Fin.tail u)
    have hg : ContDiff ℝ ∞ g :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp (hη.iteratedFDeriv_right (by simp))
    have hg' : HasCompactSupport g := ((hs.iteratedFDeriv (𝕜 := ℝ) k).comp_left
      (g := fun M : ℝ³ [×k]→L[ℝ] ℝ ↦ M (Fin.tail u)) (by simp))
    simp_rw [jet_step (potential_smooth_deriv hη hs).1 u, ih (Fin.tail u), jet_step hη u]
    exact funext fun x ↦ (potential_smooth_deriv hg hg').2 x (u 0)

private theorem lifted_potential_decay {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (n d : ℕ) (hh : d = 1 ∨ (d = 2 ∧ (∫ y, η y) = 0)) :
    ∃ C ≥ 0, JetBound univ n (fun p ↦ C * decayWeight d p.1) (fun p ↦ newtonPotential η p.1) := by
  let V := newtonPotential η
  let L := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hV := (potential_smooth_deriv hη hs).1
  let g (k : ℕ) (u : Fin k → Fin 3 ⊕ Unit) (x : ℝ³) :=
    iteratedFDeriv ℝ k η x (L ∘ energyCoordinates ∘ u)
  have hc (k : ℕ) (u : Fin k → Fin 3 ⊕ Unit) : ContDiff ℝ ∞ (g k u) :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp (hη.iteratedFDeriv_right (by simp))
  have hs' (k : ℕ) (u : Fin k → Fin 3 ⊕ Unit) : HasCompactSupport (g k u) :=
    (hs.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := fun M : ℝ³ [×k]→L[ℝ] ℝ ↦ M (L ∘ energyCoordinates ∘ u)) (by simp)
  have hz (k : ℕ) (u : Fin k → Fin 3 ⊕ Unit) :
      d = 1 ∨ (d = 2 ∧ (∫ y, g k u y) = 0) := by
    rcases hh with h | ⟨h,hq⟩
    · exact Or.inl h
    · refine Or.inr ⟨h,?_⟩
      cases k with
      | zero => simpa [g,iteratedFDeriv_zero_apply] using hq
      | succ k =>
        let f (z : ℝ³) := iteratedFDeriv ℝ k η z (Fin.tail (L ∘ energyCoordinates ∘ u))
        have hf : ContDiff ℝ ∞ f :=
          (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp (hη.iteratedFDeriv_right (by simp))
        have hfs : HasCompactSupport f := (hs.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := fun M : ℝ³ [×k]→L[ℝ] ℝ ↦
          M (Fin.tail (L ∘ energyCoordinates ∘ u))) (by simp)
        dsimp only [g]
        simp_rw [jet_step hη]
        exact integral_direction_zero hf hfs _
  have hb (k : ℕ) (u : Fin k → Fin 3 ⊕ Unit) := potential_decay (hc k u) (hs' k u) d (hz k u)
  choose C hC hC' using hb
  let B (k : ℕ) := ∑ u, C k u
  let J (k : ℕ) : ℝ := Fintype.card (Fin k → Fin 3 ⊕ Unit)
  let M := ∑ k ∈ Finset.range (n+1), J k^2*B k
  have hB (k : ℕ) : 0 ≤ B k := Finset.sum_nonneg fun u _ ↦ hC k u
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hB k)
  refine ⟨M,hM,fun k hk p _ ↦ ?_⟩
  let Q := iteratedFDeriv ℝ k (V ∘ L) p
  have hQ (u : Fin k → Fin 3 ⊕ Unit) : ‖Q (energyCoordinates ∘ u)‖ ≤ B k*decayWeight d p.1 := by
    have hh := Finset.single_le_sum (f := C k) (fun u _ ↦ hC k u) (Finset.mem_univ u)
    change ‖iteratedFDeriv ℝ k (V ∘ L) p (energyCoordinates ∘ u)‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hV p (by simp)]
    change ‖iteratedFDeriv ℝ k V p.1 (L ∘ energyCoordinates ∘ u)‖ ≤ _
    rw [show iteratedFDeriv ℝ k V p.1 (L ∘ energyCoordinates ∘ u) = newtonPotential (g k u) p.1 from
      congrFun (potential_jet hη hs k (L ∘ energyCoordinates ∘ u)) p.1]
    exact (hC' k u p.1).trans (mul_le_mul_of_nonneg_right hh (decayWeight_pos _ _).le)
  have hj : 1 ≤ J k := by dsimp [J]; exact_mod_cast Fintype.card_pos
  have hsel : J k^2*B k ≤ M := Finset.single_le_sum
    (f := fun l ↦ J l^2*B l) (fun l _ ↦ mul_nonneg (sq_nonneg _) (hB l)) (Finset.mem_range.mpr (by omega))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (decayWeight_pos _ _).le)).mp
  change ‖Q‖^2 ≤ _
  refine (norm_jet_sq_le_coordinates Q).trans ?_
  change J k^2 * ∑ u : Fin k → Fin 3 ⊕ Unit, Q (energyCoordinates ∘ u)^2 ≤ _
  calc
    _ ≤ J k^2 * ∑ _u : Fin k → Fin 3 ⊕ Unit, (B k*decayWeight d p.1)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hQ u) _)) (sq_nonneg _)
    _ ≤ (J k^2*(B k*decayWeight d p.1))^2 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change J k^2*(J k*(B k*decayWeight d p.1)^2) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right hj
        (show 0 ≤ J k^3*(B k*decayWeight d p.1)^2 by positivity)]
    _ ≤ (M*decayWeight d p.1)^2 := by
      rw [← mul_assoc]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sq_nonneg _) (hB k)) (decayWeight_pos _ _).le) (mul_le_mul_of_nonneg_right hsel (decayWeight_pos _ _).le) _

private theorem time_jet_bound {T A : ℝ} {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (n : ℕ)
    (hb : ∀ k ≤ n, ∀ t ∈ Icc 0 T, |iteratedDeriv k c t| ≤ A) :
    JetBound (slab T) n (fun _ ↦ A) (fun p ↦ c p.2) := by
  intro k hk p hp
  let L := ContinuousLinearMap.snd ℝ ℝ³ ℝ
  change ‖iteratedFDeriv ℝ k (c ∘ L) p‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hc p (by simp)]
  refine ((iteratedFDeriv ℝ k c (L p)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))
    (norm_nonneg _)).trans_eq (mul_one _)).trans (hb k hk _ hp.2)

private theorem kirchhoff_jet_decay {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) {F : ℝ³ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (n d : ℕ)
    (hb : JetBound (slab T) n (fun p ↦ K*decayWeight d p.1) (uncurry F)) :
    JetBound (slab T) n
      (fun p ↦ (4*Real.pi)⁻¹ * (2:ℝ)^(3*n) * (1+T^2) *
        (2+T)^d * averagingMeasure.real averagingSet * K * decayWeight d p.1)
      (uncurry (kirchhoff F)) := by
  let M := (2:ℝ)^n * (2+T)^d * averagingMeasure.real averagingSet * K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have havg : JetBound (slab T) n (fun p ↦ M*decayWeight d p.1) (average (uncurry F)) := by
    intro k hk p hp
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hM (decayWeight_pos _ _).le)
    intro u
    rw [show (iteratedFDeriv ℝ k (average (uncurry F)) p) u = _ from
      jet_integral_apply averaging_compact averaging_subset (average_integrand_smooth hF) k p u]
    have hfin := ((measure_mono averaging_subset).trans_lt
      (averaging_compact.measure_lt_top (μ := averagingMeasure)))
    have hh := norm_setIntegral_le_of_norm_le_const hfin (C := (2:ℝ)^n*(2+T)^d*K*
        decayWeight d p.1 * ∏ j, ‖u j‖) (f := fun a ↦
          iteratedFDeriv ℝ k (fun x ↦ a.1 * uncurry F (rayMap a x)) p u) ?_
    · exact hh.trans_eq (by dsimp [M]; ring)
    · intro a ha
      have ha' := ha.1
      have hp' : rayMap a p ∈ slab T := by
        rw [rayMap_apply]
        exact ⟨mem_univ _,mul_nonneg hp.2.1 (sub_nonneg.mpr ha'.2),
          (mul_le_of_le_one_right hp.2.1 (by linarith [ha'.1])).trans hp.2.2⟩
      have hshift : decayWeight d (rayMap a p).1 ≤ (2+T)^d*decayWeight d p.1 := by
        rw [rayMap_apply]
        apply decayWeight_shift
        rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hp.2.1 ha'.1.le),mem_sphere_zero_iff_norm.mp ha.2,mul_one]
        exact (mul_le_of_le_one_right hp.2.1 ha'.2).trans hp.2.2
      have hb' := (hb k hk _ hp').trans (mul_le_mul_of_nonneg_left hshift hK)
      rw [show (fun x ↦ a.1 * uncurry F (rayMap a x)) = a.1 • (uncurry F ∘ rayMap a) from rfl,
        iteratedFDeriv_const_smul_apply ((hF.comp (rayMap a).contDiff).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt,
        (rayMap a).iteratedFDeriv_comp_right hF p (by simp), smul_apply,
        norm_smul,Real.norm_of_nonneg ha'.1.le]
      apply (mul_le_of_le_one_left (norm_nonneg _) ha'.2).trans
      refine (ContinuousMultilinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine ((iteratedFDeriv ℝ k (uncurry F) (rayMap a p)).norm_compContinuousLinearMap_le
        (fun _ ↦ rayMap a)).trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have hpow := (pow_le_pow_left₀ (norm_nonneg _) (rayMap_norm ha) k).trans
        (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk)
      exact (mul_le_mul hb' hpow (by positivity)
        (mul_nonneg hK (mul_nonneg (by positivity) (decayWeight_pos _ _).le))).trans_eq (by ring)
  let f (p : P) := p.2^2
  have hf : ContDiff ℝ ∞ f := contDiff_snd.pow _
  have hfB : JetBound (slab T) n (fun _ ↦ (2:ℝ)^n*(1+T^2)) f := by
    intro k hk p hp
    refine (square_jet_bound k p).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
      (add_le_add_right (pow_le_pow_left₀ hp.2.1 hp.2.2 2) _) (by positivity) (by positivity)
  have hprod := JetBound.mul hf (average_smooth hF) (fun _ _ ↦ by positivity)
    (fun p _ ↦ mul_nonneg hM (decayWeight_pos _ _).le) hfB havg
  intro k hk p hp
  rw [kirchhoff_fixed hF, show (fun p : P ↦ -(4*Real.pi)⁻¹ * (p.2^2*average (uncurry F) p)) =
    (-(4*Real.pi)⁻¹ : ℝ) • (f*average (uncurry F)) from rfl,iteratedFDeriv_const_smul_apply,
    norm_smul, norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (4*Real.pi)⁻¹)]
  · exact (mul_le_mul_of_nonneg_left (hprod k hk p hp) (by positivity)).trans_eq
      (by dsimp [M]; rw [show 3*n = n+n+n by omega, pow_add,pow_add]; ring)
  · exact ((hf.mul (average_smooth hF)).of_le (by simp)).contDiffAt


end GPFilament.Wave

end
