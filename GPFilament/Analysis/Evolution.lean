/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerTimeCauchy
import all GPFilament.Analysis.SchrodingerTimeCauchy
import all GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Wave.Energy
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerEnergyScalar
import all GPFilament.Analysis.SchrodingerEnergyIntegral
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.Sobolev
import Mathlib.Analysis.ODE.Gronwall

/-! # Linear Schrödinger evolution with bounded coefficients -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate Laplacian Interval

noncomputable section

namespace GPFilament

open Schrodinger Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem hNorm_zero_eq_energy (W : ℝ³ → ℝ → ℂ) (t : ℝ) :
    hNorm 0 (W · t) = √(energy W t) := by
  simp [hNorm, energy, norm_iteratedFDeriv_zero]

private theorem hNorm_zero_eq_zero {T : ℝ} (_hT : 0 < T) {W : ℝ³ → ℝ → ℂ} (hW : IsSlabSobolev T W)
    {t : ℝ} (ht : t ∈ Icc 0 T) (h : hNorm 0 (W · t) = 0) : ∀ x, W x t = 0 := by
  intro x
  by_contra hx
  have hp : 0 < (∫ y, ‖W y t‖^2) := integral_pos_of_integrable_nonneg_ne_zero
    ((slice_cont hW.1 ht).norm.pow 2) (energy_slice_integrable hW ht)
    (fun _ ↦ sq_nonneg _) (x := x) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  rw [hNorm_zero_eq_energy] at h
  exact (Real.sqrt_pos.2 hp).ne' h

private theorem slab_zero_bounded (T : ℝ) : IsSlabBounded T (0 : ℝ³ → ℝ → ℂ) := by
  refine ⟨contDiffOn_const, fun k ↦ ⟨0,fun _ _ _ ↦ ?_⟩⟩
  simp [slabJet, show uncurry (0 : ℝ³ → ℝ → ℂ) = 0 from rfl]

private theorem energy_volterra_zero {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ} {K : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hy₀ : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hyb : ∀ t ∈ Icc 0 T, y t ≤ K * ∫ s in 0..t, y s) : ∀ t ∈ Icc 0 T, y t = 0 := by
  let y' (s : ℝ) := y (projIcc 0 T hT.le s)
  have hc : Continuous y' := hy.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) (fun s ↦
    (projIcc 0 T hT.le s).2)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : y' s = y s :=
    congrArg y (congrArg Subtype.val (projIcc_of_mem hT.le hs))
  let Y (t : ℝ) := ∫ s in 0..t, y' s
  have hd (t : ℝ) : HasDerivAt Y (y' t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) : Y t = ∫ s in 0..t, y s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact he s ⟨hs.1,hs.2.trans ht.2⟩
  have hY₀ (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ Y t := by
    rw [hY t ht]
    exact intervalIntegral.integral_nonneg ht.1 (fun s hs ↦ hy₀ s ⟨hs.1,hs.2.trans ht.2⟩)
  have hz : ∀ t ∈ Icc 0 T, Y t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := y') (K := K) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) (intervalIntegral.integral_same)
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le⟩
    rw [he t ht', Real.norm_of_nonneg (hy₀ t ht'), Real.norm_of_nonneg (hY₀ t ht'), hY t ht']
    exact hyb t ht'
  intro t ht
  exact le_antisymm ((hyb t ht).trans_eq (by rw [← hY t ht, hz t ht, mul_zero])) (hy₀ t ht)

/-- Smooth solutions with the same forcing and initial data agree throughout the closed slab. -/
theorem schrodinger_unique {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F U V : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hU : IsSlabSobolev T U) (hV : IsSlabSobolev T V)
    (hUV : ∀ x, U x 0 = V x 0) (heU : IsSchrodingerSolution c T a b F U)
    (heV : IsSchrodingerSolution c T a b F V) : ∀ x, ∀ t ∈ Icc 0 T, U x t = V x t := by
  let W := U-V
  let Z (x : ℝ³) (t : ℝ) := conj (W x t)
  let G := (0 : ℝ³ → ℝ → ℂ) - a*W - b*Z
  have hW : IsSlabSobolev T W := slab_sub hT hU hV
  have hZ : IsSlabSobolev T Z :=
    (slab_products hT (slab_zero_bounded T) hW hW).2.2.1
  have h0 : IsSlabSobolev T (0 : ℝ³ → ℝ → ℂ) := by
    simpa only [sub_self] using slab_sub hT hW hW
  have hG : IsSlabSobolev T G := slab_sub hT
    (slab_sub hT h0 (slab_products hT ha hW hW).1) (slab_products hT hb hZ hW).1
  have he : IsSchrodingerSolution c T 0 0 G W := by
    intro x t ht
    have h₁ := heU x t ht
    have h₂ := heV x t ht
    have ha' := ((space_slice_smooth hT hU ht).1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt (x := x)
    have hb' := ((space_slice_smooth hT hV ht).1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt (x := x)
    change Complex.I * c * derivWithin (U x - V x) (Icc 0 T) t + (Δ ((U · t) - (V · t))) x +
      0 * (U x t - V x t) + 0 * conj (U x t - V x t) =
        0 - a x t * (U x t - V x t) - b x t * conj (U x t - V x t)
    rw [derivWithin_sub (time_hasDeriv hT hU.1 x ht).differentiableWithinAt
      (time_hasDeriv hT hV.1 x ht).differentiableWithinAt,
      ha'.laplacian_sub hb', map_sub]
    linear_combination h₁ - h₂
  let y (t : ℝ) := hNorm 0 (W · t)
  have hy : ContinuousOn y (Icc 0 T) := hNorm_continuous hT hW 0
  have hinit : y 0 = 0 := by
    have hh : (W · 0) = 0 := funext fun x ↦ sub_eq_zero.mpr (hUV x)
    change hNorm 0 (W · 0) = 0
    rw [hh]
    simp [hNorm]
  obtain ⟨A,hA⟩ := ha.2 0
  obtain ⟨B,hB⟩ := hb.2 0
  let M := |A| + |B|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (s : ℝ) (hs : s ∈ Icc 0 T) : hNorm 0 (G · s) ≤ M * y s := by
    have hmaj (x : ℝ³) : ‖G x s‖ ≤ M*‖W x s‖ := by
      have ha₀ : ‖a x s‖ ≤ |A| := ((norm_iteratedFDerivWithin_zero (f := uncurry a)
        (𝕜 := ℝ) (s := slab T) (x := (x,s))).symm.trans_le (hA x s hs)).trans (le_abs_self _)
      have hb₀ : ‖b x s‖ ≤ |B| := ((norm_iteratedFDerivWithin_zero (f := uncurry b)
        (𝕜 := ℝ) (s := slab T) (x := (x,s))).symm.trans_le (hB x s hs)).trans (le_abs_self _)
      change ‖0 - a x s * W x s - b x s * conj (W x s)‖ ≤ _
      rw [zero_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha₀ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb₀ (norm_nonneg _))
    have hh := integral_mono (energy_slice_integrable hG hs)
      ((energy_slice_integrable hW hs).const_mul (M^2))
      (fun x ↦ (pow_le_pow_left₀ (norm_nonneg _) (hmaj x) 2).trans_eq (by rw [mul_pow]))
    have heq : M^2 * energy W s = (M * √(energy W s))^2 := by rw [mul_pow, Real.sq_sqrt (energy_nonneg _ _)]
    rw [integral_const_mul] at hh
    change energy G s ≤ M^2 * energy W s at hh
    rw [hNorm_zero_eq_energy, show y s = √(energy W s) from hNorm_zero_eq_energy W s]
    exact (Real.sqrt_le_sqrt (hh.trans_eq heq)).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨C,hC⟩ := free_energy 0
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have hVol (t : ℝ) (ht : t ∈ Icc 0 T) : y t ≤ (D*c⁻¹*M) * ∫ s in 0..t, y s := by
    have hh := hC hc hT hG hW he t ht
    change y t ≤ C * (y 0 + c⁻¹ * ∫ s in 0..t, hNorm 0 (G · s)) at hh
    rw [hinit, zero_add] at hh
    have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hn : (0:ℝ) ≤ ∫ s in 0..t, hNorm 0 (G · s) := intervalIntegral.integral_nonneg ht.1
      (fun s _ ↦ hNorm_nonneg _ _)
    have he' := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (((hNorm_continuous hT hG 0).mono hs).intervalIntegrable_of_Icc ht.1)
      (((hy.mono hs).const_mul M).intervalIntegrable_of_Icc ht.1) (fun s hs' ↦ hnorm s (hs hs'))
    rw [intervalIntegral.integral_const_mul] at he'
    calc
      _ ≤ D * (c⁻¹ * ∫ s in 0..t, hNorm 0 (G · s)) :=
        hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ ≤ D * (c⁻¹ * (M * ∫ s in 0..t, y s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr hc.le)) hD
      _ = _ := by ring
  intro x t ht
  have hyz := energy_volterra_zero hT hy (fun s _ ↦ hNorm_nonneg _ _) hVol t ht
  exact sub_eq_zero.mp (hNorm_zero_eq_zero hT hW ht hyz x)

namespace Schrodinger

private theorem through_slab_cauchy {T : ℝ} (hT : 0 < T) (k : ℕ) {W : ℕ → ℝ³ → ℝ → ℂ}
    (hW : Through T k W) :
    ∀ η, 0 < η → ∃ N, ∀ n ≥ N, ∀ n' ≥ N, SlabBound T k η (W n-W n') := by
  induction k generalizing W with
  | zero =>
    intro η hη
    have hh := hW 0 le_rfl
    obtain ⟨N,hN⟩ := hh.2 0 (√η) (Real.sqrt_pos.2 hη)
    refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
    let V := W n-W n'
    have hV := slab_sub hT (hh.1 n) (hh.1 n')
    have he (x : ℝ³) : ‖slabJet T 0 V x t‖^2 = ‖V x t‖^2 :=
      congrArg (fun r : ℝ ↦ r^2) norm_iteratedFDerivWithin_zero
    change Integrable (fun x ↦ ‖slabJet T 0 V x t‖^2) ∧ ∫ x, ‖slabJet T 0 V x t‖^2 ≤ η
    simp_rw [he]
    refine ⟨energy_slice_integrable hV ht, ?_⟩
    have h := pow_le_pow_left₀ (hNorm_nonneg 0 (V · t)) (hN n hn n' hn' t ht) 2
    change hNorm 0 (V · t)^2 ≤ (√η)^2 at h
    rw [hNorm_zero_eq_energy,Real.sq_sqrt hη.le,Real.sq_sqrt (energy_nonneg _ _)] at h
    exact h
  | succ k ih =>
    intro η hη
    let J := (Fintype.card (Fin (k+1) → Fin 3 ⊕ Unit) : ℝ)
    have hJ : 0 < J := by dsimp [J]; positivity
    let δ := η/J^3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hV (i : Fin 3 ⊕ Unit) : Through T k (fun n ↦ dir T (GPFilament.energyCoordinates i) (W n)) := by
      cases i with
      | inl i =>
        have he : GPFilament.energyCoordinates (.inl i) = spaceDir i := by
          simp [GPFilament.energyCoordinates, GPFilament.Wave.spatial, spaceDir, spaceBasis,
            EuclideanSpace.basisFun_apply]
        rw [he]
        have hW' : Through T k W := fun j hj ↦ hW j (by omega)
        exact Through.spaceDir hT hW' i
      | inr i => exact hW.derivative
    choose N hN using fun i : Fin 3 ⊕ Unit ↦ ih (hV i) δ hδ
    let M := ∑ i, N i
    have hM (i : Fin 3 ⊕ Unit) : N i ≤ M :=
      Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    refine ⟨M,fun n hn n' hn' t ht ↦ ?_⟩
    let V := W n-W n'
    have hWn (i : ℕ) : IsSlabSobolev T (W i) := (hW 0 (Nat.zero_le _)).1 i
    have hs := slab_sub hT (hWn n) (hWn n')
    let q (u : Fin (k+1) → Fin 3 ⊕ Unit) (x : ℝ³) := ‖slabJet T (k+1) V x t (GPFilament.energyCoordinates ∘ u)‖^2
    have hq (u : Fin (k+1) → Fin 3 ⊕ Unit) : Integrable (q u) ∧ (∫ x, q u x) ≤ δ := by
      let i := u (Fin.last k)
      let v := GPFilament.energyCoordinates i
      let D := dir T v (W n) - dir T v (W n')
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ³ × ℝ) ℂ (Fin.init (GPFilament.energyCoordinates ∘ u))
      have hB := hN i n ((hM i).trans hn) n' ((hM i).trans hn') t ht
      have hh (x : ℝ³) : slabJet T (k+1) V x t (GPFilament.energyCoordinates ∘ u) =
          L (slabJet T k D x t) := by
        have hDir := dir_sub_eq hT v (hWn n).1 (hWn n').1
        exact (jet_dir_snoc hT hs.1 (GPFilament.energyCoordinates ∘ u) x ht).trans
          (congrArg (fun A ↦ L A) (iteratedFDerivWithin_congr (𝕜 := ℝ) (x := (x,t)) hDir.eqOn ⟨mem_univ _,ht⟩ k))
      have hv : ‖v‖ ≤ 1 := (GPFilament.coordinate_norm _).le
      have hDs : IsSlabSobolev T D := slab_sub hT (dir_sobolev hT v hv (hWn n))
        (dir_sobolev hT v hv (hWn n'))
      have hdom (x : ℝ³) : ‖L (slabJet T k D x t)‖^2 ≤ ‖slabJet T k D x t‖^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact ((slabJet T k D x t).le_opNorm_mul_prod_of_le (b := fun _ ↦ 1)
          (fun _ ↦ (GPFilament.coordinate_norm _).le)).trans_eq (by simp)
      have hi := square_integral_comparison (L.continuous.comp (slice_continuous hT hDs.1 k ht)).aestronglyMeasurable
        hB.1 hdom
      have he : q u = (fun x ↦ ‖L (slabJet T k D x t)‖^2) :=
        funext fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) (hh x)
      rw [he]
      exact ⟨hi.1,hi.2.trans hB.2⟩
    have hI : Integrable (fun x ↦ J^2 * ∑ u, q u x) :=
      (integrable_finsetSum Finset.univ fun u _ ↦ (hq u).1).const_mul _
    have hcJ : Continuous (fun x ↦ ‖slabJet T (k+1) V x t‖) :=
      (slice_continuous hT hs.1 (k+1) ht).norm
    obtain ⟨hi,hb⟩ := square_integral_comparison hcJ.aestronglyMeasurable hI
      (fun x ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        norm_spacetime_jet_sq (slabJet T (k+1) V x t))
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hi hb
    refine ⟨hi,hb.trans ?_⟩
    rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ (hq u).1]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ (hq u).2) (sq_nonneg J)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change J^2*(J*δ) = η
    dsimp [δ]
    field_simp

end Schrodinger

/-- The linear Schrödinger problem has a unique smooth Sobolev solution on the closed slab. -/
theorem schrodinger_evolution {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hF : IsSlabSobolev T F)
    {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    ∃ Φ, IsSlabSobolev T Φ ∧ (∀ x, Φ x 0 = f x) ∧ IsSchrodingerSolution c T a b F Φ ∧
      ∀ Ψ, IsSlabSobolev T Ψ → (∀ x, Ψ x 0 = f x) → IsSchrodingerSolution c T a b F Ψ →
        ∀ x, ∀ t ∈ Icc 0 T, Ψ x t = Φ x t := by
  obtain ⟨W,hW,h₀,he⟩ := picard_sequence hc hT ha hb hF hf
  have hcauchy : SpatialCauchy T W := ⟨hW,picard_spatial_cauchy hc hT ha hb hW
    (fun n x ↦ (h₀ n x).trans (h₀ 0 x).symm) he⟩
  have hC (k : ℕ) := through_slab_cauchy hT k (picard_time_cauchy hc hT ha hb hF hcauchy he k)
  obtain ⟨V,hV,hVj,hV₀⟩ := sobolev_scale hT hW (fun k η hη ↦ hC k η hη)
  have hinit (x : ℝ³) : V x 0 = f x := tendsto_nhds_unique (hV₀ x 0 ⟨le_rfl,hT.le⟩)
    (tendsto_const_nhds.congr' (.of_forall fun n ↦ (h₀ n x).symm))
  have hshift (k : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N, ∀ n ≥ N, SlabBound T k η (W (n+1)-V) := by
    obtain ⟨N,hN⟩ := hVj k η hη
    exact ⟨N,fun n hn ↦ hN (n+1) (by omega)⟩
  have hforce (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n ↦ (F-zeroth a b (W n)) x t) atTop (𝓝 ((F-zeroth a b V) x t)) := by
    have hz := (Complex.conjLIE.continuous.tendsto (V x t)).comp (hV₀ x t ht)
    exact tendsto_const_nhds.sub (((hV₀ x t ht).const_mul (a x t)).add (hz.const_mul (b x t)))
  have hsol := solution_of_slab_limit hT (fun n ↦ hW (n+1)) hV hshift hforce he
  have hsol' : IsSchrodingerSolution c T a b F V := by
    intro x t ht
    have h := hsol x t ht
    simp only [Pi.zero_apply,zero_mul,add_zero] at h
    change Complex.I * c * derivWithin (V x) (Icc 0 T) t + (Δ (V · t)) x +
      a x t * V x t + b x t * conj (V x t) = F x t
    change _ = F x t - (a x t * V x t + b x t*conj (V x t)) at h
    linear_combination h
  exact ⟨V,hV,hinit,hsol',fun Ψ hΨ hΨ₀ heΨ ↦ schrodinger_unique hc hT ha hb hΨ hV
    (fun x ↦ (hΨ₀ x).trans (hinit x).symm) heΨ hsol'⟩

end GPFilament

end
