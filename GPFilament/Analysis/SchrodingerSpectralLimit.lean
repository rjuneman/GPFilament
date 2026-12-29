/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerLinear
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerLinear
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerBandSolution
import all GPFilament.Analysis.SobolevCutoff
import all GPFilament.Analysis.Sobolev
import all GPFilament.Wave.Energy
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Removing the Fourier cutoff with uniform square-integrable majorants -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology FourierTransform

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private def bandSet (n : ℕ) : Set ℝ³ := closedBall 0 (2*((n:ℝ)+1))

private theorem cutoff_support_band {n : ℕ} {ξ : ℝ³} (hξ : ξ ∉ bandSet n) :
    GPFilament.cutoff n ξ = 0 := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hb : GPFilament.bump (GPFilament.dilation n ξ) = 0 := by
    apply GPFilament.bump.zero_of_le_dist
    rw [dist_zero_right]
    change 2 ≤ ‖((n:ℝ)+1)⁻¹ • ξ‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    apply (le_inv_mul_iff₀ hn).mpr
    change ξ ∉ closedBall 0 (2*((n:ℝ)+1)) at hξ
    rw [mem_closedBall_zero_iff, not_le] at hξ
    linarith
  change Complex.ofRealCLM (GPFilament.bump (GPFilament.dilation n ξ)) = 0
  rw [hb, map_zero]

private theorem cutoff_norm_le (n : ℕ) (ξ : ℝ³) : ‖GPFilament.cutoff n ξ‖ ≤ 1 := by
  change ‖((GPFilament.bump (GPFilament.dilation n ξ) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg GPFilament.bump.nonneg]
  exact GPFilament.bump.le_one

private theorem cutoff_tendsto (ξ : ℝ³) : ∀ᶠ n in atTop, GPFilament.cutoff n ξ = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖ξ‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
  exact GPFilament.cutoff_one (by linarith)

private def cutAmplitude (n : ℕ) (g : P → ℂ) (p : P) := GPFilament.cutoff n p.1 * g p

private theorem cutAmplitude_smooth (n : ℕ) {g : P → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (cutAmplitude n g) := ((GPFilament.cutoff_smooth n).comp contDiff_fst).mul hg

private theorem cutAmplitude_support (n : ℕ) (g : P → ℂ) :
    ∀ ξ ∉ bandSet n, ∀ t, cutAmplitude n g (ξ,t) = 0 :=
  fun _ hξ _ ↦ mul_eq_zero_of_left (cutoff_support_band hξ) _

private theorem bandJet_mul_frequency {g : P → ℂ} (hg : ContDiff ℝ ∞ g)
    (b : ℝ³ → ℂ) {k : ℕ} (u : Fin k → P) :
    bandJet k u (fun p ↦ b p.1 * g p) = fun p ↦ b p.1 * bandJet k u g p := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    let v := u (Fin.last k)
    have he : bandSourceDir v (fun p ↦ b p.1 * g p) = fun p ↦ b p.1 * bandSourceDir v g p := by
      funext p
      simp only [bandSourceDir]
      rw [deriv_const_mul]
      · ring
      · exact (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2
    rw [bandJet, he, ih (bandSourceDir_smooth v hg) (Fin.init u)]
    rfl

private theorem fourier_cutoff_limit {g : ℝ³ → ℂ} (hg : Integrable g) (x : ℝ³) :
    Tendsto (fun n ↦ 𝓕⁻ (fun ξ ↦ GPFilament.cutoff n ξ * g ξ) x) atTop (𝓝 (𝓕⁻ g x)) := by
  simp_rw [Real.fourierInv_eq']
  let u (ξ : ℝ³) := phase x ξ
  have hu : Continuous u := phase_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hun (ξ : ℝ³) : ‖u ξ‖ = 1 := by
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * inner ℝ ξ x)
  change Tendsto (fun n ↦ ∫ ξ, u ξ * (GPFilament.cutoff n ξ * g ξ)) atTop (𝓝 (∫ ξ, u ξ * g ξ))
  refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ)) (fun ξ ↦ ‖g ξ‖) ?_ ?_ hg.norm ?_
  · exact .of_forall fun n ↦ hu.aestronglyMeasurable.mul
      ((GPFilament.cutoff_smooth n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact .of_forall fun n ↦ .of_forall fun ξ ↦ by
      rw [norm_mul, hun, one_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm_le n ξ)
  · exact .of_forall fun ξ ↦ tendsto_const_nhds.congr' ((cutoff_tendsto ξ).mono fun n hn ↦ by
      change u ξ * g ξ = u ξ * (GPFilament.cutoff n ξ * g ξ)
      rw [hn,one_mul])

private theorem band_diff_cauchy {T : ℝ} (hT : 0 < T) {g : P → ℂ} (hg : ContDiff ℝ ∞ g)
    (hdom : ∀ k (u : Fin k → P), ∃ D : ℝ³ → ℝ, Integrable D ∧
      ∀ ξ t, t ∈ Icc 0 T → ‖bandJet k u g (ξ,t)‖^2 ≤ D ξ) :
    ∀ k η, 0 < η → ∃ N, ∀ n ≥ N, ∀ m ≥ N, SlabBound T k η
      (curry (bandInverse (bandSet n) (cutAmplitude n g)) -
        curry (bandInverse (bandSet m) (cutAmplitude m g))) := by
  intro k η hη
  let L : ℝ := (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ)^2
  have hL : 0 < L := by
    dsimp [L]
    positivity
  choose D hi hD using fun u : Fin k → Fin 3 ⊕ Unit ↦ hdom k (GPFilament.energyCoordinates ∘ u)
  let d (ξ : ℝ³) := L * ∑ u, 4 * D u ξ
  have hd : Integrable d := (integrable_finsetSum Finset.univ fun u _ ↦ (hi u).const_mul 4).const_mul L
  let R (n : ℕ) : Set ℝ³ := {ξ | (n:ℝ)+1 ≤ ‖ξ‖}
  have hR (n : ℕ) : MeasurableSet (R n) := isClosed_le continuous_const continuous_norm |>.measurableSet
  have hlim : Tendsto (fun n ↦ ∫ ξ, (R n).indicator d ξ) atTop (𝓝 0) := by
    have hzero : (∫ ξ : ℝ³, (0:ℝ)) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ)) (fun ξ ↦ ‖d ξ‖) ?_ ?_ hd.norm ?_
    · exact .of_forall fun n ↦ (hd.indicator (hR n)).aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall fun ξ ↦ by
        by_cases h : ξ ∈ R n <;> simp [h]
    · refine .of_forall fun ξ ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_gt ‖ξ‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
      exact (indicator_of_notMem (show ξ ∉ R n from fun hx ↦ by
        change (n:ℝ)+1 ≤ ‖ξ‖ at hx
        linarith) d).symm
  obtain ⟨N,hN⟩ := ((tendsto_order.mp hlim).2 η hη).exists
  refine ⟨N,fun n hn m hm t ht ↦ ?_⟩
  let b (ξ : ℝ³) := GPFilament.cutoff n ξ - GPFilament.cutoff m ξ
  let K := bandSet n ∪ bandSet m
  have hK : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  let f (p : P) := b p.1 * g p
  have hf : ContDiff ℝ ∞ f := (((GPFilament.cutoff_smooth n).sub (GPFilament.cutoff_smooth m)).comp
    contDiff_fst).mul hg
  have hs : ∀ ξ ∉ K, ∀ t, f (ξ,t) = 0 := by
    intro ξ hξ s
    exact mul_eq_zero_of_left (sub_eq_zero.mpr ((cutoff_support_band (fun h ↦ hξ (Or.inl h))).trans
      (cutoff_support_band (fun h ↦ hξ (Or.inr h))).symm)) _
  have hwn : ∀ p : P, bandInverse (bandSet n) (cutAmplitude n g) p =
      bandInverse K (cutAmplitude n g) p := fun p ↦
    (bandInverse_eq (cutAmplitude_support n g) p.1 p.2).trans
      (bandInverse_eq (fun ξ hξ ↦ cutAmplitude_support n g ξ (fun h ↦ hξ (Or.inl h))) p.1 p.2).symm
  have hwm : ∀ p : P, bandInverse (bandSet m) (cutAmplitude m g) p =
      bandInverse K (cutAmplitude m g) p := fun p ↦
    (bandInverse_eq (cutAmplitude_support m g) p.1 p.2).trans
      (bandInverse_eq (fun ξ hξ ↦ cutAmplitude_support m g ξ (fun h ↦ hξ (Or.inr h))) p.1 p.2).symm
  have he : uncurry (curry (bandInverse (bandSet n) (cutAmplitude n g)) -
      curry (bandInverse (bandSet m) (cutAmplitude m g))) = bandInverse K f := by
    funext p
    change bandInverse (bandSet n) (cutAmplitude n g) p - bandInverse (bandSet m) (cutAmplitude m g) p = _
    rw [hwn,hwm]
    unfold bandInverse
    have hc (j : ℕ) : Continuous (fun ξ ↦ phase p.1 ξ * cutAmplitude j g (ξ,p.2)) :=
      (phase_smooth.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((cutAmplitude_smooth j hg).continuous.comp (continuous_id.prodMk continuous_const))
    rw [← integral_sub ((hc n).continuousOn.integrableOn_compact hK) ((hc m).continuousOn.integrableOn_compact hK)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by change _ - _ = phase p.1 ξ * f (ξ,p.2); dsimp [f,b,cutAmplitude]; ring)
  let Q (u : Fin k → Fin 3 ⊕ Unit) (x : ℝ³) := ‖bandInverse K (bandJet k (GPFilament.energyCoordinates ∘ u) f) (x,t)‖^2
  have hQ (u : Fin k → Fin 3 ⊕ Unit) : Integrable (Q u) ∧
      (∫ x, Q u x) = ∫ ξ, ‖bandJet k (GPFilament.energyCoordinates ∘ u) f (ξ,t)‖^2 :=
    band_norm_sq hK (bandJet_smooth hf (GPFilament.energyCoordinates ∘ u))
      (bandJet_support hs (GPFilament.energyCoordinates ∘ u)) t
  change Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k _ (slab T) (x,t)‖^2) ∧
    ∫ x, ‖iteratedFDerivWithin ℝ k _ (slab T) (x,t)‖^2 ≤ η
  rw [he]
  have hjet (x : ℝ³) := jet_of_extension hT (F := bandInverse K f) (bandInverse_smooth hK hf)
    (fun _ _ ↦ rfl) k (p := (x,t)) ⟨mem_univ _,ht⟩
  simp_rw [hjet]
  have hh (x : ℝ³) : ‖iteratedFDeriv ℝ k (bandInverse K f) (x,t)‖^2 ≤ L * ∑ u, Q u x := by
    simpa only [bandJet_eval hK hf,L,Q] using norm_spacetime_jet_sq (iteratedFDeriv ℝ k (bandInverse K f) (x,t))
  have hI : Integrable (fun x ↦ L * ∑ u, Q u x) :=
    (integrable_finsetSum Finset.univ fun u _ ↦ (hQ u).1).const_mul L
  have hC : Continuous (fun x ↦ iteratedFDeriv ℝ k (bandInverse K f) (x,t)) :=
    ((bandInverse_smooth hK hf).continuous_iteratedFDeriv (by simp)).comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨hIi,hIe⟩ := square_integral_comparison hC.aestronglyMeasurable hI hh
  refine ⟨hIi,hIe.trans ?_⟩
  have hterm (u : Fin k → Fin 3 ⊕ Unit) :
      (∫ x, Q u x) ≤ ∫ ξ, (R N).indicator (fun z ↦ 4 * D u z) ξ := by
    rw [(hQ u).2]
    have hi' := bandJet_smooth hf (GPFilament.energyCoordinates ∘ u)
    have hs' := bandJet_support hs (GPFilament.energyCoordinates ∘ u)
    have hcomp : HasCompactSupport (fun ξ ↦ bandJet k (GPFilament.energyCoordinates ∘ u) f (ξ,t)) :=
      HasCompactSupport.of_support_subset_isCompact hK (fun ξ hξ ↦
        Classical.not_not.mp (fun hn' ↦ hξ (hs' ξ hn' t)))
    have hcomp' : HasCompactSupport (fun ξ ↦ ‖bandJet k (GPFilament.energyCoordinates ∘ u) f (ξ,t)‖^2) :=
      hcomp.comp_left (g := fun z : ℂ ↦ ‖z‖^2) (by simp)
    have hh' : Integrable (fun ξ ↦ ‖bandJet k (GPFilament.energyCoordinates ∘ u) f (ξ,t)‖^2) :=
      ((hi'.continuous.comp (continuous_id.prodMk continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        hcomp'
    refine integral_mono hh' ((hi u).const_mul 4 |>.indicator (hR N)) (fun ξ ↦ ?_)
    rw [show f = (fun p ↦ b p.1 * g p) from rfl, bandJet_mul_frequency hg b]
    by_cases hξ : ξ ∈ R N
    · rw [indicator_of_mem hξ, norm_mul, mul_pow]
      have hbn : ‖b ξ‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [cutoff_norm_le n ξ,cutoff_norm_le m ξ])
      exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hbn 2).trans_eq (by norm_num))
        (hD u ξ t ht) (sq_nonneg _) (by norm_num)
    · rw [indicator_of_notMem hξ]
      have hh : ‖ξ‖ < (N:ℝ)+1 := lt_of_not_ge hξ
      have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
      have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
      simp [b, GPFilament.cutoff_one (n := n) (by linarith : ‖ξ‖ < (n:ℝ)+1),
        GPFilament.cutoff_one (n := m) (by linarith : ‖ξ‖ < (m:ℝ)+1)]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ (hQ u).1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hterm u) hL.le).trans ?_
  rw [← integral_finsetSum Finset.univ (fun u _ ↦ (hi u).const_mul 4 |>.indicator (hR N)), ← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))) hN.le
  change L * (∑ u, (R N).indicator (fun z ↦ 4*D u z) ξ) = (R N).indicator d ξ
  by_cases hh : ξ ∈ R N <;> simp [hh,d]

private theorem profile_cutoff (n : ℕ) (c : ℝ) (a : ℝ³ → ℂ) (g : P → ℂ) :
    profile c (fun ξ ↦ GPFilament.cutoff n ξ * a ξ) (cutAmplitude n g) =
      cutAmplitude n (profile c a g) := by
  funext p
  dsimp [profile, cutAmplitude]
  have h (s : ℝ) : Complex.exp (-(rate c p.1 * (s:ℂ))) * (GPFilament.cutoff n p.1 * g (p.1,s)) =
      GPFilament.cutoff n p.1 * (Complex.exp (-(rate c p.1 * (s:ℂ))) * g (p.1,s)) := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem free_of_spectral_majorants {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {a : ℝ³ → ℂ} {g : P → ℂ} (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (hai : Integrable a) (hgi : ∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ g (ξ,t)))
    (hdom : ∀ k (u : Fin k → P), ∃ D : ℝ³ → ℝ, Integrable D ∧
      ∀ ξ t, t ∈ Icc 0 T → ‖bandJet k u (profile c a g) (ξ,t)‖^2 ≤ D ξ) :
    ∃ W, IsSlabSobolev T W ∧ (∀ x, W x 0 = 𝓕⁻ a x) ∧
      IsSchrodingerSolution c T 0 0 (fun x t ↦ 𝓕⁻ (fun ξ ↦ g (ξ,t)) x) W := by
  let G := profile c a g
  let W (n : ℕ) := curry (bandInverse (bandSet n) (cutAmplitude n G))
  have hG := profile_smooth ha hg (c := c)
  have hcK (n : ℕ) : IsCompact (bandSet n) := isCompact_closedBall _ _
  have hW (n : ℕ) : IsSlabSobolev T (W n) := bandInverse_sobolev (hcK n) hT
    (cutAmplitude_smooth n hG) (cutAmplitude_support n G)
  obtain ⟨U,hU,hUj,hU₀⟩ := sobolev_scale hT hW (band_diff_cauchy hT hG hdom)
  refine ⟨U,hU, fun x ↦ ?_, ?_⟩
  · have hh (n : ℕ) : W n x 0 = 𝓕⁻ (fun ξ ↦ GPFilament.cutoff n ξ * a ξ) x := by
      change bandInverse (bandSet n) (cutAmplitude n G) (x,0) = _
      rw [bandInverse_eq (cutAmplitude_support n G)]
      have he : (fun ξ ↦ cutAmplitude n G (ξ,0)) = (fun ξ ↦ GPFilament.cutoff n ξ*a ξ) := by
        funext ξ
        dsimp [cutAmplitude,G]
        rw [profile_zero]
      rw [he]
    exact tendsto_nhds_unique (hU₀ x 0 ⟨le_rfl,hT.le⟩)
      ((fourier_cutoff_limit hai x).congr' (.of_forall fun n ↦ (hh n).symm))
  refine solution_of_slab_limit hT hW hU hUj (fun x t ht ↦ fourier_cutoff_limit (hgi t ht) x) (fun n ↦ ?_)
  have ha' : ContDiff ℝ ∞ (fun ξ ↦ GPFilament.cutoff n ξ * a ξ) := (GPFilament.cutoff_smooth n).mul ha
  have he := band_solves hc hT (hcK n) ha' (cutAmplitude_smooth n hg) (cutAmplitude_support n g)
  rw [profile_cutoff] at he
  exact he

end GPFilament.Schrodinger

end
