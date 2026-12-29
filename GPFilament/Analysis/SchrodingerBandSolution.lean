/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.FreeEnergy

/-! # Free Schrödinger evolution with compact Fourier support -/

@[expose] public section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology InnerProductSpace FourierTransform Laplacian

noncomputable section

namespace GPFilament.Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem bandSourceDir_space (i : Fin 3) (g : P → ℂ) :
    bandSourceDir (spaceDir i) g = fun p ↦ frequencyDirection (spaceBasis i) p.1 * g p := by
  funext p
  simp [bandSourceDir, spaceDir]

private theorem bandSourceDir_time (g : P → ℂ) :
    bandSourceDir timeDir g = fun p ↦ deriv (fun s ↦ g (p.1,s)) p.2 := by
  funext p
  simp [bandSourceDir, timeDir, frequencyDirection]

private theorem dir_bandInverse {T : ℝ} (hT : 0 < T) {K : Set ℝ³} (hK : IsCompact K)
    {g : P → ℂ} (hg : ContDiff ℝ ∞ g) (v : P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dir T v (curry (bandInverse K g)) x t = bandInverse K (bandSourceDir v g) (x,t) := by
  exact (dir_of_extension hT v (bandInverse_smooth hK hg) (fun _ _ ↦ rfl)
    (p := (x,t)) ⟨mem_univ _,ht⟩).trans (derivative_bandInverse hK hg (x,t) v)

private theorem sum_frequencyDirection_sq (ξ : ℝ³) :
    (∑ i, frequencyDirection (spaceBasis i) ξ ^ 2) = -(symbol ξ : ℂ) := by
  have he (i : Fin 3) : frequencyDirection (spaceBasis i) ξ ^ 2 =
      -((2*Real.pi)^2*⟪ξ,spaceBasis i⟫_ℝ^2 : ℝ) := by
    unfold frequencyDirection
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  simp_rw [he, ← Complex.ofReal_neg, ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.mul_sum,
    spaceBasis.sum_sq_inner_left]
  simp [symbol]

private theorem band_solves {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {K : Set ℝ³} (hK : IsCompact K)
    {a : ℝ³ → ℂ} {g : P → ℂ} (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (hgK : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) :
    IsSchrodingerSolution c T 0 0 (fun x t ↦ 𝓕⁻ (fun ξ ↦ g (ξ,t)) x)
      (curry (bandInverse K (profile c a g))) := by
  let G := profile c a g
  let W := curry (bandInverse K G)
  have hG := profile_smooth ha hg (c := c)
  have hW : ContDiffOn ℝ ∞ (uncurry W) (slab T) := (bandInverse_smooth hK hG).contDiffOn
  apply (free_iff_dir hT hW).mpr
  intro x t ht
  have hsecond (i : Fin 3) : dir T (spaceDir i) (dir T (spaceDir i) W) x t =
      bandInverse K (bandSourceDir (spaceDir i) (bandSourceDir (spaceDir i) G)) (x,t) := by
    have hh : EqOn (uncurry (dir T (spaceDir i) W)) (bandInverse K (bandSourceDir (spaceDir i) G)) (slab T) :=
      fun p hp ↦ dir_bandInverse hT hK hG (spaceDir i) p.1 hp.2
    exact (congrArg (fun L : P →L[ℝ] ℂ ↦ L (spaceDir i))
      (fderivWithin_congr hh (hh (x := (x,t)) ⟨mem_univ _,ht⟩))).trans
      (dir_bandInverse hT hK (bandSourceDir_smooth (spaceDir i) hG) (spaceDir i) x ht)
  rw [show dir T timeDir W x t = bandInverse K (bandSourceDir timeDir G) (x,t)
    from dir_bandInverse hT hK hG timeDir x ht]
  have hLap : (∑ i, dir T (spaceDir i) (dir T (spaceDir i) W) x t) =
      ∑ i, bandInverse K (fun p ↦ frequencyDirection (spaceBasis i) p.1 *
        (frequencyDirection (spaceBasis i) p.1 * G p)) (x,t) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hsecond i, bandSourceDir_space, bandSourceDir_space]
  rw [hLap, bandSourceDir_time]
  rw [← bandInverse_eq hgK x t]
  simp only [bandInverse]
  have hi {h : ℝ³ → ℂ} (hh : Continuous h) : IntegrableOn h K := hh.continuousOn.integrableOn_compact hK
  have hp : Continuous (phase x) := phase_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hg' (i : Fin 3) : Continuous (fun ξ ↦ frequencyDirection (spaceBasis i) ξ) :=
    (frequencyDirection_smooth (spaceBasis i)).continuous
  have iG : Continuous (fun ξ ↦ G (ξ,t)) := hG.continuous.comp (continuous_id.prodMk continuous_const)
  have idG : Continuous (fun ξ ↦ deriv (fun s ↦ G (ξ,s)) t) := by
    have he : (fun ξ ↦ bandSourceDir timeDir G (ξ,t)) = (fun ξ ↦ deriv (fun s ↦ G (ξ,s)) t) :=
      funext fun ξ ↦ congrFun (bandSourceDir_time G) (ξ,t)
    rw [← he]
    exact (bandSourceDir_smooth timeDir hG).continuous.comp (continuous_id.prodMk continuous_const)
  let u (i : Fin 3) (ξ : ℝ³) := phase x ξ * (frequencyDirection (spaceBasis i) ξ *
    (frequencyDirection (spaceBasis i) ξ * G (ξ,t)))
  have hu (i : Fin 3) : IntegrableOn (u i) K := hi (hp.mul ((hg' i).mul ((hg' i).mul iG)))
  have hz : IntegrableOn (fun ξ ↦ Complex.I * (c:ℂ) * (phase x ξ * deriv (fun s ↦ G (ξ,s)) t)) K :=
    hi ((hp.mul idG).const_mul _)
  change Complex.I * c * (∫ ξ in K, phase x ξ * deriv (fun s ↦ G (ξ,s)) t) +
    (∑ i, ∫ ξ in K, u i ξ) = _
  rw [← integral_const_mul, ← integral_finsetSum Finset.univ (fun i _ ↦ hu i),
    ← integral_add hz (integrable_finsetSum Finset.univ fun i _ ↦ hu i)]
  dsimp only [Pi.add_apply, u]
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  have hsum : (∑ i, phase x ξ * (frequencyDirection (spaceBasis i) ξ *
      (frequencyDirection (spaceBasis i) ξ * G (ξ,t)))) =
      phase x ξ * (-(symbol ξ : ℂ) * G (ξ,t)) := by
    rw [← sum_frequencyDirection_sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change Complex.I * c * (phase x ξ * deriv (fun s ↦ G (ξ,s)) t) + _ = phase x ξ * g (ξ,t)
  rw [hsum, (profile_hasDeriv hg.continuous ξ t (c := c) (a := a)).deriv]
  change Complex.I * c * (phase x ξ * (rate c ξ * G (ξ,t) + sourceFactor c * g (ξ,t))) +
    phase x ξ * (-(symbol ξ : ℂ) * G (ξ,t)) = phase x ξ * g (ξ,t)
  have hnc : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h₁ : Complex.I * c * rate c ξ = (symbol ξ : ℂ) := by
    unfold rate
    push_cast
    field_simp
    calc
      _ = -(Complex.I^2) * (symbol ξ:ℂ) := by ring
      _ = _ := by simp [Complex.I_sq]
  have h₂ : Complex.I * c * sourceFactor c = 1 := by
    unfold sourceFactor
    field_simp
    calc
      _ = -(Complex.I^2) := by ring
      _ = _ := by simp [Complex.I_sq]
  calc
    _ = phase x ξ * ((Complex.I*c*rate c ξ) * G (ξ,t) + (Complex.I*c*sourceFactor c) * g (ξ,t) -
        (symbol ξ:ℂ)*G (ξ,t)) := by ring
    _ = _ := by rw [h₁,h₂]; ring

/-- Free solutions for smooth data and forcing with compact Fourier support. -/
theorem free_schrodinger_band {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {K : Set ℝ³} (hK : IsCompact K)
    {a : ℝ³ → ℂ} {g : P → ℂ} (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (haK : ∀ ξ ∉ K, a ξ = 0) (hgK : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) :
    ∃ W, IsSlabSobolev T W ∧ (∀ x, W x 0 = 𝓕⁻ a x) ∧
      IsSchrodingerSolution c T 0 0 (fun x t ↦ 𝓕⁻ (fun ξ ↦ g (ξ,t)) x) W := by
  let G := profile c a g
  let W := curry (bandInverse K G)
  have hG := profile_smooth ha hg (c := c)
  have hGK := profile_support haK hgK (c := c)
  refine ⟨W,bandInverse_sobolev hK hT hG hGK, fun x ↦ ?_,band_solves hc hT hK ha hg hgK⟩
  change bandInverse K G (x,0) = _
  rw [bandInverse_eq hGK]
  have hh : (fun ξ ↦ G (ξ,0)) = a := funext (profile_zero c a g)
  rw [hh]

end GPFilament.Schrodinger

end
