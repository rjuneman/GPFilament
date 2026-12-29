/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleTensor
import all GPFilament.Wave.DipoleHigher
import all GPFilament.Wave.DipoleTensor
import all GPFilament.Wave.DipoleSignal
import all GPFilament.Wave.DipoleJets
import all GPFilament.Wave.DipoleBalance
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.Global
import all GPFilament.Wave.KirchhoffFormula

/-! # Wave estimates for dipole sources -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament

open Wave SobolevEmbedding

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem decaying_jet_pointwise {f : P → ℝ} (hf : ContDiff ℝ ∞ f)
    {T M : ℝ} (hM : 0 ≤ M) {k : ℕ} (hdec : JetBound (slab T) (k+2)
      (fun p ↦ M*decayWeight 2 p.1) f)
    (K : ℝ) (hK : 0 ≤ K)
    (hemb : ∀ {g : ℝ³ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ x,
      |g x| ≤ K * (√(∫ y, ‖fderiv ℝ g y‖^2) + √(∫ y, ‖iteratedFDeriv ℝ 2 g y‖^2)))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    ‖iteratedFDeriv ℝ k f (x,t)‖ ≤ 2*K*max
      (√(∫ y : ℝ³, ‖iteratedFDeriv ℝ (k+1) f (y,t)‖^2))
      (√(∫ y : ℝ³, ‖iteratedFDeriv ℝ (k+2) f (y,t)‖^2)) := by
  let R (n : ℕ) := (n:ℝ)+1
  let g (n : ℕ) := spatialCutoff (R n) * f
  have hR (n : ℕ) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := (spatialCutoff_smooth _).mul hf
  have hs (n : ℕ) : ConeSupport (2*R n) (g n) := by
    intro p hp
    change spatialCutoff (R n) p * f p = 0
    rw [spatialCutoff_zero (zero_lt_one.trans_le (hR n)) (by linarith [abs_nonneg p.2]),zero_mul]
  have hsame (l : ℕ) (y : ℝ³) :
      ∀ᶠ n in atTop, iteratedFDeriv ℝ l (g n) (y,t) = iteratedFDeriv ℝ l f (y,t) := by
    obtain ⟨N,hN⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : ‖y‖ < R n := by
      have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
      dsimp [R]
      linarith
    have he : g n =ᶠ[𝓝 (y,t)] f := by
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hh] with p hp
      change spatialCutoff (R n) p * f p = f p
      rw [spatialCutoff_one (zero_lt_one.trans_le (hR n)) hp,one_mul]
    exact (he.iteratedFDeriv (𝕜 := ℝ) l).eq_of_nhds
  obtain ⟨D,hD,hDb⟩ := cutoff_bound (k+2)
  have hDD : 0 ≤ D := zero_le_one.trans hD
  have hprod (n : ℕ) : JetBound (slab T) (k+2)
      (fun p ↦ (2:ℝ)^(k+2)*(D*(M*decayWeight 2 p.1))) (g n) :=
    JetBound.mul (spatialCutoff_smooth _) hf (fun _ _ ↦ hDD) (fun p _ ↦ mul_nonneg hM (decayWeight_pos _ _).le)
      (fun l hl p _ ↦ hDb (R n) (hR n) l hl p) hdec
  let B (n l : ℕ) := √(∫ y : ℝ³, ‖iteratedFDeriv ℝ l (g n) (y,t)‖^2)
  let B₀ (l : ℕ) := √(∫ y : ℝ³, ‖iteratedFDeriv ℝ l f (y,t)‖^2)
  have hInt (n l : ℕ) (hl : l ≤ k+2) : Integrable (fun y : ℝ³ ↦ ‖iteratedFDeriv ℝ l (g n) (y,t)‖^2) := by
    have hc : Continuous (fun y : ℝ³ ↦ ‖iteratedFDeriv ℝ l (g n) (y,t)‖^2) :=
      (((hg n).continuous_iteratedFDeriv (by simp)).comp (continuous_id.prodMk continuous_const)).norm.pow _
    refine (decayWeight_sq_integrable.const_mul (((2:ℝ)^(k+2)*D*M)^2)).mono' hc.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hprod n l hl (y,t) ⟨mem_univ _,ht⟩).trans_eq (by ring)) _
  have hlim (l : ℕ) (hl : l ≤ k+2) : Tendsto (B · l) atTop (𝓝 (B₀ l)) := by
    apply (Real.continuous_sqrt.tendsto _).comp
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun y : ℝ³ ↦
      ((2:ℝ)^(k+2)*D*M)^2*decayWeight 2 y^2)
    · exact .of_forall fun n ↦ (hInt n l hl).aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hprod n l hl (y,t) ⟨mem_univ _,ht⟩).trans_eq (by ring)) _
    · exact decayWeight_sq_integrable.const_mul _
    · refine .of_forall fun y ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hsame l y] with n hn
      rw [hn]
  have hpoint (n : ℕ) :
      ‖iteratedFDeriv ℝ k (g n) (x,t)‖ ≤ 2*K*max (B n (k+1)) (B n (k+2)) := by
    apply compact_pointwise (hg n) (hs n) ((Real.sqrt_nonneg _).trans (le_max_left (B n (k+1)) (B n (k+2)))) K hK hemb t
    intro l hl
    have h : l = k+1 ∨ l = k+2 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hl
    refine ⟨hInt n l (by omega),?_⟩
    rw [← Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
    change (B n l)^2 ≤ _
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
      rcases h with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _) _
  have htend := (hlim (k+1) (by omega)).max (hlim (k+2) (by omega))
  apply ge_of_tendsto (htend.const_mul (2*K))
  filter_upwards [hsame k x] with n hn
  simpa only [hn] using hpoint n

/-- A dipole source with a bounded smooth time coefficient has square-root wave energy growth. -/
theorem dipole_wave {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (j : Fin 3)
    (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ c (Icc 0 T) → (∀ b ≤ m+1, ∀ t ∈ Icc 0 T, |iteratedDerivWithin b c (Icc 0 T) t| ≤ A) →
      let ψ := kirchhoff fun x t ↦ c t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)
      (∀ k, 1 ≤ k → k ≤ m+1 → ∀ t ∈ Icc 0 T,
        Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry ψ) (slab T) (x,t)‖^2) ∧
        ∫ x, ‖iteratedFDerivWithin ℝ k (uncurry ψ) (slab T) (x,t)‖^2 ≤ (C*√(1+T)*A)^2) ∧
      ∀ k, k+2 ≤ m → ∀ x, ∀ t ∈ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k (uncurry ψ) (slab T) (x,t)‖ ≤ C*√(1+T)*A := by
  obtain ⟨D,hD,hbound⟩ := potentialWave_tensor_energy hη hs j m
  obtain ⟨K₀,hK₀⟩ := sup_le_energy
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hemb {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) (hs' : HasCompactSupport g) (x : ℝ³) :=
    (hK₀ hg hs' x).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (by positivity))
  let C := (1+2*K)*D
  have hDC : D ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hK hD]
  refine ⟨C,fun {T A c} hT hc hAc ↦ ?_⟩
  let F (x : ℝ³) (t : ℝ) := c t
  have hF : ContDiffOn ℝ ∞ (uncurry F) (slab T) :=
    hc.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  obtain ⟨G,hG,he⟩ := exists_smooth_extension hT hF
  let d := G 0
  have hd : ContDiff ℝ ∞ d := hG.comp (contDiff_const.prodMk contDiff_id)
  have hdc : EqOn d c (Icc 0 T) := fun t ht ↦ he 0 t ht
  have hAd (b : ℕ) (hb : b ≤ m+1) (t : ℝ) (ht : t ∈ Icc 0 T) : |iteratedDeriv b d t| ≤ A := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
      ((hd.of_le (by simp : (b : ℕ∞ω) ≤ ∞)).contDiffAt) ht,
      iteratedDerivWithin_congr (n := b) hdc ht]
    exact hAc b hb t ht
  let W := potentialWave (densityDir η j) d
  have hW := potentialWave_smooth (densityDir_smooth hη j) (densityDir_compact hs j) hd
  let ψ := kirchhoff fun x t ↦ c t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)
  have heψ : EqOn (uncurry ψ) W (slab T) := by
    intro p hp
    change ψ p.1 p.2 = kirchhoff (fun x t ↦ d t*newtonPotential (densityDir η j) x) p.1 p.2
    exact kirchhoff_congr
      (F := fun x t ↦ c t*fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1))
      (G := fun x t ↦ d t*newtonPotential (densityDir η j) x)
      (fun x t ht ↦ by rw [← hdc ht,(potential_smooth_deriv hη hs).2]; rfl) p.1 hp.2
  have hjet (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
      iteratedFDerivWithin ℝ k (uncurry ψ) (slab T) (x,t) = iteratedFDeriv ℝ k W (x,t) :=
    slab_jet_eq hT hW heψ k ⟨mem_univ _,ht⟩
  have hA := (abs_nonneg _).trans (hAd 0 (Nat.zero_le _) 0 ⟨le_rfl,hT.le⟩)
  have hb (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m+1) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hbound hT hd (fun l hl ↦ hAd l (by omega)) k hk hm t ht
  change (∀ k, 1 ≤ k → k ≤ m+1 → ∀ t ∈ Icc 0 T, L2Bound
    (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry ψ) (slab T) (x,t)‖) (C*√(1+T)*A)) ∧ _
  constructor
  · intro k hk hm t ht
    simp_rw [hjet k _ ht]
    exact (hb k hk hm t ht).mono (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (Real.sqrt_nonneg _)) hA)
  · intro k hk x t ht
    obtain ⟨M,hM,hdec⟩ := potentialWave_decay (densityDir_smooth hη j) (densityDir_compact hs j) hd
      hT (k+2) 2 (Or.inr ⟨rfl,integral_direction_zero hη hs _⟩)
    rw [hjet k x ht]
    refine (decaying_jet_pointwise hW hM hdec K hK hemb ht x).trans ?_
    have hb' (l : ℕ) (hl : l = k+1 ∨ l = k+2) :
        √(∫ y : ℝ³, ‖iteratedFDeriv ℝ l W (y,t)‖^2) ≤ D*√(1+T)*A :=
      (Real.sqrt_le_sqrt (hb l (by omega) (by omega) t ht).2).trans_eq (Real.sqrt_sq (by positivity))
    refine (mul_le_mul_of_nonneg_left (max_le (hb' _ (Or.inl rfl)) (hb' _ (Or.inr rfl))) (by positivity)).trans ?_
    dsimp [C]
    nlinarith only [show 0 ≤ D*√(1+T)*A by positivity]

end GPFilament

end
