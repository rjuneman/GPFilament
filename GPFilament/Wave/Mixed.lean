/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Global
public import GPFilament.Wave.Family
import all GPFilament.Wave.KirchhoffFormula

/-! # Wave estimates for mixed sources -/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped ContDiff

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)
local notation "σ" => Measure.toSphere (volume : Measure ℝ³)
local notation "𝕊²" => sphere (0 : ℝ³) 1

open Wave

private theorem kirchhoff_add_on {T : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (hG : ContDiffOn ℝ ∞ (uncurry G) (slab T)) :
    EqOn (uncurry (kirchhoff (F+G))) (uncurry (kirchhoff F) + uncurry (kirchhoff G)) (slab T) := by
  obtain ⟨F',hF',heF⟩ := exists_smooth_extension hT hF
  obtain ⟨G',hG',heG⟩ := exists_smooth_extension hT hG
  intro p hp
  have he (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : (F+G) x t = (F'+G') x t :=
    congrArg₂ (· + ·) (heF x t ht).symm (heG x t ht).symm
  change kirchhoff (F+G) p.1 p.2 = kirchhoff F p.1 p.2 + kirchhoff G p.1 p.2
  rw [kirchhoff_congr he p.1 hp.2,
    kirchhoff_congr (fun x t ht ↦ (heF x t ht).symm) p.1 hp.2,
    kirchhoff_congr (fun x t ht ↦ (heG x t ht).symm) p.1 hp.2]
  let K (H : ℝ³ → ℝ → ℝ) (r : ℝ) := waveKernel H p.1 r (p.2-r)
  have hc {H : ℝ³ → ℝ → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) : Continuous (K H) :=
    (waveKernel_smooth hH).continuous.comp (by fun_prop : Continuous (fun r : ℝ ↦ (p.1,r,p.2-r)))
  have hk (r : ℝ) : K (F'+G') r = K F' r + K G' r := by
    have hi {H : ℝ³ → ℝ → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) :
        Integrable (fun z : 𝕊² ↦ H (p.1 + r • (z:ℝ³)) (p.2-r)) σ :=
      (hH.continuous.comp (by fun_prop : Continuous (fun z : 𝕊² ↦ (p.1 + r • (z:ℝ³),p.2-r)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change r * (∫ z : 𝕊², F' (p.1+r•(z:ℝ³)) (p.2-r) + G' (p.1+r•(z:ℝ³)) (p.2-r) ∂σ) = _
    rw [integral_add (hi hF') (hi hG'),mul_add]
    rfl
  change -(4*Real.pi)⁻¹ * (∫ r in (0:ℝ)..p.2, K (F'+G') r) =
    -(4*Real.pi)⁻¹ * (∫ r in (0:ℝ)..p.2, K F' r) + -(4*Real.pi)⁻¹ * (∫ r in (0:ℝ)..p.2, K G' r)
  simp_rw [hk]
  rw [intervalIntegral.integral_add ((hc hF').intervalIntegrable _ _) ((hc hG').intervalIntegrable _ _),mul_add]

/-- Wave energy and pointwise bounds for the sum of cubic-decaying and Sobolev sources. -/
theorem mixed_wave (m : ℕ) : ∃ C : ℝ, ∀ {T A B : ℝ} {F G : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (uncurry F) (slab T) → ContDiffOn ℝ ∞ (uncurry G) (slab T) →
    HasCubicDecay T (m+3) A F → HasSobolevBound T (m+3) B G →
      (∀ k, 1 ≤ k → k ≤ m+1 → ∀ t ∈ Icc 0 T,
        Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff (F+G))) (slab T) (x,t)‖^2) ∧
        ∫ x, ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff (F+G))) (slab T) (x,t)‖^2 ≤
          (C * (√(1+T) * Real.log (2+T) * A + (1+T) * B))^2) ∧
      ∀ k, k+2 ≤ m → ∀ x, ∀ t ∈ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff (F+G))) (slab T) (x,t)‖ ≤
          C * (Real.log (2+T) * A + (1+T) * B) := by
  obtain ⟨D,hD⟩ := local_wave_energy m
  obtain ⟨E,hE⟩ := global_wave_energy m
  obtain ⟨H,hH⟩ := pointwise_wave (m+1)
  let L := Real.log 2
  let C := 2 + max D 0 / L + E^2 + |H| + |E|
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hD₀ : 0 ≤ max D 0 / L := by positivity
  have hC : 2 ≤ C := by
    dsimp [C]
    linarith [sq_nonneg E,abs_nonneg H,abs_nonneg E]
  refine ⟨C,fun {T A B F G} hT hF hG hdec hsob ↦ ?_⟩
  have hA : 0 ≤ A := by
    have hh := (norm_nonneg _).trans (hdec 0 (Nat.zero_le _) 0 0 ⟨le_rfl,hT.le⟩)
    simpa using hh
  have hB := hsob.1
  have hl : L ≤ Real.log (2+T) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hl₀ := hL.le.trans hl
  have hsum (k : ℕ) {p : ℝ³ × ℝ} (hp : p ∈ slab T) :
      iteratedFDerivWithin ℝ k (uncurry (kirchhoff (F+G))) (slab T) p =
        iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (slab T) p +
          iteratedFDerivWithin ℝ k (uncurry (kirchhoff G)) (slab T) p := by
    rw [iteratedFDerivWithin_congr (kirchhoff_add_on hT hF hG) hp k]
    have hF' := (kirchhoff_contDiffOn hT hF p hp).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
    have hG' := (kirchhoff_contDiffOn hT hG p hp).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
    exact iteratedFDerivWithin_add_apply hF' hG' (slab_uniqueDiff hT) hp
  constructor
  · intro k hk hm t ht
    obtain ⟨hiF,hbF⟩ := hD hT hF hdec k hk hm t ht
    obtain ⟨hiG,hbG⟩ := (hE hT hG hsob).1 k hk hm t ht
    let J (W : ℝ³ → ℝ → ℝ) (x : ℝ³) := iteratedFDerivWithin ℝ k (uncurry (kirchhoff W)) (slab T) (x,t)
    have hz (x : ℝ³) : ‖J (F+G) x‖^2 ≤ 2*(‖J F x‖^2+‖J G x‖^2) := by
      change ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff (F+G))) (slab T) (x,t)‖^2 ≤ _
      rw [hsum k (p := (x,t)) ⟨mem_univ _,ht⟩]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (J F x) (J G x)) 2).trans
        (by nlinarith only [sq_nonneg (‖J F x‖-‖J G x‖)])
    have hi := (hiF.add hiG).const_mul 2
    have hcJ : Continuous (fun x ↦ ‖J (F+G) x‖^2) := by
      apply Continuous.pow _ _
      apply Continuous.norm
      exact ((kirchhoff_contDiffOn (F := F+G) hT (hF.add hG)).continuousOn_iteratedFDerivWithin
        (by simp) (slab_uniqueDiff hT)).comp_continuous (continuous_id.prodMk continuous_const)
          (fun x ↦ ⟨mem_univ x,ht⟩)
    have hiJ : Integrable (fun x ↦ ‖J (F+G) x‖^2) := hi.mono' hcJ.aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg (‖J (F+G) x‖))).trans_le (hz x))
    refine ⟨hiJ,(integral_mono hiJ hi hz).trans ?_⟩
    rw [integral_const_mul,Pi.add_def,integral_add hiF hiG]
    let a := √(1+T)*Real.log (2+T)*A
    let b := (1+T)*B
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hDl : D ≤ (max D 0 / L) * Real.log (2+T) := by
      calc
        D ≤ max D 0 := le_max_left _ _
        _ = (max D 0 / L) * L := (div_mul_cancel₀ _ hL.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    have hFbound : D * (1+T)*Real.log (2+T)*A^2 ≤ (max D 0 / L)*a^2 := by
      dsimp [a]
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+T)]
      nlinarith only [mul_le_mul_of_nonneg_right hDl (show 0 ≤ (1+T)*Real.log (2+T)*A^2 by positivity)]
    calc
      _ ≤ 2*((max D 0 / L)*a^2+E^2*b^2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hbF.trans hFbound) (hbG.trans_eq (by dsimp [b]; ring))) (by norm_num)
      _ ≤ 2*(C*a^2+C*b^2) := by
        have hDC : max D 0 / L ≤ C := by
          dsimp [C]
          linarith [sq_nonneg E,abs_nonneg H,abs_nonneg E]
        have hEC : E^2 ≤ C := by
          dsimp [C]
          linarith [abs_nonneg H,abs_nonneg E]
        gcongr
      _ ≤ (C*(a+b))^2 := by
        have h1 := mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ C*(a^2+b^2) by positivity)
        have h2 : 0 ≤ C^2*a*b := by positivity
        nlinarith only [h1,h2]
  · intro k hk x t ht
    have hbF := hH hT hF hdec k (by omega) x t ht
    have hx : (√(1+‖x‖^2))⁻¹ ≤ 1 := by
      have hh := one_le_bracket x
      exact inv_le_one_of_one_le₀ hh
    have h₁ : H * Real.log (2+T)*A*(√(1+‖x‖^2))⁻¹ ≤ C*(Real.log (2+T)*A) := by
      calc
        _ ≤ |H| * Real.log (2+T)*A*(√(1+‖x‖^2))⁻¹ := by gcongr; exact le_abs_self _
        _ ≤ |H| * (Real.log (2+T)*A) := (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [sq_nonneg E,abs_nonneg E]) (by positivity)
    have h₂ : E*(1+T)*B ≤ C*((1+T)*B) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self E).trans (by dsimp [C]; linarith [sq_nonneg E,abs_nonneg H])) (by positivity)
    rw [hsum k (p := (x,t)) ⟨mem_univ _,ht⟩,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hbF.trans h₁) (((hE hT hG hsob).2 k hk x t ht).trans h₂))

end GPFilament

end
