/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeSeparable
import GPFilament.Approximation.InnerFieldSmooth

/-! # Slow mixed jets of the first matching correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus InnerField LeadingProfile WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem separable_smooth {T : ℝ} {D : Set ℝ²} {a : ℝ → ℝ → ℝ} {f : ℝ² → ℂ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (uSet (Icc 0 T))) (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (uncurry (fun p y ↦ a p.1 p.2 • f y)) (uSet (Icc 0 T) ×ˢ D) :=
  (ha.comp (s := uSet (Icc 0 T) ×ˢ D) contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)).smul
    (hf.comp (s := uSet (Icc 0 T) ×ˢ D) contDiff_snd.contDiffOn (fun _ hp ↦ hp.2))

private theorem sum_pair_bound {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D) {i k q : ℕ}
    {f g : (ℝ × ℝ) → ℝ² → ℂ} {A B : ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T) ×ˢ D))
    (h₁ : ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤ A)
    (h₂ : ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ ≤ B) :
    ‖tubeJet T (fun s y t ↦ f (s,t) y + g (s,t) y) i k q s y t‖ ≤ A + B := by
  rw [tubeJet_add hT hD hf hg ht hy]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

set_option maxHeartbeats 1100000 in
set_option maxSynthPendingDepth 4 in
theorem first_correction_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∃ P : ℕ, ∀ {T ε R R₁ A : ℝ} {k b : ℝ → ℝ → ℝ²},
      0 < T → 0 < ε → 1 ≤ |Real.log ε| → 24 ≤ R → R ≤ R₁ → 0 ≤ A →
      TimeJets T univ 3 k A A A →
      TimeJets T univ 3 b (A*|Real.log ε|) (A*|Real.log ε|) (A*|Real.log ε|) →
      let f (s : ℝ) (y : ℝ²) (t : ℝ) :=
        correctionFromFrame hw ε R R₁ (uncurry k) (uncurry b) (s,t) y
      (∀ i j q, i+j ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², ‖y‖ < 9 →
        ‖tubeJet T f i j q s y t‖ ≤ B*A*ε*|Real.log ε|) ∧
      ∀ i j q, i+j ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 2 < ‖y‖ → ‖y‖ < R →
        ‖tubeJet T (fun s y t ↦ f s y t / GLSolvability.vortex w y) i j q s y t‖ ≤
          B*A*ε*profileWeight R₁ P y * ‖y‖^(-(i:ℝ)) := by
  obtain ⟨B,hB,hCore⟩ := cut_first_profile_core hw 3
  obtain ⟨C,hC,P,hTail⟩ := first_profile_tail hw 3
  have hb (i : Fin 2) : ContDiff ℝ ∞ (fun y ↦ -coreBasis w i y) := by
    exact (core_slice_smooth hw (EuclideanSpace.single i 1)).neg
  choose D hD hBound using fun i : Fin 2 ↦ compact_model_bound (V := (univ : Set ℝ²))
    (T := closedBall 0 9) isOpen_univ (isCompact_closedBall (0 : ℝ²) 9) (subset_univ _)
    (hb i).contDiffOn 3
  let H := 2*(B + C + D 0 + D 1)
  have hD₀ := hD 0
  have hD₁ := hD 1
  refine ⟨H,by dsimp [H]; positivity,P,?_⟩
  intro T ε R R₁ A k b hT hε hlog hR hRR₁ hA hk hb' f
  let a (i : Fin 2) (s t : ℝ) := ε * k s t i
  let d (i : Fin 2) (s t : ℝ) := ε * b s t i
  have hProj (i : Fin 2) : ‖ε • EuclideanSpace.proj i (𝕜 := ℝ)‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le (fun x ↦ ?_)
    change ‖ε * x i‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) hε.le
  have ha (i : Fin 2) : TimeJets T univ 3 (a i) (ε*A) (ε*A) (ε*A) :=
    (hk.map hT uniqueDiffOn_univ (ε • EuclideanSpace.proj i)).mono
      (mul_le_mul_of_nonneg_right (hProj i) hA) (mul_le_mul_of_nonneg_right (hProj i) hA)
      (mul_le_mul_of_nonneg_right (hProj i) hA)
  have hd (i : Fin 2) : TimeJets T univ 3 (d i)
      (ε*(A*|Real.log ε|)) (ε*(A*|Real.log ε|)) (ε*(A*|Real.log ε|)) :=
    (hb'.map hT uniqueDiffOn_univ (ε • EuclideanSpace.proj i)).mono
      (mul_le_mul_of_nonneg_right (hProj i) (by positivity))
      (mul_le_mul_of_nonneg_right (hProj i) (by positivity))
      (mul_le_mul_of_nonneg_right (hProj i) (by positivity))
  let p (i : Fin 2) (y : ℝ²) := matchingCutoff (R/2) y • firstProfile hw R₁ i y
  let r (i : Fin 2) (y : ℝ²) := -coreBasis w i y
  have hp (i : Fin 2) : ContDiff ℝ ∞ (p i) := by
    obtain ⟨_,h,_⟩ := firstProfile_spec hw (by linarith : 8 ≤ R₁) i
    exact (Matching.cutoff_smooth _).smul h.1
  have split (p₀ : ℝ × ℝ) (y : ℝ²) : f p₀.1 y p₀.2 =
      (a 0 p₀.1 p₀.2 • p 0 y + a 1 p₀.1 p₀.2 • p 1 y) +
      (matchingCutoff (R/2) y • (d 0 p₀.1 p₀.2 • r 0 y + d 1 p₀.1 p₀.2 • r 1 y)) := by
    unfold f correctionFromFrame
    rw [firstCorrection_sum,Fin.sum_univ_two,Fin.sum_univ_two]
    simp only [p,r,a,d,uncurry,Complex.real_smul,Complex.ofReal_mul]
    ring
  refine ⟨?_,?_⟩
  · intro i j q hij hq s t ht y hy
    let V := ball (0 : ℝ²) 9
    have hyV : y ∈ V := mem_ball_zero_iff.mpr hy
    let ff (l : Fin 2) (v : ℝ × ℝ) (z : ℝ²) := a l v.1 v.2 • p l z
    let gg (l : Fin 2) (v : ℝ × ℝ) (z : ℝ²) := d l v.1 v.2 • r l z
    have hs (l : Fin 2) := separable_smooth (D := V) (ha l).smooth (hp l).contDiffOn
    have hs' (l : Fin 2) := separable_smooth (D := V) (hd l).smooth (hb l).contDiffOn
    have he : EqOn (uncurry (fun p y ↦ f p.1 y p.2))
        (uncurry (fun p y ↦ (ff 0 p y + ff 1 p y) + (gg 0 p y + gg 1 p y)))
        (uSet (Icc 0 T) ×ˢ V) := by
      intro z hz
      have hh := mem_ball_zero_iff.mp hz.2
      change f z.1.1 z.2 z.1.2 = _
      rw [split,Matching.cutoff_one (by linarith : 0 < R/2) (by linarith : ‖z.2‖ ≤ 7/8*(R/2)),one_smul]
      rfl
    have h₁ (l : Fin 2) : ‖tubeJet T (fun s y t ↦ ff l (s,t) y) i j q s y t‖ ≤ ε*A*B := by
      rw [tubeJet_separable hT ht isOpen_ball (ha l).smooth (hp l).contDiffOn hyV]
      have h := timeJets_mixed_bound (ha l) (by omega : j ≤ 3) hq ht s
      simp only [ite_self,Real.norm_eq_abs] at h
      exact mul_le_mul h (hCore hR hRR₁ l i (by omega) y hy) (norm_nonneg _) (by positivity)
    have h₂ (l : Fin 2) :
        ‖tubeJet T (fun s y t ↦ gg l (s,t) y) i j q s y t‖ ≤ ε*(A*|Real.log ε|)*D l := by
      rw [tubeJet_separable hT ht isOpen_ball (hd l).smooth (hb l).contDiffOn hyV]
      have h := timeJets_mixed_bound (hd l) (by omega : j ≤ 3) hq ht s
      simp only [ite_self,Real.norm_eq_abs] at h
      have hh := hBound l i (by omega) y (mem_closedBall_zero_iff.mpr hy.le)
      rw [iteratedFDerivWithin_univ] at hh
      exact mul_le_mul h hh (norm_nonneg _) (by positivity)
    have H₁ := sum_pair_bound hT ht isOpen_ball hyV (hs 0) (hs 1) (h₁ 0) (h₁ 1)
    have H₂ := sum_pair_bound hT ht isOpen_ball hyV (hs' 0) (hs' 1) (h₂ 0) (h₂ 1)
    rw [tubeJet_eqOn ht isOpen_ball hyV he]
    have hF : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ ff 0 p y + ff 1 p y)) (uSet (Icc 0 T) ×ˢ V) :=
      (hs 0).add (hs 1)
    have hG : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ gg 0 p y + gg 1 p y)) (uSet (Icc 0 T) ×ˢ V) :=
      (hs' 0).add (hs' 1)
    refine (sum_pair_bound hT ht isOpen_ball hyV hF hG H₁ H₂).trans ?_
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ε*A*B by positivity)
    have hh' : 0 ≤ ε*A*C*|Real.log ε| := by positivity
    have hD₀' : 0 ≤ ε*A*D 0*|Real.log ε| := by positivity
    have hD₁' : 0 ≤ ε*A*D 1*|Real.log ε| := by positivity
    dsimp only [H]
    nlinarith only [hh,hh',hD₀',hD₁']
  · intro i j q hij hq s t ht y hy₂ hyR
    let U : Set ℝ² := {z | 2 < ‖z‖ ∧ ‖z‖ < R}
    let V := profileAnnulus R
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hyU : y ∈ U := ⟨hy₂,hyR⟩
    have hp' (l : Fin 2) := hTail (show 20 ≤ R by linarith) hRR₁ l
    let g (l : Fin 2) (z : ℝ²) := matchingCutoff (R/2) z •
      (firstProfile hw R₁ l z / GLSolvability.vortex w z)
    have hgs (l : Fin 2) : ContDiffOn ℝ ∞ (g l) U := by
      exact (smooth_section_left (hp' l).smooth (mem_univ (0 : ℝ))).mono
        (fun _ hz ↦ ⟨(by norm_num : (1:ℝ)<2).trans hz.1,hz.2⟩)
    let ff (l : Fin 2) (v : ℝ × ℝ) (z : ℝ²) := a l v.1 v.2 • g l z
    have hs (l : Fin 2) := separable_smooth (ha l).smooth (hgs l)
    have he : EqOn (uncurry (fun p y ↦ f p.1 y p.2 / GLSolvability.vortex w y))
        (uncurry (fun p y ↦ ff 0 p y + ff 1 p y)) (uSet (Icc 0 T) ×ˢ U) := by
      intro z hz
      have e (l : Fin 2) : r l z.2 = 0 := by
        dsimp only [r]
        rw [coreBasis_eq, coreBasisPhase_zero _ hz.2.1.le]
        simp
      change f z.1.1 z.2 z.1.2 / GLSolvability.vortex w z.2 = ff 0 z.1 z.2 + ff 1 z.1 z.2
      rw [split, e 0, e 1]
      simp only [smul_zero,add_zero,ff,g,p,Complex.real_smul,add_div]
      ring
    have h₁ (l : Fin 2) : ‖tubeJet T (fun s y t ↦ ff l (s,t) y) i j q s y t‖ ≤
        (ε*A)*(C*profileWeight R₁ P y * ‖y‖^(-(i:ℝ))) := by
      rw [tubeJet_separable hT ht hU (ha l).smooth (hgs l) hyU]
      have h := timeJets_mixed_bound (ha l) (by omega : j ≤ 3) hq ht s
      simp only [ite_self, Real.norm_eq_abs] at h
      have hyV : y ∈ V := ⟨by linarith,hyR⟩
      have hpW := static_envelope_bound (profileAnnulus_open R) (hp' l) (show i ≤ 3 by omega) hyV
      refine mul_le_mul h (hpW.trans ?_) (norm_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (profileWeight_nonneg (by linarith) P hyV.1.le))
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (le_add_of_nonneg_left zero_le_one)
        (neg_nonpos.mpr (Nat.cast_nonneg _))
    rw [tubeJet_eqOn ht hU hyU he]
    refine (sum_pair_bound hT ht hU hyU (hs 0) (hs 1) (h₁ 0) (h₁ 1)).trans ?_
    have hpW := profileWeight_nonneg (by linarith : 1 ≤ R₁) P (by linarith : 1 ≤ ‖y‖)
    have B₁ : 2*C ≤ H := by dsimp only [H]; linarith
    calc
      _ = (2*C)*A*ε*profileWeight R₁ P y * ‖y‖^(-(i:ℝ)) := by ring
      _ ≤ _ := by gcongr

end GPFilament.TerminalTube
