/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeCoreField
public import GPFilament.Linear.TerminalTubeProfileCore
public import GPFilament.Linear.TerminalTubeBatchRatios
import GPFilament.Approximation.StageResidualSymbols

/-! # Spatial core jets of the seed, first profile, and radiative correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate ContinuousLinearMap InnerField LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "D₉" => ball (0 : ℝ²) 9
local notation "U" => Set.prod (univ : Set ℝ) D₉

private theorem extend_axial_timeJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A₀ A₁ A₂ : ℝ} {a : ℝ → ℝ → E} {n : ℕ} (h : TimeJets T univ n a A₀ A₁ A₂) :
    TimeJets T U n (fun p t ↦ a p.1 t) A₀ A₁ A₂ := by
  let L : (ℝ × ℝ²) →L[ℝ] ℝ := fst ℝ ℝ ℝ²
  let W (p : (ℝ × ℝ²) × ℝ) := (p.1.1,p.2)
  have hW : ContDiff ℝ ∞ W := by unfold W; fun_prop
  have hh {f : ℝ → E} {B : ℝ} (h : JetBound n univ f B) :
      JetBound n U (fun p ↦ f p.1) B :=
    h.affine L.toContinuousAffineMap uniqueDiffOn_univ
      (uniqueDiffOn_univ.prod isOpen_ball.uniqueDiffOn) (fun _ _ ↦ mem_univ _) (norm_fst_le ..)
  exact ⟨h.smooth.comp hW.contDiffOn (fun p hp ↦ ⟨hp.1.1,hp.2⟩),
    fun t ht ↦ hh (h.value t ht),fun t ht ↦ hh (h.rate t ht),fun t ht ↦ hh (h.accel t ht)⟩

private theorem fixed_core_jets {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ≤ 3, ∀ y : ℝ², ‖y‖ < 9 → ‖iteratedFDeriv ℝ i f y‖ ≤ B) :
    JetBound 3 U (fun p ↦ f p.2) B := by
  let L : (ℝ × ℝ²) →L[ℝ] ℝ² := snd ℝ ℝ ℝ²
  have H : JetBound 3 D₉ f B := by
    refine ⟨hB,hf.contDiffOn,?_⟩
    intro i hi y hy
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy]
    exact h i hi y (mem_ball_zero_iff.mp hy)
  exact H.affine L.toContinuousAffineMap isOpen_ball.uniqueDiffOn
    (uniqueDiffOn_univ.prod isOpen_ball.uniqueDiffOn) (fun _ hp ↦ hp.2) (norm_snd_le ..)

set_option maxHeartbeats 1300000 in
set_option maxSynthPendingDepth 4 in
theorem first_core_timeJets {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ {T ε R R₁ A : ℝ} {k b : ℝ → ℝ → ℝ²},
      0 < T → 0 < ε → 1 ≤ |Real.log ε| → 24 ≤ R → R ≤ R₁ → 0 ≤ A →
      TimeJets T univ 3 k A A A →
      TimeJets T univ 3 b (A*|Real.log ε|) (A*|Real.log ε|) (A*|Real.log ε|) →
      let f (p : ℝ × ℝ²) (t : ℝ) := correctionFromFrame hw ε R R₁ (uncurry k) (uncurry b) (p.1,t) p.2
      TimeJets T U 3 f (B*A*ε*|Real.log ε|) (B*A*ε*|Real.log ε|) (B*A*ε*|Real.log ε|) := by
  obtain ⟨C,hC,hCore⟩ := cut_first_profile_core hw 3
  have hb (i : Fin 2) : ContDiff ℝ ∞ (fun y ↦ -coreBasis w i y) :=
    (core_slice_smooth hw (EuclideanSpace.single i 1)).neg
  choose D hD hDjet using fun i : Fin 2 ↦ core_normal_jet (hb i) 3
  let B := 8*(2*C+D 0+D 1)
  have hD₀ := hD 0
  have hD₁ := hD 1
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro T ε R R₁ A k b hT hε hlog hR hRR₁ hA hk hb' f
  let a (i : Fin 2) (s t : ℝ) := (ε * k s t i : ℝ)
  let d (i : Fin 2) (s t : ℝ) := (ε * b s t i : ℝ)
  let L (i : Fin 2) := Complex.ofRealCLM.comp (ε • EuclideanSpace.proj i)
  have hL (i : Fin 2) : ‖L i‖ ≤ ε := by
    refine (L i).opNorm_le_bound hε.le (fun x ↦ ?_)
    change ‖((ε * x i : ℝ) : ℂ)‖ ≤ ε * ‖x‖
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) hε.le
  let P (i : Fin 2) (y : ℝ²) := matchingCutoff (R/2) y • firstProfile hw R₁ i y
  let Q (i : Fin 2) (y : ℝ²) := -coreBasis w i y
  have hP (i : Fin 2) : JetBound 3 U (fun p ↦ P i p.2) C := by
    obtain ⟨_,hf,_⟩ := firstProfile_spec hw (by linarith : 8 ≤ R₁) i
    exact fixed_core_jets ((Matching.cutoff_smooth _).smul hf.1) hC (hCore hR hRR₁ i)
  have hU := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod
    (show IsOpen D₉ from isOpen_ball).uniqueDiffOn
  have ha (i : Fin 2) : TimeJets T U 3 (fun p t ↦ ((a i p.1 t : ℝ) : ℂ))
      (ε*A) (ε*A) (ε*A) :=
    extend_axial_timeJets ((hk.map hT uniqueDiffOn_univ (L i)).mono
      (mul_le_mul_of_nonneg_right (hL i) hA) (mul_le_mul_of_nonneg_right (hL i) hA)
      (mul_le_mul_of_nonneg_right (hL i) hA))
  have hd (i : Fin 2) : TimeJets T U 3 (fun p t ↦ ((d i p.1 t : ℝ) : ℂ))
      (ε*(A*|Real.log ε|)) (ε*(A*|Real.log ε|)) (ε*(A*|Real.log ε|)) :=
    extend_axial_timeJets ((hb'.map hT uniqueDiffOn_univ (L i)).mono
      (mul_le_mul_of_nonneg_right (hL i) (by positivity))
      (mul_le_mul_of_nonneg_right (hL i) (by positivity))
      (mul_le_mul_of_nonneg_right (hL i) (by positivity)))
  have F (i : Fin 2) : TimeJets T U 3 (fun p t ↦ (a i p.1 t : ℂ)*P i p.2)
      (8*(ε*A)*C) (8*(ε*A)*C) (8*(ε*A)*C) := by
    simpa only [zero_mul,mul_zero,add_zero,show (2:ℝ)^3 = 8 by norm_num,mul_assoc]
      using (ha i).mul (TimeJets.const_time (hP i)) hT hU
  have G (i : Fin 2) : TimeJets T U 3 (fun p t ↦ (d i p.1 t : ℂ)*Q i p.2)
      (8*(ε*(A*|Real.log ε|))*D i) (8*(ε*(A*|Real.log ε|))*D i) (8*(ε*(A*|Real.log ε|))*D i) := by
    simpa only [zero_mul,mul_zero,add_zero,show (2:ℝ)^3 = 8 by norm_num,mul_assoc]
      using (hd i).mul (TimeJets.const_time (hDjet i)) hT hU
  have H := ((F 0).add (F 1) hT hU).add ((G 0).add (G 1) hT hU) hT hU
  have hbnd : (8*(ε*A)*C+8*(ε*A)*C)+
      (8*(ε*(A*|Real.log ε|))*D 0+8*(ε*(A*|Real.log ε|))*D 1) ≤ B*A*ε*|Real.log ε| := by
    dsimp only [B]
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16*ε*A*C by positivity)
    nlinarith only [h]
  refine (H.mono hbnd hbnd hbnd).congr ?_
  intro p hp
  have hy := mem_ball_zero_iff.mp hp.1.2
  have hmatch := Matching.cutoff_one (show 0 < R/2 by linarith) (show ‖p.1.2‖ ≤ 7/8*(R/2) by linarith)
  change f p.1 p.2 = ((a 0 p.1.1 p.2 : ℂ)*P 0 p.1.2+(a 1 p.1.1 p.2 : ℂ)*P 1 p.1.2) +
    ((d 0 p.1.1 p.2 : ℂ)*Q 0 p.1.2+(d 1 p.1.1 p.2 : ℂ)*Q 1 p.1.2)
  unfold f correctionFromFrame P
  rw [hmatch,firstCorrection_sum,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [one_smul,Complex.ofReal_one,one_mul,a,d,Q,uncurry,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem core_symbol_timeJets {T T' c A : ℝ} {f : (ℝ × ℝ) → ℝ² → ℂ} (hT : 0 < T)
    (hT' : 0 < T') (hc : 0 < c) (hcT : c*T' = T) (hA : 0 ≤ A)
    (hf : IsSymbol 5 A 0 (uSet (Icc 0 T')) D₉ f) :
    TimeJets T U 3 (fun p t ↦ f (p.1,t/c) p.2) A (c⁻¹*A) (c⁻¹^2*A) := by
  have hfJ := StageResidual.symbol_jet (by norm_num : (0:ℝ) ≤ 0) hA
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT')) isOpen_ball hf
  have hR := timeOp_jet hT' isOpen_ball hfJ
  have hRR := timeOp_jet hT' isOpen_ball hR
  have H := rescaled_spatial_timeJets (a := 1) hT hT' hc hcT isOpen_ball isOpen_ball
    (by norm_num : |(1:ℝ)| ≤ 1) (fun y (hy : y ∈ D₉) ↦ by rwa [one_smul])
    (hfJ.of_le_order (by decide : 3 ≤ 5)) (hR.of_le_order (by decide : 3 ≤ 4)) hRR
  exact H.congr (fun _ _ ↦ by simp only [uncurry,one_smul])

end GPFilament.TerminalTube
