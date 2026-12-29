/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseFourierAnalysis
public import GPFilament.Curve.TimeScaled

/-! # Fourier coefficients of forcing and initial data -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.LinearInverse

open CurveMap TimeScaled KernelFourier

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

local instance : InnerProductSpace ℝ ℂ³ := InnerProductSpace.complexToReal

variable {L T : ℝ} [Fact (0 < L)]

def graphCoeff (z : graphSpace L T) (t : ℝ) : ℤ → ℂ³ :=
  directionCoeff L (graphOf z t) (meanOf z t)

theorem graphCoeff_mean (z : graphSpace L T) (t : ℝ) : HasMeanMode (graphCoeff z t) := by
  intro n hn
  simp [graphCoeff,directionCoeff,hn]

theorem graphCoeff_rapid (z : graphSpace L T) (t : ℝ) : IsRapid (graphCoeff z t) := by
  rw [graphCoeff,← graphCoeff_eq]
  exact stateFourier_rapid (pathSpace.smooth_space z.1 t)

theorem graphCoeff_tame (hT : 0 < T) :
    ∃ C : ℕ → ℕ → ℝ, (∀ j p, 0 ≤ C j p) ∧ ∀ z : graphSpace L T,
      IsSmoothSeq T (graphCoeff z) ∧ ∀ j p : ℕ, ∀ t ∈ Icc 0 T,
        seqNorm p (seqJet T (graphCoeff z) j t) ≤ C j p * pathSeminorm Fact.out hT (2*j+p) z.1 := by
  have hL : 0 < L := Fact.out
  obtain ⟨C,hC,H⟩ := fourier_path_tame (L := L) hT
  let D (j p : ℕ) := C p * ((pathIndices (2*j+p)).card : ℝ)
  refine ⟨D,fun j p ↦ mul_nonneg (hC p) (Nat.cast_nonneg _),fun z ↦ ?_⟩
  let v := mapPath complexState z.1
  have he (t : ℝ) : AddCircle.fourierCoeff (circleAt v t) = graphCoeff z t := by
    rw [graphCoeff,← graphCoeff_eq]
    rfl
  have hv (m : ℕ) : pathSeminorm hL hT m v ≤ (pathIndices m).card * pathSeminorm hL hT m z.1 := by
    rw [pathSeminorm_apply,pathSeminorm_apply]
    apply pathNorm_le_of_mixed_bound hT
    intro j q h t ht
    have hc : Continuous (mixedDeriv T j q (v : ℝ → ℝ → ℂ³) · t) :=
      (pathSpace.smooth_space (⟨_,mixedDeriv_path hT j q v⟩ : pathSpace L T ℂ³) t).smooth.continuous
    have hr : Continuous (mixedDeriv T j q (z.1 : ℝ → ℝ → StateValue) · t) :=
      (pathSpace.smooth_space (⟨_,mixedDeriv_path hT j q z.1⟩ : pathSpace L T StateValue) t).smooth.continuous
    exact ((circleL2_le_of_bound hL.le hc hr zero_le_one fun s ↦ by
      change ‖mixedDeriv T j q (mapPath complexState z.1 : ℝ → ℝ → ℂ³) s t‖ ≤ _
      rw [mixedDeriv_mapPath hT,norm_complexState,one_mul]).trans_eq (one_mul _)).trans
        (circleL2_mixedDeriv_le_pathNorm hL hT h z.1 ht)
  have HB := H v
  simp_rw [he] at HB
  exact ⟨HB.1,fun j p t ht ↦ (HB.2 j p t ht).trans (by
    dsimp only [D]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _) (hC p))⟩

theorem initialCoeff_bound (y : initialSpace L) (p : ℕ) :
    seqNorm p (stateFourier L y.1) ≤
      ((2:ℝ)^p * (Real.sqrt L)⁻¹ * (1+L^p)) * circleNorm L p y.1 := by
  have hL : 0 < L := Fact.out
  have hy : IsSmoothPeriodic L y.1 := y.2.1
  have h : IsSmoothPeriodic L (complexState ∘ y.1) :=
    ⟨complexState.contDiff.comp hy.smooth,hy.periodic.comp complexState⟩
  have hn (q : ℕ) :
      circleL2 L (iteratedDeriv q (complexState ∘ y.1)) = circleL2 L (iteratedDeriv q y.1) := by
    unfold circleL2
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    have H := complexState.iteratedFDeriv_comp_left (hy.smooth.contDiffAt (x := s)) (by simp : (q:ℕ∞ω) ≤ ∞)
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [H]
    exact congrArg (·^2) (norm_complexState _)
  have hl (q : ℕ) (hq : q ≤ p) :
      circleL2 L (iteratedDeriv q y.1) ≤ circleNorm L p y.1 := circleL2_iteratedDeriv_le hL.le hq
  refine (coeff_L2_bound p h).trans ?_
  rw [mul_assoc ((2:ℝ)^p * (Real.sqrt L)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hzero := hn 0
  rw [iteratedDeriv_zero,iteratedDeriv_zero] at hzero
  rw [hzero,hn p,add_mul,one_mul]
  exact add_le_add (by simpa using hl 0 (Nat.zero_le p)) (mul_le_mul_of_nonneg_left (hl p le_rfl) (by positivity))

theorem smooth_action (hT : 0 < T) {S : ℝ → OpMatrix ℂ³} {V : ℝ → ℤ → ℂ³}
    (hS : IsSmoothMatrix T S) (hV : IsSmoothSeq T V) :
    IsSmoothSeq T (fun t ↦ (S t).apply (V t)) := by
  obtain ⟨C,_,H⟩ := apply_scaled (F := ℂ³) 0 (-1) 2 le_rfl
  exact (H (μ := 1) (A := 0) hT le_rfl le_rfl hS hV
    (fun j q hq h _ _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    (fun j q hq h _ _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])).1

theorem stateFourier_split_inj {a b c : ℝ → StateValue}
    (ha : IsSmoothPeriodic L a) (hb : IsSmoothPeriodic L b) (hc : IsSmoothPeriodic L c)
    (he : stateFourier L a + Complex.I • stateFourier L b = stateFourier L c) : a = c := by
  let A := toCircle L (complexState ∘ a)
  let B := toCircle L (complexState ∘ b)
  let C := toCircle L (complexState ∘ c)
  let E := A+Complex.I • B-C
  have hE (n : ℤ) : coefficient n E = 0 := by
    have H := congrFun he n
    change coefficient n A + Complex.I • coefficient n B = coefficient n C at H
    rw [show E = A+Complex.I • B-C from rfl,map_sub,map_add,map_smul,H,sub_self]
  have hval (x : AddCircle L) (i : Fin 3) : E x i = 0 := by
    let d : ℂ³ →L[ℂ] ℂ := EuclideanSpace.proj i
    let U : C(AddCircle L,ℂ) := ⟨d ∘ E,d.continuous.comp E.continuous⟩
    have hU (n : ℤ) : AddCircle.fourierCoeff U n = 0 := by
      change AddCircle.fourierCoeff (fun x ↦ d (E x)) n = 0
      rw [coefficient_map,hE,map_zero]
    have hs : Summable (AddCircle.fourierCoeff U) := by rw [show AddCircle.fourierCoeff U = 0 from funext hU]; exact summable_zero
    have H := (AddCircle.hasSum_fourier_series_apply_of_summable hs x).tsum_eq
    simp_rw [hU,zero_smul,tsum_zero] at H
    exact H.symm
  funext s
  ext i
  have h := hval (s : AddCircle L) i
  dsimp only [E,A,B,C] at h
  rw [sub_apply,add_apply,smul_apply,
    toCircle_apply (complexState.continuous.comp ha.smooth.continuous) (ha.periodic.comp complexState),
    toCircle_apply (complexState.continuous.comp hb.smooth.continuous) (hb.periodic.comp complexState),
    toCircle_apply (complexState.continuous.comp hc.smooth.continuous) (hc.periodic.comp complexState)] at h
  have H := congrArg Complex.re h
  simpa only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,comp_apply,complexState,coordinateMap_apply,
    Complex.ofRealCLM_apply,Complex.sub_re,Complex.add_re,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.zero_re,sub_eq_zero] using H

end GPFilament.LinearInverse

end
