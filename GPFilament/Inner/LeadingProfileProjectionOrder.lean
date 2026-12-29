/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileCommutatorOrder
public import GPFilament.Inner.LeadingProfileRemainderOrder
public import GPFilament.Inner.LeadingProfileMomentBound

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem order_add {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ}
    {n L : ℕ} {A B a b : ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (ho : HasOrder w n A a b L u) (ho' : HasOrder w n B a b L v) :
    HasOrder w n (A+B) a b L (u+v) := by
  have H := (ho'.smul hw hv (-1))
  have hs : ContDiff ℝ ∞ ((-1:ℝ) • v) := hv.const_smul (-1:ℝ)
  simpa only [abs_neg,abs_one,one_mul,neg_one_smul,sub_neg_eq_add] using ho.sub hw hu hs H

theorem norm_le_coord_sum (v : ℝ²) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hv]
  exact (norm_add_le ..).trans_eq (by simp [norm_smul,Real.norm_eq_abs,EuclideanSpace.single,PiLp.norm_single])

theorem dualField_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (a b : ℝ) :
    ∃ B ≥ 0, ∀ d : ℝ², HasOrder w n (B*‖d‖) a b 0 (dualField w d) := by
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  let f (i : Fin 2) := dualField w (e i)
  have hs (i : Fin 2) := dualField_smooth hw (e i)
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  let S := Metric.closedBall (0:ℝ²) 2 ∩ {y : ℝ² | 1 ≤ ‖y‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hSU : S ⊆ U := fun _ hy ↦
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy.2))
  have hF (i : Fin 2) : ∃ B ≥ 0, HasOrder w n B a b 0 (f i) := by
    obtain ⟨A,hA,hA'⟩ := exists_compact_jets (isCompact_closedBall (0:ℝ²) 5) isOpen_univ
      (subset_univ _) (hs i).contDiffOn n
    have H (p : ℂ →L[ℝ] ℝ) (s : ℝ) : ∃ C ≥ 0, ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ j (fun z ↦ p (GLSolvability.psi w (f i) z)) y‖ ≤ C*‖y‖^(s-j) := by
      obtain ⟨C,hC,hC'⟩ := exists_compact_jets hS hU hSU
        (p.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw (hs i))) n
      let D := (2:ℝ) ^ (max 0 ((n:ℝ)-s))
      have hD : 0 ≤ D := by positivity
      refine ⟨C*D,by positivity,fun j hj y hy ↦ ?_⟩
      by_cases hz : 2 < ‖y‖
      · have he : (fun z ↦ p (GLSolvability.psi w (f i) z)) =ᶠ[𝓝 y] (0 : ℝ² → ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z hz'
          simp [GLSolvability.psi,f,dualField,dualCutoff,cutoff_one hz'.le]
        rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
        positivity
      · refine (hC' j hj y ⟨Metric.mem_closedBall.mpr (by simpa using le_of_not_gt hz),hy⟩).trans ?_
        have hr : 0 < ‖y‖ := zero_lt_one.trans_le hy
        have hpow : ‖y‖^((j:ℝ)-s) ≤ D := by
          calc
            _ ≤ ‖y‖^(max 0 ((n:ℝ)-s)) :=
              Real.rpow_le_rpow_of_exponent_le hy ((sub_le_sub_right (by exact_mod_cast hj) _).trans (le_max_right ..))
            _ ≤ _ := Real.rpow_le_rpow hr.le (le_of_not_gt hz) (le_max_left ..)
        rw [show s-j = -((j:ℝ)-s) by ring,Real.rpow_neg hr.le,← div_eq_mul_inv]
        exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hpow hC)
    obtain ⟨C,hC,hC'⟩ := H Complex.reCLM a
    obtain ⟨D,hD,hD'⟩ := H Complex.imCLM b
    refine ⟨A+C+D,by positivity,⟨fun j hj y hy ↦ ?_,fun j hj y hy ↦ ?_,fun j hj y hy ↦ ?_⟩⟩
    · exact (hA' j hj y (Metric.mem_closedBall.mpr (by simpa using hy))).trans (by linarith)
    · rw [pow_zero,mul_one]
      exact (hC' j hj y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [pow_zero,mul_one]
      exact (hD' j hj y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  choose B hB h using hF
  refine ⟨B 0+B 1,add_nonneg (hB 0) (hB 1),fun d ↦ ?_⟩
  have he : dualField w d = d 0 • f 0 + d 1 • f 1 := by
    have H : d = d 0 • e 0 + d 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e]
    funext y
    have hder : fderiv ℝ (vortex w) y d =
        d 0 • fderiv ℝ (vortex w) y (e 0) + d 1 • fderiv ℝ (vortex w) y (e 1) :=
      (congrArg (fderiv ℝ (vortex w) y) H).trans (by simp only [map_add,map_smul])
    simp only [f,dualField,hder,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
    ring
  rw [he]
  have hsf (i : Fin 2) : ContDiff ℝ ∞ (d i • f i) := (hs i).const_smul (d i)
  refine (order_add hw (hsf 0) (hsf 1)
    ((h 0).smul hw (hs 0) (d 0)) ((h 1).smul hw (hs 1) (d 1))).mono le_rfl ?_
  have hd (i : Fin 2) : |d i| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d i
  calc
    _ ≤ ‖d‖*B 0 + ‖d‖*B 1 := add_le_add (mul_le_mul_of_nonneg_right (hd 0) (hB 0))
      (mul_le_mul_of_nonneg_right (hd 1) (hB 1))
    _ = _ := by ring

theorem translation_global_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ i y, ‖translation w i y‖ ≤ B := by
  obtain ⟨A,hA,hA'⟩ := Matching.vortex_jets hw 1
  let f (i : Fin 2) := translation w i
  have h (i : Fin 2) : ∃ B ≥ 0, ∀ y ∈ Metric.closedBall (0:ℝ²) 1, ‖f i y‖ ≤ B := by
    obtain ⟨D,hD,hD'⟩ := exists_compact_jets (isCompact_closedBall (0:ℝ²) 1) isOpen_univ
      (subset_univ _) (translation_smooth hw i).contDiffOn 0
    exact ⟨D,hD,fun y hy ↦ by simpa only [norm_iteratedFDeriv_zero] using hD' 0 le_rfl y hy⟩
  choose D hD hD' using h
  let B := 4*A + (D 0 + D 1)
  have hB : 0 ≤ B := by dsimp [B]; linarith [hD 0,hD 1]
  refine ⟨B,hB,fun i y ↦ ?_⟩
  by_cases hy : ‖y‖ ≤ 1
  · have H : D i ≤ D 0 + D 1 := by
      fin_cases i
      · exact le_add_of_nonneg_right (hD 1)
      · exact le_add_of_nonneg_left (hD 0)
    exact (hD' i y (Metric.mem_closedBall.mpr (by simpa using hy))).trans
      (H.trans (le_add_of_nonneg_left (by positivity)))
  · have hr : 1 ≤ ‖y‖ := le_of_lt (lt_of_not_ge hy)
    have H := hA' 1 le_rfl y hr
    rw [norm_iteratedFDeriv_fderiv (n := 0) |>.symm,norm_iteratedFDeriv_zero] at H
    have hR : 0 < ‖y‖ := zero_lt_one.trans_le hr
    have HL := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR)
    rw [Real.log_sqrt hR.le] at HL
    have hlog : (1+Real.log ‖y‖)^2 ≤ 4*‖y‖ := by
      have hh := pow_le_pow_left₀ (by linarith [Real.log_nonneg hr] : 0 ≤ 1+Real.log ‖y‖)
        (by linarith : 1+Real.log ‖y‖ ≤ 2*Real.sqrt ‖y‖) 2
      simpa only [mul_pow,Real.sq_sqrt hR.le,show (2:ℝ)^2 = 4 by norm_num] using hh
    have hb : ‖fderiv ℝ (GLSolvability.vortex w) y‖ ≤ 4*A := by
      refine H.trans ?_
      rw [Nat.cast_one,Real.rpow_neg_one]
      refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq ?_
      field_simp
    have HH := (fderiv ℝ (GLSolvability.vortex w) y).le_opNorm (EuclideanSpace.single i 1)
    have he : ‖(EuclideanSpace.single i 1 : ℝ²)‖ = 1 := by simp [EuclideanSpace.single,PiLp.norm_single]
    rw [he,mul_one] at HH
    exact HH.trans (hb.trans (le_add_of_nonneg_right (add_nonneg (hD 0) (hD 1))))

theorem commutator_coefficients_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, ‖globalCoefficients w (commutator w R (tailField w k))‖ ≤
      B*(R⁻¹*(1+Real.log R)^4) := by
  obtain ⟨A,hA,hA'⟩ := commutator_cartesian_order hw 0 k
  obtain ⟨D,hD,hD'⟩ := translation_global_bound hw
  let I := (dualMass w)⁻¹
  have hI : 0 ≤ I := inv_nonneg.mpr (gram_mass_pos hw).le
  let B := 16*I*A*D*π
  refine ⟨B,by positivity,fun R hR ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  let f := commutator w R (tailField w k)
  let L := (1+Real.log R)^4
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have H (i : Fin 2) : |∫ y, ⟪f y,translation w i y⟫_ℝ| ≤ 8*A*D*π*(R⁻¹*L) := by
    let P (y : ℝ²) := ⟪f y,translation w i y⟫_ℝ
    have he : (Metric.ball (0:ℝ²) R).indicator P = P := by
      funext y
      by_cases hy : y ∈ Metric.ball (0:ℝ²) R
      · exact indicator_of_mem hy _
      · have hr : R ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy (by simpa [Metric.mem_ball,dist_zero_right] using h))
        have hz := (commutator_zero_near (w := w) hR₀ (tailField w k) (y := y) (Or.inr (by linarith))).self_of_nhds
        simp [P,f,hz,indicator_of_notMem hy]
    change |∫ y, P y| ≤ _
    rw [← he,integral_indicator Metric.isOpen_ball.measurableSet]
    have hb (y : ℝ²) (hy : y ∈ Metric.ball (0:ℝ²) R) : ‖P y‖ ≤ (8*A*D*L)/R^3 := by
      by_cases hz : ‖y‖ < 7/8*R
      · have hf := (commutator_zero_near (w := w) hR₀ (tailField w k) (Or.inl hz)).self_of_nhds
        simp [P,f,hf]; positivity
      · have hr : R/2 ≤ ‖y‖ := by linarith [le_of_not_gt hz]
        have hr₁ : 1 ≤ ‖y‖ := by linarith
        have ho := hA' R hR 0 le_rfl y hr₁
        simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at ho
        have hRpow : ‖y‖^(-3:ℝ) ≤ 8/R^3 := by
          rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
          calc
            _ ≤ ((R/2)^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr 3)
            _ = _ := by ring
        refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
        calc
          _ ≤ (A*(8/R^3)*L)*D :=
            mul_le_mul (ho.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow hA) hL))
              (hD' i y) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have HH := norm_setIntegral_le_of_norm_le_const (C := 8*A*D*L/R^3) (measure_ball_lt_top (μ := volume) (x := (0:ℝ²)) (r := R))
      (fun y hy ↦ hb y hy)
    refine HH.trans_eq ?_
    have Hvol : volume.real (Metric.ball (0:ℝ²) R) = π*R^2 := by
      rw [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR₀.le,
        ENNReal.toReal_ofReal Real.pi_pos.le]
      ring
    rw [Hvol]
    field_simp
  have hb (i : Fin 2) : |globalCoefficients w f i| ≤ I*(8*A*D*π*(R⁻¹*L)) := by
    rw [globalCoefficients_apply,abs_mul,abs_of_nonneg hI]
    exact mul_le_mul_of_nonneg_left (H i) hI
  refine (norm_le_coord_sum _).trans ((add_le_add (hb 0) (hb 1)).trans_eq ?_)
  dsimp [B]
  ring

theorem globalCoefficients_add {w : ℝ → ℝ} (hw : IsVortexProfile w) {f g : ℝ² → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    globalCoefficients w (f+g) = globalCoefficients w f + globalCoefficients w g := by
  ext j
  rw [globalCoefficients_apply, PiLp.add_apply,globalCoefficients_apply,globalCoefficients_apply]
  simp_rw [Pi.add_apply,inner_add_left]
  rw [integral_add (pair_integrable_of_compact hw hf hf' j) (pair_integrable_of_compact hw hg hg' j)]
  ring

theorem globalCoefficients_op {w : ℝ → ℝ} (hw : IsVortexProfile w) {f : ℝ² → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f) :
    globalCoefficients w (GLSolvability.linearizedOp w f) = 0 := by
  ext j
  have H : (∫ y, ⟪GLSolvability.linearizedOp w f y,translation w j y⟫_ℝ) = 0 :=
    (op_compact_orthogonal hw hf hf' j).2
  rw [globalCoefficients_apply,H,mul_zero,PiLp.zero_apply]

theorem globalCoefficients_cutoff (w : ℝ → ℝ) (R : ℝ) (f : ℝ² → ℂ) :
    globalCoefficients w (fun y ↦ -(matchingCutoff R y : ℂ)*f y) = -dualCoefficients w R f := by
  ext j
  rw [globalCoefficients_apply,PiLp.neg_apply,coefficients_apply]
  simp_rw [neg_mul,inner_neg_left,← Complex.real_smul,real_inner_smul_left,integral_neg,mul_neg]
  rfl

theorem log_four_over_radius {R : ℝ} (hR : 1 ≤ R) : R⁻¹*(1+Real.log R)^4 ≤ 4^4 := by
  have hR₀ := zero_lt_one.trans_le hR
  have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR₀ (1/4:ℝ))
  rw [Real.log_rpow hR₀] at H
  have HL : (1+Real.log R)^4 ≤ 4^4*R := by
    calc
      _ ≤ (4*R^(1/4:ℝ))^4 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hR]) (by linarith) _
      _ = _ := by
        rw [mul_pow,← Real.rpow_natCast (R^(1/4:ℝ)) 4,← Real.rpow_mul hR₀.le]
        norm_num
  rw [mul_comm,← div_eq_mul_inv]
  exact (div_le_iff₀ hR₀).mpr HL

theorem cutoff_remainder_coefficients {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, ‖globalCoefficients w (fun y ↦ -(matchingCutoff R y : ℂ)*tailRemainder w R k y)‖ ≤ B := by
  obtain ⟨A,hA,hA'⟩ := commutator_coefficients_bound hw k
  obtain ⟨B,hB,hB'⟩ := weighted_tail_bound hw
  let I := (dualMass w)⁻¹
  have hI : 0 ≤ I := inv_nonneg.mpr (gram_mass_pos hw).le
  refine ⟨2*I*B*‖k‖*4^4 + A*4^4,by positivity,fun R hR ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  let C (y : ℝ²) := (matchingCutoff R y : ℂ)
  let τ := tailField w k
  let T (y : ℝ²) := C y * τ y
  let f (y : ℝ²) := -C y * tailRemainder w R k y
  let g := commutator w R τ
  have hC : ContDiff ℝ ∞ C := Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)
  have hC' : HasCompactSupport C := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) (15/16*R)) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hy (by simp [C,Matching.cutoff_zero hR₀ h.le])
  have hsτ := tailField_smooth hw k
  have hsT : ContDiff ℝ ∞ T := hC.mul hsτ
  have hcT : HasCompactSupport T := hC'.mono (fun y hy hz ↦ hy (by simp [T,hz]))
  have hf : ContDiff ℝ ∞ f := hC.neg.mul (tailRemainder_smooth hw R k)
  have hf' : HasCompactSupport f := hC'.mono (fun y hy hz ↦ hy (by simp [f,hz]))
  have hg := commutator_smooth hw R hsτ
  have hg' : HasCompactSupport g := ((op_compact (w := w) hcT).sub
    (hC'.mono (fun y hy hz ↦ hy (by change C y * GLSolvability.linearizedOp w τ y = 0; rw [hz,zero_mul])))).neg
  have he : (fun y ↦ -C y * leadingSource w R k 0 y) = GLSolvability.linearizedOp w T + f + g := by
    funext y
    simp only [f,g,commutator,tailRemainder,Pi.add_apply,T,C,τ]
    ring
  have hO := op_smooth hw hsT
  have hO' := op_compact (w := w) hcT
  have hOF : Continuous (GLSolvability.linearizedOp w T + f) := hO.continuous.add hf.continuous
  have he' : globalCoefficients w f =
      -dualCoefficients w R (leadingSource w R k 0) - globalCoefficients w g := by
    have H := congrArg (globalCoefficients w) he
    rw [globalCoefficients_add hw hOF hg.continuous (hO'.add hf') hg',
      globalCoefficients_add hw hO.continuous hf.continuous hO' hf',globalCoefficients_op hw hsT hcT,
      zero_add] at H
    change globalCoefficients w (fun y ↦ -(matchingCutoff R y : ℂ)*leadingSource w R k 0 y) = _ at H
    rw [globalCoefficients_cutoff] at H
    rw [H,add_sub_cancel_right]
  have hlog := log_four_over_radius (by linarith : 1 ≤ R)
  have hlog' : (1+Real.log R)/R^2 ≤ 4^4 := by
    calc
      _ ≤ (1+Real.log R)/R := div_le_div_of_nonneg_left (by linarith [Real.log_nonneg (by linarith : 1 ≤ R)])
        hR₀ (by nlinarith)
      _ = R⁻¹*(1+Real.log R) := by ring
      _ ≤ R⁻¹*(1+Real.log R)^4 := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ R)] :
          1 ≤ 1+Real.log R) (by norm_num : 1 ≤ (4:ℕ))) (by positivity)
      _ ≤ _ := hlog
  have hd (j : Fin 2) : |dualCoefficients w R (leadingSource w R k 0) j| ≤ I*(B*‖k‖*4^4) := by
    rw [coefficients_apply,abs_mul,abs_of_nonneg hI]
    refine mul_le_mul_of_nonneg_left ((hB' R hR k j).trans ?_) hI
    calc
      _ = (B*‖k‖)*((1+Real.log R)/R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog' (by positivity)
  have hdt := (norm_le_coord_sum (dualCoefficients w R (leadingSource w R k 0))).trans (add_le_add (hd 0) (hd 1))
  change ‖globalCoefficients w f‖ ≤ _
  rw [he']
  refine (norm_sub_le ..).trans ?_
  rw [norm_neg]
  exact (add_le_add hdt ((hA' R hR).trans (mul_le_mul_of_nonneg_left hlog hA))).trans_eq (by ring)

theorem projected_remainder_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, HasOrder w n B (-3) (-1) 0
      (globalProject w (fun y ↦ -(matchingCutoff R y : ℂ)*tailRemainder w R k y)) := by
  obtain ⟨A,hA,hA'⟩ := cutoff_remainder_order hw n k
  obtain ⟨B,hB,hB'⟩ := cutoff_remainder_coefficients hw k
  obtain ⟨D,hD,hD'⟩ := dualField_order hw n (-3) (-1)
  refine ⟨A+D*B,by positivity,fun R hR ↦ ?_⟩
  let f (y : ℝ²) := -(matchingCutoff R y : ℂ)*tailRemainder w R k y
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)).neg.mul
    (tailRemainder_smooth hw R k)
  change HasOrder w n _ _ _ _ (f - dualField w (globalCoefficients w f))
  exact (hA' R hR).sub hw hf (dualField_smooth hw _) ((hD' _).mono le_rfl
    (mul_le_mul_of_nonneg_left (hB' R hR) hD))

theorem projected_commutator_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, HasOrder w n (B*(R⁻¹*(1+Real.log R)^4)) (-2) (-1) 0
      (globalProject w (commutator w R (tailField w k))) := by
  obtain ⟨A,hA,hA'⟩ := commutator_order hw n k
  obtain ⟨B,hB,hB'⟩ := commutator_coefficients_bound hw k
  obtain ⟨D,hD,hD'⟩ := dualField_order hw n (-2) (-1)
  refine ⟨A+D*B,by positivity,fun R hR ↦ ?_⟩
  let f := commutator w R (tailField w k)
  have hf := commutator_smooth hw R (tailField_smooth hw k)
  change HasOrder w n _ _ _ _ (f - dualField w (globalCoefficients w f))
  have H := (hA' R hR).sub hw hf (dualField_smooth hw _) ((hD' _).mono le_rfl
    (mul_le_mul_of_nonneg_left (hB' R hR) hD))
  convert H using 1
  ring

end LeadingProfile
end GPFilament
