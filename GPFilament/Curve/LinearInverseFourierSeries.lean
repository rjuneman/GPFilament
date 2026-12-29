/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledTranslate
public import GPFilament.Curve.TimeScaledCalculus
public import GPFilament.Curve.CurveMapPaths
import all GPFilament.Analysis.Paths
import all GPFilament.Curve.TimeScaledTranslate

/-! # Smooth synthesis of uniformly rapid Fourier paths -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament.LinearInverse

open TimeScaled CurveMap

variable {L T : ℝ} [Fact (0 < L)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

def angularFrequency (L : ℝ) (n : ℤ) : ℂ := 2 * Real.pi * Complex.I * n / L

def wave (L : ℝ) (n : ℤ) (s : ℝ) : ℂ := Complex.exp (angularFrequency L n * s)

omit [Fact (0 < L)] in
theorem wave_eq (n : ℤ) (s : ℝ) : wave L n s = AddCircle.fourier n (s : AddCircle L) := by
  rw [AddCircle.fourier_coe_apply]
  unfold wave angularFrequency
  congr 1
  ring

omit [Fact (0 < L)] in
theorem wave_periodic (n : ℤ) : Periodic (wave L n) L := fun s ↦ by
  rw [wave_eq,wave_eq,AddCircle.coe_add,AddCircle.coe_period,add_zero]

omit [Fact (0 < L)] in
theorem wave_norm (n : ℤ) (s : ℝ) : ‖wave L n s‖ = 1 := by rw [wave_eq,AddCircle.fourier_apply,Circle.norm_coe]

omit [Fact (0 < L)] in
theorem wave_smooth (n : ℤ) : ContDiff ℝ ∞ (wave L n) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

omit [Fact (0 < L)] in
theorem iterated_wave (n : ℤ) (q : ℕ) (s : ℝ) :
    iteratedDeriv q (wave L n) s = angularFrequency L n ^ q * wave L n s :=
  iterated_exp_real _ _ _

def fourierJet (L T : ℝ) (V : ℝ → ℤ → E) (j q : ℕ) (s t : ℝ) (n : ℤ) : E :=
  (angularFrequency L n ^ q * wave L n s) • seqJet T V j t n

omit [FiniteDimensional ℂ E] in
theorem fourierJet_bound {V : ℝ → ℤ → E} (hV : IsSmoothSeq T V) (j q : ℕ) :
    ∃ B ≥ 0, ∀ n s t, t ∈ Icc 0 T →
      ‖fourierJet L T V j q s t n‖ ≤ B * freqWeight n ^ (-2 : ℝ) := by
  obtain ⟨A,hA⟩ := hV.2 j ((q:ℝ)+2)
  let B := max A 0 * (L⁻¹)^q
  have hL : 0 < L := Fact.out
  refine ⟨B,by dsimp [B]; positivity,fun n s t ht ↦ ?_⟩
  have hp := ((hA t ht).1.square ((q:ℝ)+2)).pointwise n
  have H := hp.trans ((hA t ht).2.trans (le_max_left A (0:ℝ)))
  have hl : ‖angularFrequency L n‖ ≤ L⁻¹ * freqWeight n := by
    rw [show ‖angularFrequency L n‖ = _ from phase_norm hL n,div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    exact nonneg_le_nonneg_of_sq_le_sq (freqWeight_pos n).le (by
      simpa only [← pow_two, sq_abs, freqWeight_sq] using
        (le_add_of_nonneg_left (a := (2 * Real.pi * n) ^ 2) zero_le_one))
  unfold fourierJet
  rw [norm_smul,norm_mul,wave_norm,mul_one,norm_pow]
  calc
    _ ≤ (L⁻¹ * freqWeight n)^q * ‖seqJet T V j t n‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hl q) (norm_nonneg _)
    _ = (L⁻¹)^q * (freqWeight n ^ (-2:ℝ) * (freqWeight n ^ ((q:ℝ)+2) * ‖seqJet T V j t n‖)) := by
      rw [mul_pow,← Real.rpow_natCast (freqWeight n) q,← mul_assoc (freqWeight n ^ (-2:ℝ)),← Real.rpow_add (freqWeight_pos n)]
      ring_nf
    _ ≤ B * freqWeight n ^ (-2:ℝ) := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (freqWeight_pos n).le _))
      (pow_nonneg (inv_nonneg.mpr hL.le) _)).trans_eq (by dsimp only [B]; ring)

def modePath {V : ℝ → ℤ → E} (hV : IsSmoothSeq T V) (n : ℤ) : pathSpace L T E :=
  cutPath (fun s t ↦ wave L n s • V t n)
    (((wave_smooth n).comp contDiff_fst).contDiffOn.smul
      ((hV.1 n).comp contDiffOn_snd (fun _ hx ↦ hx.2)))
    (fun _ _ s ↦ congrArg (· • _) (wave_periodic n s))

omit [Fact (0 < L)] [FiniteDimensional ℂ E] in
theorem mixed_modePath (hT : 0 < T) {V : ℝ → ℤ → E} (hV : IsSmoothSeq T V)
    (j q : ℕ) (n : ℤ) (s t : ℝ) (ht : t ∈ Icc 0 T) :
    mixedDeriv T j q (modePath (L := L) hV n : ℝ → ℝ → E) s t = fourierJet L T V j q s t n := by
  rw [mixedDeriv_commute hT]
  have H (s : ℝ) : iteratedDerivWithin j ((modePath (L := L) hV n : ℝ → ℝ → E) s) (Icc 0 T) t =
      wave L n s • seqJet T V j t n := by
    have hcut : EqOn ((modePath (L := L) hV n : ℝ → ℝ → E) s)
        (fun u ↦ wave L n s • V u n) (Icc 0 T) := fun u hu ↦
      (cutPath_apply s u).trans (ite_eq_left hu)
    rw [iteratedDerivWithin_congr hcut ht]
    exact iteratedDerivWithin_fun_const_smul ht (uniqueDiffOn_Icc hT) _ ((hV.1 n t ht).of_le (by simp))
  rw [funext H,iteratedDeriv_smul_const ((wave_smooth n).contDiffAt.of_le (by simp)),iterated_wave]
  rfl

omit [Fact (0 < L)] [FiniteDimensional ℂ E] in
private theorem mixed_path_sum (hT : 0 < T) (j q : ℕ) (S : Finset ℤ)
    (v : ℤ → pathSpace L T E) (s t : ℝ) :
    mixedDeriv T j q ((∑ k ∈ S, v k : pathSpace L T E) : ℝ → ℝ → E) s t =
      ∑ k ∈ S, mixedDeriv T j q (v k : ℝ → ℝ → E) s t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mixedDeriv]
  | insert k S hk ih => rw [Finset.sum_insert hk,mixedDeriv_add hT,Pi.add_apply,Pi.add_apply,ih,Finset.sum_insert hk]

private theorem tendsto_modes : Tendsto modes atTop atTop := by
  refine tendsto_atTop.mpr fun S ↦ ?_
  have h : ∀ᶠ N in atTop, ∀ n ∈ S, n ∈ modes N :=
    by rw [Finset.eventually_all]; exact fun n _ ↦ eventually_mem_modes n
  exact h

omit [FiniteDimensional ℂ E] in
theorem fourierJet_summable {V : ℝ → ℤ → E} (hV : IsSmoothSeq T V) (j q : ℕ) (s t : ℝ)
    (ht : t ∈ Icc 0 T) : Summable (fun n ↦ ‖fourierJet L T V j q s t n‖) := by
  obtain ⟨B,_,hB⟩ := fourierJet_bound (L := L) hV j q
  exact (summable_freqWeight_neg_two.mul_left B).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ hB n s t ht)

/-- Synthesis on the entire time slab, with its mixed derivatives given by the mode series. -/
theorem synthesize_fourier_path (hT : 0 < T) {V : ℝ → ℤ → E} (hV : IsSmoothSeq T V) :
    ∃ f : pathSpace L T E, ∀ j q s t, t ∈ Icc 0 T →
      mixedDeriv T j q (f : ℝ → ℝ → E) s t = ∑' n, fourierJet L T V j q s t n := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let v (N : ℕ) := ∑ n ∈ modes N, modePath (L := L) hV n
  let F (j q : ℕ) (N : ℕ) (x : ℝ×ℝ) := mixedDeriv T j q (v N : ℝ → ℝ → E) x.1 x.2
  let J (j q : ℕ) (x : ℝ×ℝ) := ∑' n, fourierJet L T V j q x.1 x.2 n
  have hconv (j q : ℕ) : TendstoUniformlyOn (F j q) (J j q) atTop (timeSlab T) := by
    obtain ⟨B,_,hB⟩ := fourierJet_bound (L := L) hV j q
    have H := tendstoUniformlyOn_tsum (summable_freqWeight_neg_two.mul_left B)
      (fun n x (hx : x ∈ timeSlab T) ↦ hB n x.1 x.2 hx.2)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_modes.eventually (Metric.tendstoUniformlyOn_iff.mp H ε hε)] with N hN x hx
    have H' : F j q N x = ∑ n ∈ modes N, fourierJet L T V j q x.1 x.2 n := by
      change mixedDeriv T j q (v N : ℝ → ℝ → E) x.1 x.2 = _
      dsimp only [v]
      rw [mixed_path_sum hT]
      exact Finset.sum_congr rfl fun n _ ↦ mixed_modePath hT hV j q n x.1 x.2 hx.2
    simpa only [H'] using hN x hx
  have hCauchy (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ M ≥ N, ∀ K ≥ N, pathSeminorm Fact.out hT m (v M - v K) < ε := by
    let B := ((pathIndices m).card+1 : ℝ)*(Real.sqrt L+1)
    have hL : 0 < L := Fact.out
    have hB : 0 < B := by positivity
    have hε' : 0 < ε/(2*B) := div_pos hε (by positivity)
    have H : ∀ᶠ N in atTop, ∀ p ∈ pathIndices m, ∀ x ∈ timeSlab T,
        dist (F p.1 p.2 N x) (J p.1 p.2 x) < ε/(2*B) := by
      rw [Finset.eventually_all]
      exact fun p _ ↦ (Metric.tendstoUniformlyOn_iff.mp (hconv p.1 p.2) _ hε').mono
        (fun N hN x hx ↦ by simpa only [dist_comm] using hN x hx)
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    refine ⟨N,fun M hM K hK ↦ ?_⟩
    change pathNorm L T m ((v M-v K : pathSpace L T E) : ℝ → ℝ → E) < ε
    refine (pathNorm_le_of_mixed_bound hT _ (B := ε/B * Real.sqrt L) (fun j q hj t ht ↦ ?_)).trans_lt ?_
    · apply circleL2_le_const hL.le
        (pathSpace.smooth_space (⟨_,mixedDeriv_path hT j q (v M-v K)⟩ : pathSpace L T E) t).smooth.continuous
        (div_nonneg hε.le hB.le)
      intro s _
      change ‖mixedDeriv T j q ((v M-v K : pathSpace L T E) : ℝ → ℝ → E) s t‖ ≤ _
      rw [mixedDeriv_sub hT]
      change ‖F j q M (s,t) - F j q K (s,t)‖ ≤ _
      rw [← dist_eq_norm]
      have hp : (j,q) ∈ pathIndices m := mem_pathIndices.mpr hj
      have hx : (s,t) ∈ timeSlab T := ⟨mem_univ _,ht⟩
      exact (dist_triangle _ (J j q (s,t)) _).trans (by
        rw [dist_comm (J j q (s,t))]
        linarith only [hN M hM (j,q) hp (s,t) hx,hN K hK (j,q) hp (s,t) hx,
          show ε/(2*B)+ε/(2*B) = ε/B by rw [← add_div]; ring_nf])
    · rw [show (pathIndices m).card * (ε/B * Real.sqrt L) =
        ((pathIndices m).card * Real.sqrt L * ε)/B by ring,div_lt_iff₀ hB,mul_comm ε]
      exact mul_lt_mul_of_pos_right (by dsimp [B]; nlinarith [Real.sqrt_nonneg L]) hε
  obtain ⟨f,hf⟩ := isGradedComplete_path Fact.out hT v hCauchy
  obtain ⟨B,hB,hN⟩ := norm_mixedDeriv_le_pathNorm (L := L) (E := E) Fact.out hT
  refine ⟨f,fun j q s t ht ↦ ?_⟩
  have htend : Tendsto (fun N ↦ F j q N (s,t)) atTop
      (𝓝 (mixedDeriv T j q (f : ℝ → ℝ → E) s t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hf (2*j+q+1)) (ε/B) (div_pos hε hB)] with N hN'
    rw [dist_eq_norm]
    change ‖F j q N (s,t) - mixedDeriv T j q (f : ℝ → ℝ → E) s t‖ < ε
    have H := hN j q (v N-f) s t
    rw [mixedDeriv_sub hT,← pathSeminorm_apply Fact.out hT] at H
    exact H.trans_lt ((mul_lt_mul_of_pos_left
      (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)] using hN') hB).trans_eq
        (mul_div_cancel₀ _ hB.ne'))
  exact tendsto_nhds_unique htend ((hconv j q).tendsto_at ⟨mem_univ _,ht⟩)

end GPFilament.LinearInverse

end
