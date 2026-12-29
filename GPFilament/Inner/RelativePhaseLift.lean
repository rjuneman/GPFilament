/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseBase
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Lifting a unit phase along segments in the parameter set -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Real Topology ComplexConjugate

namespace GPFilament.RelativePhase

open PhaseKernel

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def unitExp (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

theorem unitExp_add (s t : ℝ) : unitExp (s+t) = unitExp s * unitExp t := by
  simp only [unitExp,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem unitExp_neg (s : ℝ) : unitExp (-s) = (unitExp s)⁻¹ := by
  simp only [unitExp,Complex.ofReal_neg,mul_neg,Complex.exp_neg]

theorem unitExp_norm (s : ℝ) : ‖unitExp s‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem unitExp_arg {z : ℂ} (hz : ‖z‖ = 1) : unitExp z.arg = z := by
  have H := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul,mul_comm] at H
  exact H

theorem unitExp_deriv {f : ℝ → ℝ} {a s : ℝ} {S : Set ℝ}
    (h : HasDerivWithinAt f a S s) :
    HasDerivWithinAt (unitExp ∘ f) (Complex.I * (a:ℂ) * unitExp (f s)) S s := by
  have H := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s h).const_mul Complex.I).cexp
  have H' : HasDerivWithinAt (unitExp ∘ f)
      (unitExp (f s) * (Complex.I * (a:ℂ))) S s := H
  exact H'.congr_deriv (mul_comm _ _)

def phaseSlope (b : H → ℂ) (S : Set H) (p : H) : H →L[ℝ] ℝ :=
  Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ) (conj (b p))).comp (fderivWithin ℝ b S p))

theorem phaseSlope_apply (b : H → ℂ) (S : Set H) (p v : H) :
    phaseSlope b S p v = (conj (b p) * fderivWithin ℝ b S p v).im := rfl

theorem phaseSlope_smooth {S : Set H} (hS : UniqueDiffOn ℝ S) {b : H → ℂ}
    (hb : ContDiffOn ℝ ∞ b S) : ContDiffOn ℝ ∞ (phaseSlope b S) S := by
  have hd := hb.fderivWithin (m := ∞) hS (by simp)
  have hc := Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn hb
  have hc' : ContDiffOn ℝ ∞ (fun x ↦ (ContinuousLinearMap.mul ℝ ℂ) (conj (b x))) S :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hc
  exact contDiffOn_const.clm_comp (hc'.clm_comp hd)

theorem hasFDerivWithinAt_unit_tangent {S : Set H} {b : H → ℂ} {p : H} (hp : p ∈ S)
    (hu : UniqueDiffWithinAt ℝ S p) (hb : DifferentiableWithinAt ℝ b S p)
    (hunit : ∀ q ∈ S, ‖b q‖ = 1) (v : H) :
    fderivWithin ℝ b S p v = Complex.I * (phaseSlope b S p v : ℂ) * b p := by
  let D := fderivWithin ℝ b S p
  have hh := hb.hasFDerivWithinAt.inner ℝ hb.hasFDerivWithinAt
  have he : EqOn (fun q ↦ ⟪b q,b q⟫_ℝ) (fun _ ↦ (1:ℝ)) S := by
    intro q hq
    change ⟪b q,b q⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq,hunit q hq,one_pow]
  have H := DFunLike.congr_fun (hh.fderivWithin hu) v
  rw [fderivWithin_congr he (he hp)] at H
  simp only [fderivWithin_fun_const] at H
  change 0 = ⟪b p,D v⟫_ℝ + ⟪D v,b p⟫_ℝ at H
  have hr : (conj (b p) * D v).re = 0 := by
    simp only [Complex.inner] at H
    rw [mul_comm (conj (b p)) (D v)]
    have hi : ((b p) * conj (D v)).re = (D v * conj (b p)).re := by
      rw [← Complex.conj_re ((b p) * conj (D v)),map_mul,Complex.conj_conj,mul_comm]
    rw [hi] at H
    linarith
  have HC : conj (b p) * D v = Complex.I * (phaseSlope b S p v : ℂ) := by
    apply Complex.ext
    · simp [hr,Complex.mul_re]
    · simp [phaseSlope_apply,Complex.mul_im,D]
  have hb₁ : b p * conj (b p) = 1 := by rw [Complex.mul_conj',hunit p hp]; norm_num
  calc
    D v = b p * (conj (b p) * D v) := by rw [← mul_assoc,hb₁,one_mul]
    _ = _ := by rw [HC]; ring

/-- A convex parameter domain admits a smooth real lift of its smooth unit phase. -/
theorem lift_unit_phase {S : Set H} (hconv : Convex ℝ S) (hS : UniqueDiffOn ℝ S)
    {p₀ : H} (hp₀ : p₀ ∈ S) {b : H → ℂ} (hb : ContDiffOn ℝ ∞ b S)
    (hunit : ∀ q ∈ S, ‖b q‖ = 1) :
    ∃ β : H → ℝ, ContDiffOn ℝ ∞ β S ∧ (∀ p ∈ S, unitExp (β p) = b p) ∧
      ∀ p ∈ S, fderivWithin ℝ β S p = phaseSlope b S p := by
  let I := Icc (0:ℝ) 1
  let A := phaseSlope b S
  let path (p : H) (t : ℝ) := p₀ + t • (p-p₀)
  let F (p : H) (t : ℝ) := A (path p t) (p-p₀)
  let β (p : H) := (b p₀).arg + ∫ t in (0:ℝ)..1, F p t
  have hpath (p : H) (hp : p ∈ S) {t : ℝ} (ht : t ∈ I) : path p t ∈ S := by
    have H := hconv hp₀ hp (a := 1-t) (b := t) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [show path p t = (1-t) • p₀ + t • p by
      simp only [path,smul_sub,sub_smul,one_smul]; abel]
    exact H
  have hA := phaseSlope_smooth hS hb
  have hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ I) := by
    have hP : ContDiff ℝ ∞ (uncurry path) := by unfold path uncurry; fun_prop
    have hmap : MapsTo (uncurry path) (S ×ˢ I) S := fun p hp ↦ hpath p.1 hp.1 hp.2
    exact (hA.comp hP.contDiffOn hmap).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  have hβ : ContDiffOn ℝ ∞ β S := by
    have HH := interval_integral_contDiffOn hconv isOpen_univ
      (by simpa only [inter_univ] using hS : UniqueDiffOn ℝ (S ∩ univ)) zero_lt_one
      (by simpa only [inter_univ] using hF)
    exact contDiffOn_const.add (by simpa only [inter_univ] using HH)
  have hβeq : ∀ p ∈ S, unitExp (β p) = b p := by
    intro p hp
    let d := p-p₀
    let Q (t : ℝ) := min 1 (max 0 t)
    have hQ : Continuous Q := continuous_const.min (continuous_const.max continuous_id)
    have hQI (t : ℝ) : Q t ∈ I :=
      ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
    have hQeq (t : ℝ) (ht : t ∈ I) : Q t = t := by
      unfold Q
      rw [max_eq_right ht.1,min_eq_right ht.2]
    let g (t : ℝ) := F p (Q t)
    have hg : Continuous g := by
      have hh := hF.continuousOn.comp_continuous (f := fun t ↦ (p,Q t))
        (continuous_const.prodMk hQ) (fun t ↦ ⟨hp,hQI t⟩)
      exact hh
    let v (t : ℝ) := (b p₀).arg + ∫ x in (0:ℝ)..t, g x
    let u (t : ℝ) := b (path p t) * unitExp (-v t)
    have hd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt u 0 I t := by
      have hpathd : HasDerivAt (path p) d t := by
        simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add p₀
      have hh := ((hb _ (hpath p hp ht)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hbd := hh.comp_hasDerivWithinAt t hpathd.hasDerivWithinAt (fun s hs ↦ hpath p hp hs)
      have hd' : fderivWithin ℝ b S (path p t) d =
          Complex.I * (A (path p t) d : ℂ) * b (path p t) :=
        hasFDerivWithinAt_unit_tangent (hpath p hp ht) (hS _ (hpath p hp ht))
          hh.differentiableWithinAt hunit d
      have hvar : HasDerivAt v (A (path p t) d) t := by
        have h := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
          hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (b p₀).arg
        simpa only [g,hQeq _ ht,F] using h
      have he := hbd.mul (unitExp_deriv hvar.neg.hasDerivWithinAt)
      apply he.congr_deriv
      rw [hd']
      change Complex.I * (A (path p t) d : ℂ) * b (path p t) * unitExp (-v t) +
        b (path p t) * (Complex.I * ((-(A (path p t) d) : ℝ) : ℂ) * unitExp (-v t)) = 0
      rw [Complex.ofReal_neg]
      ring
    have hconst : u 1 = u 0 := by
      apply (convex_Icc 0 1).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hd t ht).differentiableWithinAt)
      · intro t ht
        rw [(hd t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact ContinuousLinearMap.toSpanSingleton_zero ℝ
      · exact ⟨zero_le_one,le_rfl⟩
      · exact ⟨le_rfl,zero_le_one⟩
    have hpath₀ : path p 0 = p₀ := by simp [path]
    have hpath₁ : path p 1 = p := by simp [path]
    have hv₁ : v 1 = β p := by
      unfold v β
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [g,hQeq _ ht]
    have hv₀ : v 0 = (b p₀).arg := by simp [v]
    simp only [u,hpath₀,hpath₁,hv₁,hv₀,unitExp_neg,unitExp_arg (hunit p₀ hp₀),
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hunit p₀ hp₀]; norm_num))] at hconst
    have H := (mul_inv_eq_iff_eq_mul₀ (norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num))).mp hconst
    simpa only [one_mul] using H.symm
  refine ⟨β,hβ,hβeq,?_⟩
  intro p hp
  have hBeq : EqOn (unitExp ∘ β) b S := hβeq
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt p
    ((hβ p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt).const_mul Complex.I).cexp
  apply ContinuousLinearMap.ext
  intro v
  have H := DFunLike.congr_fun (hd.fderivWithin (hS _ hp)) v
  change fderivWithin ℝ (unitExp ∘ β) S p v =
    unitExp (β p) * (Complex.I * (fderivWithin ℝ β S p v : ℂ)) at H
  rw [fderivWithin_congr hBeq (hBeq hp),show unitExp (β p) = b p from hBeq hp] at H
  have Hb : conj (b p) * b p = 1 := by rw [Complex.conj_mul',hunit p hp]; norm_num
  rw [phaseSlope_apply,H,← mul_assoc,Hb,one_mul,Complex.mul_im]
  simp

theorem unitExp_eq_iff {a b : ℝ} : unitExp a = unitExp b ↔
    ∃ n : ℤ, a = b + 2 * Real.pi * n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨n,?_⟩
    have H := congrArg Complex.im hn
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      Complex.add_im,zero_mul,one_mul,mul_zero,zero_add,add_zero,sub_zero] at H
    norm_num at H
    linarith
  · rintro ⟨n,rfl⟩
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    use n
    push_cast
    ring

theorem unitExp_injective_close {a b : ℝ} (h : unitExp a = unitExp b)
    (hclose : |a-b| < 2*Real.pi) : a = b := by
  obtain ⟨n,hn⟩ := unitExp_eq_iff.mp h
  have hn₀ : n = 0 := by
    by_contra hn'
    have h' : (1:ℝ) ≤ |(n:ℝ)| := by
      exact_mod_cast Int.one_le_abs hn'
    rw [hn,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hclose
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*Real.pi by positivity)]
  simpa [hn₀] using hn

omit [NormedSpace ℝ H] in
theorem unitExp_eventually_eq {S : Set H} {f g : H → ℝ} {x : H}
    (hf : ContinuousWithinAt f S x) (hg : ContinuousWithinAt g S x) (hx : f x = g x)
    (he : ∀ᶠ y in 𝓝[S] x, unitExp (f y) = unitExp (g y)) :
    f =ᶠ[𝓝[S] x] g := by
  have H : ContinuousWithinAt (fun y ↦ |f y-g y|) S x := (hf.sub hg).abs
  have hu : ∀ᶠ y in 𝓝[S] x, |f y-g y| < 2*Real.pi := by
    have he : ∀ᶠ y : ℝ in 𝓝 |f x-g x|, y < 2*Real.pi :=
      gt_mem_nhds (by rw [hx,sub_self,abs_zero]; positivity)
    exact H.eventually he
  exact (he.and hu).mono (fun _ hy ↦ unitExp_injective_close hy.1 hy.2)

theorem periodic_lift_jump {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : Convex ℝ K) (hKd : UniqueDiffOn ℝ K) (hKn : K.Nonempty)
    {L : ℝ} {β : ℝ × P → ℝ} (hb : ContinuousOn β (univ ×ˢ K))
    (hper : ∀ v ∈ K, ∀ s, unitExp (β (s+L,v)) = unitExp (β (s,v))) :
    ∃ n : ℤ, ∀ v ∈ K, ∀ s, β (s+L,v) - β (s,v) = 2*Real.pi*n := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let δ (p : ℝ × P) := β (p.1+L,p.2) - β p
  have hδ : ContinuousOn δ S := by
    have hc : Continuous (fun p : ℝ × P ↦ (p.1+L,p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hm : MapsTo (fun p : ℝ × P ↦ (p.1+L,p.2)) S S :=
      fun p hp ↦ ⟨mem_univ _,hp.2⟩
    exact (hb.comp hc.continuousOn hm).sub hb
  have hδexp (p : ℝ × P) (hp : p ∈ S) : unitExp (δ p) = unitExp 0 := by
    change unitExp (β (p.1+L,p.2) + -β p) = _
    rw [unitExp_add,unitExp_neg,hper p.2 hp.2 p.1,mul_inv_cancel₀
      (norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num))]
    simp [unitExp]
  have hloc (p : ℝ × P) (hp : p ∈ S) : δ =ᶠ[𝓝[S] p] fun _ ↦ δ p := by
    have H : ∀ᶠ q in 𝓝[S] p, unitExp (δ q) = unitExp (δ p) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hδexp q hq).trans (hδexp p hp).symm
    exact unitExp_eventually_eq (hδ p hp) continuousWithinAt_const rfl H
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKd
  have hd (p : ℝ × P) (hp : p ∈ S) : HasFDerivWithinAt δ (0 : (ℝ × P) →L[ℝ] ℝ) S p :=
    (hasFDerivWithinAt_const (δ p) p S).congr_of_eventuallyEq (hloc p hp) rfl
  obtain ⟨v,hv⟩ := hKn
  have hp₀ : ((0:ℝ),v) ∈ S := ⟨mem_univ _,hv⟩
  obtain ⟨n,hn⟩ := unitExp_eq_iff.mp (hδexp _ hp₀)
  refine ⟨n,fun w hw s ↦ ?_⟩
  have H := (convex_univ.prod hK).is_const_of_fderivWithin_eq_zero
    (fun p hp ↦ (hd p hp).differentiableWithinAt)
    (fun p hp ↦ (hd p hp).fderivWithin (hs p hp)) (show (s,w) ∈ S from ⟨mem_univ _,hw⟩) hp₀
  exact H.trans (by simpa only [zero_add] using hn)

end GPFilament.RelativePhase

end
