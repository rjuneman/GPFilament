/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! Quaternion lifts and the boundary connection used to quantify the signed area of a sphere map. -/

@[expose] public section

open Filter Set Metric MeasureTheory Quaternion
open scoped Topology ContDiff InnerProductSpace Quaternion ComplexConjugate

noncomputable section

namespace GPFilament.SphereArea

local notation "ℝ²p" => ℝ × ℝ
local notation "iQ" => ((Complex.I : ℂ) : ℍ)

scoped instance : MeasurableSpace ℍ := borel ℍ

scoped instance : BorelSpace ℍ := ⟨rfl⟩

local instance : StarModule ℝ ℍ where
  star_smul r q := by ext <;> simp

theorem qstar_one {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  rfl

theorem qmul_star_one {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  rfl

private theorem pure_sq {a : ℍ} (har : a.re = 0) (ha : ‖a‖ = 1) : a * a = -1 := by
  have h := qstar_one ha
  have hs : star a = -a := QuaternionAlgebra.star_eq_neg.mpr har
  rw [hs, neg_mul] at h
  exact neg_eq_iff_eq_neg.mp h

private def quaternionStep (a b : ℍ) : ℍ :=
  ‖1 - b * a‖⁻¹ • (1 - b * a)

private theorem step_properties {a b : ℍ} (ha : a * a = -1) (hb : b * b = -1)
    (hne : 1 - b * a ≠ 0) :
    ‖quaternionStep a b‖ = 1 ∧ quaternionStep a b * a = b * quaternionStep a b := by
  refine ⟨?_, ?_⟩
  · rw [quaternionStep, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [quaternionStep, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [sub_mul, one_mul, mul_assoc b a a, ha, mul_neg_one, mul_sub, mul_one,
      ← mul_assoc b b a, hb, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]

private theorem step_ne {a b : ℍ} (ha : a * a = -1) (hab : b ≠ -a) : 1 - b * a ≠ 0 := by
  intro h
  have h' : b * a = 1 := (sub_eq_zero.mp h).symm
  have he := congrArg (· * a) h'
  rw [mul_assoc, ha, mul_neg_one, one_mul] at he
  exact hab (neg_eq_iff_eq_neg.mp he)

private theorem iQ_norm : ‖iQ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num

private theorem iQ_sq : iQ * iQ = -1 := pure_sq Complex.I_re iQ_norm

private theorem initialLift (a : ℍ) (ha : ‖a‖ = 1) (har : a.re = 0) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ q * iQ = a * q := by
  by_cases h : a = -iQ
  · subst a
    refine ⟨⟨0, 0, 1, 0⟩, ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      norm_num
    · ext <;> simp
  · exact ⟨_, step_properties iQ_sq (pure_sq har ha) (step_ne iQ_sq h)⟩

/-- Lift a unit imaginary quaternion map by successive unit rotations along a subdivided radial segment. -/
theorem smoothLiftOnBall {u : ℝ²p → ℍ} (hu : ContDiff ℝ ∞ u)
    (hn : ∀ p, ‖u p‖ = 1) (hr : ∀ p, (u p).re = 0) {R : ℝ} (hR : 0 < R) :
    ∃ q : ℝ²p → ℍ, Measurable q ∧ ContDiffOn ℝ ∞ q (ball 0 R) ∧
      ∀ p ∈ ball (0 : ℝ²p) R, ‖q p‖ = 1 ∧ q p * iQ = u p * q p := by
  obtain ⟨q₀, hq₀, hq₀'⟩ := initialLift (u 0) (hn _) (hr _)
  have hc : IsCompact (closedBall (0 : ℝ²p) R) := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hu.continuous.continuousOn) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ + 1)
  have hN0 : 0 < (N : ℝ) := by linarith [div_pos hR hδ]
  have hsmall : R / (N : ℝ) < δ := by
    apply (div_lt_iff₀ hN0).mpr
    have := (div_lt_iff₀ hδ).mp (show R / δ < (N : ℝ) by linarith)
    linarith
  let w (k : ℕ) (p : ℝ²p) := u ((k / (N : ℝ)) • p)
  have hw (k : ℕ) : ContDiff ℝ ∞ (w k) := by unfold w; fun_prop
  have hm (p : ℝ²p) (hp : p ∈ ball (0 : ℝ²p) R) {k : ℕ} (hk : k ≤ N) :
      ((k / (N : ℝ)) • p) ∈ closedBall (0 : ℝ²p) R := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg p) ((div_le_one hN0).mpr (by exact_mod_cast hk))).trans
      ((by simpa [mem_ball, dist_zero_right] using hp) : ‖p‖ < R).le
  have hstep (k : ℕ) (hk : k < N) (p : ℝ²p) (hp : p ∈ ball (0 : ℝ²p) R) :
      1 - w (k+1) p * w k p ≠ 0 := by
    apply step_ne (pure_sq (hr _) (hn _))
    intro hh
    have hh' := hδu _ (hm p hp (Nat.succ_le_of_lt hk)) _ (hm p hp hk.le)
      (show dist (((k+1 : ℕ) / (N : ℝ)) • p) ((k / (N : ℝ)) • p) < δ by
        rw [dist_eq_norm, ← sub_smul, show ((k+1 : ℕ) : ℝ) / N - k / N = 1 / N by push_cast; ring]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
        exact ((div_lt_div_iff_of_pos_right hN0).mpr (by simpa [mem_ball, dist_zero_right] using hp)).trans hsmall)
    change dist (w (k+1) p) (w k p) < 1 at hh'
    change w (k+1) p = -w k p at hh
    rw [hh, dist_eq_norm, show -w k p - w k p = -(2 * w k p) by noncomm_ring,
      norm_neg, norm_mul, show ‖w k p‖ = 1 from hn _, mul_one] at hh'
    have hn2 : ‖(2 : ℍ)‖ = 2 := by
      rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) from rfl, Quaternion.norm_coe]
      norm_num
    linarith
  have lift (k : ℕ) (hk : k ≤ N) : ∃ q : ℝ²p → ℍ, Measurable q ∧ ContDiffOn ℝ ∞ q (ball 0 R) ∧
      ∀ p ∈ ball (0 : ℝ²p) R, ‖q p‖ = 1 ∧ q p * iQ = w k p * q p := by
    induction k with
    | zero =>
      exact ⟨fun _ ↦ q₀, measurable_const, contDiffOn_const, fun _ _ ↦ ⟨hq₀, by simpa [w] using hq₀'⟩⟩
    | succ k ih =>
      obtain ⟨q, hqm, hqs, hq⟩ := ih (by omega)
      have hd : ContDiff ℝ ∞ (fun p ↦ 1 - w (k+1) p * w k p) := by fun_prop
      have hds := hd.contDiffOn (s := ball (0 : ℝ²p) R)
      have hns := hds.norm ℝ (hstep k (by omega))
      have hstepM : Measurable (fun p ↦ quaternionStep (w k p) (w (k+1) p)) :=
        (hd.continuous.measurable.norm.inv).smul hd.continuous.measurable
      refine ⟨fun p ↦ quaternionStep (w k p) (w (k+1) p) * q p, hstepM.mul hqm,
        ((hns.inv fun p hp ↦ norm_ne_zero_iff.mpr (hstep k (by omega) p hp)).smul hds).mul hqs, ?_⟩
      intro p hp
      obtain ⟨hnp, hep⟩ := hq p hp
      obtain ⟨hn', he'⟩ := step_properties (pure_sq (hr _) (hn _)) (pure_sq (hr _) (hn _))
        (hstep k (by omega) p hp)
      constructor
      · rw [norm_mul, hn', hnp, mul_one]
      · rw [mul_assoc, hep, ← mul_assoc, he', mul_assoc]
  obtain ⟨q, hqm, hq, hqu⟩ := lift N le_rfl
  exact ⟨q, hqm, hq, fun p hp ↦ by simpa [w, hN0.ne'] using hqu p hp⟩

def partI : ℍ →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 1).comp Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap

private theorem commutator_i (p : ℍ) :
    p * iQ - iQ * p = ⟨0, 0, 2 * p.imK, -2 * p.imJ⟩ := by
  ext <;> simp <;> ring

private theorem re_cyclic (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem curvature_algebra {q s t u us ut : ℍ} (hq : ‖q‖ = 1)
    (hu : q * iQ = u * q)
    (hS : s * iQ = us * q + u * s) (hT : t * iQ = ut * q + u * t)
    (hps : star s * q + star q * s = 0) (hpt : star t * q + star q * t = 0) :
    -(u * us * ut).re = -2 * (star s * t - star t * s).imI := by
  let p := star q * s
  let r := star q * t
  have hp : star p = -p := by
    change star (star q * s) = -p
    rw [star_mul, star_star]
    exact eq_neg_of_add_eq_zero_left hps
  have hr : star r = -r := by
    change star (star q * t) = -r
    rw [star_mul, star_star]
    exact eq_neg_of_add_eq_zero_left hpt
  have hp' : s = q * p := by simp [p, ← mul_assoc, qmul_star_one hq]
  have hr' : t = q * r := by simp [r, ← mul_assoc, qmul_star_one hq]
  have hu' : u = q * iQ * star q := by rw [hu, mul_assoc, qmul_star_one hq, mul_one]
  have hs' : us = q * (p * iQ - iQ * p) * star q := by
    calc
      us = (us * q) * star q := by rw [mul_assoc, qmul_star_one hq, mul_one]
      _ = (s * iQ - u * s) * star q := by rw [hS, add_sub_cancel_right]
      _ = _ := by
        rw [hp', hu', show q * iQ * star q * (q * p) = q * iQ * p by
          rw [mul_assoc, ← mul_assoc (star q), qstar_one hq, one_mul]]
        noncomm_ring
  have ht' : ut = q * (r * iQ - iQ * r) * star q := by
    calc
      ut = (ut * q) * star q := by rw [mul_assoc, qmul_star_one hq, mul_one]
      _ = (t * iQ - u * t) * star q := by rw [hT, add_sub_cancel_right]
      _ = _ := by
        rw [hr', hu', show q * iQ * star q * (q * r) = q * iQ * r by
          rw [mul_assoc, ← mul_assoc (star q), qstar_one hq, one_mul]]
        noncomm_ring
  have hcancel (x : ℍ) : star q * (q * x) = x := by rw [← mul_assoc, qstar_one hq, one_mul]
  rw [hu', hs', ht', hp', hr']
  simp only [star_mul, mul_assoc, hcancel, hp, hr]
  have hre (z : ℍ) : (q * (z * star q)).re = z.re := by
    rw [re_cyclic q, mul_assoc, qstar_one hq, mul_one]
  rw [show iQ * ((p * iQ - iQ * p) * ((r * iQ - iQ * r) * star q)) =
    (iQ * (p * iQ - iQ * p) * (r * iQ - iQ * r)) * star q by noncomm_ring, hre]
  have hpr : p.re = 0 := by
    have := congrArg (fun w : ℍ ↦ w.re) hp
    simp at this
    linarith
  have hrr : r.re = 0 := by
    have := congrArg (fun w : ℍ ↦ w.re) hr
    simp at this
    linarith
  simp [commutator_i, hpr, hrr]
  ring

local notation "ex" => ((1, 0) : ℝ²p)
local notation "ey" => ((0, 1) : ℝ²p)

/-- The component along the fixed imaginary unit of the left logarithmic derivative. -/
def conn (q : ℝ²p → ℍ) (d : ℝ²p) (p : ℝ²p) : ℝ :=
  partI (star (q p) * fderiv ℝ q p d)

theorem deriv_horizontal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ²p → F} {p : ℝ²p} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ ↦ f (s, p.2)) (fderiv ℝ f p ex) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _))

theorem deriv_vertical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ²p → F} {p : ℝ²p} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v : ℝ ↦ f (p.1, v)) (fderiv ℝ f p ey) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1 : HasDerivAt (fun _ : ℝ ↦ p.1) 0 p.2).prodMk (hasDerivAt_id p.2))

private theorem conn_diff {q : ℝ²p → ℍ} {p : ℝ²p} (hq : ContDiffAt ℝ ∞ q p) (e d : ℝ²p) :
    fderiv ℝ (conn q d) p e =
      (star (fderiv ℝ q p e) * fderiv ℝ q p d +
        star (q p) * (fderiv ℝ (fderiv ℝ q) p e) d).imI := by
  have hD := ((ContinuousLinearMap.apply ℝ ℍ d).hasFDerivAt.comp p
    ((hq.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)).hasFDerivAt)
  have h := partI.hasFDerivAt.comp p
    ((hq.differentiableAt (by simp)).hasFDerivAt.star.mul' hD)
  have heq := congrArg (fun L : ℝ²p →L[ℝ] ℝ ↦ L e) h.fderiv
  exact heq.trans (by
    change (star (q p) * ((fderiv ℝ (fderiv ℝ q) p e) d) +
      star (fderiv ℝ q p e) * fderiv ℝ q p d).imI = _
    rw [add_comm])

/-- The signed area density is minus twice the exterior derivative of the connection. -/
theorem curvature {u q : ℝ²p → ℍ} {R : ℝ} {p : ℝ²p} (hp : p ∈ ball 0 R)
    (hu : ContDiff ℝ ∞ u) (hq : ContDiffOn ℝ ∞ q (ball 0 R))
    (hqu : ∀ p ∈ ball 0 R, ‖q p‖ = 1 ∧ q p * iQ = u p * q p) :
    -((u p * fderiv ℝ u p ex) * fderiv ℝ u p ey).re =
      -2 * (fderiv ℝ (conn q ey) p ex - fderiv ℝ (conn q ex) p ey) := by
  have hqAt := (hq p hp).contDiffAt (isOpen_ball.mem_nhds hp)
  have hqp := (hqAt.differentiableAt (by simp)).hasFDerivAt
  have hup := (hu.differentiable (by simp) p).hasFDerivAt
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ ball (0 : ℝ²p) R := isOpen_ball.mem_nhds hp
  have hd (d : ℝ²p) : fderiv ℝ q p d * iQ = fderiv ℝ u p d * q p + u p * fderiv ℝ q p d := by
    have h := (hup.mul' hqp).congr_of_eventuallyEq
      (hnear.mono (fun x hx ↦ (hqu x hx).2))
    have hh := congrArg (fun L : ℝ²p →L[ℝ] ℍ ↦ L d) ((hqp.mul_const' iQ).fderiv.symm.trans h.fderiv)
    exact hh.trans (add_comm _ _)
  have hn (d : ℝ²p) : star (fderiv ℝ q p d) * q p + star (q p) * fderiv ℝ q p d = 0 := by
    have h := (hqp.star.mul' hqp).congr_of_eventuallyEq
      (hnear.mono (fun x hx ↦ (qstar_one (hqu x hx).1).symm))
    have hh := congrArg (fun L : ℝ²p →L[ℝ] ℍ ↦ L d) h.fderiv
    rw [(hasFDerivAt_const (1 : ℍ) p).fderiv] at hh
    change (0 : ℍ) = star (q p) * fderiv ℝ q p d + star (fderiv ℝ q p d) * q p at hh
    rw [add_comm, ← hh]
  rw [curvature_algebra (hqu p hp).1 (hqu p hp).2 (hd ex) (hd ey) (hn ex) (hn ey),
    conn_diff hqAt ex ey, conn_diff hqAt ey ex, hqAt.isSymmSndFDerivAt (by simp) ex ey]
  simp

def complexPart : ℍ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 0).comp
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap).prod partI)

theorem edge_ratio {a b u : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hai : a * iQ = u * a) (hbi : b * iQ = u * b) :
    let z := complexPart (star a * b)
    (z : ℍ) = star a * b ∧ ‖z‖ = 1 := by
  let h := star a * b
  have he : iQ * star a = star a * u := by
    have hh := congrArg (fun x ↦ star a * x * star a) hai
    simpa [← mul_assoc, qstar_one ha, mul_assoc (star a * u), qmul_star_one ha] using hh
  have hc : iQ * h = h * iQ := by
    change iQ * (star a * b) = (star a * b) * iQ
    rw [← mul_assoc, he, mul_assoc, mul_assoc, hbi]
  have hJ := congrArg (fun w : ℍ ↦ w.imK) hc
  have hK := congrArg (fun w : ℍ ↦ w.imJ) hc
  have hJ₀ : h.imJ = 0 := by
    have e : h.imJ = -h.imJ := by simpa using hJ
    linarith
  have hK₀ : h.imK = 0 := by
    have e : -h.imK = h.imK := by simpa using hK
    linarith
  have hh : ((complexPart h : ℂ) : ℍ) = h := by
    ext <;> first | rfl | exact hJ₀.symm | exact hK₀.symm
  have hnorm (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [pow_two]
  exact ⟨hh, by change ‖complexPart h‖ = 1; rw [← hnorm, hh]; dsimp only [h]; rw [norm_mul, Quaternion.norm_star, ha, hb, mul_one]⟩

private theorem edge_log_deriv {a b u da db : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hai : a * iQ = u * a) (hbi : b * iQ = u * b)
    (hd : star da * a + star a * da = 0) :
    (conj (complexPart (star a * b)) * complexPart (star da * b + star a * db)).im =
      (star b * db).imI - (star a * da).imI := by
  let h := star a * b
  let z := complexPart h
  obtain ⟨hh, hn⟩ := edge_ratio ha hb hai hbi
  change (z : ℍ) = h at hh
  change ‖z‖ = 1 at hn
  have hs : star h * star a = star b := by simp [h, mul_assoc, qmul_star_one ha]
  have hh' : a * h = b := by simp [h, ← mul_assoc, qmul_star_one ha]
  have hm : star h * (star da * b + star a * db) =
      star b * db - star h * (star a * da) * h := by
    rw [mul_add, ← mul_assoc (star h) (star a), hs, ← hh',
      ← mul_assoc (star da), eq_neg_of_add_eq_zero_left hd]
    noncomm_ring
  have hc (w : ℍ) : (star h * w * h).imI = w.imI := by
    rw [← hh]
    have hn' : z.re ^ 2 + z.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using (show Complex.normSq z = 1 by rw [Complex.normSq_eq_norm_sq, hn, one_pow])
    simp
    linear_combination w.imI * hn'
  have he : (conj z * complexPart (star da * b + star a * db)).im =
      (star h * (star da * b + star a * db)).imI := by
    rw [← hh]
    simp [Complex.mul_im, complexPart, partI]
  change (conj z * _).im = _
  rw [he, hm, Quaternion.imI_sub, hc]

private theorem phase_integral {T : ℝ} (hT : 0 < T) {z : ℝ → ℂ} {A : ℝ → ℝ}
    (hAm : Measurable A) (hA : ∀ t ∈ Icc 0 T, ContinuousAt A t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (Complex.I * (A t : ℂ) * z t) t) :
    z T = Complex.exp (Complex.I * ((∫ t in (0 : ℝ)..T, A t : ℝ) : ℂ)) * z 0 := by
  let W (t : ℝ) := Complex.exp (-(Complex.I * ((∫ r in (0 : ℝ)..t, A r : ℝ) : ℂ))) * z t
  have dW (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt W 0 t := by
    have hcont : ContinuousOn A (Icc 0 t) :=
      fun r hr ↦ (hA r ⟨hr.1, hr.2.trans ht.2⟩).continuousWithinAt
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable_of_Icc ht.1) (hAm.stronglyMeasurable.stronglyMeasurableAtFilter) (hA t ht)
    convert ((hd.ofReal_comp.const_mul Complex.I).neg.cexp.mul (hz t ht)) using 1
    ring
  have hw := constant_of_derivWithin_zero
    (fun t ht ↦ (dW t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (dW t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ⟨ht.1, ht.2.le⟩))
    T ⟨hT.le, le_rfl⟩
  have h := congrArg (Complex.exp (Complex.I * ((∫ t in (0 : ℝ)..T, A t : ℝ) : ℂ)) * ·) hw
  simpa [W, ← mul_assoc, ← Complex.exp_add] using h

/-- For two lifts of the same edge, the connection difference integrates to the change in their relative phase. -/
theorem edge_phase {T : ℝ} (hT : 0 < T) {a b u da db : ℝ → ℍ}
    (ha : ∀ t ∈ Icc 0 T, HasDerivAt a (da t) t) (hb : ∀ t ∈ Icc 0 T, HasDerivAt b (db t) t)
    (hnear : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t,
      ‖a s‖ = 1 ∧ ‖b s‖ = 1 ∧ a s * iQ = u s * a s ∧ b s * iQ = u s * b s)
    (hAm : Measurable (fun s ↦ (star (b s) * db s).imI - (star (a s) * da s).imI))
    (hA : ∀ t ∈ Icc 0 T, ContinuousAt (fun s ↦ (star (b s) * db s).imI - (star (a s) * da s).imI) t) :
    complexPart (star (a T) * b T) =
      Complex.exp (Complex.I * (↑(∫ t in (0 : ℝ)..T, (star (b t) * db t).imI - (star (a t) * da t).imI) : ℂ)) *
        complexPart (star (a 0) * b 0) := by
  apply phase_integral (z := fun s : ℝ ↦ complexPart (star (a s) * b s)) hT hAm hA
  intro t ht
  let z := fun s ↦ complexPart (star (a s) * b s)
  let dz := complexPart (star (da t) * b t + star (a t) * db t)
  have hz : HasDerivAt z dz t := complexPart.hasFDerivAt.comp_hasDerivAt t ((ha t ht).star.mul (hb t ht))
  have hunit := (hnear t ht).mono fun s hs ↦ (edge_ratio hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).2
  have ha0 : (fun s ↦ star (a s) * a s) =ᶠ[𝓝 t] fun _ ↦ 1 :=
    (hnear t ht).mono fun _ hs ↦ qstar_one hs.1
  have ha' := (((ha t ht).star.mul (ha t ht)).congr_of_eventuallyEq ha0.symm).deriv
  simp only [deriv_const'] at ha'
  have hz0 : (fun s ↦ conj (z s) * z s) =ᶠ[𝓝 t] fun _ ↦ 1 := hunit.mono fun s hs ↦ by
    change conj (z s) * z s = 1
    change ‖z s‖ = 1 at hs
    rw [mul_comm, Complex.mul_conj', hs, Complex.ofReal_one, one_pow]
  have hz' := ((hz.star.mul hz).congr_of_eventuallyEq hz0.symm).deriv
  simp only [deriv_const'] at hz'
  have hre : (conj (z t) * dz).re = 0 := by
    have hh := congrArg Complex.re hz'
    simp [Complex.mul_re] at hh ⊢
    linarith
  obtain ⟨han, hbn, hai, hbi⟩ := (hnear t ht).self_of_nhds
  have hIm := edge_log_deriv (db := db t) han hbn hai hbi ha'.symm
  have hx : conj (z t) * dz = Complex.I * ((star (b t) * db t).imI - (star (a t) * da t).imI : ℝ) := by
    apply Complex.ext
    · rw [hre]; simp
    · simpa [z, dz] using hIm
  convert hz using 1
  have hh := congrArg (z t * ·) hx
  have hunitT : conj (z t) * z t = 1 := hz0.self_of_nhds
  rw [← mul_assoc, mul_comm (z t) (conj (z t)), hunitT, one_mul, mul_comm (z t)] at hh
  exact hh.symm

theorem conn_smooth {q : ℝ²p → ℍ} {R : ℝ} (hq : ContDiffOn ℝ ∞ q (ball 0 R)) (d : ℝ²p) :
    ContDiffOn ℝ ∞ (conn q d) (ball 0 R) := by
  have hd := (hq.fderivWithin isOpen_ball.uniqueDiffOn (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).congr
    (fun p hp ↦ (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hp)).symm)
  have hs : ContDiffOn ℝ ∞ (fun p ↦ star (q p)) (ball 0 R) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp_contDiffOn hq
  exact partI.contDiff.comp_contDiffOn (hs.mul (hd.clm_apply contDiffOn_const))


end GPFilament.SphereArea
