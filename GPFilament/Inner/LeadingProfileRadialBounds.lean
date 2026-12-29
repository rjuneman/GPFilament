/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTail
public import GPFilament.Planar.RadialDerivatives
public import GPFilament.Planar.RadialWeights
import GPFilament.Basic.ProfileInfinity

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

open scoped ContDiff

theorem radialOrder_const_mul {n : ℕ} {A s : ℝ} {f : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (c : ℝ) : HasRadialOrder n (|c| * A) s (fun r => c * f r) := by
  intro j hj r hr
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf j hj r hr) (abs_nonneg c)).trans_eq (by ring)

theorem radialOrder_add {n : ℕ} {A B s : ℝ} {f g : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (hg : HasRadialOrder n B s g)
    (hfc : ContDiffOn ℝ ∞ f (Ioi 0)) (hgc : ContDiffOn ℝ ∞ g (Ioi 0)) :
    HasRadialOrder n (A + B) s (f + g) := by
  intro j hj r hr
  have hn := Ioi_mem_nhds (zero_lt_one.trans_le hr)
  rw [iteratedDeriv_add ((hfc.contDiffAt hn).of_le (by simp)) ((hgc.contDiffAt hn).of_le (by simp))]
  exact ((abs_add_le ..).trans (add_le_add (hf j hj r hr) (hg j hj r hr))).trans_eq (by ring)

theorem radialOrder_mono_exponent {n : ℕ} {A s t : ℝ} {f : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (hA : 0 ≤ A) (hst : s ≤ t) : HasRadialOrder n A t f :=
  fun j hj r hr => (hf j hj r hr).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (sub_le_sub_right hst _)) hA)

theorem radialOrder_mul {n : ℕ} {A B s t : ℝ} {f g : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (hg : HasRadialOrder n B t g)
    (hfc : ContDiffOn ℝ ∞ f (Ioi 0)) (hgc : ContDiffOn ℝ ∞ g (Ioi 0))
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    HasRadialOrder n (2 ^ n * A * B) (s + t) (f * g) := by
  intro j hj r hr
  have hr₀ := zero_lt_one.trans_le hr
  have hn := Ioi_mem_nhds hr₀
  rw [iteratedDeriv_mul ((hfc.contDiffAt hn).of_le (by simp)) ((hgc.contDiffAt hn).of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      |(j.choose i : ℝ) * iteratedDeriv i f r * iteratedDeriv (j - i) g r| ≤
        (j.choose i : ℝ) * (A * B * r ^ (s + t - j)) := by
    have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub hij
    have he : r ^ (s - i) * r ^ (t - (j - i : ℕ)) = r ^ (s + t - j) := by
      rw [← Real.rpow_add hr₀, hcast]
      congr 1
      ring
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.choose i : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((mul_le_mul (hf i (hij.trans hj) r hr) (hg _ ((Nat.sub_le ..).trans hj) r hr)
        (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hr₀.le _))).trans_eq ?_) (by positivity)
    rw [← he]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (by positivity : 0 ≤ A * B * r ^ (s + t - j))
  exact h.trans_eq (by ring)

def RadialBound (n : ℕ) (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ ∃ A ≥ 0, HasRadialOrder n A s f

theorem RadialBound.ofEq {n : ℕ} {s : ℝ} {f g : ℝ → ℝ}
    (hf : RadialBound n s f) (h : EqOn g f (Ioi 0)) : RadialBound n s g := by
  obtain ⟨hs,A,hA,hf⟩ := hf
  refine ⟨hs.congr h,A,hA,fun j hj r hr ↦ ?_⟩
  have H : g =ᶠ[𝓝 r] f := (show ∀ᶠ x in 𝓝 r, x ∈ Ioi (0:ℝ) from Ioi_mem_nhds (zero_lt_one.trans_le hr)).mono h
  rw [(H.iteratedDeriv j).self_of_nhds]
  exact hf j hj r hr

theorem RadialBound.weaken {n : ℕ} {s t : ℝ} {f : ℝ → ℝ}
    (hf : RadialBound n s f) (hst : s ≤ t) : RadialBound n t f := by
  obtain ⟨hs,A,hA,hf⟩ := hf
  exact ⟨hs,A,hA,radialOrder_mono_exponent hf hA hst⟩

theorem RadialBound.rpow (n : ℕ) (s : ℝ) : RadialBound n s (fun r ↦ r ^ s) := by
  refine ⟨fun r hr ↦ ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hr)).contDiffWithinAt), ?_⟩
  exact exists_rpow_radialOrder n s

theorem RadialBound.add {n : ℕ} {s : ℝ} {f g : ℝ → ℝ}
    (hf : RadialBound n s f) (hg : RadialBound n s g) : RadialBound n s (f+g) := by
  obtain ⟨hs,A,hA,hf⟩ := hf
  obtain ⟨ht,B,hB,hg⟩ := hg
  exact ⟨hs.add ht,A+B,add_nonneg hA hB,radialOrder_add hf hg hs ht⟩

theorem RadialBound.mul {n : ℕ} {s t : ℝ} {f g : ℝ → ℝ}
    (hf : RadialBound n s f) (hg : RadialBound n t g) : RadialBound n (s+t) (f*g) := by
  obtain ⟨hs,A,hA,hf⟩ := hf
  obtain ⟨ht,B,hB,hg⟩ := hg
  exact ⟨hs.mul ht,2^n*A*B,by positivity,radialOrder_mul hf hg hs ht hA hB⟩

theorem RadialBound.scale {n : ℕ} {s : ℝ} {f : ℝ → ℝ}
    (hf : RadialBound n s f) (c : ℝ) : RadialBound n s (fun r ↦ c * f r) := by
  obtain ⟨hs,A,hA,hf⟩ := hf
  exact ⟨contDiffOn_const.mul hs, |c| * A,by positivity,radialOrder_const_mul hf c⟩

theorem RadialBound.sub {n : ℕ} {s : ℝ} {f g : ℝ → ℝ}
    (hf : RadialBound n s f) (hg : RadialBound n s g) : RadialBound n s (f-g) :=
  (hf.add (hg.scale (-1))).ofEq (fun r _ ↦ by simp [sub_eq_add_neg])

theorem RadialBound.deriv {n : ℕ} {s : ℝ} {f : ℝ → ℝ}
    (hf : RadialBound (n+1) s f) : RadialBound n (s-1) (deriv f) := by
  obtain ⟨hs,A,hA,hf⟩ := hf
  refine ⟨hs.deriv_of_isOpen isOpen_Ioi (by simp), A,hA, fun j hj r hr ↦ ?_⟩
  rw [← iteratedDeriv_succ']
  rw [show s-1-(j:ℝ) = s-((j+1:ℕ):ℝ) by push_cast; ring]
  exact hf (j+1) (by omega) r hr

theorem RadialBound.const (n : ℕ) (c : ℝ) : RadialBound n 0 (fun _ ↦ c) :=
  ((RadialBound.rpow n 0).scale c).ofEq (fun r _ ↦ by simp)

theorem profile_defect_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-2) (fun r ↦ 1 - w r) := by
  choose C hC using fun j ↦ hw.exists_iteratedDeriv_one_sub_bound j
  let A := ∑ j ∈ Finset.range (n+1), |C j|
  refine ⟨contDiffOn_const.sub hw.contDiffOn_infty,A,Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _),?_⟩
  intro j hj r hr
  have h := hC j r hr
  have hh : C j ≤ A := (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have he : r ^ ((-2:ℝ) - j) = (r^(j+2:ℕ))⁻¹ := by
    rw [show (-2:ℝ)-j = -((j+2:ℕ):ℝ) by push_cast; ring,Real.rpow_neg (by positivity),Real.rpow_natCast]
  rw [he, ← div_eq_mul_inv]
  exact h.trans (div_le_div_of_nonneg_right hh (by positivity))

theorem profile_deriv_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-3) (deriv w) := by
  have H := ((profile_defect_order hw (n+1)).deriv.scale (-1))
  have he : (-2:ℝ)-1 = -3 := by norm_num
  rw [he] at H
  refine H.ofEq (fun r hr ↦ ?_)
  have h := ((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have H : HasDerivAt (fun x ↦ 1 - w x) (-deriv w r) r := by simpa using h.const_sub 1
  change _ = -1 * deriv (fun x ↦ 1 - w x) r
  rw [H.deriv]
  ring

theorem profile_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n 0 w :=
  ((RadialBound.const n 1).sub ((profile_defect_order hw n).weaken (by norm_num))).ofEq
    (fun r _ ↦ by change w r = 1 - (1 - w r); ring)

private theorem exists_profile_inv_radialOrder {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ HasRadialOrder n C 0 (fun r => (w r)⁻¹) := by
  let f := fun r => (w r)⁻¹
  let c := w 1
  have hc : 0 < c := hw.pos one_pos
  have hl r (hr : 1 ≤ r) : c ≤ w r :=
    hw.toGL.strictMonoOn.monotoneOn (by norm_num : (1 : ℝ) ∈ Ici 0) (zero_le_one.trans hr) hr
  have hf : ContDiffOn ℝ ∞ f (Ioi 0) := hw.contDiffOn_infty.inv fun r hr => (hw.pos hr).ne'
  induction n with
  | zero =>
    refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun j hj r hr => ?_⟩
    rw [Nat.le_zero.mp hj, iteratedDeriv_zero]
    simp only [abs_inv, abs_of_pos (hw.pos (zero_lt_one.trans_le hr)), Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    exact inv_anti₀ hc (hl r hr)
  | succ n ih =>
    obtain ⟨D, hD, hD'⟩ := ih
    obtain ⟨B, hB, hB'⟩ := (profile_order hw (n + 1)).2
    let M := (2 : ℝ) ^ (n + 1) * B * D / c
    refine ⟨max D M, hD.trans (le_max_left ..), fun j hj r hr => ?_⟩
    have hr₀ := zero_lt_one.trans_le hr
    by_cases hj' : j ≤ n
    · exact (hD' j hj' r hr).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hr₀.le _))
    have hjn : j = n + 1 := by omega
    subst j
    have hn := Ioi_mem_nhds hr₀
    have he : (w * f) =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) := by
      filter_upwards [hn] with t ht using mul_inv_cancel₀ (hw.pos ht).ne'
    have hsum : ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) *
        iteratedDeriv i w r * iteratedDeriv (n + 1 - i) f r = 0 := by
      rw [← iteratedDeriv_mul ((hw.contDiffOn_infty.contDiffAt hn).of_le (by simp))
        ((hf.contDiffAt hn).of_le (by simp)), he.iteratedDeriv_eq]
      rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n)]
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hsum
    let T := ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
      iteratedDeriv (i + 1) w r * iteratedDeriv (n + 1 - (i + 1)) f r
    have heq : w r * iteratedDeriv (n + 1) f r = -T := by linarith
    have hT : |T| ≤ (2 : ℝ) ^ (n + 1) * (B * D * r ^ (-(n + 1 : ℝ))) := by
      unfold T
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            (B * D * r ^ (-(n + 1 : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n + 1).choose (i + 1) : ℝ)), mul_assoc]
          refine mul_le_mul_of_nonneg_left
            ((mul_le_mul (hB' (i + 1) (by omega) r hr) (hD' (n + 1 - (i + 1)) (by omega) r hr)
              (abs_nonneg _) (by positivity)).trans_eq ?_) (by positivity)
          rw [mul_mul_mul_comm B, ← Real.rpow_add hr₀, Nat.cast_sub (show i + 1 ≤ n + 1 by omega)]
          push_cast
          congr 2
          ring
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have he : ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) = (2 : ℝ) ^ (n + 1) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at he
          linarith
    have habs := congrArg abs heq
    rw [abs_mul, abs_of_pos (hw.pos hr₀), abs_neg] at habs
    have hgoal : |iteratedDeriv (n + 1) f r| ≤ M * r ^ (0 - ((n + 1 : ℕ) : ℝ)) := by
      have h := (mul_le_mul_of_nonneg_right (hl r hr) (abs_nonneg (iteratedDeriv (n + 1) f r))).trans
        (habs.trans_le hT)
      unfold M
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      push_cast
      rw [zero_sub]
      nlinarith
    exact hgoal.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _))

theorem profile_inv_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n 0 (fun r ↦ (w r)⁻¹) :=
  ⟨hw.contDiffOn_infty.inv (fun _ hr ↦ (hw.pos hr).ne'), exists_profile_inv_radialOrder hw n⟩

theorem profile_deriv_ratio_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-3) (fun r ↦ deriv w r / w r) := by
  have H := (profile_deriv_order hw n).mul (profile_inv_order hw n)
  rw [add_zero] at H
  exact H.ofEq (fun _ _ ↦ by rfl)

theorem profile_sq_defect_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-2) (fun r ↦ 1 - w r ^ 2) := by
  have H := (profile_defect_order hw n).mul ((RadialBound.const n 1).add (profile_order hw n))
  rw [add_zero] at H
  exact H.ofEq (fun r _ ↦ by change 1-w r^2 = (1-w r)*(1+w r); ring)

theorem log_radial_order (n : ℕ) (s : ℝ) (hs : 0 < s) : RadialBound n s Real.log := by
  obtain ⟨A,hA,hP⟩ := exists_rpow_radialOrder n (-1)
  refine ⟨Real.contDiffOn_log.mono (fun _ hr ↦ ne_of_gt hr), max s⁻¹ A,
    (inv_nonneg.mpr hs.le).trans (le_max_left _ _), ?_⟩
  intro j hj r hr
  cases j with
  | zero =>
    simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero,abs_of_nonneg (Real.log_nonneg hr)]
    exact (by simpa [div_eq_mul_inv,mul_comm] using Real.log_le_rpow_div (zero_le_one.trans hr) hs :
      Real.log r ≤ s⁻¹ * r^s).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (zero_le_one.trans hr) _))
  | succ j =>
    rw [iteratedDeriv_succ',Real.deriv_log']
    have H := hP j (by omega) r hr
    simp_rw [Real.rpow_neg_one] at H
    exact H.trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith))
      (Real.rpow_nonneg (zero_le_one.trans hr) _) ((inv_nonneg.mpr hs.le).trans (le_max_left _ _)))

private def Q (w : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv w) r + r⁻¹ * deriv w r

private theorem Q_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-4) (Q w) := by
  have H := (profile_deriv_order hw (n+1)).deriv
  have H' := (RadialBound.rpow n (-1)).mul (profile_deriv_order hw n)
  have he : (-3:ℝ)-1 = -4 := by norm_num
  have he' : (-1:ℝ)+(-3) = -4 := by norm_num
  rw [he] at H
  rw [he'] at H'
  exact (H.add H').ofEq (fun r _ ↦ by simp [Q,Real.rpow_neg_one])

theorem profile_ratio_defect_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-5) (fun r ↦ (r^3)⁻¹ - deriv w r / w r) := by
  let f (r : ℝ) := Q w r * (w r)⁻¹
  have hF := (Q_order hw (n+1)).mul (profile_inv_order hw (n+1))
  have hF' := hF.deriv
  have hD := ((profile_sq_defect_order hw n).mul (profile_inv_order hw n)).mul (profile_inv_order hw n)
  have hr := RadialBound.rpow n (-3)
  have hi := ((profile_inv_order hw n).mul (profile_inv_order hw n)).scale (1/2)
  have H := (hD.mul hr)
  have H' := hF'.mul hi
  norm_num at H H'
  apply ((H.add H').scale (-1)).ofEq
  intro r hr
  have he (r : ℝ) (hr : 0 < r) : 1 - w r^2 = (r^2)⁻¹ - f r := by
    have H := hw.ode r hr
    dsimp [f,Q]
    field_simp [hr.ne',(hw.pos hr).ne'] at H ⊢
    linear_combination H
  have hEq : (fun r ↦ 1 - w r^2) =ᶠ[𝓝 r] fun r ↦ (r^2)⁻¹ - f r :=
    (show ∀ᶠ x in 𝓝 r, x ∈ Ioi (0:ℝ) from Ioi_mem_nhds hr).mono (fun r hr ↦ he r hr)
  have hwr := ((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hleft : HasDerivAt (fun x ↦ 1 - w x ^ 2) (-(2 * w r ^ 1 * deriv w r)) r := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply] using (hwr.pow 2).const_sub 1
  have hright : HasDerivAt (fun x ↦ (x^2)⁻¹ - f x)
      (-(2 * r ^ 1 * 1) / (r ^ 2) ^ 2 - deriv f r) r := by
    convert ((((hasDerivAt_id r).pow 2).inv (pow_ne_zero _ hr.ne')).sub
      (((show ContDiffOn ℝ ∞ f (Ioi 0) from hF.1).contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt)
      using 1 <;> rfl
  have hODE := hEq.deriv_eq
  rw [hleft.deriv,hright.deriv] at hODE
  have hdef : Q w * (fun r ↦ (w r)⁻¹) = f := rfl
  simp only [hdef, Pi.mul_apply, Pi.add_apply]
  field_simp [hr.ne',(hw.pos hr).ne'] at hODE ⊢
  linear_combination hODE

theorem inv_nat_pow_order (n k : ℕ) :
    RadialBound n (-(k:ℝ)) (fun r ↦ (r^k)⁻¹) :=
  (RadialBound.rpow n (-(k:ℝ))).ofEq (fun r hr ↦ by
    change (r^k)⁻¹ = r^(-(k:ℝ))
    rw [Real.rpow_neg (le_of_lt hr), Real.rpow_natCast])

theorem remainderPhase_radial_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-3) (remainderPhase w 0) := by
  let hlog := log_radial_order n (1/2) (by norm_num)
  have hl := hlog.add ((RadialBound.const n 1).weaken (by norm_num))
  have hl' := (hlog.mul hlog).sub ((hlog.scale 2).weaken (by norm_num))
  have h₁ := (inv_nat_pow_order n 3).scale (-2)
  have h₂ := (profile_ratio_defect_order hw n).mul hl
  have h₃ := ((profile_deriv_ratio_order hw n).mul hl').mul (inv_nat_pow_order n 2)
  have h₁' : RadialBound n (-3) (fun r ↦ -2 * (r^3)⁻¹) := by norm_num at h₁ ⊢; exact h₁
  refine ((h₁'.add (h₂.weaken (by norm_num))).add (h₃.weaken (by norm_num))).ofEq ?_
  intro r _
  simp only [remainderPhase, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, add_zero, div_eq_mul_inv]
  ring

theorem remainderAmplitude_radial_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    RadialBound n (-1) (remainderAmplitude w 0) := by
  let hlog := log_radial_order n (1/2) (by norm_num)
  have hl := ((RadialBound.const n 1).weaken (by norm_num : (0:ℝ) ≤ 1/2+1/2)).sub (hlog.mul hlog)
  have hl' := hlog.sub ((RadialBound.const n 1).weaken (by norm_num))
  have h₁ := hl.mul (inv_nat_pow_order n 3)
  have h₂ := ((profile_deriv_ratio_order hw n).mul hl').mul (inv_nat_pow_order n 2)
  have h₃ := (((profile_sq_defect_order hw n).mul hlog).mul (inv_nat_pow_order n 1)).scale (-1)
  have h₄ := profile_deriv_ratio_order hw n
  refine ((((h₁.weaken (by norm_num)).add (h₂.weaken (by norm_num))).add
    (h₃.weaken (by norm_num))).add (h₄.weaken (by norm_num))).ofEq ?_
  intro r _
  simp only [remainderAmplitude, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
    pow_one, div_eq_mul_inv]
  ring

theorem remainderPhase_affine (w : ℝ → ℝ) (c r : ℝ) :
    remainderPhase w c r = remainderPhase w 0 r - c * (deriv w r / w r) := by
  simp only [remainderPhase, div_eq_mul_inv, add_zero]
  ring

theorem remainderAmplitude_affine (w : ℝ → ℝ) (c r : ℝ) :
    remainderAmplitude w c r = remainderAmplitude w 0 r - c * r⁻¹ := by
  simp only [remainderAmplitude,div_eq_mul_inv]
  ring

end LeadingProfile
end GPFilament
