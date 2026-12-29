/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile

/-!
# Differentiated decay of the radial profile (node D3)

For the defect `u = 1 - w`, the equation has the constant mass `2`. At each order,
the equation differentiated two fewer times first gives a weaker decay bound.
This suffices for the nonlinear source and the radial derivative commutator.
The massive comparison then gives the full decay rate.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

private abbrev radialInv (p : ℕ) (r : ℝ) : ℝ := r ^ (-(p : ℤ))

private abbrev Decays (k : ℕ) (f : ℝ → ℝ) : Prop :=
  f =O[atTop] radialInv k

private theorem decays_iff {k : ℕ} {f : ℝ → ℝ} :
    Decays k f ↔ ∃ C : ℝ, ∃ R ≥ 1, ∀ r ≥ R, |f r| ≤ C / r ^ k := by
  constructor
  · intro h
    obtain ⟨C, -, hC⟩ := h.exists_nonneg
    obtain ⟨R, hR⟩ := eventually_atTop.1 hC.bound
    refine ⟨C, max R 1, le_max_right _ _, fun r hr ↦ ?_⟩
    have hr₁ : 1 ≤ r := (le_max_right R 1).trans hr
    simpa [radialInv, Real.norm_eq_abs, zpow_neg, zpow_natCast, abs_of_pos (show 0 < r by linarith),
      div_eq_mul_inv] using hR r ((le_max_left R 1).trans hr)
  · rintro ⟨C, R, hR, h⟩
    refine Asymptotics.IsBigO.of_bound C (eventually_atTop.2 ⟨R, fun r hr ↦ ?_⟩)
    have hr₁ := hR.trans hr
    simpa [radialInv, Real.norm_eq_abs, zpow_neg, zpow_natCast, abs_of_pos (show 0 < r by linarith),
      div_eq_mul_inv] using h r hr

private theorem decays_mono {a b : ℕ} {f : ℝ → ℝ} (h : Decays b f) (hab : a ≤ b) :
    Decays a f := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hp : 0 < r := by linarith
  simpa [radialInv, Real.norm_eq_abs, abs_of_pos hp, zpow_neg, zpow_natCast, one_div] using
    one_div_le_one_div_of_le (pow_pos hp a) (pow_le_pow_right₀ hr hab)

private theorem decays_mul {a b : ℕ} {f g : ℝ → ℝ} (hf : Decays a f) (hg : Decays b g) :
    Decays (a + b) (fun r ↦ f r * g r) := by
  refine (hf.mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← zpow_add₀ hr.ne']
  rw [radialInv, Nat.cast_add, neg_add]

private theorem decays_iterated_radialInv (p n : ℕ) :
    Decays (p + n) (iteratedDeriv n (radialInv p)) := by
  unfold radialInv
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow']
  have he : -(p : ℤ) - (n : ℤ) = -((p + n : ℕ) : ℤ) := by push_cast; ring
  rw [he]
  exact (isBigO_refl _ _).const_mul_left _

private theorem contDiffOn_iterated {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) (Ioi 0) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

private theorem decays_leibniz_sum {f g : ℝ → ℝ} {k d : ℕ} {s : Finset ℕ} {p q : ℕ → ℕ}
    (h : ∀ i ∈ s, Decays (p i) (iteratedDeriv i f) ∧
      Decays (q (k - i)) (iteratedDeriv (k - i) g) ∧ d ≤ p i + q (k - i)) :
    Decays d (fun r ↦ ∑ i ∈ s, (k.choose i : ℝ) * iteratedDeriv i f r * iteratedDeriv (k - i) g r) :=
  IsBigO.fun_sum fun i hi ↦
    let ⟨hf, hg, hd⟩ := h i hi
    decays_mono (decays_mul (hf.const_mul_left _) hg) hd

private theorem decays_iterated_mul {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    {k d : ℕ} {p q : ℕ → ℕ}
    (h : ∀ i ≤ k, Decays (p i) (iteratedDeriv i f) ∧
      Decays (q (k - i)) (iteratedDeriv (k - i) g) ∧ d ≤ p i + q (k - i)) :
    Decays d (iteratedDeriv k (f * g)) := by
  refine (decays_leibniz_sum (s := Finset.range (k + 1))
    (fun i hi ↦ h i (by simpa using hi))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (iteratedDeriv_mul ((hf.contDiffAt (Ioi_mem_nhds hr)).of_le (by simp))
    ((hg.contDiffAt (Ioi_mem_nhds hr)).of_le (by simp))).symm

private theorem contDiffOn_radialInv (p : ℕ) : ContDiffOn ℝ ∞ (radialInv p) (Ioi 0) :=
  fun r hr ↦ by
    have h : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (y ^ p)⁻¹) r :=
      (contDiffAt_id.pow p).inv (pow_ne_zero p (ne_of_gt hr))
    unfold radialInv
    simp only [zpow_neg, zpow_natCast]
    exact h.contDiffWithinAt

private theorem iteratedDeriv_mul_constant (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (r : ℝ) :
    iteratedDeriv n ((fun _ : ℝ ↦ c) * f) r = c * iteratedDeriv n f r :=
  iteratedDeriv_const_mul_field c f

private def profileSource (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialInv 2 r * u r - 3 * (u r * u r) + (u r * u r) * u r - radialInv 2 r

private theorem decays_profileSource {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi 0))
    {n : ℕ} (hn : 0 < n) (hweak : ∀ j ≤ n, Decays j (iteratedDeriv j u))
    (hstrong : ∀ j < n, Decays (j + 2) (iteratedDeriv j u))
    {k : ℕ} (hk : k ≤ n) : Decays (k + 2) (iteratedDeriv k (profileSource u)) := by
  -- At most one factor of the quadratic term can carry all n derivatives.
  have hsquare (j : ℕ) (hj : j ≤ n) : Decays (j + 2) (iteratedDeriv j (u * u)) := by
    let p (i : ℕ) := if i < n then i + 2 else i
    have hp (i : ℕ) (hi : i ≤ n) : Decays (p i) (iteratedDeriv i u) := by
      by_cases h : i < n
      · simpa [p, h] using hstrong i h
      · simpa [p, h] using hweak i hi
    apply decays_iterated_mul hu hu (p := p) (q := p)
    intro i hi
    refine ⟨hp i (hi.trans hj), hp (j - i) ((Nat.sub_le ..).trans hj), ?_⟩
    dsimp [p]
    split <;> split <;> omega
  have hradial : Decays (k + 2) (iteratedDeriv k (radialInv 2 * u)) := by
    apply decays_iterated_mul (contDiffOn_radialInv 2) hu (p := fun i ↦ 2 + i) (q := id)
    exact fun i hi ↦ ⟨decays_iterated_radialInv 2 i, hweak _ ((Nat.sub_le ..).trans hk), by dsimp; omega⟩
  have hcube : Decays (k + 2) (iteratedDeriv k ((u * u) * u)) := by
    apply decays_iterated_mul (hu.mul hu) hu (p := fun i ↦ i + 2) (q := id)
    exact fun i hi ↦ ⟨hsquare i (hi.trans hk), hweak _ ((Nat.sub_le ..).trans hk), by dsimp; omega⟩
  have hradial' : Decays (k + 2) (iteratedDeriv k (radialInv 2)) := by
    rw [Nat.add_comm]
    exact decays_iterated_radialInv 2 k
  refine (((hradial.sub ((hsquare k hk).const_mul_left 3)).add hcube).sub hradial').congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs : ContDiffAt ℝ (k : ℕ∞ω) u r := (hu.contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  have ha : ContDiffAt ℝ (k : ℕ∞ω) (radialInv 2) r :=
    ((contDiffOn_radialInv 2).contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  have hm : ContDiffAt ℝ (k : ℕ∞ω) (radialInv 2 * u) r := ha.mul hs
  have hsq : ContDiffAt ℝ (k : ℕ∞ω) (u * u) r := hs.mul hs
  have h3 : ContDiffAt ℝ (k : ℕ∞ω) ((fun _ : ℝ ↦ (3 : ℝ)) * (u * u)) r :=
    contDiffAt_const.mul hsq
  have hcu : ContDiffAt ℝ (k : ℕ∞ω) ((u * u) * u) r := hsq.mul hs
  change _ = iteratedDeriv k
    (radialInv 2 * u - (fun _ : ℝ ↦ (3 : ℝ)) * (u * u) + (u * u) * u - radialInv 2) r
  have hs₁ : ContDiffAt ℝ (k : ℕ∞ω) (radialInv 2 * u - (fun _ : ℝ ↦ (3 : ℝ)) * (u * u)) r :=
    hm.sub h3
  have hs₂ : ContDiffAt ℝ (k : ℕ∞ω)
      (radialInv 2 * u - (fun _ : ℝ ↦ (3 : ℝ)) * (u * u) + (u * u) * u) r := hs₁.add hcu
  rw [iteratedDeriv_sub hs₂ ha, iteratedDeriv_add hs₁ hcu,
    iteratedDeriv_sub hm h3, iteratedDeriv_mul_constant]

private theorem profile_ode_iterated {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) :
    let u : ℝ → ℝ := fun r ↦ 1 - w r
    iteratedDeriv (k + 2) u =ᶠ[atTop] fun r ↦
      -iteratedDeriv k (radialInv 1 * deriv u) r + 2 * iteratedDeriv k u r +
        iteratedDeriv k (profileSource u) r := by
  dsimp only
  let u : ℝ → ℝ := fun r ↦ 1 - w r
  have hu : ContDiffOn ℝ ∞ u (Ioi 0) := contDiffOn_const.sub hw.contDiffOn_infty
  have heq : EqOn (deriv (deriv u))
      (-(radialInv 1 * deriv u) + (fun _ : ℝ ↦ (2 : ℝ)) * u + profileSource u) (Ioi 0) := by
    intro r hr
    have hd : deriv u = -(deriv w) := funext fun _ ↦ deriv_const_sub _
    change deriv (deriv u) r = -(radialInv 1 r * deriv u r) + 2 * u r + profileSource u r
    rw [hd, deriv.neg]
    have h := hw.ode r hr
    simp only [profileSource, radialInv, Nat.cast_ofNat, Nat.cast_one, zpow_neg, zpow_one,
      zpow_two, Pi.neg_apply, u] at *
    field_simp [ne_of_gt hr] at h ⊢
    linear_combination -h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hloc : deriv (deriv u) =ᶠ[𝓝 r]
      -(radialInv 1 * deriv u) + (fun _ : ℝ ↦ (2 : ℝ)) * u + profileSource u := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using heq hx
  have h := hloc.iteratedDeriv_eq k
  have hs : ContDiffAt ℝ (k : ℕ∞ω) u r := (hu.contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  have hd : ContDiffAt ℝ (k : ℕ∞ω) (deriv u) r := by
    rw [← iteratedDeriv_one]
    exact ((contDiffOn_iterated hu 1).contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  have ha (p : ℕ) : ContDiffAt ℝ (k : ℕ∞ω) (radialInv p) r :=
    ((contDiffOn_radialInv p).contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  have hleft : ContDiffAt ℝ (k : ℕ∞ω) (-(radialInv 1 * deriv u)) r := ((ha 1).mul hd).neg
  have hmid : ContDiffAt ℝ (k : ℕ∞ω) ((fun _ : ℝ ↦ (2 : ℝ)) * u) r :=
    contDiffAt_const.mul hs
  have hsum : ContDiffAt ℝ (k : ℕ∞ω)
      (-(radialInv 1 * deriv u) + (fun _ : ℝ ↦ (2 : ℝ)) * u) r := hleft.add hmid
  have hright : ContDiffAt ℝ (k : ℕ∞ω) (profileSource u) r :=
    (((ha 2).mul hs).sub (contDiffAt_const.mul (hs.mul hs))).add ((hs.mul hs).mul hs) |>.sub (ha 2)
  rw [iteratedDeriv_add hsum hright, iteratedDeriv_add hleft hmid,
    iteratedDeriv_neg, iteratedDeriv_mul_constant] at h
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  exact h

private theorem decays_radial_commutator {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi 0))
    (n : ℕ) (hweak : ∀ j ≤ n, Decays j (iteratedDeriv j u)) :
    Decays (n + 2) (fun r ↦ iteratedDeriv n (radialInv 1 * deriv u) r -
      radialInv 1 r * iteratedDeriv (n + 1) u r) := by
  let s := (Finset.range (n + 1)).erase 0
  have hsum := decays_leibniz_sum (f := radialInv 1) (g := deriv u) (k := n) (d := n + 2)
    (s := s) (p := fun i ↦ 1 + i) (q := fun j ↦ j + 1) (fun i hi ↦ by
      obtain ⟨hi₀, hi⟩ := Finset.mem_erase.1 hi
      have hi₁ := Finset.mem_range.1 hi
      refine ⟨decays_iterated_radialInv 1 i, ?_, by omega⟩
      rw [← iteratedDeriv_succ']
      exact hweak _ (by omega))
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have ha : ContDiffAt ℝ (n : ℕ∞ω) (radialInv 1) r :=
    ((contDiffOn_radialInv 1).contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  have hd : ContDiffAt ℝ (n : ℕ∞ω) (deriv u) r :=
    ((hu.deriv_of_isOpen isOpen_Ioi (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).contDiffAt
      (Ioi_mem_nhds hr)).of_le (by simp)
  rw [iteratedDeriv_mul ha hd, ← (Finset.range (n + 1)).sum_erase_add _ (by simp : 0 ∈ Finset.range (n + 1))]
  simp [s, ← iteratedDeriv_succ']

private theorem decays_of_massive {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hlim : Tendsto f atTop (𝓝 0)) {n : ℕ}
    (h : Decays n (fun r ↦ deriv (deriv f) r + deriv f r / r - 2 * f r)) :
    Decays n f := by
  obtain ⟨K, R₀, hR₀, hK⟩ := decays_iff.1 h
  let R := max R₀ (2 * (n : ℝ))
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hR₁ : 1 ≤ R := hR₀.trans hR₀R
  have hR : 0 < R := by linarith
  have hRn : 2 * (n : ℝ) ^ 2 ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ 2 * (n : ℝ) by positivity)
      (show 2 * (n : ℝ) ≤ R from le_max_right _ _) 2
    nlinarith
  have hs : ∀ r > 0, ContDiffAt ℝ ∞ f r := fun r hr ↦ hf.contDiffAt (Ioi_mem_nhds hr)
  have hd : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by simp)
  refine decays_iff.2 ⟨_, R, hR₁, GLSolvability.abs_le_div_pow_of_massive
    (c := fun _ ↦ 2) hR hRn continuousOn_const (fun _ _ ↦ by norm_num)
    (hf.continuousOn.mono (fun _ hr ↦ hR.trans_le hr))
    (fun r hr ↦ (hs r (hR.trans hr)).differentiableAt (by simp))
    (fun r hr ↦ (hd.contDiffAt (Ioi_mem_nhds (hR.trans hr))).differentiableAt (by simp))
    hlim (fun r hr ↦ hK r (hR₀R.trans hr.le))⟩

private theorem decays_defect_zero_one {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    let u : ℝ → ℝ := fun r ↦ 1 - w r
    Decays 2 u ∧ Decays 3 (deriv u) := by
  dsimp only
  obtain ⟨R₀, C, _, h⟩ := hw.exists_infinity_bounds
  have h₀ : Decays 4 (fun r ↦ w r - (1 - 1 / (2 * r ^ 2))) :=
    decays_iff.2 ⟨C, max R₀ 1, le_max_right _ _, fun r hr ↦ (h r ((le_max_left _ _).trans hr)).1⟩
  have h₁ : Decays 5 (fun r ↦ deriv w r - 1 / r ^ 3) :=
    decays_iff.2 ⟨C, max R₀ 1, le_max_right _ _, fun r hr ↦ (h r ((le_max_left _ _).trans hr)).2.1⟩
  have ha (p : ℕ) : Decays p (radialInv p) := isBigO_refl _ _
  constructor
  · refine (((ha 2).const_mul_left (1 / 2)).sub (decays_mono h₀ (by decide))).congr_left ?_
    intro r
    simp [radialInv, div_eq_mul_inv]
    ring
  · refine ((decays_mono h₁ (by decide)).add (ha 3)).neg_left.congr_left ?_
    intro r
    rw [deriv_const_sub]
    simp [radialInv, div_eq_mul_inv]

private theorem decays_iterated_defect {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    Decays (n + 2) (iteratedDeriv n (fun r ↦ 1 - w r)) := by
  let u : ℝ → ℝ := fun r ↦ 1 - w r
  have hu : ContDiffOn ℝ ∞ u (Ioi 0) := contDiffOn_const.sub hw.contDiffOn_infty
  have hd : ContDiffOn ℝ ∞ (deriv u) (Ioi 0) := hu.deriv_of_isOpen isOpen_Ioi (by simp)
  change Decays (n + 2) (iteratedDeriv n u)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simpa only [iteratedDeriv_zero] using (decays_defect_zero_one hw).1
    · change Decays 3 (iteratedDeriv 1 u)
      rw [iteratedDeriv_one]
      exact (decays_defect_zero_one hw).2
    -- First use the equation at order k. All terms there use derivatives of order at most k + 1.
    have hfirst : Decays (k + 2) (iteratedDeriv k (radialInv 1 * deriv u)) := by
      apply decays_iterated_mul (contDiffOn_radialInv 1) hd (p := fun i ↦ 1 + i) (q := fun j ↦ j + 3)
      intro i hi
      refine ⟨decays_iterated_radialInv 1 i, ?_, by omega⟩
      rw [← iteratedDeriv_succ']
      exact ih _ (by omega)
    have hsource : Decays (k + 2) (iteratedDeriv k (profileSource u)) :=
      decays_profileSource hu (n := k + 1) (by omega)
        (fun j hj ↦ decays_mono (ih j (by omega)) (by omega))
        (fun j hj ↦ ih j (by omega)) (by omega)
    have hweakTop : Decays (k + 2) (iteratedDeriv (k + 2) u) :=
      ((hfirst.neg_left.add ((ih k (by omega)).const_mul_left 2)).add hsource).congr'
        (profile_ode_iterated hw k).symm EventuallyEq.rfl
    have hweak (j : ℕ) (hj : j ≤ k + 2) : Decays j (iteratedDeriv j u) := by
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact decays_mono (ih j hj) (by omega)
      · exact hweakTop
    -- With this weaker bound, both sources in the massive equation have the full decay rate.
    have hsource' := decays_profileSource hu (show 0 < k + 2 by omega) hweak ih (le_refl _)
    have hcomm := decays_radial_commutator hu (k + 2) hweak
    apply decays_of_massive (contDiffOn_iterated hu (k + 2))
    · exact hweakTop.trans_tendsto (tendsto_zpow_atTop_zero (by omega))
    · refine (hsource'.sub hcomm).congr' ?_ EventuallyEq.rfl
      filter_upwards [profile_ode_iterated hw (k + 2)] with r he
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      change iteratedDeriv (k + 2 + 2) u r =
        -iteratedDeriv (k + 2) (radialInv 1 * deriv u) r + 2 * iteratedDeriv (k + 2) u r +
          iteratedDeriv (k + 2) (profileSource u) r at he
      rw [he]
      simp only [radialInv, Nat.cast_one, zpow_neg, zpow_one, div_eq_mul_inv]
      ring

private theorem decays_bound_from_one {k : ℕ} {f : ℝ → ℝ} (h : Decays k f)
    (hf : ContinuousOn f (Ioi 0)) : ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → |f r| ≤ C / r ^ k := by
  obtain ⟨C, R, _, hC⟩ := decays_iff.1 h
  have hs : Icc (1 : ℝ) R ⊆ Ioi 0 := fun r hr ↦ lt_of_lt_of_le zero_lt_one hr.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.mono hs).abs.mul ((continuous_id.pow k).continuousOn))
  refine ⟨max C K, fun r hr ↦ ?_⟩
  have hp : 0 < r ^ k := pow_pos (zero_lt_one.trans_le hr) _
  rcases le_total R r with hR | hR
  · exact (hC r hR).trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  · apply (le_div_iff₀ hp).2
    have hk := hK r ⟨hr, hR⟩
    change ‖|f r| * r ^ k‖ ≤ K at hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hp.le)] at hk
    exact hk.trans (le_max_right _ _)

/-- `1 - w` and all its derivatives, in one statement. -/
theorem IsVortexProfile.exists_iteratedDeriv_one_sub_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → |iteratedDeriv n (fun s ↦ 1 - w s) r| ≤ C / r ^ (n + 2) :=
  decays_bound_from_one (decays_iterated_defect hw n)
    (contDiffOn_iterated (contDiffOn_const.sub hw.contDiffOn_infty) n).continuousOn

/-- Every derivative of the profile decays: `w^{(n)}(r) = O(r^{-n-2})` for `n ≥ 1`. -/
theorem IsVortexProfile.exists_iteratedDeriv_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → |iteratedDeriv n w r| ≤ C / r ^ (n + 2) := by
  obtain ⟨C, hC⟩ := hw.exists_iteratedDeriv_one_sub_bound n
  exact ⟨C, fun r hr ↦ by
    simpa only [iteratedDeriv_const_sub (show 0 < n from hn), iteratedDeriv_neg, abs_neg] using hC r hr⟩

end GPFilament

end
