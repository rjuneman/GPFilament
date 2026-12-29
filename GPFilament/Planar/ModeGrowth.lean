/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Integrals
public import GLSolvability.Proof.ModeSystem.Lagrange
import all GLSolvability.Proof.ModeOne.Nondegeneracy
public import GLSolvability.Proof.ModeOne.Symplectic
public import GLSolvability.Proof.HigherModes.Symplectic
import all GLSolvability.Proof.ModeSystem.Lagrange
import GLSolvability.Proof.HigherModes.Nondegeneracy

/-! # Uniqueness of the modes under linear growth -/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology InnerProductSpace

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem inner_derivative_of_pairing {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {k : ℕ} {u u' z z' : ℝ → ℝ²}
    (hu : IsModeSolution w k 1 (Ioi 0) 0 u u') (hz : IsModeSolution w k 1 (Ioi 0) 0 z z')
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => ⟪u s, z s⟫_ℝ)
      (2 * ⟪u r, z' r⟫_ℝ - lagrangePairing w u u' z z' 1 / (w r ^ 2 * r)) r := by
  refine (HasDerivAt.inner ℝ (hu r hr).1 (hz r hr).1).congr_deriv ?_
  rw [← hw.toGL.lagrangePairing_eq isOpen_Ioi ordConnected_Ioi subset_rfl hu hz hr one_pos,
    lagrangePairing]
  field_simp [hr.ne', (hw.pos hr).ne']
  ring

/-- Pairing with a sufficiently fast decaying column vanishes even under the
at-most-linear growth condition. The derivative of the inner product avoids
requiring an a priori bound on the derivative of the linearly growing solution. -/
theorem lagrangePairing_zero_of_linear_growth {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {k : ℕ} {u u' z z' : ℝ → ℝ²}
    (hu : IsModeSolution w k 1 (Ioi 0) 0 u u') (hz : IsModeSolution w k 1 (Ioi 0) 0 z z')
    (huInf : u =O[atTop] fun r => r)
    (hzInf : z =O[atTop] fun r => r⁻¹ ^ 2)
    (hz'Inf : z' =O[atTop] fun r => r⁻¹ ^ 3) :
    lagrangePairing w u u' z z' 1 = 0 := by
  let L := lagrangePairing w u u' z z' 1
  let H := fun s => L * ⟪u s, z s⟫_ℝ
  obtain ⟨B, hB⟩ := huInf.bound
  obtain ⟨C, hC⟩ := hzInf.bound
  obtain ⟨D, hD⟩ := hz'Inf.bound
  by_contra hL
  have hL₂ : 0 < L ^ 2 := sq_pos_of_ne_zero hL
  have hlarge : ∀ᶠ r : ℝ in atTop,
      1 ≤ r ∧ 4 * (|L| * |B| * |D|) / L ^ 2 ≤ r ∧
        ‖u r‖ ≤ |B| * r ∧ ‖z r‖ ≤ |C| * r⁻¹ ^ 2 ∧ ‖z' r‖ ≤ |D| * r⁻¹ ^ 3 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * (|L| * |B| * |D|) / L ^ 2),
      hB, hC, hD] with r hr hR huR hzR hz'R
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    simp only [Real.norm_of_nonneg hr0, norm_pow, norm_inv] at huR hzR hz'R
    exact ⟨hr, hR, huR.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr0),
      hzR.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)),
      hz'R.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp hlarge
  have hR1 := (hR R le_rfl).1
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let J := fun r => H r + (L ^ 2 / 2) * Real.log r
  have hJ (r : ℝ) (hr : 0 < r) :
      HasDerivAt J (L * (2 * ⟪u r, z' r⟫_ℝ - L / (w r ^ 2 * r)) + (L ^ 2 / 2) * r⁻¹) r :=
    ((inner_derivative_of_pairing hw hu hz hr).const_mul L).add
      ((Real.hasDerivAt_log hr.ne').const_mul _)
  have hanti : AntitoneOn J (Ici R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun r hr =>
      (hJ r (hR0.trans_le hr)).continuousAt.continuousWithinAt)
      (fun r hr => (hJ r (hR0.trans (by simpa using hr))).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hrr : R ≤ r := (show R < r by simpa using hr).le
    obtain ⟨hr1, hleast, huR, _, hz'R⟩ := hR r hrr
    have hr0 := zero_lt_one.trans_le hr1
    have hb : L * ⟪u r, z' r⟫_ℝ ≤ |L| * |B| * |D| * r⁻¹ ^ 2 := by
      calc
        _ ≤ |L * ⟪u r, z' r⟫_ℝ| := le_abs_self _
        _ ≤ |L| * (‖u r‖ * ‖z' r‖) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ |L| * ((|B| * r) * (|D| * r⁻¹ ^ 3)) := by gcongr
        _ = _ := by field_simp [hr0.ne']
    have h₀ : 2 * (|L| * |B| * |D| * r⁻¹ ^ 2) ≤ (L ^ 2 / 2) * r⁻¹ := by
      have hh := (div_le_iff₀ hL₂).mp hleast
      field_simp [hr0.ne']
      nlinarith
    have hw1 := pow_le_one₀ (hw.pos hr0).le (hw.lt_one hr0).le (n := 2)
    have h₁ : L ^ 2 * r⁻¹ ≤ L * (L / (w r ^ 2 * r)) := by
      rw [← mul_div_assoc, ← sq, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hw.pos hr0; positivity)
        (mul_le_of_le_one_left hr0.le hw1)
    rw [(hJ r hr0).deriv]
    linarith
  have hbound (r : ℝ) (hr : R ≤ r) : -(|L| * |B| * |C|) ≤ H r := by
    obtain ⟨hr1, _, huR, hzR, _⟩ := hR r hr
    have hr0 := zero_lt_one.trans_le hr1
    have hh : |H r| ≤ |L| * |B| * |C| := by
      dsimp [H]
      rw [abs_mul]
      calc
        _ ≤ |L| * ((|B| * r) * (|C| * r⁻¹ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul huR hzR (norm_nonneg _) (by positivity))
        _ = |L| * |B| * |C| * r⁻¹ := by field_simp [hr0.ne']
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hr1)
    exact (neg_le_neg hh).trans (neg_abs_le _)
  have htop : Tendsto (fun r => -(|L| * |B| * |C|) + (L ^ 2 / 2) * Real.log r) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.const_mul_atTop (half_pos hL₂))
  obtain ⟨r, hr, hgt⟩ := ((eventually_ge_atTop R).and
    (htop.eventually (eventually_gt_atTop (J R)))).exists
  have hle := hanti (show R ∈ Ici R from le_rfl) hr hr
  have hboundr := hbound r hr
  change H r + (L ^ 2 / 2) * Real.log r ≤ J R at hle
  linarith

set_option maxHeartbeats 600000 in
private theorem eqOn_origin_modeOne_span {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') (hs : IsSymplecticBasis w z z' 1)
    {u u' : ℝ → ℝ²} (hu : IsModeSolution w 1 1 (Ioi 0) 0 u u')
    (hu0 : u =O[𝓝[>] 0] fun r => r⁻¹) :
    ∃ c d : ℝ, EqOn u (c • z 0 + d • z 2) (Ioi 0) ∧ EqOn u' (c • z' 0 + d • z' 2) (Ioi 0) := by
  obtain ⟨v, v', hv, ⟨δ, hδ, C, hb⟩, -, hspan⟩ := hw.toGL.exists_modeOne_origin_basis
  have henv r (hr : r ∈ Ioc 0 δ) :
      ‖v 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧
      ‖v 1 r - eulerBasis 1 1 r‖ ≤ C * r * |Real.log r| ∧
      ‖v 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧
      ‖v 3 r - eulerBasis 1 3 r‖ ≤ C / r :=
    ⟨(hb r hr).1.1, (hb r hr).2.1.1, (hb r hr).2.2.1.1, (hb r hr).2.2.2.1⟩
  have hcoeff {y y' : ℝ → ℝ²} (hy : IsModeSolution w 1 1 (Ioi 0) 0 y y')
      (hy0 : y =O[𝓝[>] 0] fun r => r⁻¹) :
      ∃ a b : ℝ, EqOn y (a • v 0 + b • v 2) (Ioi 0) ∧ EqOn y' (a • v' 0 + b • v' 2) (Ioi 0) := by
    obtain ⟨d, hd, hd'⟩ := hspan y y' hy
    have hO : (fun r => ∑ i, d i • v i r) =O[𝓝[>] 0] fun r => r⁻¹ :=
      hy0.congr' (eventually_mem_nhdsWithin.mono fun r hr => by simpa [Finset.sum_apply] using hd hr)
        EventuallyEq.rfl
    obtain ⟨h1, h3⟩ := GLSolvability.origin_coeff hδ henv hO
    refine ⟨d 0, d 2, fun r hr => ?_, fun r hr => ?_⟩
    · simpa [Finset.sum_apply, Fin.sum_univ_four, h1, h3] using hd hr
    · simpa [Finset.sum_apply, Fin.sum_univ_four, h1, h3] using hd' hr
  obtain ⟨a, b, hau, hau'⟩ := hcoeff hu hu0
  have hzHom := hz.1
  have hzind := hz.2.2.2.1
  obtain ⟨_, _, _, _, K, hK, _⟩ := hz
  have hz0 : z 0 =O[𝓝[>] 0] fun r => r⁻¹ := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le), ← div_eq_mul_inv]
    exact (hK r hr).1.1
  have hz2 : z 2 =O[𝓝[>] 0] fun r => r⁻¹ := by
    refine IsBigO.of_bound |K| ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hr1 : r ≤ 1 := hr.2.trans (by norm_num)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    exact ((hK r hr).2.2.1.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr.1.le)).trans
      (mul_le_mul_of_nonneg_left (hr1.trans ((one_le_inv₀ hr.1).mpr hr1)) (abs_nonneg _))
  obtain ⟨a₀, b₀, hab₀, hab₀'⟩ := hcoeff (hzHom 0) hz0
  obtain ⟨a₂, b₂, hab₂, hab₂'⟩ := hcoeff (hzHom 2) hz2
  have hdet : a₀ * b₂ - a₂ * b₀ ≠ 0 := by
    intro he
    have hlin (c d : ℝ) (ha : c * a₀ + d * a₂ = 0) (hb : c * b₀ + d * b₂ = 0) : c = 0 ∧ d = 0 := by
      let F : Fin 4 → ℝ := ![c, 0, d, 0]
      have hF : EqOn (∑ i, F i • z i) 0 (Ioi 0) := by
        intro r hr
        simp [F, Finset.sum_apply, Fin.sum_univ_four]
        rw [hab₀ hr, hab₂ hr]
        simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
        rw [add_add_add_comm, ← add_smul, ← add_smul, ha, hb, zero_smul, zero_smul, add_zero]
      have hzero := hzind F hF
      exact ⟨congrFun hzero 0, congrFun hzero 2⟩
    have h₁ := hlin b₂ (-b₀) (by linarith) (by ring)
    have h₂ := hlin a₂ (-a₀) (by ring) (by linarith)
    have ha₀ : a₀ = 0 := neg_eq_zero.mp h₂.2
    have hb₀ : b₀ = 0 := neg_eq_zero.mp h₁.2
    have hw₀ := hab₀ (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    have hw₀' := hab₀' (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    simp [ha₀, hb₀] at hw₀ hw₀'
    have h := hs.1
    simp [lagrangePairing, hw₀, hw₀'] at h
  let c := (a * b₂ - a₂ * b) / (a₀ * b₂ - a₂ * b₀)
  let d := (a₀ * b - a * b₀) / (a₀ * b₂ - a₂ * b₀)
  have h₁ : c * a₀ + d * a₂ = a := by
    change (a * b₂ - a₂ * b) / (a₀ * b₂ - a₂ * b₀) * a₀ +
      (a₀ * b - a * b₀) / (a₀ * b₂ - a₂ * b₀) * a₂ = a
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    ring
  have h₂ : c * b₀ + d * b₂ = b := by
    change (a * b₂ - a₂ * b) / (a₀ * b₂ - a₂ * b₀) * b₀ +
      (a₀ * b - a * b₀) / (a₀ * b₂ - a₂ * b₀) * b₂ = b
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    ring
  refine ⟨c, d, fun r hr => ?_, fun r hr => ?_⟩
  · have he₀ := hab₀ hr
    have he₂ := hab₂ hr
    simp only [Pi.add_apply, Pi.smul_apply] at he₀ he₂ ⊢
    rw [hau hr]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [he₀, he₂]
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul, h₁, h₂]
  · have he₀ := hab₀' hr
    have he₂ := hab₂' hr
    simp only [Pi.add_apply, Pi.smul_apply] at he₀ he₂ ⊢
    rw [hau' hr]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [he₀, he₂]
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul, h₁, h₂]

private theorem exp_isBigO_invPow (n : ℕ) {d : ℝ} (hd : 0 < d) :
    (fun r : ℝ => Real.exp (-(d * r))) =O[atTop] fun r => r⁻¹ ^ n := by
  obtain ⟨C, hC⟩ := (isLittleO_rpow_exp_pos_mul_atTop (n : ℝ) hd).isBigO.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with r h hr
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hr.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [Real.exp_neg, norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_inv,
    Real.norm_of_nonneg hr.le, inv_pow, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.exp_pos _) (pow_pos hr n)]
  simpa only [one_mul, mul_comm (Real.exp _)] using h

private theorem exp_column_isBigO_invPow (n : ℕ) {V : ℝ → ℝ²} {C : ℝ}
    (h : ∀ r, 1 ≤ r → |V r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * Real.exp (-(√2 * r))) ∧
      |V r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * Real.exp (-(√2 * r)))) :
    V =O[atTop] fun r => r⁻¹ ^ n := by
  obtain ⟨B, hB⟩ := (exp_isBigO_invPow n (show 0 < √(2 : ℝ) by positivity)).bound
  refine IsBigO.of_bound (2 * |C| * B) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hB] with r hr hbr
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hbr
  have hr0 := zero_le_one.trans hr
  have hC (a : ℝ) (ha : a ≤ 0) : C * (r ^ a * Real.exp (-(√2 * r))) ≤ |C| * Real.exp (-(√2 * r)) := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos hr ha)) (abs_nonneg _))
  calc
    _ ≤ |V r 0| + |V r 1| := EuclideanSpace.norm_le_abs_add_abs _
    _ ≤ 2 * |C| * Real.exp (-(√2 * r)) := by
      linarith [(h r hr).1.trans (hC _ (by norm_num)), (h r hr).2.trans (hC _ (by norm_num))]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq (by ring)

/-- In the mode-one class, at most linear growth already implies
the usual translation-kernel conclusion. -/
theorem modeOne_kernel_linear {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') (hs : IsSymplecticBasis w z z' 1)
    {u u' : ℝ → ℝ²} (hu : IsModeSolution w 1 1 (Ioi 0) 0 u u')
    (hu0 : u =O[𝓝[>] 0] fun r => r⁻¹) (huInf : u =O[atTop] fun r => r) :
    ∃ c : ℝ, EqOn u (c • translationSol w) (Ioi 0) := by
  obtain ⟨c, d, hc, hc'⟩ := eqOn_origin_modeOne_span hw hz hs hu hu0
  have hzHom := hz.1
  have htrans := hz.2.1
  obtain ⟨_, _, _, _, C, _, hC⟩ := hz
  have hdec : z 3 =O[atTop] fun r => r⁻¹ ^ 2 :=
    exp_column_isBigO_invPow 2 (fun r hr =>
      let h := (hC r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).2.2.2
      ⟨h.1, h.2.1⟩)
  have hdec' : z' 3 =O[atTop] fun r => r⁻¹ ^ 3 :=
    exp_column_isBigO_invPow 3 (fun r hr =>
      (hC r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).2.2.2.2.2)
  have he := lagrangePairing_zero_of_linear_growth hw hu (hzHom 3) huInf hdec hdec'
  rw [lagrangePairing, hc one_pos, hc' one_pos] at he
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left] at he
  have h₀ := hs.2.2.2.1
  have h₂ := hs.2.1
  unfold lagrangePairing at h₀ h₂
  have hd : d = 0 := by linear_combination -he + c * h₀ + d * h₂
  refine ⟨c, fun r hr => ?_⟩
  simpa only [hd, zero_smul, add_zero, htrans] using hc hr

/-- The higher-mode kernel is still trivial with the weaker growth condition. -/
theorem highMode_kernel_linear {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') (hs : IsSymplecticBasis w z z' 1)
    {u u' : ℝ → ℝ²} (hu : IsModeSolution w k 1 (Ioi 0) 0 u u')
    (hu0 : u =O[𝓝[>] 0] fun r => r⁻¹) (huInf : u =O[atTop] fun r => r) :
    EqOn u 0 (Ioi 0) := by
  obtain ⟨a, ha, ha'⟩ := hw.toGL.exists_eqOn_sum_of_isModeSolution isOpen_Ioi ordConnected_Ioi
    subset_rfl hz.1 hz.2.1 hu
  have hzHom := hz.1
  obtain ⟨_, _, C, _, hC⟩ := hz
  have hcoef := hs.coeff a
  have hdec : z 3 =O[atTop] fun r => r⁻¹ ^ 2 :=
    exp_column_isBigO_invPow 2 (fun r hr =>
      let h := (hC r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).2.2.2
      ⟨h.1, h.2.1⟩)
  have hdec' : z' 3 =O[atTop] fun r => r⁻¹ ^ 3 :=
    exp_column_isBigO_invPow 3 (fun r hr =>
      (hC r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).2.2.2.2.2)
  have hz0 : z 0 =O[atTop] fun r => r⁻¹ ^ 2 := by
    refine IsBigO.of_bound (2 * |C|) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 := zero_lt_one.trans_le hr
    obtain ⟨h0, h1, _, _⟩ := (hC r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).1
    rw [norm_pow, norm_inv, Real.norm_of_nonneg hr0.le,
      show r⁻¹ ^ 2 = r ^ (-(2 : ℤ)) by simp [zpow_neg, inv_pow]]
    have h₀ : r ^ (-(k : ℤ)) ≤ r ^ (-(2 : ℤ)) := zpow_le_zpow_right₀ hr (by omega)
    have h₁ : r ^ (-(k : ℤ) - 2) ≤ r ^ (-(2 : ℤ)) := zpow_le_zpow_right₀ hr (by omega)
    have b0 := h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_nonneg hr0.le _)).trans
      (mul_le_mul_of_nonneg_left h₀ (abs_nonneg C)))
    have b1 := h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_nonneg hr0.le _)).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C)))
    exact (EuclideanSpace.norm_le_abs_add_abs _).trans (by linarith)
  have hz0' : z' 0 =O[atTop] fun r => r⁻¹ ^ 3 := by
    refine IsBigO.of_bound (2 * |C|) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 := zero_lt_one.trans_le hr
    obtain ⟨_, _, h0, h1⟩ := (hC r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).1
    rw [norm_pow, norm_inv, Real.norm_of_nonneg hr0.le,
      show r⁻¹ ^ 3 = r ^ (-(3 : ℤ)) by simp [zpow_neg, inv_pow]]
    have h₀ : r ^ (-(k : ℤ) - 1) ≤ r ^ (-(3 : ℤ)) := zpow_le_zpow_right₀ hr (by omega)
    have h₁ : r ^ (-(k : ℤ) - 3) ≤ r ^ (-(3 : ℤ)) := zpow_le_zpow_right₀ hr (by omega)
    have b0 := h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_nonneg hr0.le _)).trans
      (mul_le_mul_of_nonneg_left h₀ (abs_nonneg C)))
    have b1 := h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_nonneg hr0.le _)).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C)))
    exact (EuclideanSpace.norm_le_abs_add_abs _).trans (by linarith)
  have ha1 := lagrangePairing_zero_of_linear_growth hw hu (hzHom 0) huInf hz0 hz0'
  have ha2 := lagrangePairing_zero_of_linear_growth hw hu (hzHom 3) huInf hdec hdec'
  have hp₁ := ha one_pos
  have hp₂ := ha' one_pos
  simp only [lagrangePairing, hp₁, hp₂] at ha1 ha2
  have h₁ : a 1 = 0 := hcoef.2.1.symm.trans ha1
  have h₂ : a 2 = 0 := neg_eq_zero.mp (hcoef.2.2.1.symm.trans ha2)
  have hub : u =O[atTop] fun _ => (1 : ℝ) := by
    refine (((hz0.const_smul_left (a 0)).add (hdec.const_smul_left (a 3))).trans ?_).congr' ?_ EventuallyEq.rfl
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      simp only [norm_pow, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hr), norm_one, one_mul]
      exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hr)) (inv_le_one_of_one_le₀ hr)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simpa [Finset.sum_apply, Fin.sum_univ_four, h₁, h₂] using (ha hr).symm
  exact (hw.toGL.higher_mode_kernel_trivial hk hu hu0 hub).1

end GPFilament
