/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.PhaseRateSymbol
public import GPFilament.Phase.Expansion

/-! # Normal coordinate, polar field and logarithm estimates -/

@[expose] public noncomputable section

open Set Function Filter ContinuousLinearMap Metric
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.PhaseRate

open PhaseKernel NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
theorem normal_symbol (N : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1) (a : ℤ) (b : ℕ)
    {f : ℝ² → E} (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set ℝ²))
    {g : ℝ → E} (hscale : ∀ r > 0, ∀ u : ℝ², u ≠ 0 → f (r • u) = r^a • f u + g r)
    (hg : ∀ r > 0, r ≤ 1 → ‖g r‖ ≤ weight a b r) :
    ∃ B, ∀ {K : Set Q}, IsTubeSymbol N B ρ a b K (fun _ _ z ↦ f z) := by
  let V : Set ℝ² := {0}ᶜ
  let T : Set ℝ² := sphere (0:ℝ²) 1
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have hTV : T ⊆ V := fun x hx ↦ norm_ne_zero_iff.mp
    (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  obtain ⟨B,hB,hJ⟩ := compact_model_bound hV (isCompact_sphere _ _) hTV hf N
  refine ⟨B+1,fun {K} ↦ ⟨hf.comp contDiff_snd.contDiffOn
    (fun p hp ↦ norm_ne_zero_iff.mp hp.2.1.ne'),?_⟩⟩
  intro n k hnk s v hv z hz hzρ
  let r := ‖z‖
  let u := r⁻¹ • z
  have hu : u ∈ T := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne']
  have huV := hTV hu
  have hu₀ : u ≠ 0 := huV
  have hru : r • u = z := by rw [show u = r⁻¹ • z from rfl,smul_smul,mul_inv_cancel₀ (show r ≠ 0 from hz.ne'),one_smul]
  have hJ' (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i f u‖ ≤ B := by
    simpa only [iteratedFDerivWithin_of_isOpen i hV huV] using hJ i hi u hu
  have hnorm : ‖iteratedFDeriv ℝ k f z‖ ≤ (B+1) * weight (a-k) b r := by
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero,← hru,hscale r hz u hu₀]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg (zpow_nonneg hz.le _)]
      have HB : ‖f u‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using hJ' 0 (Nat.zero_le _)
      have hl : 1 ≤ (1+|Real.log r|)^b := one_le_pow₀ (by linarith [abs_nonneg (Real.log r)])
      have hw : r^a ≤ weight a b r := le_mul_of_one_le_right (zpow_nonneg hz.le _) hl
      rw [Nat.cast_zero,sub_zero]
      exact (add_le_add (mul_le_mul hw HB (norm_nonneg _) (weight_nonneg a b hz.le))
        (hg r hz (hzρ.le.trans hρ))).trans_eq (by ring)
    | succ k =>
      let i := k+1
      let Z := dilateAt r z
      let U := dilateAt (1:ℝ) u
      have hU : IsOpen (U ⁻¹' V) := hV.preimage U.continuous
      have h0 : (0 : ℝ²) ∈ U ⁻¹' V := by
        change u + (1:ℝ) • (0:ℝ²) ∈ V
        simpa only [smul_zero,add_zero] using huV
      have he : f ∘ Z =ᶠ[𝓝 (0:ℝ²)] fun y ↦ r^a • (f ∘ U) y + g r := by
        filter_upwards [hU.mem_nhds h0] with y hy
        have hY : Z y = r • U y := by change z + r • y = r • (u + (1:ℝ) • y); rw [smul_add,hru,one_smul]
        exact (congrArg f hY).trans (hscale r hz _ hy)
      have hd := (he.iteratedFDeriv ℝ i).eq_of_nhds
      have hU₀ : U 0 = u := by change u + (1:ℝ) • (0:ℝ²) = u; simp
      have hs : ContDiffAt ℝ ∞ (f ∘ U) 0 :=
        (show ContDiffAt ℝ ∞ f (U 0) by rw [hU₀]; exact (hf u huV).contDiffAt (hV.mem_nhds huV)).comp 0
          U.contDiff.contDiffAt
      rw [iteratedFDeriv_add_const_apply (by omega : 1 ≤ i) _] at hd
      change _ = iteratedFDeriv ℝ i (r^a • (f ∘ U)) 0 at hd
      rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)),
        iterated_dilateAt hV huV i (hf.of_le (by simp)) 1,
        iterated_dilateAt hV (norm_ne_zero_iff.mp hz.ne' : z ∈ V) i (hf.of_le (by simp)) r,
        one_pow,one_smul] at hd
      have H : r^i * ‖iteratedFDeriv ℝ i f z‖ ≤ r^a * B := by
        have hnorms := congrArg norm hd
        rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hz.le _),
          norm_smul,Real.norm_of_nonneg (zpow_nonneg hz.le _)] at hnorms
        exact hnorms.le.trans (mul_le_mul_of_nonneg_left (hJ' i (by omega))
          (zpow_nonneg hz.le _))
      apply (mul_le_mul_iff_right₀ (pow_pos hz i)).mp
      refine H.trans ?_
      change _ ≤ r^i * ((B+1) * weight (a-i) b r)
      rw [mul_left_comm,scale_weight a b i hz]
      have hl : r^a ≤ weight a b r := le_mul_of_one_le_right (zpow_nonneg hz.le _)
        (one_le_pow₀ (by linarith [abs_nonneg (Real.log r)]))
      rw [mul_comm (r^a) B]
      exact mul_le_mul (by linarith) hl (zpow_nonneg hz.le _) (by positivity)
  cases n with
  | zero =>
    simpa only [norm_iteratedFDerivWithin_zero,weight,r,mul_assoc] using hnorm
  | succ n =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity : 0 ≤ B+1) (zpow_nonneg hz.le _)) (by positivity)

theorem normal_coordinates (N : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1) :
    ∃ B, ∀ {K : Set Q}, IsTubeSymbol N B ρ 1 0 K (fun _ _ z ↦ z) := by
  exact normal_symbol N hρ 1 0 contDiff_id.contDiffOn
    (g := fun _ ↦ 0) (fun r hr u _ ↦ by simp)
    (fun r hr _ ↦ by simpa using weight_nonneg 1 0 hr.le)

theorem polar_symbol (N : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1) :
    ∃ B, ∀ {K : Set Q}, IsTubeSymbol N B ρ (-1) 0 K (fun _ _ z ↦ polarField z) := by
  have he (z : ℝ²) : polarField z = (‖z‖^2)⁻¹ • rotR z := by rw [polarField,rotR_apply]
  refine normal_symbol N hρ (-1) 0 (f := polarField) ?_ (g := fun _ ↦ 0) ?_ ?_
  · refine ((((contDiff_id.contDiffOn : ContDiffOn ℝ ∞ (id : ℝ² → ℝ²) ({0}ᶜ : Set ℝ²)).norm ℝ
      (fun z hz ↦ show z ≠ 0 from hz)).pow 2).inv
      (fun z hz ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).smul
      rotR.contDiff.contDiffOn |>.congr (fun z _ ↦ he z)
  · intro r hr u hu
    simp only [he,norm_smul,Real.norm_of_nonneg hr.le,map_smul,zpow_neg,zpow_one,add_zero,smul_smul]
    congr 1
    field_simp [hr.ne',norm_ne_zero_iff.mpr hu]
  · intro r hr _
    simpa using weight_nonneg (-1) 0 hr.le

theorem log_symbol (N : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1) :
    ∃ B, ∀ {K : Set Q}, IsTubeSymbol N B ρ 0 1 K (fun _ _ z ↦ Real.log ‖z‖) := by
  refine normal_symbol N hρ 0 1 (f := fun z ↦ Real.log ‖z‖) ?_ (g := Real.log) ?_ ?_
  · exact (contDiffOn_id.norm ℝ (fun _ hz ↦ hz)).log (fun _ hz ↦ norm_ne_zero_iff.mpr hz)
  · intro r hr u hu
    rw [norm_smul,Real.norm_of_nonneg hr.le,Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hu)]
    simp [add_comm]
  · intro r hr _
    simp [weight,Real.norm_eq_abs]

end GPFilament.PhaseRate

end
