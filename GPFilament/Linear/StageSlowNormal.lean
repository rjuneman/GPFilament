/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseBase
import GPFilament.Phase.Quantitative
import GPFilament.Approximation.InnerFieldFrameBounds
import GPFilament.Approximation.InnerFieldPhase
import GPFilament.Approximation.InnerField
import GPFilament.Approximation.DefectIncrementBounds

/-! # The transverse weights for the relative phase near the axis -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.StageSlow

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def normalWeight (i : ℕ) (r : ℝ) : ℝ :=
  r ^ (1-i : ℝ) * (if i ≤ 1 then 1+|Real.log r| else 1)

theorem normalWeight_nonneg (i : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ normalWeight i r := by
  unfold normalWeight
  split <;> positivity

def logVector (z : ℝ²) : ℝ² := Real.log ‖z‖ • z

private theorem id_jets_high {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : ℕ} (hi : 2 ≤ i) (x : E) : iteratedFDeriv ℝ i (fun x : E ↦ x) x = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  ext w
  rw [show (fun z : E ↦ z) = id from rfl, iteratedFDeriv_succ_apply_right]
  simp only [fderiv_id]
  rw [iteratedFDeriv_const_of_ne (show j ≠ 0 by omega),Pi.zero_apply]
  rfl

private theorem id_jets (i : ℕ) (z : ℝ²) (hz : 0 < ‖z‖) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ² ↦ x) z‖ ≤ normalWeight i ‖z‖ := by
  rcases i with _|i
  · rw [norm_iteratedFDeriv_zero]
    simpa [normalWeight] using le_mul_of_one_le_right (norm_nonneg z)
      (le_add_of_nonneg_right (abs_nonneg _))
  rcases i with _|i
  · have H : ‖iteratedFDeriv ℝ 1 (fun x : ℝ² ↦ x) z‖ ≤ 1 := by
      refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun w ↦ ?_
      simp [iteratedFDeriv_one_apply]
    exact H.trans (by simp [normalWeight])
  rw [id_jets_high (by omega),norm_zero]
  exact normalWeight_nonneg _ hz.le

theorem logVector_smooth : ContDiffOn ℝ ∞ logVector ({0}ᶜ : Set ℝ²) := by
  have hn : ContDiffOn ℝ ∞ norm ({0}ᶜ : Set ℝ²) :=
    contDiffOn_id.norm ℝ fun _ hz ↦ hz
  exact (hn.log (fun _ hz ↦ norm_ne_zero_iff.mpr hz)).smul contDiffOn_id

private theorem logVector_scale {a : ℝ} (ha : 0 < a) {z : ℝ²} (hz : z ≠ 0) :
    logVector (a • z) = a • (logVector z + Real.log a • z) := by
  simp only [logVector,norm_smul,Real.norm_of_nonneg ha.le,
    Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hz),smul_add,smul_smul]
  rw [← add_smul]
  congr 1
  ring

set_option maxHeartbeats 850000 in
theorem logVector_jets (n : ℕ) :
    ∃ B ≥ 0, ∀ i ≤ n, ∀ z : ℝ², 0 < ‖z‖ →
      ‖iteratedFDeriv ℝ i logVector z‖ ≤ B * normalWeight i ‖z‖ := by
  let V := ({0}ᶜ : Set ℝ²)
  let U := sphere (0:ℝ²) 1
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have hUV : U ⊆ V := fun x hx ↦ norm_ne_zero_iff.mp
    (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  obtain ⟨C,hC,hU⟩ := compact_model_bound hV (isCompact_sphere _ _) hUV logVector_smooth n
  refine ⟨C+1,by positivity,?_⟩
  intro i hi z hz
  let r := ‖z‖
  let u := r⁻¹ • z
  have hu : u ∈ U := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne']
  have huN : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have huV := hUV hu
  have hzV : z ∈ V := norm_ne_zero_iff.mp hz.ne'
  have hru : r • u = z := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
  have hC' : ‖iteratedFDeriv ℝ i logVector u‖ ≤ C := by
    simpa only [iteratedFDerivWithin_of_isOpen i hV huV] using hU i hi u hu
  let D := dilateAt r z
  let A := dilateAt 1 u
  have hAv : (0 : ℝ²) ∈ A ⁻¹' V := by
    change u + (1:ℝ) • (0:ℝ²) ∈ V
    simpa only [smul_zero,add_zero] using huV
  have hNear : logVector ∘ D =ᶠ[𝓝 (0:ℝ²)]
      r • (logVector ∘ A + Real.log r • ((fun w : ℝ² ↦ w) ∘ A)) := by
    filter_upwards [(hV.preimage A.continuous).mem_nhds hAv] with y hy
    have H : D y = r • A y := by
      change z+r • y = r • (u+(1:ℝ) • y)
      rw [smul_add,hru,one_smul]
    exact (congrArg logVector H).trans (logVector_scale hz hy)
  have hSmooth : ContDiffAt ℝ ∞ (logVector ∘ A) 0 :=
    (show ContDiffAt ℝ ∞ logVector (A 0) from
      (logVector_smooth _ hAv).contDiffAt (hV.mem_nhds hAv)).comp 0 A.contDiff.contDiffAt
  have hId : ContDiffAt ℝ ∞ ((fun w : ℝ² ↦ w) ∘ A) 0 := A.contDiff.contDiffAt
  have hiEq := (hNear.iteratedFDeriv ℝ i).eq_of_nhds
  have hSm := iteratedFDeriv_const_smul_apply (f := logVector ∘ A + Real.log r • ((fun w ↦ w) ∘ A)) (a := r)
    ((hSmooth.add (hId.const_smul (Real.log r))).of_le (show (i:ℕ∞ω) ≤ ∞ by simp))
  have hAdd := iteratedFDeriv_add_apply (f := logVector ∘ A) (g := Real.log r • ((fun w ↦ w) ∘ A))
    (hSmooth.of_le (show (i:ℕ∞ω) ≤ ∞ by simp))
    ((hId.const_smul (Real.log r)).of_le (show (i:ℕ∞ω) ≤ ∞ by simp))
  rw [hSm,hAdd] at hiEq
  have hSm' := iteratedFDeriv_const_smul_apply (f := (fun w ↦ w) ∘ A) (a := Real.log r) (hId.of_le (show (i:ℕ∞ω) ≤ ∞ by simp))
  rw [hSm',iterated_dilateAt hV hzV i (logVector_smooth.of_le (by simp)) r,
    iterated_dilateAt hV huV i (logVector_smooth.of_le (by simp)) 1,
    iterated_dilateAt (g := fun w : ℝ² ↦ w) isOpen_univ (mem_univ u) i contDiff_id.contDiffOn 1,one_pow,one_smul,one_smul] at hiEq
  have hIdB : ‖iteratedFDeriv ℝ i (fun w : ℝ² ↦ w) u‖ ≤ (if i ≤ 1 then 1 else 0) := by
    by_cases h : i ≤ 1
    · simpa only [ite_eq_left h,normalWeight,huN,Real.one_rpow,Real.log_one,abs_zero,add_zero,mul_one]
        using id_jets i u (by rw [huN]; norm_num)
    · rw [ite_eq_right h,id_jets_high (by omega),norm_zero]
  have hPow : normalWeight i r = (r/r^i) * (if i ≤ 1 then 1+|Real.log r| else 1) := by
    unfold normalWeight
    rw [Real.rpow_sub hz,Real.rpow_one,Real.rpow_natCast]
  change ‖iteratedFDeriv ℝ i logVector z‖ ≤ (C+1)*normalWeight i r
  let w := if i ≤ 1 then 1+|Real.log r| else 1
  have hW : (C+1)*normalWeight i r = (r*((C+1)*w))/r^i := by
    rw [hPow]
    dsimp only [w]
    ring
  rw [hW]
  apply (le_div_iff₀ (pow_pos hz i)).mpr
  rw [mul_comm ‖iteratedFDeriv ℝ i logVector z‖ (r^i),
    ← Real.norm_of_nonneg (pow_nonneg hz.le i),← norm_smul,hiEq,norm_smul,
    Real.norm_of_nonneg hz.le]
  have hA := (norm_add_le (iteratedFDeriv ℝ i logVector u)
    (Real.log r • iteratedFDeriv ℝ i (fun w : ℝ² ↦ w) u))
  rw [norm_smul,Real.norm_eq_abs] at hA
  apply mul_le_mul_of_nonneg_left (hA.trans (add_le_add hC'
    (mul_le_mul_of_nonneg_left hIdB (abs_nonneg _))) |>.trans ?_) hz.le
  dsimp only [w]
  by_cases h : i ≤ 1
  · rw [ite_eq_left h,ite_eq_left h]
    nlinarith [mul_nonneg hC (abs_nonneg (Real.log r))]
  · rw [ite_eq_right h,ite_eq_right h]
    ring_nf
    linarith

private theorem inner_normal_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {k i : ℕ} {a : ℝ × P → ℝ²} {g : ℝ² → ℝ²} {z : ℝ²} {B : ℝ}
    (hu : UniqueDiffOn ℝ K) (hA : JetBound k (univ ×ˢ K) a B)
    (hg : ContDiffAt ℝ ∞ g z) :
    JetBound k (univ ×ˢ K)
      (fun p ↦ iteratedFDeriv ℝ i (fun y ↦ ⟪a p,g y⟫_ℝ) z)
      (‖(innerSL ℝ : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ i g z‖ * B) := by
  let M := iteratedFDeriv ℝ i g z
  let L := (compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ ℝ²) ℝ² ℝ).flip M
  let A := L.comp (innerSL ℝ)
  have hL : ‖L‖ ≤ ‖M‖ := by
    refine L.opNorm_le_bound (norm_nonneg M) fun f ↦ ?_
    change ‖f.compContinuousMultilinearMap M‖ ≤ ‖M‖*‖f‖
    rw [mul_comm]
    exact f.norm_compContinuousMultilinearMap_le M
  have hB := ((hA.clm A (uniqueDiffOn_univ.prod hu)).mono
    (mul_le_mul_of_nonneg_right ((opNorm_comp_le ..).trans ((mul_le_mul_of_nonneg_right hL
      (norm_nonneg (innerSL ℝ (E := ℝ²)))).trans_eq (mul_comm _ _))) hA.nonneg))
  refine hB.congr (fun p _ ↦ ?_)
  exact (innerSL ℝ (a p)).iteratedFDeriv_comp_left (hg.of_le (by simp)) le_rfl

set_option maxHeartbeats 850000 in
theorem phaseJet_bounds {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} [Fact (0 < L)] (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      ∀ i ≤ n, ∀ z : ℝ², 0 < ‖z‖ →
        JetBound n (univ ×ˢ K)
          (fun p ↦ iteratedFDeriv ℝ i (phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1) z)
          (B * normalWeight i ‖z‖) := by
  obtain ⟨B,hB,hFrame⟩ := InnerField.frame_bounds (P := P) (L := L) hm n M
  obtain ⟨C,hC,hLog⟩ := logVector_jets n
  let U : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ := innerSL ℝ
  let R := InnerField.rotation
  let F := (1/2:ℝ) * (‖U‖*B+‖U‖*C*(‖R‖*B))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨F,hF,?_⟩
  intro K lam γ e₁ e₂ hK hu hTube i hi z hz
  have hL : 0 < L := Fact.out
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hu
  obtain ⟨hk,hb⟩ := hFrame (ε := 1) (G := 1) hK hu hTube zero_lt_one le_rfl (by norm_num)
  rw [mul_one] at hb
  have hrot := hk.clm (-R) hS
  rw [norm_neg] at hrot
  have hJ₁ := inner_normal_bound (i := i) (g := fun w : ℝ² ↦ w) hu hb (contDiff_id.contDiffAt (x := z))
  have hJ₂ := inner_normal_bound (i := i) hu hrot
    ((logVector_smooth z (norm_ne_zero_iff.mp hz.ne')).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp hz.ne')))
  have H := DefectIncrement.scale_jet hS (hJ₁.add hJ₂ hS) (1/2:ℝ)
  refine (H.congr ?_).mono ?_
  · intro p hp
    let b := frameDrift L 1 lam γ e₁ e₂ p
    let k := frameCurvature lam γ e₁ e₂ p
    have h₀ : L*lam p.2 ≠ 0 := (mul_pos hL (hTube.framed _ hp.2).pos).ne'
    have hEq : phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 =ᶠ[𝓝 z]
        (1/2:ℝ) • (fun y ↦ ⟪b,y⟫_ℝ + ⟪(-R) k,logVector y⟫_ℝ) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp hz.ne' : z ∈ ({0}ᶜ : Set ℝ²))] with y hy
      rw [InnerField.phaseJet_unscaled p h₀ hy]
      simp only [Pi.smul_apply,smul_eq_mul,logVector,show (-R) k = -rotPlane k from rfl,inner_neg_left,
        real_inner_smul_right]
      dsimp only [b,k]
      ring
    change iteratedFDeriv ℝ i (phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1) z = _
    rw [(hEq.iteratedFDeriv ℝ i).eq_of_nhds]
    have h₁ : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ ⟪b,y⟫_ℝ) z := (U b).contDiff.contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun y ↦ ⟪(-R) k,logVector y⟫_ℝ) z :=
      (U ((-R) k)).contDiff.contDiffAt.comp z ((logVector_smooth z (norm_ne_zero_iff.mp hz.ne')).contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp hz.ne')))
    have H₁i := h₁.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)
    have H₂i := h₂.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)
    rw [iteratedFDeriv_const_smul_apply (a := (1/2:ℝ))
      (f := fun y ↦ ⟪b,y⟫_ℝ + ⟪(-R) k,logVector y⟫_ℝ) (H₁i.add H₂i)]
    rw [fun_iteratedFDeriv_add_apply H₁i H₂i]
    rfl
  · rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    change (1/2:ℝ) * (‖U‖ * ‖iteratedFDeriv ℝ i (fun w : ℝ² ↦ w) z‖ * B +
      ‖U‖ * ‖iteratedFDeriv ℝ i logVector z‖ * (‖R‖ * B)) ≤ _
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (id_jets i z hz) (norm_nonneg U)) hB
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLog i hi z hz) (norm_nonneg U)) (mul_nonneg (norm_nonneg R) hB)
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)).trans_eq (by unfold F; ring)

end GPFilament.StageSlow
