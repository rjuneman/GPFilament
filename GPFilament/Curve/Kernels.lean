/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.OpMatrix
public import GPFilament.Curve.KernelSymbols
import GPFilament.Curve.KernelFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.ProjIcc

/-! # Multiplication and integral kernels as bounded Fourier matrices -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal Interval

noncomputable section

namespace GPFilament

open KernelFourier

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {L : ℝ} [Fact (0 < L)]

namespace OpMatrix

local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

private abbrev End (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] := F →L[ℂ] F

private abbrev PairMap (L : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  C(AddCircle L, End F × End F)

private def first (u : PairMap L F) : C(AddCircle L, End F) := ⟨fun x ↦ (u x).1, u.continuous.fst⟩

private def second (u : PairMap L F) : C(AddCircle L, End F) := ⟨fun x ↦ (u x).2, u.continuous.snd⟩

omit [FiniteDimensional ℂ F] in
private theorem norm_first (u : PairMap L F) : ‖first u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le (first u) (norm_nonneg u)).2 fun x ↦ (norm_fst_le (u x)).trans (u.norm_coe_le_norm x)

omit [FiniteDimensional ℂ F] in
private theorem norm_second (u : PairMap L F) : ‖second u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le (second u) (norm_nonneg u)).2 fun x ↦ (norm_snd_le (u x)).trans (u.norm_coe_le_norm x)

/-- Use the mean from the first component and recover the other modes from the derivative. -/
private def recover (u : PairMap L F) (j : ℤ) : End F :=
  if j = 0 then coefficient j (first u) else ((L : ℂ) / (2 * Real.pi * Complex.I * j)) • coefficient j (second u)

omit [FiniteDimensional ℂ F] in
private theorem recover_add (u v : PairMap L F) (j : ℤ) : recover (u+v) j = recover u j + recover v j := by
  by_cases hj : j = 0
  · simp [recover, hj, show first (u+v) = first u + first v from rfl, -coefficient_apply]
  · simp [recover, hj, show second (u+v) = second u + second v from rfl, -coefficient_apply, smul_add]

omit [FiniteDimensional ℂ F] in
private theorem recover_smul (a : ℝ) (u : PairMap L F) (j : ℤ) : recover (a • u) j = a • recover u j := by
  have map_real (v : C(AddCircle L, End F)) :
      coefficient j (a • v) = a • coefficient j v :=
    ((coefficient j : C(AddCircle L, End F) →L[ℂ] End F).restrictScalars ℝ).map_smul a v
  by_cases hj : j = 0
  · rw [recover, recover, ite_eq_left hj, ite_eq_left hj, show first (a • u) = a • first u from rfl, map_real]
  · rw [recover, recover, ite_eq_right hj, ite_eq_right hj, show second (a • u) = a • second u from rfl, map_real, smul_comm]

omit [FiniteDimensional ℂ F] in
private theorem recover_translate (a : ℝ) (u : PairMap L F) (j : ℤ) :
    recover (translateCircle a u) j = AddCircle.fourier j (a : AddCircle L) • recover u j := by
  by_cases hj : j = 0
  · rw [recover, recover, ite_eq_left hj, ite_eq_left hj,
      show first (translateCircle a u) = translateCircle a (first u) from rfl, coefficient_translate]
  · rw [recover, recover, ite_eq_right hj, ite_eq_right hj,
      show second (translateCircle a u) = translateCircle a (second u) from rfl, coefficient_translate, smul_comm]

private theorem recover_bound : ∃ C ≥ 0, ∀ u : PairMap L F,
    Summable (fun j ↦ ‖recover u j‖) ∧ ∑' j, ‖recover u j‖ ≤ C * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := inverse_frequency_bound (L := L) (E := End F)
  let A := L/(2*Real.pi)
  have hA : 0 ≤ A := div_nonneg (Fact.out : 0 < L).le (by positivity)
  have h0 : Summable (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ite_eq_right (by simpa using hj)
  refine ⟨1 + A*C, by positivity, fun u ↦ ?_⟩
  let b (j : ℤ) := (if j = 0 then 1 else 0) * ‖u‖ + A * (invFreq j * ‖coefficient j (second u)‖)
  have hb : Summable b := (h0.mul_right ‖u‖).add ((h (second u)).1.mul_left A)
  have hR (j : ℤ) : ‖recover u j‖ ≤ b j := by
    by_cases hj : j = 0
    · have h' := (norm_coefficient_le j (first u)).trans (norm_first u)
      simpa [recover,b,hj,invFreq] using h'
    · unfold recover b
      rw [ite_eq_right hj, ite_eq_right hj, zero_mul, zero_add, norm_smul, norm_div]
      simp [Complex.norm_I, invFreq, A, abs_of_pos (Fact.out : 0 < L),
        abs_of_pos Real.pi_pos, div_eq_mul_inv, mul_assoc]
      ring_nf
      exact le_rfl
  have hs := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hR
  refine ⟨hs, (hs.tsum_le_tsum hR hb).trans ?_⟩
  rw [show (∑' j, b j) = ‖u‖ + A * ∑' j, invFreq j * ‖coefficient j (second u)‖ from by
    rw [Summable.tsum_add (h0.mul_right _) ((h (second u)).1.mul_left _),
      h0.tsum_mul_right, (h (second u)).1.tsum_mul_left]
    simp]
  have hM := mul_le_mul_of_nonneg_left ((h (second u)).2.trans (mul_le_mul_of_nonneg_left (norm_second u) hC)) hA
  linarith

private theorem recover_on_deriv {c : ℝ → End F} (hc : ContDiff ℝ 1 c) (hp : Periodic c L) (j : ℤ) :
    recover (toCircle L fun s ↦ (c s, deriv c s)) j = coefficient j (toCircle L c) := by
  have hd : Periodic (deriv c) L := fun s ↦ (deriv_comp_add_const c L s).symm.trans
    (congrArg (fun f ↦ deriv f s) (funext hp))
  have h₁ : first (toCircle L fun s ↦ (c s, deriv c s)) = toCircle L c := by
    apply ContinuousMap.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      exact (congrArg Prod.fst (toCircle_apply (hc.continuous.prodMk (hc.continuous_deriv (by simp)))
        (fun s ↦ Prod.ext (hp s) (hd s)) s)).trans (toCircle_apply hc.continuous hp s).symm
  have h₂ : second (toCircle L fun s ↦ (c s, deriv c s)) = toCircle L (deriv c) := by
    apply ContinuousMap.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      exact (congrArg Prod.snd (toCircle_apply (hc.continuous.prodMk (hc.continuous_deriv (by simp)))
        (fun s ↦ Prod.ext (hp s) (hd s)) s)).trans (toCircle_apply (hc.continuous_deriv (by simp)) hd s).symm
  unfold recover
  by_cases hj : j = 0
  · rw [ite_eq_left hj,h₁]
  · rw [ite_eq_right hj,h₂]
    exact (coefficient_deriv hc hp hj).symm

private def multiplication (u : PairMap L F) : OpMatrix F :=
  ofEntries (fun j _ ↦ recover u j) ((Classical.choose_spec (recover_bound (L := L) (F := F))).2 u).1
    (fun _ _ ↦ le_rfl)

private theorem multiplication_norm (u : PairMap L F) :
    ‖multiplication u‖ ≤ Classical.choose (recover_bound (L := L) (F := F)) * ‖u‖ :=
  (norm_ofEntries_le (fun j (_ : ℤ) ↦ recover u j) _ _).trans
    (((Classical.choose_spec (recover_bound (L := L) (F := F))).2 u).2)

private def multiplicationLinear : PairMap L F →ₗ[ℝ] OpMatrix F where
  toFun := multiplication
  map_add' u v := by
    apply lp.ext; funext j; apply lp.ext; funext k
    exact recover_add u v j
  map_smul' a u := by
    apply lp.ext; funext j; apply lp.ext; funext k
    exact recover_smul a u j

private def multiplicationCLM : PairMap L F →L[ℝ] OpMatrix F := by
  refine ⟨multiplicationLinear, ?_⟩
  exact AddMonoidHomClass.continuous_of_bound (multiplicationLinear (L := L) (F := F))
    (Classical.choose (recover_bound (L := L) (F := F))) (fun u ↦ multiplication_norm u)

private def pointwise (c : C(AddCircle L, End F)) : C(AddCircle L,F) →L[ℂ] C(AddCircle L,F) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ c x (u x), c.continuous.clm_apply u.continuous⟩
      map_add' := fun u v ↦ by ext x; exact (c x).map_add (u x) (v x)
      map_smul' := fun a u ↦ by ext x; exact (c x).map_smul a (u x) } ‖c‖ fun u ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ((c x).le_opNorm _).trans
      (mul_le_mul (c.norm_coe_le_norm x) (u.norm_coe_le_norm x) (norm_nonneg (u x)) (norm_nonneg c))

/-- Multiplication by a periodic coefficient using its value and spatial derivative. -/
theorem exists_multiplication : ∃ m : C(AddCircle L, (F →L[ℂ] F) × (F →L[ℂ] F)) →L[ℝ] OpMatrix F,
    (∀ a u, IsTranslate L a (m u) (m (translateCircle a u))) ∧
    ∀ {c : ℝ → F →L[ℂ] F}, ContDiff ℝ 1 c → Periodic c L →
      (∀ j k, m (toCircle L fun s ↦ (c s, deriv c s)) j k = AddCircle.fourierCoeff (toCircle L c) j) ∧
      ∀ 𝒯 : C(AddCircle L, F) → C(AddCircle L, F), (∀ u x, 𝒯 u x = toCircle L c x (u x)) →
        Represents (m (toCircle L fun s ↦ (c s, deriv c s))) 𝒯 := by
  refine ⟨multiplicationCLM, fun a u j k ↦ ?_, ?_⟩
  · change recover (translateCircle a u) j = Complex.exp (2 * Real.pi * Complex.I * j * a / L) • recover u j
    rw [recover_translate, AddCircle.fourier_coe_apply]
  · intro c hc hp
    refine ⟨fun j k ↦ recover_on_deriv hc hp j, fun P hP ↦ ?_⟩
    have hh : P = fun u ↦ pointwise (toCircle L c) u := funext fun u ↦ ContinuousMap.ext (hP u)
    rw [hh]
    apply represents_of_monomial
    intro n k v
    exact (coefficient_monomial_action (toCircle L c) k n v).trans
      (congrArg (fun A : End F ↦ A v) (recover_on_deriv hc hp (n-k))).symm

section Integral

private abbrev HalfPeriod (L : ℝ) := Icc (-(L/2)) (L/2)

private abbrev KernelMap (L : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  C(AddCircle L × HalfPeriod L, End F × End F)

private theorem half_le : -(L/2) ≤ L/2 := by linarith [(Fact.out : 0 < L)]

private def slice (u : KernelMap L F) (h : ℝ) : PairMap L F :=
  ⟨fun x ↦ u (x,projIcc (-(L/2)) (L/2) half_le h), u.continuous.comp (continuous_id.prodMk continuous_const)⟩

omit [FiniteDimensional ℂ F] in
private theorem slice_continuous (u : KernelMap L F) : Continuous (slice u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (u.continuous.comp (continuous_snd.prodMk
    (continuous_projIcc.comp continuous_fst)))

omit [FiniteDimensional ℂ F] in
private theorem slice_norm (u : KernelMap L F) (h : ℝ) : ‖slice u h‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le (slice u h) (norm_nonneg u)).2 fun x ↦ u.norm_coe_le_norm (x, projIcc (-(L/2)) (L/2) half_le h)

private theorem recover_continuous (j : ℤ) : Continuous (fun u : PairMap L F ↦ recover u j) := by
  let r := lp.evalCLM ℝ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ End F) ∞) 1 j
  let c := lp.evalCLM ℝ (fun _ : ℤ ↦ End F) ∞ (0 : ℤ)
  change Continuous (fun u : PairMap L F ↦ c (r (multiplicationCLM u)))
  exact c.continuous.comp (r.continuous.comp multiplicationCLM.continuous)

private def kernelEntry (κ : ℝ → ℝ) (u : KernelMap L F) (j k : ℤ) : End F :=
  ∫ h in -(L/2)..L/2, κ h • (AddCircle.fourier k (h : AddCircle L) • recover (slice u h) j)

private def kernelBound (κ : ℝ → ℝ) (u : KernelMap L F) (j : ℤ) : ℝ :=
  ∫ h in -(L/2)..L/2, |κ h| * ‖recover (slice u h) j‖

private def kernelConst (L : ℝ) (κ : ℝ → ℝ) : ℝ := ∫ h in -(L/2)..L/2, |κ h|

private theorem kernelEntry_integrable {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2))
    (u : KernelMap L F) (j k : ℤ) :
    IntervalIntegrable (fun h ↦ κ h • (AddCircle.fourier k (h : AddCircle L) • recover (slice u h) j))
      volume (-(L/2)) (L/2) :=
  hκ.smul_continuousOn (((AddCircle.fourier k).continuous.comp (AddCircle.continuous_mk' L)).smul
    ((recover_continuous j).comp (slice_continuous u))).continuousOn

private theorem kernelBound_integrable {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2))
    (u : KernelMap L F) (j : ℤ) :
    IntervalIntegrable (fun h ↦ |κ h| * ‖recover (slice u h) j‖) volume (-(L/2)) (L/2) :=
  hκ.abs.mul_continuousOn (((recover_continuous j).comp (slice_continuous u)).norm.continuousOn)

omit [FiniteDimensional ℂ F] in
private theorem kernelEntry_le (κ : ℝ → ℝ) (u : KernelMap L F) (j k : ℤ) :
    ‖kernelEntry κ u j k‖ ≤ kernelBound κ u j := by
  unfold kernelEntry kernelBound
  refine (intervalIntegral.norm_integral_le_integral_norm half_le).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro h _
  simp only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Real.norm_eq_abs]

private theorem kernelBound_summable {κ : ℝ → ℝ}
    (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2)) (u : KernelMap L F) :
    Summable (kernelBound κ u) ∧
      ∑' j, kernelBound κ u j ≤ (kernelConst L κ * Classical.choose (recover_bound (L := L) (F := F))) * ‖u‖ := by
  let C := Classical.choose (recover_bound (L := L) (F := F))
  have hC := (Classical.choose_spec (recover_bound (L := L) (F := F))).1
  have hb (j : ℤ) : 0 ≤ kernelBound κ u j :=
    intervalIntegral.integral_nonneg_of_forall half_le fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hsum (S : Finset ℤ) : ∑ j ∈ S, kernelBound κ u j ≤ (kernelConst L κ*C)*‖u‖ := by
    unfold kernelBound
    rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ kernelBound_integrable hκ u j)]
    calc
      _ ≤ ∫ h in -(L/2)..L/2, |κ h| * (C * ‖u‖) := by
        refine intervalIntegral.integral_mono_on half_le
          (by
            have hi := IntervalIntegrable.sum S (fun j _ ↦ kernelBound_integrable hκ u j)
            convert hi using 1
            funext x
            exact (Finset.sum_apply x S (fun j h ↦ |κ h| * ‖recover (slice u h) j‖)).symm)
          (hκ.abs.mul_const _) fun h _ ↦ ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have H := (Classical.choose_spec (recover_bound (L := L) (F := F))).2 (slice u h)
        exact (H.1.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)).trans (H.2.trans
          (mul_le_mul_of_nonneg_left (slice_norm u h) hC))
      _ = _ := by rw [intervalIntegral.integral_mul_const, kernelConst, mul_assoc]
  exact ⟨summable_of_sum_le hb hsum, Real.tsum_le_of_sum_le hb hsum⟩

private def kernelMatrix {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2))
    (u : KernelMap L F) : OpMatrix F :=
  ofEntries (kernelEntry κ u) (kernelBound_summable hκ u).1 (kernelEntry_le κ u)

private def kernelLinear {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2)) :
    KernelMap L F →ₗ[ℝ] OpMatrix F where
  toFun := kernelMatrix hκ
  map_add' u v := by
    apply lp.ext; funext j; apply lp.ext; funext k
    change kernelEntry κ (u+v) j k = kernelEntry κ u j k + kernelEntry κ v j k
    unfold kernelEntry
    simp_rw [show ∀ h, slice (u+v) h = slice u h + slice v h from fun _ ↦ rfl, recover_add, smul_add]
    exact intervalIntegral.integral_add (kernelEntry_integrable hκ u j k) (kernelEntry_integrable hκ v j k)
  map_smul' a u := by
    apply lp.ext; funext j; apply lp.ext; funext k
    change kernelEntry κ (a • u) j k = a • kernelEntry κ u j k
    unfold kernelEntry
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro h _
    dsimp only
    rw [show slice (a • u) h = a • slice u h from rfl, recover_smul,
      smul_comm (AddCircle.fourier k (h : AddCircle L)) a, smul_comm (κ h) a]

private def kernelCLM {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2)) :
    KernelMap L F →L[ℝ] OpMatrix F :=
  (kernelLinear hκ).mkContinuous _ fun u ↦
    (norm_ofEntries_le (kernelEntry κ u) (kernelBound_summable hκ u).1 (kernelEntry_le κ u)).trans
      (kernelBound_summable hκ u).2

private def evaluationKernel (u : KernelMap L F) (v : C(AddCircle L,F)) (h : ℝ) : C(AddCircle L,F) :=
  pointwise (first (slice u h)) (translateCircle h v)

omit [FiniteDimensional ℂ F] in
private theorem evaluationKernel_continuous (u : KernelMap L F) (v : C(AddCircle L,F)) :
    Continuous (evaluationKernel u v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun p : ℝ × AddCircle L ↦ (u (p.2,projIcc (-(L/2)) (L/2) half_le p.1)).1
    (v (p.2 + (p.1 : AddCircle L))))
  exact ((u.continuous.comp (continuous_snd.prodMk (continuous_projIcc.comp continuous_fst))).fst).clm_apply
    (v.continuous.comp (continuous_snd.add ((AddCircle.continuous_mk' L).comp continuous_fst)))

omit [FiniteDimensional ℂ F] in
private theorem evaluationKernel_integrable {κ : ℝ → ℝ}
    (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2)) (u : KernelMap L F) (v : C(AddCircle L,F)) :
    IntervalIntegrable (fun h ↦ κ h • evaluationKernel u v h) volume (-(L/2)) (L/2) :=
  hκ.smul_continuousOn (evaluationKernel_continuous u v).continuousOn

private def evaluateLinear {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L/2)) (L/2))
    (u : KernelMap L F) : C(AddCircle L,F) →L[ℂ] C(AddCircle L,F) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ h in -(L/2)..L/2, κ h • evaluationKernel u v h
      map_add' := fun v w ↦ by
        have h (h : ℝ) : evaluationKernel u (v+w) h = evaluationKernel u v h + evaluationKernel u w h :=
          ContinuousMap.ext fun x ↦ by
            dsimp [evaluationKernel, pointwise]
            exact (first (slice u h) x).map_add _ _
        simp_rw [h, smul_add]
        exact intervalIntegral.integral_add (evaluationKernel_integrable hκ u v) (evaluationKernel_integrable hκ u w)
      map_smul' := fun a v ↦ by
        have h (h : ℝ) : evaluationKernel u (a • v) h = a • evaluationKernel u v h :=
          ContinuousMap.ext fun x ↦ by
            dsimp [evaluationKernel, pointwise]
            exact (first (slice u h) x).map_smul _ _
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [h, smul_comm (κ x) a] }
    (kernelConst L κ * ‖u‖) fun v ↦ by
      refine (intervalIntegral.norm_integral_le_integral_norm half_le).trans ?_
      calc
        _ ≤ ∫ h in -(L/2)..L/2, |κ h| * (‖u‖ * ‖v‖) := by
          refine intervalIntegral.integral_mono_on half_le (evaluationKernel_integrable hκ u v).norm
            (hκ.abs.mul_const _) fun h _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_) (abs_nonneg _)
          change ‖(u (x,projIcc (-(L/2)) (L/2) half_le h)).1 (v (x+(h : AddCircle L)))‖ ≤ ‖u‖ * ‖v‖
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            ((norm_fst_le _).trans (u.norm_coe_le_norm _)) (v.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg u))
        _ = _ := by rw [intervalIntegral.integral_mul_const, kernelConst, mul_assoc]

/-- A fixed integrable weight gives a bounded matrix-valued map of a kernel and its spatial derivative. -/
theorem exists_integralOperator {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L / 2)) (L / 2)) :
    ∃ m : C(AddCircle L × Icc (-(L / 2)) (L / 2), (F →L[ℂ] F) × (F →L[ℂ] F)) →L[ℝ] OpMatrix F,
    (∀ a u u', (∀ p, u' p = u (p.1 + (a : AddCircle L), p.2)) → IsTranslate L a (m u) (m u')) ∧
    ∀ (K : ℝ → ℝ → F →L[ℂ] F) (u : C(AddCircle L × Icc (-(L / 2)) (L / 2), (F →L[ℂ] F) × (F →L[ℂ] F))),
      (∀ h ∈ Icc (-(L / 2)) (L / 2), ContDiff ℝ 1 (K · h) ∧ Periodic (K · h) L) →
      (∀ (s : ℝ) h, u ((s : AddCircle L), h) = (K s h, deriv (K · h) s)) →
      ∀ 𝒯 : C(AddCircle L, F) → C(AddCircle L, F),
        (∀ v (s : ℝ), 𝒯 v (s : AddCircle L) = ∫ h in (-(L / 2))..(L / 2), κ h • K s h (v ((s + h : ℝ) : AddCircle L))) →
        Represents (m u) 𝒯 := by
  refine ⟨kernelCLM hκ, fun a u v hv j k ↦ ?_, fun K u hK hu T hT ↦ ?_⟩
  · have hs (h : ℝ) : slice v h = translateCircle a (slice u h) := ContinuousMap.ext fun x ↦ hv _
    change kernelEntry κ v j k = Complex.exp (2 * Real.pi * Complex.I * j * a / L) • kernelEntry κ u j k
    rw [kernelEntry, kernelEntry, ← AddCircle.fourier_coe_apply, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro h _
    dsimp only
    rw [hs, recover_translate, smul_comm (AddCircle.fourier k (h : AddCircle L))
      (AddCircle.fourier j (a : AddCircle L)), smul_comm (κ h) (AddCircle.fourier j (a : AddCircle L))]
  · have hs (h : HalfPeriod L) :
        slice u (h : ℝ) = toCircle L fun s ↦ (K s h, deriv (K · (h : ℝ)) s) := by
      obtain ⟨hc, hp⟩ := hK h h.2
      have hd : Periodic (deriv (K · (h : ℝ))) L := fun s ↦
        (deriv_comp_add_const _ L s).symm.trans (congrArg (fun f ↦ deriv f s) (funext hp))
      apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        rw [toCircle_apply (hc.continuous.prodMk (hc.continuous_deriv (by simp))) (fun _ ↦ Prod.ext (hp _) (hd _))]
        change u ((s : AddCircle L), projIcc (-(L/2)) (L/2) half_le (h : ℝ)) = _
        rw [projIcc_of_mem half_le h.2]
        exact hu s h
    have hh : T = fun v ↦ evaluateLinear hκ u v := by
      funext v
      apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        rw [hT v s]
        change _ = (ContinuousMap.evalCLM ℂ (s : AddCircle L))
          (∫ h in -(L/2)..L/2, κ h • evaluationKernel u v h)
        rw [← (ContinuousMap.evalCLM ℂ (s : AddCircle L)).intervalIntegral_comp_comm
          (evaluationKernel_integrable hκ u v)]
        apply intervalIntegral.integral_congr
        intro h hh
        have hp : h ∈ HalfPeriod L := by simpa [uIcc_of_le half_le] using hh
        change κ h • K s h (v ((s+h : ℝ) : AddCircle L)) =
          κ h • (u ((s : AddCircle L),projIcc (-(L/2)) (L/2) half_le h)).1
            (v ((s : AddCircle L) + (h : AddCircle L)))
        rw [projIcc_of_mem half_le hp, hu s ⟨h,hp⟩, AddCircle.coe_add]
    rw [hh]
    apply represents_of_monomial
    intro n k v
    change coefficient n (∫ h in -(L/2)..L/2, κ h • evaluationKernel u (monomial k v) h) =
      kernelEntry κ u (n-k) k v
    rw [← (coefficient n).intervalIntegral_comp_comm (evaluationKernel_integrable hκ u (monomial k v))]
    change _ = (ContinuousLinearMap.apply ℂ F v)
      (∫ h in -(L/2)..L/2, κ h • (AddCircle.fourier k (h : AddCircle L) • recover (slice u h) (n-k)))
    rw [← (ContinuousLinearMap.apply ℂ F v).intervalIntegral_comp_comm
      (kernelEntry_integrable hκ u (n-k) k)]
    apply intervalIntegral.integral_congr
    intro h hh
    have hp : h ∈ HalfPeriod L := by simpa [uIcc_of_le half_le] using hh
    have hmono : translateCircle h (monomial (L := L) k v) =
        AddCircle.fourier k (h : AddCircle L) • monomial k v := by
      ext x
      change AddCircle.fourier k (x+(h : AddCircle L)) • v =
        AddCircle.fourier k (h : AddCircle L) • (AddCircle.fourier k x • v)
      rw [fourier_mul_arg, smul_smul, mul_comm]
    have hrec : recover (slice u h) (n-k) = coefficient (n-k) (first (slice u h)) := by
      rw [hs ⟨h,hp⟩, recover_on_deriv (hK h hp).1 (hK h hp).2]
      congr 1
      symm
      apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        change (toCircle L (fun x ↦ (K x h, deriv (K · h) x)) ↑s).1 = toCircle L (K · h) ↑s
        have hd : Periodic (deriv (K · h)) L := fun s ↦ (deriv_comp_add_const _ L s).symm.trans
          (congrArg (fun f ↦ deriv f s) (funext (hK h hp).2))
        rw [toCircle_apply ((hK h hp).1.continuous.prodMk ((hK h hp).1.continuous_deriv (by simp)))
          (fun s ↦ Prod.ext ((hK h hp).2 s) (hd s)), toCircle_apply (hK h hp).1.continuous (hK h hp).2]
    let c := first (slice u h)
    let z := AddCircle.fourier k (h : AddCircle L)
    let W := pointwise c
    let B : End F →L[ℂ] F := ContinuousLinearMap.apply ℂ F v
    have hL : coefficient n (κ h • evaluationKernel u (monomial k v) h) =
        κ h • coefficient n (evaluationKernel u (monomial k v) h) :=
      ((coefficient n : C(AddCircle L,F) →L[ℂ] F).restrictScalars ℝ).map_smul (κ h) _
    have hR : B (κ h • (z • recover (slice u h) (n-k))) =
        κ h • B (z • recover (slice u h) (n-k)) :=
      (B.restrictScalars ℝ).map_smul (κ h) _
    have hE : evaluationKernel u (monomial k v) h = W (translateCircle h (monomial k v)) := rfl
    have hW : coefficient n (W (monomial k v)) = coefficient (n-k) c v :=
      coefficient_monomial_action c k n v
    change coefficient n (κ h • evaluationKernel u (monomial k v) h) =
      B (κ h • (z • recover (slice u h) (n-k)))
    rw [hL, hR, hE, hmono]
    change κ h • coefficient n (W (z • monomial k v)) = _
    rw [W.map_smul, (coefficient n : C(AddCircle L,F) →L[ℂ] F).map_smul, hW, B.map_smul, hrec]
    rfl

end Integral

end OpMatrix

end GPFilament

end
