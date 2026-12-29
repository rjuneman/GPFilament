/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldKernel
public import GPFilament.Analysis.CircleMaps
public import GPFilament.Analysis.Circle
public import GPFilament.Analysis.Superposition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Averaged jets for the finite-part map -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The values of the first three derivatives of a curve. -/
abbrev FieldJet := EuclideanSpace ℝ (Fin 3 × Fin 3)

def fieldJet (c : ℝ → ℝ³) (s : ℝ) : FieldJet :=
  WithLp.toLp 2 fun p ↦ iteratedDeriv (p.1 + 1) c s p.2

/-- The jets with nonvanishing divided differences throughout the half-period. -/
def fieldDomain (L : ℝ) : Set C(AddCircle L, FieldJet) :=
  {u | ∀ (x : AddCircle L), ∀ h ∈ Icc (-(L / 2)) (L / 2),
    ∫ r in (0 : ℝ)..1, (WithLp.toLp 2 fun i ↦ u (x + ((r * h : ℝ) : AddCircle L)) (0, i) : ℝ³) ≠ 0}

namespace Field

local notation "J" => ℝ³ × ℝ³ × ℝ³

def jetProjection (j : Fin 3) : FieldJet →L[ℝ] ℝ³ :=
  (show FieldJet →ₗ[ℝ] ℝ³ from
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (j,i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

theorem jetProjection_apply (j : Fin 3) (v : FieldJet) :
    jetProjection j v = (WithLp.toLp 2 fun i ↦ v (j,i) : ℝ³) := rfl

theorem fieldJet_smooth_periodic {L : ℝ} {c : ℝ → ℝ³} (hc : IsSmoothPeriodic L c) :
    IsSmoothPeriodic L (fieldJet c) := by
  constructor
  · have h (p : Fin 3 × Fin 3) : ContDiff ℝ ∞ (fun s ↦ iteratedDeriv (p.1+1) c s p.2) :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) p.2).contDiff.comp (hc.iteratedDeriv _).smooth
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr h)
  · intro s
    apply WithLp.ofLp_injective
    funext p
    exact congrFun (congrArg WithLp.ofLp ((hc.iteratedDeriv (p.1+1)).periodic s)) p.2

theorem jetProjection_fieldJet (c : ℝ → ℝ³) (i : Fin 3) (s : ℝ) :
    jetProjection i (fieldJet c s) = iteratedDeriv (i+1) c s := by
  rfl

section Integrate
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def integrate (μ : Measure Y) [IsFiniteMeasure μ] : C(X × Y, E) →L[ℝ] C(X,E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∫ y, f (x,y) ∂μ, by
        simpa using continuous_parametric_integral_of_continuous (f := fun x y ↦ f (x,y))
          (μ := μ) f.continuous isCompact_univ⟩
      map_add' := fun f g ↦ by
        ext x
        exact integral_add
          ((f.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((g.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f ↦ by ext x; exact integral_smul r _ }
    (μ.real univ) (fun f ↦ by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      exact (norm_integral_le_of_norm_le_const (.of_forall fun y ↦ f.norm_coe_le_norm (x,y))).trans_eq (mul_comm _ _))

omit [CompleteSpace E] in
theorem integrate_apply (μ : Measure Y) [IsFiniteMeasure μ] (f : C(X × Y,E)) (x : X) :
    integrate μ f x = ∫ y, f (x,y) ∂μ := rfl

end Integrate

abbrev UnitInterval := Icc (0 : ℝ) 1

abbrev HalfPeriod (L : ℝ) := Icc (-(L/2)) (L/2)

abbrev OffsetSpace (L : ℝ) := AddCircle L × HalfPeriod L

def intervalMeasure {a b : ℝ} : Measure (Icc a b) := Measure.comap Subtype.val volume

instance {a b : ℝ} : IsFiniteMeasure (intervalMeasure (a := a) (b := b)) :=
  ⟨by rw [intervalMeasure, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ↦ (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr) _ MeasurableSet.univ]
      rw [Set.image_univ, Subtype.range_coe]
      exact isCompact_Icc.measure_lt_top⟩

theorem integral_intervalMeasure {a b : ℝ} (hab : a ≤ b) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x : Icc a b, f x ∂intervalMeasure) = ∫ x in a..b, f x := by
  rw [intervalMeasure, integral_subtype_comap measurableSet_Icc, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]

def jetPull (L : ℝ) (p : OffsetSpace L × UnitInterval) : AddCircle L :=
  p.1.1 + ((p.2.val * p.1.2.val : ℝ) : AddCircle L)

def pack {L : ℝ} (p : OffsetSpace L × UnitInterval) (v : FieldJet) : J :=
  (jetProjection 0 v, p.2.val • jetProjection 1 v, p.2.val^2 • jetProjection 2 v)

def pulledJets (L : ℝ) [Fact (0 < L)] : C(AddCircle L,FieldJet) →L[ℝ] C(OffsetSpace L × UnitInterval,J) :=
  (show C(AddCircle L,FieldJet) →ₗ[ℝ] C(OffsetSpace L × UnitInterval,J) from
    { toFun := fun u ↦ ⟨fun p ↦ pack p (u (jetPull L p)), by
        unfold pack jetPull
        have hcast : Continuous (fun t : ℝ ↦ (t : AddCircle L)) := AddCircle.continuous_mk' L
        exact ((jetProjection 0).continuous.comp (u.continuous.comp (by fun_prop))).prodMk
          ((continuous_subtypeVal.comp continuous_snd).smul ((jetProjection 1).continuous.comp
            (u.continuous.comp (by fun_prop))) |>.prodMk
            (((continuous_subtypeVal.comp continuous_snd).pow 2).smul
              ((jetProjection 2).continuous.comp (u.continuous.comp (by fun_prop)))))⟩
      map_add' := fun u v ↦ by
        ext p : 1
        change pack p ((u+v) (jetPull L p)) = pack p (u (jetPull L p)) + pack p (v (jetPull L p))
        simp [pack, smul_add]
      map_smul' := fun r u ↦ by
        ext p : 1
        change pack p ((r • u) (jetPull L p)) = r • pack p (u (jetPull L p))
        simp [pack, smul_smul, mul_comm] }).mkContinuous
    (‖jetProjection 0‖ + ‖jetProjection 1‖ + ‖jetProjection 2‖)
    (fun u ↦ by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro p
      have hu := u.norm_coe_le_norm (jetPull L p)
      have hd (j : Fin 3) := (jetProjection j).le_opNorm (u (jetPull L p)) |>.trans
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
      have hr := p.2.property
      have e : ‖p.2.val‖ ≤ 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr.2
      have e₂ := pow_le_pow_left₀ (norm_nonneg _) e 2
      change ‖pack p (u (jetPull L p))‖ ≤ _
      simp only [pack, Prod.norm_def, max_le_iff, norm_smul, norm_pow]
      rw [add_mul, add_mul]
      have h₀ : 0 ≤ ‖jetProjection 0‖ * ‖u‖ := by positivity
      have h₁ : 0 ≤ ‖jetProjection 1‖ * ‖u‖ := by positivity
      have h₂ : 0 ≤ ‖jetProjection 2‖ * ‖u‖ := by positivity
      exact ⟨(hd 0).trans (by linarith), (mul_le_of_le_one_left (norm_nonneg _) e).trans ((hd 1).trans (by linarith)),
        (mul_le_of_le_one_left (norm_nonneg _) (by simpa using e₂)).trans ((hd 2).trans (by linarith))⟩)

def averageJets (L : ℝ) [Fact (0 < L)] : C(AddCircle L, FieldJet) →L[ℝ] C(OffsetSpace L,J) :=
  integrate intervalMeasure ∘L pulledJets L

theorem averageJets_fst {L : ℝ} [Fact (0 < L)] (u : C(AddCircle L,FieldJet)) (x : OffsetSpace L) :
    (averageJets L u x).1 = ∫ r in (0 : ℝ)..1,
      (WithLp.toLp 2 fun i ↦ u (x.1 + ((r*x.2.val : ℝ) : AddCircle L)) (0,i) : ℝ³) := by
  change (∫ r : UnitInterval, pack (x,r) (u (jetPull L (x,r))) ∂intervalMeasure).1 = _
  let F := ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³)
  change F _ = _
  have hi : Integrable (fun r : UnitInterval => pack (x,r) (u (jetPull L (x,r)))) intervalMeasure :=
    ((pulledJets L u).continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← F.integral_comp_comm (μ := intervalMeasure) hi]
  exact integral_intervalMeasure zero_le_one
    (fun r : ℝ => (WithLp.toLp 2 fun i => u (x.1 + ((r*x.2.val : ℝ) : AddCircle L)) (0,i) : ℝ³))

def scaleOffset {L : ℝ} (h : HalfPeriod L) (r : UnitInterval) : HalfPeriod L :=
  ⟨r.val * h.val, abs_le.mp (by
    rw [abs_mul, abs_of_nonneg r.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.property.2).trans (abs_le.mpr h.property))⟩

def offsetPull (L : ℝ) : C(OffsetSpace L × UnitInterval, OffsetSpace L) :=
  ⟨fun p => (p.1.1, scaleOffset p.1.2 p.2), by
    refine continuous_fst.fst.prodMk ?_
    exact (continuous_snd.subtypeVal.mul continuous_fst.snd.subtypeVal).subtype_mk _⟩

/-- Average over the segment from zero to the given offset. -/
def averageOffsets (L : ℝ) [Fact (0 < L)] : C(OffsetSpace L,ℝ³) →L[ℝ] C(OffsetSpace L,ℝ³) :=
  integrate intervalMeasure ∘L ContinuousMap.compCLM ℝ ℝ³ (offsetPull L)

theorem averageOffsets_apply {L : ℝ} [Fact (0 < L)] (u : C(OffsetSpace L,ℝ³)) (x : OffsetSpace L) :
    averageOffsets L u x = ∫ r : UnitInterval, u (x.1,scaleOffset x.2 r) ∂intervalMeasure := rfl

end Field

end GPFilament
