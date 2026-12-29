/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRemainderMap
public import GPFilament.Curve.CoordinateConstraintActual
public import GPFilament.Curve.CoordinateFamilyField

/-! # A closed reserve for the graph-dependent bounded remainder -/

@[expose] public noncomputable section

open Function Set Metric
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

def smallConstraintDomain : Set (CoordinateInput L) :=
  {p ∈ coordinateDomain S ∩ Prod.fst ⁻¹' tangentDensityDomain S | ‖tangentConstraintCorrection S p‖ < 1}

theorem smallConstraintDomain_open : IsOpen (smallConstraintDomain S) :=
  ((tangentConstraintCorrection_smooth S).continuousOn.mono inter_subset_right).norm.isOpen_inter_preimage
    ((coordinateDomain_open S).inter ((tangentDensityDomain_open S).preimage continuous_fst)) isOpen_Iio

theorem baseline_mem_smallConstraintDomain {a δ 𝔠 : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (h : RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    coordinateInput (input L b 0 0 δ 𝔠) ∈ smallConstraintDomain S := by
  have ha := coordinateZero_actual S hb h
  have ht := tangentConstraintCorrection_zero S hb h
  exact ⟨⟨ha.1,ht.1⟩,by rw [ht.2,norm_zero]; exact zero_lt_one⟩

theorem shiftedBaselineInputs_smallConstraint (hσ : 0 < σ)
    (hzero : ∀ {a δ 𝔠 : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
      RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    closure (shiftedBaselineInputs L R) ⊆ smallConstraintDomain S := by
  let F : Set (CoordinateInput L) := Prod.fst ⁻¹' frameReserve S 0
  have hF : IsClosed F := (frameReserve_closed S hσ).preimage continuous_fst
  have hFrame : MapsTo Prod.fst F (loopFrameDomain S) := fun _ h ↦ frameReserve_domain S hσ h
  let D : Set (CoordinateInput L) := F ∩ {p | tangentConstraintA S p.1 = ContinuousMap.const (AddCircle L) 1}
  have hA : ContinuousOn (fun p : CoordinateInput L ↦ tangentConstraintA S p.1) F :=
    (tangentConstraintA_built S).1.continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ (hFrame hp).1)
  have hD : IsClosed D := hA.preimage_isClosed_of_isClosed hF isClosed_singleton
  have hd : MapsTo Prod.fst D (tangentDensityDomain S) := fun _ hp ↦
    tangentDensity_mem S _ (hFrame hp.1).1 hp.2
  let C : Set (CoordinateInput L) := D ∩ {p | tangentConstraintCorrection S p = 0}
  have hC : IsClosed C :=
    ((tangentConstraintCorrection_smooth S).continuousOn.mono hd).preimage_isClosed_of_isClosed hD isClosed_singleton
  have hb : shiftedBaselineInputs L R ⊆ C := by
    intro p hp
    change p ∈ ⋃ a : ℝ, translateCoordinateInput a '' baselineInputs L R at hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    change ∃ v ∈ baselineInputs L R, translateCoordinateInput a v = p at ha
    obtain ⟨v,hv,rfl⟩ := ha
    obtain ⟨b,a₀,δ,𝔠,hb,hb',rfl⟩ := hv
    let p := coordinateInput (input L b 0 0 δ 𝔠)
    have h := hzero hb hb'
    have hF' := baseline_mem_frameReserve S hb hb' h
    have hA' := (tangentConstraint_zero S hb h).1
    have hK := tangentConstraintCorrection_zero S hb h
    refine ⟨⟨frameReserve_translate S hσ a hF',?_⟩,?_⟩
    · change tangentConstraintA S (translateCircle a p.1) = _
      rw [(tangentConstraintA_built S).2 a p.1 (frameReserve_domain S hσ hF').1,hA']
      rfl
    · change tangentConstraintCorrection S (translateCoordinateInput a p) = 0
      rw [eq_translate (tangentConstraintCorrection_translate S a hK.1),hK.2]
      exact (translateCLM L a).map_zero
  intro p hp
  have h₀ := (shiftedBaselineInputs_closure_domain S hσ hzero hp).1
  have h₁ : p ∈ C := closure_minimal hb hC hp
  have he : tangentConstraintCorrection S p = 0 := h₁.2
  exact ⟨⟨h₀,hd h₁.1⟩,by rw [he,norm_zero]; exact zero_lt_one⟩

theorem tangentConstraintA_cutInput {m : ℕ} (hm : 2 ≤ m) {u : Path L InputJet} (hu : u ∈ chartReady S) :
    tangentConstraintA S (cutInput m u) = tangentConstraintA S u := by
  have hc : backgroundRow 0 0 (cutInput m u) = backgroundRow 0 0 u := by
    apply ContinuousMap.ext
    intro x
    change (cutInput m u x).2.1 0 0 = (u x).2.1 0 0
    rw [cutInput_apply]
    exact ite_eq_left ⟨by omega,by decide⟩
  rw [tangentConstraintA,tangentConstraintA,graphRows_cutInput S hm (by decide) hu,hc]

theorem tangentRatio_cutInput_iff {m : ℕ} (hm : 2 ≤ m) (u : Path L InputJet) :
    cutInput m u ∈ tangentRatioDomain S ↔ u ∈ tangentRatioDomain S := by
  have h := chartReady_cutInput_iff S hm u
  constructor
  · intro hu
    refine ⟨h.mp hu.1,fun x ↦ ?_⟩
    rw [← tangentConstraintA_cutInput S hm (h.mp hu.1)]
    exact hu.2 x
  · intro hu
    refine ⟨h.mpr hu.1,fun x ↦ ?_⟩
    rw [tangentConstraintA_cutInput S hm hu.1]
    exact hu.2 x

theorem tangentRatio_retainedField_iff {m : ℕ} (hm : 2 ≤ m) (u : Path L InputJet) :
    retainedField m u ∈ tangentRatioDomain S ↔ u ∈ tangentRatioDomain S := by
  rw [← tangentRatio_cutInput_iff S (show 2 ≤ 2 by decide) (retainedField m u),cutInput_retainedField hm,
    tangentRatio_cutInput_iff S (show 2 ≤ 2 by decide)]

theorem forcingDomain_retainedField_iff {m : ℕ} (hm : 4 ≤ m) (u : Path L InputJet) :
    retainedField m u ∈ tangentForcingDomain S ↔ u ∈ tangentForcingDomain S := by
  change ((retainedField m u ∈ ready S ∧ retainedField m u ∈ loopFrameDomain S) ∧
    retainedField m u ∈ tangentRatioDomain S) ↔ _
  rw [ready_retainedField_iff S hm,frameDomain_retainedField_iff S (by omega),
    tangentRatio_retainedField_iff S (by omega)]
  rfl

theorem linearRemainderDomain_mem {u : Path L LinearJet}
    (h₁ : stateBackground L u ∈ ready S) (h₂ : coordinatePathInput u ∈ smallConstraintDomain S) :
    u ∈ linearRemainderDomain S := by
  have hfr₀ : cutInput 3 (stateBackground L u) ∈ loopFrameDomain S := h₂.1.1.1
  have hfr := (loopFrameDomain_cutInput_iff S (by decide : 3 ≤ 3) _).mp hfr₀
  have hden : cutInput 3 (stateBackground L u) ∈ tangentDensityDomain S := h₂.1.2
  have hrt : stateBackground L u ∈ tangentRatioDomain S :=
    (tangentRatio_cutInput_iff S (by decide : 2 ≤ 3) _).mp hden.1
  have hf : stateBackground L u ∈ tangentForcingDomain S := ⟨⟨h₁,hfr⟩,hrt⟩
  have h₆ : retainedField 6 (stateBackground L u) ∈ tangentForcingDomain S :=
    (forcingDomain_retainedField_iff S (by decide : 4 ≤ 6) _).mpr hf
  have h₅ : retainedField 5 (retainedField 6 (stateBackground L u)) ∈ tangentForcingDomain S :=
    (forcingDomain_retainedField_iff S (by decide : 4 ≤ 5) _).mpr h₆
  exact ⟨⟨⟨⟨h₁,hfr⟩,h₂.1⟩,⟨h₆,h₅⟩⟩,graphSymbolInput_mem S h₁ hfr,h₂.2⟩

theorem exists_linearReserve {ρ ρ₁ : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hR : 0 < R) (hσ : 0 < σ) :
    ∃ ε > 0, ε ≤ ρ ∧ ε < σ ∧
      (∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
        ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
          (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε →
            RecoveredGraph S b f g β lam δ 𝔠) ∧
      ∃ F : Set (Path L LinearJet), IsClosed F ∧ F ⊆ linearRemainderDomain S ∧
      (∀ a, MapsTo (translateCircle a) F F) ∧
      ∀ {T a δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β lam : ℝ → ℝ} {g : ℝ → ℝ → ℝ},
        0 < T → IsBackgroundPath L T R a δ 𝔠 b → IsGraphPath L T ε ρ₁ b f β g lam →
          ∀ t ∈ Icc 0 T, toCircle L (linearJet T δ 𝔠 b f β t) ∈ F ∧
            RecoveredGraph S (b t) (f · t) (g · t) (β t) (lam t) δ 𝔠 := by
  obtain ⟨ε,hε,heρ,heσ,hgeom⟩ := exists_recoveredGraph S h𝔾 hR hσ
  have hbase := shiftedBaselineInputs_smallConstraint S hσ (fun hb hB ↦
    hgeom hb hB (zeroGraph_chart hb h𝔾.pos.2.le) (fun _ _ _ ↦ by simpa using hε) (by simpa using hε))
  let C := closure (shiftedBaselineInputs L R)
  have hC : IsCompact C := shiftedBaselineInputs_compact hR.le
  obtain ⟨d,hd,hclose⟩ := hC.exists_cthickening_subset_open (smallConstraintDomain_open S) hbase
  obtain ⟨D,hDU,hD,hDT,hactual⟩ := h𝔾.closed
  let F : Set (Path L LinearJet) := (coordinatePathInput ⁻¹' cthickening d C) ∩
    (stateBackground L ⁻¹' FieldClosed.inside S ε) ∩ (stateBackground L ⁻¹' D)
  have hF : IsClosed F := ((isClosed_cthickening.preimage coordinatePathInput_smooth.continuous).inter
    ((FieldClosed.inside_closed S heσ).preimage (stateBackground L).continuous)).inter
      (hD.preimage (stateBackground L).continuous)
  refine ⟨min ε d,lt_min hε hd,(min_le_left _ _).trans heρ,(min_le_left _ _).trans_lt heσ,?_,F,hF,?_ ,?_ ,?_⟩
  · intro a δ 𝔠 β lam b hb hB f g hc hs hβ
    exact hgeom hb hB hc (fun s i hi ↦ (hs s i hi).trans_le (min_le_left _ _))
      (hβ.trans_le (min_le_left _ _))
  · intro u hu
    exact linearRemainderDomain_mem S (FieldClosed.inside_ready hR S heσ hu.1.2) (hclose hu.1.1)
  · intro a u hu
    have h₁ : coordinatePathInput (translateCircle a u) ∈ cthickening d C := by
      rw [coordinatePathInput_translate]
      exact coordinateReserve_translate hR.le hd.le a hu.1.1
    have h₂ : stateBackground L (translateCircle a u) ∈ FieldClosed.inside S ε := by
      rw [stateBackground_translate]
      exact FieldClosed.inside_translate S heσ a hu.1.2
    have h₃ : stateBackground L (translateCircle a u) ∈ D := by
      rw [stateBackground_translate]
      exact hDT a _ hu.2
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  · intro T a δ 𝔠 b f β lam g hT hb hg t ht
    let p := coordinateInput (input L (b t) (f · t) (β t) δ 𝔠)
    let u := toCircle L (linearJet T δ 𝔠 b f β t)
    have hpath : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ (f w.1 w.2,β w.2)) (univ ×ˢ Icc 0 T) :=
      hg.smooth.fst.prodMk hg.smooth.snd.fst
    have hstate : stateBackground L u = input L (b t) (f · t) (β t) δ 𝔠 :=
      stateBackground_linearJet hT hb hpath (fun τ hτ ↦ (hg.chart τ hτ).graph_smooth.2) ht
    have h₀ : coordinateInput (input L (b t) 0 0 δ 𝔠) ∈ C := subset_closure (baseline_subset_shifted
      ⟨b t,a,δ,𝔠,(hb.slice t ht).1,(hb.slice t ht).2,rfl⟩)
    have hsmall := hg.small t ht
    have hε' (s : ℝ) (i : ℕ) (hi : i ≤ 3) : ‖iteratedDeriv i (f · t) s‖ < ε :=
      (hsmall.1 s i hi).trans_le (min_le_left _ _)
    have hβ : |β t| < ε := hsmall.2.trans_le (min_le_left _ _)
    have hc := hg.chart t ht
    have hf : IsSmoothPeriodic L (f · t) := ⟨hc.graph_smooth.1,hc.graph_smooth.2⟩
    have hrec := hgeom (hb.slice t ht).1 (hb.slice t ht).2 hc hε' hβ
    refine ⟨⟨⟨?_,?_⟩,?_⟩,hrec⟩
    · change coordinateInput (stateBackground L u) ∈ cthickening d C
      rw [hstate]
      exact mem_cthickening_of_dist_le _ _ _ _ h₀
        ((coordinateInput_near_zero (hb.slice t ht).1 hf.smooth hf.periodic (lt_min hε hd).le
          (fun s i hi ↦ (hsmall.1 s i hi).le) hsmall.2.le).trans (min_le_right _ _))
    · change stateBackground L u ∈ FieldClosed.inside S ε
      rw [hstate]
      exact FieldClosed.input_inside S (hb.slice t ht).1 (hb.slice t ht).2 hf.smooth hf.periodic
        (fun s ↦ by simpa only [iteratedDeriv_zero] using hε' s 0 (by decide))
        (fun s ↦ by simpa only [iteratedDeriv_one] using hε' s 1 (by decide)) hβ hc.smooth
        (jets_recovered_eval S (hb.slice t ht).1 hf hrec) hrec.near
    · change stateBackground L u ∈ D
      rw [hstate]
      exact hactual (hb.slice t ht).1 (hb.slice t ht).2 hf.smooth hf.periodic
        (fun s i hi ↦ (hε' s i hi).trans_le heρ) (hβ.trans_le heρ)

end GPFilament.Coordinate
