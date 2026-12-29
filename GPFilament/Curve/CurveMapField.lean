/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapTaylor
public import GPFilament.NashMoser.TameMap

/-! # The translation-equivariant field in the path coordinates -/

@[expose] public noncomputable section

open Set Filter Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {L T : ℝ} [Fact (0 < L)]

def decodeCircle : C(AddCircle L, Input) →L[ℝ] C(AddCircle L, RawInput) :=
  inputModel.symm.toContinuousLinearMap.compLeftContinuous ℝ _

def packState : C(AddCircle L, ℝ² × ℝ) →L[ℝ] C(AddCircle L, StateValue) :=
  split.symm.toContinuousLinearMap.compLeftContinuous ℝ _

def unpackState : C(AddCircle L, StateValue) →L[ℝ] C(AddCircle L, ℝ² × ℝ) :=
  split.toContinuousLinearMap.compLeftContinuous ℝ _

omit [Fact (0 < L)] in
@[simp]
theorem unpackState_packState (y : C(AddCircle L,ℝ² × ℝ)) :
    unpackState (packState y) = y := by
  apply ContinuousMap.ext
  intro s
  exact split.apply_symm_apply _

omit [Fact (0 < L)] in
theorem circleAt_ext {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {y z : pathSpace L T E}
    (h : ∀ t ∈ Icc 0 T, circleAt y t = circleAt z t) : y = z := by
  apply Subtype.ext
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · have H := congrArg (fun u : C(AddCircle L,E) ↦ u (s : AddCircle L)) (h t ht)
    simpa only [circleAt_apply] using H
  · rw [pathSpace.zero_outside y ht s,pathSpace.zero_outside z ht s]

omit [Fact (0 < L)] in
theorem graphOf_smooth (z : graphSpace L T) (t : ℝ) : IsSmoothPeriodic L (graphOf z t) := by
  let A : StateValue →L[ℝ] ℝ² := (ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap
  exact ⟨A.contDiff.comp (pathSpace.smooth_space z.1 t).smooth,
    fun s ↦ congrArg A (pathSpace.periodic z.1 t s)⟩

omit [Fact (0 < L)] in
theorem unpackState_circleAt (z : graphSpace L T) (t : ℝ) :
    unpackState (circleAt z.1 t) = toCircle L fun s ↦ (graphOf z t s,meanOf z t) := by
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    change split (circleAt z.1 t (s : AddCircle L)) = _
    rw [circleAt_apply,split_graph]
    symm
    apply toCircle_apply
    · exact (graphOf_smooth z t).smooth.continuous.prodMk continuous_const
    · intro a
      exact congrArg (fun x ↦ (x,meanOf z t)) ((graphOf_smooth z t).periodic a)

omit [Fact (0 < L)] in
theorem unpackState_rate (hT : 0 < T) (z : graphSpace L T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    unpackState (circleAt (graphRate hT z).1 t) = toCircle L (rateOf z t) := by
  have H (s : ℝ) : split (((graphRate hT z).1 : ℝ → ℝ → StateValue) s t) = (rateOf z t s) := by
    let A : StateValue →L[ℝ] ℝ² := (ContinuousLinearMap.fst ℝ ℝ² ℝ).comp split.toContinuousLinearMap
    let B : StateValue →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ² ℝ).comp split.toContinuousLinearMap
    have H₀ := ((pathSpace.smooth_time z.1 s).differentiableOn (by simp) t ht).hasDerivWithinAt
    apply Prod.ext
    · exact ((A.hasFDerivAt.comp_hasDerivWithinAt t H₀).derivWithin (uniqueDiffOn_Icc hT t ht)).symm
    · have h : (fun τ ↦ B ((z.1 : ℝ → ℝ → StateValue) s τ)) = meanOf z :=
        funext fun τ ↦ z.2 s 0 τ
      have hh := (B.hasFDerivAt.comp_hasDerivWithinAt t H₀).derivWithin (uniqueDiffOn_Icc hT t ht)
      change B (((graphRate hT z).1 : ℝ → ℝ → StateValue) s t) = derivWithin (meanOf z) (Icc 0 T) t
      rw [← h]
      exact hh.symm
  have he : rateOf z t = fun s ↦ split (((graphRate hT z).1 : ℝ → ℝ → StateValue) s t) :=
    funext fun s ↦ (H s).symm
  rw [he]
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    change split (circleAt (graphRate hT z).1 t (s : AddCircle L)) = _
    rw [circleAt_apply]
    symm
    apply toCircle_apply
    · exact split.continuous.comp (pathSpace.smooth_space (graphRate hT z).1 t).smooth.continuous
    · exact fun a ↦ congrArg split (pathSpace.periodic (graphRate hT z).1 t a)

omit [Fact (0 < L)] in
theorem directionCircle_decode (hT : 0 < T) (z : graphSpace L T) (t : ℝ) :
    decodeCircle (circleAt (directionPath hT z) t) = toCircle L fun s ↦ (jetOf z t s,0) := by
  symm
  have H (s : ℝ) :
      (inputModel.symm ((directionPath hT z : ℝ → ℝ → Input) s t)) = (jetOf z t s,0) :=
    directionPath_decode hT z s t
  rw [← funext H]
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    change _ = inputModel.symm (circleAt (directionPath hT z) t (s : AddCircle L))
    rw [circleAt_apply]
    apply toCircle_apply
    · exact inputModel.symm.continuous.comp (pathSpace.smooth_space _ t).smooth.continuous
    · exact fun a ↦ congrArg inputModel.symm (pathSpace.periodic (directionPath hT z) t a)

omit [Fact (0 < L)] in
theorem inputCircle_decode {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z : graphSpace L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    decodeCircle (circleAt (inputPath hT hb δ 𝔠 z) t) =
      toCircle L fun s ↦ (jetOf z t s,backgroundJet (b t) δ 𝔠 s) := by
  let p := inputPath hT hb δ 𝔠 z
  have H := funext (fun s ↦ inputPath_decode hT hb δ 𝔠 z s t ht)
  rw [← H]
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    change inputModel.symm (circleAt p t (s : AddCircle L)) = _
    rw [circleAt_apply]
    symm
    apply toCircle_apply
    · exact inputModel.symm.continuous.comp (pathSpace.smooth_space p t).smooth.continuous
    · exact fun a ↦ congrArg inputModel.symm (pathSpace.periodic p t a)

omit [Fact (0 < L)] in
theorem inputPath_add {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 : ℝ) (z v : graphSpace L T) :
    inputPath hT hb δ 𝔠 (z+v) = inputPath hT hb δ 𝔠 z + directionPath hT v := by
  simp only [inputPath,map_add]
  abel

omit [Fact (0 < L)] in
theorem inputPath_segment {R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (δ 𝔠 τ : ℝ) (z v : graphSpace L T) :
    (1-τ) • inputPath hT hb δ 𝔠 z + τ • inputPath hT hb δ 𝔠 v =
      inputPath hT hb δ 𝔠 ((1-τ) • z + τ • v) := by
  simp only [inputPath,map_add,map_smul]
  module

/-- Fixed data and a ball whose doubled radius still satisfies the strict chart bounds. -/
structure Setup (hT : 0 < T) where
  R : ℝ
  ρ : ℝ
  ρ₁ : ℝ
  𝔞 : ℝ
  c₀ : ℝ
  U : Set C(AddCircle L,RawInput)
  G : C(AddCircle L,RawInput) → C(AddCircle L,ℝ² × ℝ)
  field : IsFieldMap L R ρ ρ₁ U G
  b : ℝ → Background
  backgrounds : ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b
  nonneg : 0 ≤ c₀
  r : ℝ
  r_pos : 0 < r
  r_le_one : r ≤ 1
  small : ∀ z : graphSpace L T, graphSeminorm Fact.out hT 0 z ≤ 2*r →
    ∀ t, (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf z t) s‖ < ρ) ∧ |meanOf z t| < ρ

namespace Setup

variable {hT : 0 < T} (S : Setup (L := L) hT)

theorem baseBackground : IsBackgroundPath L T S.R S.𝔞 0 0 S.b :=
  S.backgrounds 0 ⟨le_rfl,zero_le_one⟩ 0 (by rw [abs_zero]; exact S.nonneg)

def basePath (δ 𝔠 : ℝ) (z : graphSpace L T) : pathSpace L T Input :=
  inputPath hT S.baseBackground δ 𝔠 z

def domain : Set C(AddCircle L,Input) := decodeCircle ⁻¹' S.U

def closed : Set C(AddCircle L,Input) := decodeCircle ⁻¹' Classical.choose S.field.closed

def encoded : C(AddCircle L,Input) → C(AddCircle L,StateValue) := packState ∘ S.G ∘ decodeCircle

theorem domain_open : IsOpen S.domain := S.field.isOpen.preimage decodeCircle.continuous

theorem closed_closed : IsClosed S.closed :=
  (Classical.choose_spec S.field.closed).2.1.preimage decodeCircle.continuous

theorem closed_subset : S.closed ⊆ S.domain := fun _ h ↦ (Classical.choose_spec S.field.closed).1 h

theorem closed_translate (a : ℝ) (p : C(AddCircle L,Input)) (hp : p ∈ S.closed) :
    translateCircle a p ∈ S.closed := by
  have H : decodeCircle (translateCircle a p) = translateCircle a (decodeCircle p) := by apply ContinuousMap.ext; intro s; rfl
  change decodeCircle (translateCircle a p) ∈ Classical.choose S.field.closed
  rw [H]
  exact (Classical.choose_spec S.field.closed).2.2.1 _ _ hp

theorem encoded_smooth : ContDiffOn ℝ ∞ S.encoded S.domain := by
  let A := decodeCircle (L := L)
  let B := packState (L := L)
  change ContDiffOn ℝ ∞ (B ∘ S.G ∘ A) (A ⁻¹' S.U)
  exact B.contDiff.comp_contDiffOn
    (S.field.smooth.comp A.contDiff.contDiffOn (mapsTo_preimage A S.U))

theorem encoded_equivariant : TranslationEquivariant S.domain S.encoded := by
  intro a p hp
  have H : decodeCircle (translateCircle a p) = translateCircle a (decodeCircle p) := by apply ContinuousMap.ext; intro s; rfl
  have h := S.field.equivariant a (decodeCircle p) hp
  refine ⟨?_,?_⟩
  · change decodeCircle (translateCircle a p) ∈ S.U
    rw [H]
    exact h.1
  · change packState (S.G (decodeCircle (translateCircle a p))) =
      translateCircle a (packState (S.G (decodeCircle p)))
    rw [H,h.2]
    apply ContinuousMap.ext
    intro s
    rfl

theorem decode_base (δ 𝔠 : ℝ) (z : graphSpace L T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    decodeCircle (circleAt (S.basePath δ 𝔠 z) t) =
      toCircle L fun s ↦ (jetOf z t s,backgroundJet (S.b t) δ 𝔠 s) :=
  inputCircle_decode hT S.baseBackground δ 𝔠 z ht

theorem base_closed {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ 2*S.r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleAt (S.basePath δ 𝔠 z) t ∈ S.closed := by
  have hb := (S.backgrounds δ hδ 𝔠 h𝔠).slice t ht
  have hs := S.small z hz t
  change decodeCircle (circleAt (S.basePath δ 𝔠 z) t) ∈ Classical.choose S.field.closed
  rw [S.decode_base δ 𝔠 z ht]
  exact (Classical.choose_spec S.field.closed).2.2.2 hb.1 hb.2
    (graphOf_smooth z t).smooth (graphOf_smooth z t).periodic hs.1 hs.2

theorem base_add (δ 𝔠 : ℝ) (z v : graphSpace L T) :
    S.basePath δ 𝔠 (z+v) = S.basePath δ 𝔠 z + directionPath hT v :=
  inputPath_add hT S.baseBackground δ 𝔠 z v

theorem base_segment (δ 𝔠 τ : ℝ) (z v : graphSpace L T) :
    (1-τ) • S.basePath δ 𝔠 z + τ • S.basePath δ 𝔠 v =
      S.basePath δ 𝔠 ((1-τ) • z + τ • v) :=
  inputPath_segment hT S.baseBackground δ 𝔠 τ z v

theorem base_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ S.c₀ → ∀ z : graphSpace L T,
      pathSeminorm Fact.out hT m (S.basePath δ 𝔠 z) ≤ C * (1 + pathSeminorm Fact.out hT (m+8) z.1) :=
  inputPath_bound Fact.out hT S.baseBackground S.c₀ m

theorem encoded_scalar {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ 2*S.r)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x y : AddCircle L) :
    S.encoded (circleAt (S.basePath δ 𝔠 z) t) x 2 =
      S.encoded (circleAt (S.basePath δ 𝔠 z) t) y 2 := by
  have hb := (S.backgrounds δ hδ 𝔠 h𝔠).slice t ht
  have hsp := graphOf_smooth z t
  have hs := S.small z hz t
  obtain ⟨_,⟨p,hp,_⟩⟩ := S.field.chart hb.1 hb.2 hsp.smooth hsp.periodic hs.1 hs.2
  have H := S.field.eq hb.1 hb.2 hs.1 hs.2 hp
  change (packState (S.G (decodeCircle (circleAt (S.basePath δ 𝔠 z) t))) x) 2 =
    (packState (S.G (decodeCircle (circleAt (S.basePath δ 𝔠 z) t))) y) 2
  rw [S.decode_base δ 𝔠 z ht]
  change (packState (S.G (toCircle L fun s ↦ (stateJet (graphOf z t) (meanOf z t) s,
      backgroundJet (S.b t) δ 𝔠 s))) x) 2 =
    (packState (S.G (toCircle L fun s ↦ (stateJet (graphOf z t) (meanOf z t) s,
      backgroundJet (S.b t) δ 𝔠 s))) y) 2
  rw [H]
  let f (s : ℝ) := ((reducedField L δ 𝔠 p.2 (S.b t) (graphOf z t) p.1).1 s,
    (reducedField L δ 𝔠 p.2 (S.b t) (graphOf z t) p.1).2)
  change (packState (toCircle L f) x) 2 = (packState (toCircle L f) y) 2
  by_cases hh : Continuous f ∧ Periodic f L
  · have hc (a : AddCircle L) : (packState (toCircle L f) a) 2 =
        (reducedField L δ 𝔠 p.2 (S.b t) (graphOf z t) p.1).2 := by
      induction a using QuotientAddGroup.induction_on with
      | H s =>
        change (toCircle L f (s : AddCircle L)).2 = _
        rw [toCircle_apply hh.1 hh.2]
    exact (hc x).trans (hc y).symm
  · rw [toCircle,dite_eq_right hh,map_zero]
    rfl

/-- Realise the circle-valued field derivative as a smooth path. -/
def derivativePath (q : ℕ) {z : pathSpace L T Input} (v : Fin q → pathSpace L T Input)
    (hz : ∀ t ∈ Icc 0 T, circleAt z t ∈ S.domain) : pathSpace L T StateValue := by
  let G (t : ℝ) := iteratedFDeriv ℝ q S.encoded (circleAt z t) (fun i ↦ circleAt (v i) t)
  let J (s t : ℝ) := G t (s : AddCircle L)
  let E₀ : C(AddCircle L,StateValue) →L[ℝ] StateValue := ContinuousMap.evalCLM ℝ 0
  have he (s t : ℝ) (ht : t ∈ Icc 0 T) :
      E₀ (iteratedFDeriv ℝ q S.encoded (translatedPath z (s,t))
        (fun i ↦ translatedPath (v i) (s,t))) = J s t := by
    change iteratedFDeriv ℝ q S.encoded (translateCircle s (circleAt z t))
      (fun i ↦ translateCircle s (circleAt (v i) t)) 0 = _
    rw [derivative_translate S.domain_open S.encoded_smooth
      S.encoded_equivariant s (hz t ht)]
    simp [J,G]
  have hJ : ContDiffOn ℝ ∞ (uncurry J) (timeSlab T) := by
    have H := contDiffOn_evaluatedTranslates hT S.domain_open S.encoded_smooth z v
      (fun p hp ↦ (S.encoded_equivariant p.1 _ (hz p.2 hp.2)).1)
    exact (E₀.contDiff.comp_contDiffOn H).congr (fun p hp ↦ (he p.1 p.2 hp.2).symm)
  exact cutPath J hJ (fun t _ s ↦ by
    change G t ((s+L : ℝ) : AddCircle L) = G t (s : AddCircle L)
    rw [AddCircle.coe_add_period])

theorem derivativePath_circle (q : ℕ) {z : pathSpace L T Input} (v : Fin q → pathSpace L T Input)
    (hz : ∀ t ∈ Icc 0 T, circleAt z t ∈ S.domain) {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleAt (S.derivativePath q v hz) t =
      iteratedFDeriv ℝ q S.encoded (circleAt z t) (fun i ↦ circleAt (v i) t) := by
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    rw [circleAt_apply]
    change (if t ∈ Icc 0 T then
      iteratedFDeriv ℝ q S.encoded (circleAt z t) (fun i ↦ circleAt (v i) t) (s : AddCircle L)
      else 0) = _
    rw [ite_eq_left ht]

theorem fderiv_packState (p : C(AddCircle L,Input)) (hp : p ∈ S.domain)
    (v : C(AddCircle L,Input)) :
    fderiv ℝ S.encoded p v = packState (fderiv ℝ S.G (decodeCircle p) (decodeCircle v)) := by
  have h := ((S.field.smooth _ hp).contDiffAt (S.field.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have H := packState.hasFDerivAt.comp p (h.hasFDerivAt.comp p decodeCircle.hasFDerivAt)
  exact congrArg (fun A : C(AddCircle L,Input) →L[ℝ] C(AddCircle L,StateValue) ↦ A v) H.fderiv

theorem fderiv_scalar {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 0 z ≤ S.r) (v : graphSpace L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x y : AddCircle L) :
    (fderiv ℝ S.encoded (circleAt (S.basePath δ 𝔠 z) t) (circleAt (directionPath hT v) t) x) 2 =
      (fderiv ℝ S.encoded (circleAt (S.basePath δ 𝔠 z) t) (circleAt (directionPath hT v) t) y) 2 := by
  let P := graphSeminorm (L := L) Fact.out hT 0
  let X := circleAt (S.basePath δ 𝔠 z) t
  let V := circleAt (directionPath hT v) t
  let A : C(AddCircle L,StateValue) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 2).comp (ContinuousMap.evalCLM ℝ x - ContinuousMap.evalCLM ℝ y)
  have hX : X ∈ S.domain := S.closed_subset (S.base_closed hδ h𝔠
    (hz.trans (by linarith [S.r_pos])) ht)
  let e := S.r/(1+P v)
  have he : 0 < e := div_pos S.r_pos (by positivity)
  have heV : e * P v ≤ S.r := by
    calc
      _ ≤ e * (1+P v) := mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = S.r := div_mul_cancel₀ _ (by positivity)
  have hn : (fun a : ℝ ↦ A (S.encoded (X+a • V))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with a ha
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ha
    have hb : P (z+a • v) ≤ 2*S.r := by
      exact (map_add_le_add P _ _).trans (by
        rw [map_smul_eq_mul,Real.norm_eq_abs]
        linarith only [hz,(mul_le_mul_of_nonneg_right ha.le (apply_nonneg P v)).trans heV])
    have hc := S.encoded_scalar hδ h𝔠 hb ht x y
    rw [S.base_add,circleAt_add,map_smul,circleAt_smul] at hc
    change (S.encoded (X+a • V) x) 2 - (S.encoded (X+a • V) y) 2 = 0
    exact sub_eq_zero.mpr hc
  have hb : HasDerivAt (fun a : ℝ ↦ X+a • V) V 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add X
  have hd := ((S.encoded_smooth X hX).contDiffAt (S.domain_open.mem_nhds hX)).differentiableAt (by simp)
  have hg : HasFDerivAt S.encoded (fderiv ℝ S.encoded X) (X + (0:ℝ) • V) := by
    simpa only [zero_smul,add_zero] using hd.hasFDerivAt
  have H := A.hasFDerivAt.comp_hasDerivAt 0 (hg.comp_hasDerivAt 0 hb)
  have HH := (H.congr_of_eventuallyEq hn.symm).deriv
  rw [deriv_const] at HH
  exact sub_eq_zero.mp HH.symm

end Setup

end GPFilament.CurveMap

end
