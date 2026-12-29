/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Approximation.ChartMotionModel
public import GPFilament.Approximation.MotionTaylorState
public import GPFilament.Curve.CoordinateFieldDerivative
public import GPFilament.Curve.CoordinateCompactness

/-! # Joint parameter bounds for the finite-part field of a tube family -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff NNReal

namespace GPFilament.InnerField

open PhaseKernel MotionTaylor Coordinate ChartMotion

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {L m : ℝ} [Fact (0 < L)]

def packFieldJet : (Fin 3 → ℝ³) →L[ℝ] FieldJet :=
  (show (Fin 3 → ℝ³) →ₗ[ℝ] FieldJet from
    {toFun := fun u ↦ WithLp.toLp 2 fun i ↦ u i.1 i.2
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl}).toContinuousLinearMap

def curveJetFamily (γ : ℝ → P → ℝ³) (p : ℝ × P) : FieldJet :=
  fieldJet (γ · p.2) p.1

theorem curveJetFamily_jet {γ : ℝ → P → ℝ³} {n : ℕ} {B : ℝ} (hK : UniqueDiffOn ℝ K)
    (hγ : JetBound (n+3) (Domain K) (uncurry γ) B) :
    JetBound n (Domain K) (curveJetFamily γ) (‖packFieldJet‖ * B) := by
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  have hj (i : Fin 3) : JetBound n (Domain K)
      (fun p ↦ iteratedDeriv (i.val+1) (γ · p.2) p.1) B :=
    spatial_iterated (f := γ) (n := n) (i := i.val+1) hK
      (hγ.of_le_order (by have := i.isLt; omega))
  exact (jet_pi hZ hγ.nonneg hj).clm packFieldJet hZ

omit [Fact (0 < L)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem curveJetFamily_periodic {γ : ℝ → P → ℝ³}
    (hγp : ∀ v ∈ K, Periodic (γ · v) L) : PeriodicFamily L K (curveJetFamily γ) := by
  intro v hv s
  change fieldJet (γ · v) (s+L) = fieldJet (γ · v) s
  apply PiLp.ext
  intro i
  exact congrArg (fun w : ℝ³ ↦ w i.2) (FieldChart.iterated_periodic (hγp v hv) (i.1.val+1) s)

def fieldOrbitCompact (B : NNReal) (m : ℝ) : Set (FieldPath (L := L)) :=
  {u | (∀ x, ‖u x‖ ≤ B) ∧ LipschitzWith B u} ∩
    {u | ∀ x, m ≤ ‖(Field.averageJets L u x).1‖}

theorem fieldOrbitCompact_compact (B : NNReal) (m : ℝ) :
    IsCompact (fieldOrbitCompact (L := L) B m) := by
  apply (compact_lipschitz_circle B).inter_right
  have h (x : Field.OffsetSpace L) : Continuous (fun u : FieldPath (L := L) ↦ ‖(Field.averageJets L u x).1‖) :=
    ((continuous_eval_const x).comp (Field.averageJets L).continuous).fst.norm
  simp only [ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_le continuous_const (h x)

theorem fieldOrbitCompact_subset {B : NNReal} (hm : 0 < m) :
    fieldOrbitCompact (L := L) B m ⊆ fieldDomain L := by
  intro u hu x h hh
  have H := norm_ne_zero_iff.mp ((hu.2 (x,⟨h,hh⟩)).trans_lt' hm).ne'
  rwa [Field.averageJets_fst] at H

theorem fieldOrbit (hKu : UniqueDiffOn ℝ K) {n : ℕ} {M : ℕ → ℝ} {B : NNReal}
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hf : IsTubeFamily L n M m K lam γ e₁ e₂) (hm : 0 < m)
    (hj : JetBound 1 (Domain K) (curveJetFamily γ) B) {x : ℝ × P} (hx : x ∈ Domain K) :
    circleFamily L (curveJetFamily γ) x ∈ fieldOrbitCompact (L := L) B m := by
  have hL : 0 < L := Fact.out
  have hΓ : IsSmoothPeriodic L (γ · x.2) := ⟨(hf.framed x.2 hx.2).smooth,(hf.periodic x.2 hx.2).1⟩
  have hp := curveJetFamily_periodic (L := L) (fun v hv ↦ (hf.periodic v hv).1)
  refine ⟨circleFamily_compact hKu hj hp hx,?_⟩
  have he : circleFamily L (curveJetFamily γ) x = translateCircle x.1 (toCircle L (fieldJet (γ · x.2))) :=
    circleFamily_translate hj.smooth hp hx
  rintro ⟨s,h⟩
  obtain ⟨t,rfl⟩ := Quotient.exists_rep s
  change m ≤ ‖(Field.averageJets L (circleFamily L (curveJetFamily γ) x) ((t : AddCircle L),h)).1‖
  rw [he,Field.averageJets_fst]
  have hJ := Field.fieldJet_smooth_periodic hΓ
  have H (r : ℝ) :
      (WithLp.toLp 2 fun i ↦
        (translateCircle x.1 (toCircle L (fieldJet (γ · x.2)))) ((t : AddCircle L) + ((r*h.val : ℝ) : AddCircle L)) (0,i) : ℝ³) =
        deriv (γ · x.2) (t+x.1+r*h.val) := by
    rw [translateCircle_apply, ← AddCircle.coe_add, ← AddCircle.coe_add,
      toCircle_apply hJ.smooth.continuous hJ.periodic, add_right_comm t]
    exact (Field.jetProjection_fieldJet (γ · x.2) 0 _).trans (by simp only [Fin.val_zero,zero_add,iteratedDeriv_one])
  simp_rw [H]
  exact dividedDiff_bound_below hm hf x.2 hx.2 (t+x.1) h.val hL (abs_le.mpr h.property)

theorem fieldOrbit_eval {n : ℕ} {M : ℕ → ℝ} {B : NNReal}
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hf : IsTubeFamily L n M m K lam γ e₁ e₂) (hm : 0 < m)
    (hj : JetBound 1 (Domain K) (curveJetFamily γ) B) {x : ℝ × P} (hx : x ∈ Domain K) :
    Coordinate.finitePart L (circleFamily L (curveJetFamily γ) x) 0 = loopField L (γ · x.2) x.1 := by
  have hL : 0 < L := Fact.out
  have hΓ : IsSmoothPeriodic L (γ · x.2) := ⟨(hf.framed x.2 hx.2).smooth,(hf.periodic x.2 hx.2).1⟩
  have hp := curveJetFamily_periodic (L := L) (fun v hv ↦ (hf.periodic v hv).1)
  have he : circleFamily L (curveJetFamily γ) x = translateCircle x.1 (toCircle L (fieldJet (γ · x.2))) :=
    circleFamily_translate hj.smooth hp hx
  obtain ⟨hO,hEval⟩ := finitePart_eval hΓ (fun s h hh ↦ norm_ne_zero_iff.mp
    (hm.trans_le (dividedDiff_bound_below hm hf x.2 hx.2 s h hL (abs_le.mpr hh))).ne')
  rw [he,(finitePart_translate x.1 _ hO).2, translateCircle_apply,zero_add,hEval]

theorem loopFieldFamily_bound (hm : 0 < m) (k : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (k+4) M m K lam γ e₁ e₂ →
    JetBound k (Domain K) (fun x ↦ loopField L (γ · x.2) x.1) B := by
  obtain ⟨A,hA,hγ⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (k+4) M
  let B : NNReal := ⟨‖packFieldJet‖*A,by positivity⟩
  let F : FieldPath (L := L) → ℝ³ := (ContinuousMap.evalCLM ℝ (0 : AddCircle L)) ∘ Coordinate.finitePart L
  have hF : ContDiffOn ℝ ∞ F (fieldDomain L) :=
    (ContinuousMap.evalCLM ℝ (0 : AddCircle L)).contDiff.comp_contDiffOn finitePart_smooth
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := ℝ × P) finitePart_domain_open
    (fieldOrbitCompact_compact B m) (fieldOrbitCompact_subset hm) hF k (show 0 ≤ (B:ℝ) from B.2)
  refine ⟨C,hC,?_⟩
  intro K lam γ e₁ e₂ hK hKu hf
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  have hj : JetBound (k+1) (Domain K) (curveJetFamily γ) B := curveJetFamily_jet hKu (hγ hf.curve)
  have hj₁ := hj.of_le_order (show 1 ≤ k+1 by omega)
  have hp := curveJetFamily_periodic (L := L) (fun v hv ↦ (hf.periodic v hv).1)
  have H := circleFamily_bound hK hKu hj hp
  exact (h hZ (fun _ hx ↦ fieldOrbit hKu hf hm hj₁ hx) (H.of_le_order (show k ≤ k+1 by omega))).congr
    (fun _ hx ↦ (fieldOrbit_eval hf hm hj₁ hx).symm)

theorem curveJetFamily_rate {γ : ℝ → P → ℝ³}
    (hK : UniqueDiffOn ℝ K) (hγ : ContDiffOn ℝ ∞ (uncurry γ) (Domain K))
    (e : P) {X : ℝ → P → ℝ³}
    (he : EqOn (parameterRate K e (uncurry γ)) (uncurry X) (Domain K)) :
    EqOn (parameterRate K e (curveJetFamily γ)) (curveJetFamily X) (Domain K) := by
  let f (z : ℝ × P) (i : Fin 3) := iteratedDeriv (i.val+1) (γ · z.2) z.1
  have hf : ContDiffOn ℝ ∞ f (Domain K) :=
    contDiffOn_pi.mpr fun i ↦ spatial_iterate_smooth hK hγ (i.val+1)
  intro x hx
  change parameterRate K e (packFieldJet ∘ f) x = _
  rw [parameterRate_clm hK hf packFieldJet e hx]
  have H (i : Fin 3) : (parameterRate K e f x) i =
      iteratedDeriv (i.val+1) (X · x.2) x.1 := by
    let A : (Fin 3 → ℝ³) →L[ℝ] ℝ³ := ContinuousLinearMap.proj i
    have H₀ := parameterRate_clm hK hf A e hx
    change parameterRate K e (fun z ↦ iteratedDeriv (i.val+1) (γ · z.2) z.1) x =
      (parameterRate K e f x) i at H₀
    rw [← H₀]
    have H' := spatial_iterate_rate hK hγ e (i.val+1) hx.2 x.1
    change parameterRate K e (fun z ↦ iteratedDeriv (i.val+1) (γ · z.2) z.1) x = _ at H'
    rw [H']
    have H₁ : (fun s ↦ parameterRate K e (uncurry γ) (s,x.2)) = (X · x.2) :=
      funext fun s ↦ he ⟨mem_univ _,hx.2⟩
    rw [H₁]
  exact congrArg packFieldJet (funext H)

theorem loopFieldFamily_rate_bound (hm : 0 < m) (k : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³} {e : P},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (k+4) M m K lam γ e₁ e₂ →
    IsBoundedFamily (k+4) M K X → PeriodicFamily L K (uncurry X) →
    EqOn (parameterRate K e (uncurry γ)) (uncurry X) (Domain K) →
    JetBound k (Domain K) (parameterRate K e (fun x ↦ loopField L (γ · x.2) x.1)) B := by
  obtain ⟨A,hA,hγ⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (k+4) M
  let B : NNReal := ⟨‖packFieldJet‖*A,by positivity⟩
  let F : FieldPath (L := L) → ℝ³ := (ContinuousMap.evalCLM ℝ (0 : AddCircle L)) ∘ Coordinate.finitePart L
  have hO : IsOpen (fieldDomain L) := finitePart_domain_open
  have hF : ContDiffOn ℝ ∞ F (fieldDomain L) :=
    (ContinuousMap.evalCLM ℝ (0 : AddCircle L)).contDiff.comp_contDiffOn finitePart_smooth
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := ℝ × P) hO
    (fieldOrbitCompact_compact B m) (fieldOrbitCompact_subset hm) (fderiv_smoothOn hO hF) k
      (show 0 ≤ (B:ℝ) from B.2)
  refine ⟨(2:ℝ)^k*C*B,by positivity,?_⟩
  intro K lam γ e₁ e₂ X e hK hKu hf hX hXp he
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  let p := circleFamily L (curveJetFamily γ)
  have hj : JetBound (k+1) (Domain K) (curveJetFamily γ) B := curveJetFamily_jet hKu (hγ hf.curve)
  have hj₁ := hj.of_le_order (show 1 ≤ k+1 by omega)
  have hper := curveJetFamily_periodic (L := L) (fun v hv ↦ (hf.periodic v hv).1)
  have hp := circleFamily_bound hK hKu hj hper
  have hmP : MapsTo p (Domain K) (fieldOrbitCompact (L := L) B m) :=
    fun _ hx ↦ fieldOrbit hKu hf hm hj₁ hx
  have hmO : MapsTo p (Domain K) (fieldDomain L) := fun _ hx ↦ fieldOrbitCompact_subset hm (hmP hx)
  have hp' : JetBound k (Domain K) (parameterRate K e p) B := by
    have hx : JetBound (k+1) (Domain K) (curveJetFamily X) B := curveJetFamily_jet hKu (hγ hX)
    have hX' := (hx.of_le_order (show k ≤ k+1 by omega)).congr (curveJetFamily_rate hKu hf.curve.smooth e he)
    have HU := circleFamily_bound hK hKu hX' (parameterRate_periodic hKu hj.smooth hper e)
    exact HU.congr (fun _ hx ↦ circleFamily_rate hK hKu hj.smooth hper e hx)
  have hD := h hZ hmP (hp.of_le_order (show k ≤ k+1 by omega))
  refine (jet_eval hD hp' hZ).congr ?_
  intro x hx
  have he' : EqOn (fun x ↦ loopField L (γ · x.2) x.1) (F ∘ p) (Domain K) :=
    fun _ hx ↦ (fieldOrbit_eval hf hm hj₁ hx).symm
  rw [parameterRate_congr he' e hx,parameterRate_comp hKu hO hF hp.smooth hmO e hx]
  rfl

end GPFilament.InnerField
