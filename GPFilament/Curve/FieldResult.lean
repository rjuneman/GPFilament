/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldVelocity

/-! # Evaluation of the circle construction on reconstructed curves -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.FieldResult

open FieldChart FieldPoint FieldRecovery FieldMaps FieldVelocity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem toCircle_of_eval {E : Type*} [NormedAddCommGroup E] {w : Path L E} {f : ℝ → E}
    (h : ∀ s : ℝ, w (s : AddCircle L) = f s) : toCircle L f = w := by
  let g (s : ℝ) := w (s : AddCircle L)
  have he : g = f := funext h
  have hc : Continuous f := he ▸ ChartPrimitive.coe_continuous w
  have hp : Periodic f L := he ▸ ChartPrimitive.coe_periodic w
  apply ContinuousMap.ext
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [toCircle_apply hc hp,h]

theorem addChart_eval {r ρ R K 𝔞 : ℝ} (S : Solver L r ρ R K) {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (β δ C s : ℝ) :
    let u := input L b f β δ C
    addChart S u (s : AddCircle L) = ((stateJet f β s,backgroundJet b δ C s),
      S.graph (read L u) (s : AddCircle L),S.speed (read L u)) := by
  dsimp only [addChart,ContinuousMap.prod_eval,ContinuousMap.const_apply]
  rw [input_apply L hb hf hp]

theorem evalPointDomain {r ρ R K 𝔞 : ℝ} (S : Solver L r ρ R K) {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (β δ C : ℝ)
    (h : ∀ s, actual 0 b f (fun t ↦ S.graph (read L (input L b f β δ C)) t)
      (S.speed (read L (input L b f β δ C))) s ∈ domain 0) :
    ∀ x, addChart S (input L b f β δ C) x ∈ pointDomain := by
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [addChart_eval S hb hf hp]
  change truncate _ ∈ domain 2
  rw [truncate_actual b f (fun t : ℝ ↦ S.graph (read L (input L b f β δ C)) t) β _ δ C s]
  exact actual_domain 2 (h s)

theorem jets_eval {r ρ R K 𝔞 : ℝ} (S : Solver L r ρ R K) {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (β δ C : ℝ) :
    let u := input L b f β δ C
    let g : ℝ → ℝ := fun s ↦ S.graph (read L u) s
    let lam := S.speed (read L u)
    (∀ s, HasDerivAt g (rhs (actual 0 b f g lam s)) s) →
    (∀ s, actual 0 b f g lam s ∈ domain 0) →
    ∀ s : ℝ, jets S u (s : AddCircle L) = fieldJet (b.graph f g) s := by
  intro u g lam hg hdom s
  rw [jets,superposition_apply pointJet_smooth.continuousOn (evalPointDomain S hb hf hp β δ C hdom)]
  rw [addChart_eval S hb hf hp]
  change velocityJet (truncate _) = _
  rw [truncate_actual b f g β lam δ C s]
  exact velocityJet_actual hb hf hg hdom s

omit [Fact (0 < L)] in
theorem normalData_eq {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ} {β δ C lam s : ℝ} :
    let Γ := b.graph f g
    normalData L (((stateJet f β s,backgroundJet b δ C s),g s,lam),
      fieldJet Γ s,loopField L Γ s) =
      (loopVelocity L δ C lam Γ s,⟪deriv (deriv Γ) s,loopVelocity L δ C lam Γ s⟫_ℝ / lam) := by
  unfold normalData normalVelocity loopVelocity tangentialField
  simp only [row_actual,Fin.val_zero,Fin.val_one,zero_add,iteratedDeriv_one,
    iteratedDeriv_succ' (n := 1), backgroundJet,Field.cross_apply]

theorem driftAt_eq (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (β δ C lam s : ℝ) :
    driftAt ((stateJet f β s,backgroundJet b δ C s),g s,lam) = b.drift f g s := by
  simp only [driftAt,stateJet,derivs,backgroundJet,Fin.val_zero,Fin.val_one,
    iteratedDeriv_zero,iteratedDeriv_one,Background.drift]
  rfl

theorem finalMap_eq {r ρ R K 𝔞 : ℝ} (S : Solver L r ρ R K) {N : Path L FieldJet → Path L ℝ³}
    {b : Background} (hb : b.IsSmooth L 𝔞) {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f L)
    (β δ C : ℝ) :
    let u := input L b f β δ C
    let g : ℝ → ℝ := fun s ↦ S.graph (read L u) s
    let lam := S.speed (read L u)
    let Γ := b.graph f g
    u ∈ ready S → (∀ s : ℝ, jets S u (s : AddCircle L) = fieldJet Γ s) →
    (∀ s : ℝ, N (jets S u) (s : AddCircle L) = loopField L Γ s) →
    finalMap (coordinateMap S N u) =
      toCircle L fun s ↦ ((reducedField L δ C lam b f g).1 s,(reducedField L δ C lam b f g).2) := by
  intro u g lam Γ hu hJs hNs
  have hg (x : AddCircle L) : 0 < (addChart S u x).2.2 := hu.1.2.1
  let w := normalMap S N u
  have hw (s : ℝ) : w (s : AddCircle L) =
      (loopVelocity L δ C lam Γ s,⟪deriv (deriv Γ) s,loopVelocity L δ C lam Γ s⟫_ℝ / lam) := by
    change normalMap S N u (s : AddCircle L) = _
    rw [normalMap,superposition_apply normalData_smooth.continuousOn
      (fun x ↦ show _ from hg x)]
    simp only [ContinuousMap.prod_eval]
    rw [addChart_eval S hb hf hfp,hJs,hNs]
    exact normalData_eq
  have hprim (s : ℝ) : primitiveMap w (s : AddCircle L) =
      liftComponent L lam Γ (loopVelocity L δ C lam Γ) s := by
    rw [primitiveMap,ChartPrimitive.primitive_apply]
    unfold liftComponent
    congr 1
    funext t
    rw [superposition_apply continuous_snd.continuousOn
      (fun _ ↦ mem_univ _) (t : AddCircle L),hw]
  let v := coordinateMap S N u
  have hv (s : ℝ) : v (s : AddCircle L) =
      ((reducedField L δ C lam b f g).1 s,
        ⟪relativeVelocity L δ C lam b f g s,deriv b.c s⟫_ℝ) := by
    change coordinateMap S N u (s : AddCircle L) = _
    rw [coordinateMap,superposition_apply coordinates_smooth.continuousOn (fun x ↦ show _ from hg x)]
    simp only [ContinuousMap.prod_eval]
    change coordinates (addChart S u _,jets S u _,w _,primitiveMap w _) = _
    rw [addChart_eval S hb hf hfp,hJs,hw,hprim]
    unfold coordinates relativeAt relativeVelocity constantSpeedLift reducedField
    rw [row_actual,driftAt_eq b f g β δ C lam s,
      show ((0 : Fin 3).val + 1) = 1 from rfl,iteratedDeriv_one]
    simp only [backgroundJet,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,Fin.val_zero,iteratedDeriv_zero,relativeVelocity,constantSpeedLift]
    rfl
  symm
  apply toCircle_of_eval
  intro s
  change finalMap v (s : AddCircle L) = _
  simp only [finalMap, ContinuousMap.prod_eval, ContinuousMap.const_apply]
  apply Prod.ext
  · change superposition univ Prod.fst v (s : AddCircle L) = (reducedField L δ C lam b f g).1 s
    rw [superposition_apply continuous_fst.continuousOn (fun _ ↦ mem_univ _),hv]
  · change ChartPrimitive.mean (superposition univ Prod.snd v) = (reducedField L δ C lam b f g).2
    rw [ChartPrimitive.mean_apply]
    change circleMean L _ = circleMean L _
    congr 1
    funext t
    rw [superposition_apply continuous_snd.continuousOn (fun _ ↦ mem_univ _) (t : AddCircle L),hv]

end GPFilament.FieldResult

end
