/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyPathPartial
public import GPFilament.NashMoser.Jets

/-! # Packing smooth partial derivatives into graph paths -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveMap CurveStep PhaseKernel ModulationTime MotionFamily

local notation "State" => CurveStep.State
local notation "X" => ℝ × ℝ

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

local notation "N" => graphSeminorm (L := L) Fact.out hT

omit [Fact (0 < L)] in
theorem packed_state_eq {f : ℝ → ℝ → State} (hf : SmoothState L T f)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) : state hf.packed s t = f s t := by
  unfold state
  rw [ofPath_apply s ht, split.apply_symm_apply]

omit [Fact (0 < L)] in
private theorem state_ext {u z : graphSpace L T}
    (h : ∀ s t, t ∈ Icc 0 T → state u s t = state z s t) : u = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · exact split.injective (h s t ht)
  · rw [pathSpace.zero_outside _ ht s, pathSpace.zero_outside _ ht s]

private def stateLinear (s t : ℝ) : graphSpace L T →ₗ[ℝ] State where
  toFun z := state z s t
  map_add' _ _ := split.map_add _ _
  map_smul' a _ := split.map_smul a _

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set P} {f : X × P → State}

omit [Fact (0 < L)] in
private theorem partialState (hT : 0 < T) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (Slab T ×ˢ V))
    (hfP : ∀ p ∈ V, PeriodicState L T fun s t ↦ f ((s,t),p))
    {p : P} (hp : p ∈ V) (j : ℕ) (v : Fin j → P) :
    SmoothState L T (fun s t ↦ partialJet (Slab T) V f j v ((s,t),p)) := by
  have hs := unique hT
  refine ⟨(partialJet_smooth hs hV.uniqueDiffOn hf j v).comp
    (freezeRight (H := ℝ × ℝ) p).contDiff.contDiffOn (fun _ hx ↦ ⟨hx,hp⟩), ?_⟩
  intro t ht
  have ax (s : ℝ) : (s,t) ∈ Slab T := ⟨mem_univ _,ht⟩
  have he (s : ℝ) := partialJet_eq_slice hs hV hf (ax s) hp j v
  constructor
  · intro s
    change partialJet (Slab T) V f j v ((s+L,t),p) = partialJet (Slab T) V f j v ((s,t),p)
    rw [he (s+L), he s]
    exact congrArg (fun A : P [×j]→L[ℝ] State ↦ A v)
      ((show EqOn (fun q ↦ f ((s+L,t),q)) (fun q ↦ f ((s,t),q)) V from
        fun q hq ↦ (hfP q hq t ht).1 s).iteratedFDerivWithin j hp)
  · intro s
    change (partialJet (Slab T) V f j v ((s,t),p)).2 =
      (partialJet (Slab T) V f j v ((0,t),p)).2
    rw [he s, he 0]
    let A : State →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    have H (s : ℝ) : ContDiffOn ℝ ∞ (fun q ↦ f ((s,t),q)) V :=
      hf.comp (freezeLeft (J := P) (s,t)).contDiff.contDiffOn (fun q hq ↦ ⟨ax s,hq⟩)
    have hcomp (s : ℝ) :
        iteratedFDerivWithin ℝ j (A ∘ (fun q ↦ f ((s,t),q))) V p v =
          (iteratedFDerivWithin ℝ j (fun q ↦ f ((s,t),q)) V p v).2 := by
      rw [A.iteratedFDerivWithin_comp_left (H s p hp) hV.uniqueDiffOn hp (by simp)]
      rfl
    rw [← hcomp s, ← hcomp 0]
    exact congrArg (fun D : P [×j]→L[ℝ] ℝ ↦ D v)
      ((show EqOn (A ∘ (fun q ↦ f ((s,t),q))) (A ∘ (fun q ↦ f ((0,t),q))) V from
        fun q hq ↦ (hfP q hq t ht).2 s).iteratedFDerivWithin j hp)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem partialLift_update {j : ℕ} [DecidableEq (Fin j)] (v : Fin j → P) (i : Fin j) (u : P) :
    (partialLift (update v i u) : Fin j → X × P) = update (partialLift v) i (0,u) := by
  funext q
  by_cases h : q = i
  · subst q; simp [partialLift]
  · simp [partialLift,h]

private def packedJet (hT : 0 < T) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (Slab T ×ˢ V))
    (hfP : ∀ p ∈ V, PeriodicState L T fun s t ↦ f ((s,t),p)) :
    NashMoser.JetSeq P (graphSpace L T) := by
  classical
  intro j p
  by_cases hp : p ∈ V
  · refine {
      toFun := fun v ↦ (partialState hT hV hf hfP hp j v).packed
      map_update_add' := ?_
      map_update_smul' := ?_ }
    · intro _ v i a b
      apply state_ext
      intro s t ht
      change state ((partialState hT hV hf hfP hp j (update v i (a+b))).packed) s t =
        stateLinear s t (((partialState hT hV hf hfP hp j (update v i a)).packed) +
          ((partialState hT hV hf hfP hp j (update v i b)).packed))
      rw [map_add]
      change _ = state _ s t + state _ s t
      simp only [packed_state_eq _ s ht, partialJet]
      rw [partialLift_update, partialLift_update, partialLift_update]
      rw [show ((0,a+b) : X × P) = (0,a)+(0,b) from by simp]
      exact (iteratedFDerivWithin ℝ j f (Slab T ×ˢ V) ((s,t),p)).map_update_add
        (partialLift v) i (0,a) (0,b)
    · intro _ v i a b
      apply state_ext
      intro s t ht
      change state ((partialState hT hV hf hfP hp j (update v i (a • b))).packed) s t =
        stateLinear s t (a • ((partialState hT hV hf hfP hp j (update v i b)).packed))
      rw [map_smul]
      change _ = a • state _ s t
      simp only [packed_state_eq _ s ht, partialJet]
      rw [partialLift_update, partialLift_update]
      rw [show ((0,a • b) : X × P) = a • (0,b) from by simp]
      exact (iteratedFDerivWithin ℝ j f (Slab T ×ˢ V) ((s,t),p)).map_update_smul
        (partialLift v) i a (0,b)
  · exact 0

omit [Fact (0 < L)] in
private theorem packedJet_state (hT : 0 < T) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (Slab T ×ˢ V))
    (hfP : ∀ p ∈ V, PeriodicState L T fun s t ↦ f ((s,t),p))
    {p : P} (hp : p ∈ V) (j : ℕ) (v : Fin j → P)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    state (packedJet hT hV hf hfP j p v) s t = partialJet (Slab T) V f j v ((s,t),p) := by
  have e : packedJet hT hV hf hfP j p v = (partialState hT hV hf hfP hp j v).packed := by
    unfold packedJet
    rw [dite_eq_left hp]
    rfl
  rw [e, packed_state_eq _ s ht]

/-- Package the partial derivatives of a smooth periodic family, and give both grade estimates. -/
theorem pack_family (hT : 0 < T) : ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {f : X × P → State},
      IsOpen V → Convex ℝ V → (∀ p ∈ V, PeriodicState L T fun s t ↦ f ((s,t),p)) →
      ContDiffOn ℝ ∞ f (Slab T ×ˢ V) →
      ∃ (J : NashMoser.JetSeq P (graphSpace L T)),
        (∀ p ∈ V, ∀ s t, t ∈ Icc 0 T → state (J 0 p ![]) s t = f ((s,t),p)) ∧
        (∀ n j C, JetBound (40+20*n+j) (Slab T ×ˢ V) f C →
          ∀ p ∈ V, ∀ v, graphSeminorm Fact.out hT n (J j p v) ≤ A n*C*∏ i, ‖v i‖) ∧
        ∀ n j C, JetBound (40+20*n+(j+2)) (Slab T ×ˢ V) f C →
          ∀ p ∈ V, ∀ h : P, p+h ∈ V → ∀ v,
            graphSeminorm Fact.out hT n (J j (p+h) v - J j p v - J (j+1) p (Fin.cons h v)) ≤
              A n*((2:ℝ)^(40+20*n))*C*‖h‖^2*∏ i, ‖v i‖ := by
  choose A hA hpack using packed_seminorm_bound (L := L) hT
  refine ⟨A,hA,?_⟩
  intro P _ _ V f hV hv hfP hf
  let J := packedJet hT hV hf hfP
  refine ⟨J,?_,?_,?_⟩
  · intro p hp s t ht
    rw [packedJet_state hT hV hf hfP hp 0 ![] s ht]
    exact iteratedFDerivWithin_zero_apply _
  · intro n j C hC p hp v
    let u := J j p v
    have he : (state_smooth u).packed = u := by
      apply state_ext
      exact fun s t ht ↦ packed_state_eq _ s ht
    have HH := partialJet_slice_bound (unique hT) hV.uniqueDiffOn hC v hp
    have hb := HH.congr (g := uncurry (state u)) (fun x hx ↦
      packedJet_state hT hV hf hfP hp j v x.1 hx.2)
    have H := hpack n (state_smooth u) hb
    rw [he, ← mul_assoc] at H
    exact H
  · intro n j C hC p hp h hh v
    let u := J j (p+h) v - J j p v - J (j+1) p (Fin.cons h v)
    have he : (state_smooth u).packed = u := by
      apply state_ext
      exact fun s t ht ↦ packed_state_eq _ s ht
    have HH := partialJet_remainder (S := Slab T) (convex_univ.prod (convex_Icc 0 T))
      (unique hT) hv hV hC hp hh v
    have hb := HH.congr (g := uncurry (state u)) (fun x hx ↦ by
      change state u x.1 x.2 = _
      simp only [u, state_sub, Pi.sub_apply, J,
        packedJet_state hT hV hf hfP hh j v x.1 hx.2,
        packedJet_state hT hV hf hfP hp j v x.1 hx.2,
        packedJet_state hT hV hf hfP hp (j+1) (Fin.cons h v) x.1 hx.2])
    have H := hpack n (state_smooth u) hb
    rw [he] at H
    simpa only [mul_assoc] using H

end GPFilament.SeedCurve
