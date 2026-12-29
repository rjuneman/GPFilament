/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionTaylorState
public import GPFilament.Approximation.MotionTaylorRemainder

/-! # The translated jets on a field increment segment -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.MotionTaylor

variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L : ℝ} [Fact (0 < L)] {K : Set P}

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [Fact (0 < L)] in
theorem periodicFamily_eq {f : ℝ × P → X} (hf : PeriodicFamily L K f) {v : P} (hv : v ∈ K) (s : ℝ) :
    f (s+L,v) = f (s,v) := hf v hv s

omit [NormedSpace ℝ P] in
theorem circleFamily_segment {p a b : ℝ × P → X}
    (hp : ContinuousOn p (Domain K)) (ha : ContinuousOn a (Domain K)) (hb : ContinuousOn b (Domain K))
    (hP : PeriodicFamily L K p) (hA : PeriodicFamily L K a) (hB : PeriodicFamily L K b)
    {z : ℝ × P} (hz : z ∈ Domain K) (r t : ℝ) :
    circleFamily L (fun x ↦ p x+r • (a x+t • b x)) z =
      circleFamily L p z+r • (circleFamily L a z+t • circleFamily L b z) := by
  ext y
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico y
  have hq : PeriodicFamily L K (fun x ↦ p x+r • (a x+t • b x)) := by
    intro v hv s
    change p (s+L,v)+r • (a (s+L,v)+t • b (s+L,v)) = p (s,v)+r • (a (s,v)+t • b (s,v))
    rw [periodicFamily_eq hP hv s,periodicFamily_eq hA hv s,periodicFamily_eq hB hv s]
  have hqC : ContinuousOn (fun x ↦ p x+r • (a x+t • b x)) (Domain K) :=
    hp.add ((ha.add (hb.const_smul t)).const_smul r)
  rw [circleFamily_apply hqC hq hz]
  change _ = circleFamily L p z (s : AddCircle L)+r •
    (circleFamily L a z (s : AddCircle L)+t • circleFamily L b z (s : AddCircle L))
  rw [circleFamily_apply hp hP hz,circleFamily_apply ha hA hz,circleFamily_apply hb hB hz]

def suppliedJet (d : ℝ × P → BackgroundJet) (f : ℝ → P → ℝ² × ℝ) (v : P) :
    C(AddCircle L, StateJet × BackgroundJet) :=
  toCircle L fun s ↦ (stateJet (fun t ↦ (f t v).1) (f 0 v).2 s,d (s,v))

omit [Fact (0 < L)] in
theorem circleFamily_state {f : ℝ → P → ℝ² × ℝ} {d : ℝ × P → BackgroundJet}
    (hs : ContDiffOn ℝ ∞ (fun x ↦ (stateFamily f x,d x)) (Domain K))
    (hp : PeriodicFamily L K (fun x ↦ (stateFamily f x,d x)))
    (hβ : ∀ v ∈ K, ∀ s, (f s v).2 = (f 0 v).2) {z : ℝ × P} (hz : z ∈ Domain K) :
    circleFamily L (fun x ↦ (stateFamily f x,d x)) z =
      translateCircle z.1 (suppliedJet d f z.2) := by
  rw [circleFamily_translate hs hp hz]
  congr 1
  unfold suppliedJet
  congr 1
  funext s
  simp only [stateFamily,hβ z.2 hz.2 s]

theorem stateFamily_add {f g : ℝ → P → ℝ² × ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Domain K)) (hg : ContDiffOn ℝ ∞ (uncurry g) (Domain K))
    {z : ℝ × P} (hz : z ∈ Domain K) :
    stateFamily (f+g) z = stateFamily f z+stateFamily g z := by
  exact stateJet_add (contDiff_fst.comp (slice_smooth hf hz.2))
    (contDiff_fst.comp (slice_smooth hg hz.2)) z.1

theorem stateFamily_smul {f : ℝ → P → ℝ² × ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Domain K)) (r : ℝ) {z : ℝ × P} (hz : z ∈ Domain K) :
    stateFamily (r • f) z = r • stateFamily f z :=
  stateJet_smul (contDiff_fst.comp (slice_smooth hf hz.2)) r z.1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem mixed_small {u h g : ℝ → P → ℝ² × ℝ} {v : P} {ρ : ℝ}
    (hu : ContDiff ℝ ∞ (fun s ↦ (u s v).1))
    (hh : ContDiff ℝ ∞ (fun s ↦ (h s v).1))
    (hg : ContDiff ℝ ∞ (fun s ↦ (g s v).1))
    (h₁ : ∀ s i, i ≤ 3 → ‖iteratedDeriv i (fun s ↦ (u s v).1) s‖ < ρ/3)
    (h₂ : ∀ s i, i ≤ 3 → ‖iteratedDeriv i (fun s ↦ (h s v).1) s‖ < ρ/3)
    (h₃ : ∀ s i, i ≤ 3 → ‖iteratedDeriv i (fun s ↦ (g s v).1) s‖ < ρ/3)
    {r t : ℝ} (hr : |r| ≤ 1) (ht : |t| ≤ 1) :
    ∀ s i, i ≤ 3 → ‖iteratedDeriv i (fun s ↦ ((u+r • (h+t • g)) s v).1) s‖ < ρ := by
  intro s i hi
  let U₀ (s : ℝ) := (u s v).1
  let H₀ (s : ℝ) := (h s v).1
  let G₀ (s : ℝ) := (g s v).1
  have hp : ContDiff ℝ ∞ (t • G₀) := hg.const_smul t
  have hq : ContDiff ℝ ∞ (H₀+t • G₀) := hh.add hp
  have hq' : ContDiff ℝ ∞ (r • (H₀+t • G₀)) := hq.const_smul r
  change ‖iteratedDeriv i (U₀+r • (H₀+t • G₀)) s‖ < ρ
  rw [iteratedDeriv_add (show ContDiffAt ℝ i U₀ s from hu.contDiffAt.of_le (by simp))
      (hq'.contDiffAt.of_le (by simp)),
    iteratedDeriv_const_smul (hq.contDiffAt.of_le (by simp)),
    iteratedDeriv_add (show ContDiffAt ℝ i H₀ s from hh.contDiffAt.of_le (by simp))
      (hp.contDiffAt.of_le (by simp)),
    iteratedDeriv_const_smul (show ContDiffAt ℝ i G₀ s from hg.contDiffAt.of_le (by simp))]
  have H (c : ℝ) (hc : |c| ≤ 1) (x : ℝ²) : ‖c • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  let U₁ := iteratedDeriv i U₀ s
  let H₁ := iteratedDeriv i H₀ s
  let G₁ := iteratedDeriv i G₀ s
  have h := (H r hr (H₁+t • G₁)).trans
    ((norm_add_le H₁ (t • G₁)).trans (add_le_add (le_refl ‖H₁‖) (H t ht G₁)))
  have hu' : ‖U₁‖ < ρ/3 := h₁ s i hi
  have hh' : ‖H₁‖ < ρ/3 := h₂ s i hi
  have hg' : ‖G₁‖ < ρ/3 := h₃ s i hi
  change ‖U₁+r • (H₁+t • G₁)‖ < ρ
  linarith [norm_add_le U₁ (r • (H₁+t • G₁))]

theorem mixed_beta {u h g : ℝ} {ρ r t : ℝ} (hu : |u| < ρ/3) (hh : |h| < ρ/3)
    (hg : |g| < ρ/3) (hr : |r| ≤ 1) (ht : |t| ≤ 1) :
    |u+r*(h+t*g)| < ρ := by
  have H (c x : ℝ) (hc : |c| ≤ 1) : |c*x| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc
  have hbound := (H r (h+t*g) hr).trans ((abs_add_le _ _).trans (add_le_add (le_refl _) (H t g ht)))
  linarith [abs_add_le u (r*(h+t*g))]

theorem equivariant_fderiv {U : Set C(AddCircle L,X)}
    {F : C(AddCircle L,X) → C(AddCircle L,Y)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (he : TranslationEquivariant U F)
    (s : ℝ) {z : C(AddCircle L,X)} (hz : z ∈ U) (b : C(AddCircle L,X)) :
    fderiv ℝ F (translateCircle s z) (translateCircle s b) = translateCircle s (fderiv ℝ F z b) := by
  let A : C(AddCircle L,X) →L[ℝ] C(AddCircle L,X) :=
    ContinuousMap.compCLM ℝ X ⟨fun a ↦ a + (s : AddCircle L),by fun_prop⟩
  let B : C(AddCircle L,Y) →L[ℝ] C(AddCircle L,Y) :=
    ContinuousMap.compCLM ℝ Y ⟨fun a ↦ a + (s : AddCircle L),by fun_prop⟩
  have hAz : A z ∈ U := (he s z hz).1
  have hA := ((hF.contDiffAt (hU.mem_nhds hAz)).differentiableAt (by simp)).hasFDerivAt
  have hB := ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hEq : EqOn (F ∘ A) (B ∘ F) U := fun w hw ↦ (he s w hw).2
  have hDer := fderivWithin_congr hEq (hEq hz) (𝕜 := ℝ)
  rw [(hA.comp z A.hasFDerivAt).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn z hz),
    (B.hasFDerivAt.comp z hB).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn z hz)] at hDer
  exact congrArg (fun D : C(AddCircle L,X) →L[ℝ] C(AddCircle L,Y) ↦ D b) hDer

end GPFilament.MotionTaylor
