/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepTransport
public import GPFilament.Approximation.CurveStepFamilyRotation
public import GPFilament.Approximation.TubeStepCoordinates
import GPFilament.Approximation.ModulationTime
import GPFilament.Inner.RelativePhaseUnique
import GPFilament.Approximation.CurveStepUpdate

/-! # The stage geometry and defect in the turned chart -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel RelativePhase TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Geometry" => ℝ³ × (ℝ³ × ℝ³) × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_endpoint_norm (σ : ℝ) :
    ‖(endpointParam (P := P) σ).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(x.1,x.2,(0:ℝ))‖ ≤ 1*‖x‖
  simp [Prod.norm_def]

theorem family_endpoint_bounded {V : Set P} {T A σ : ℝ} {n : ℕ} {M : ℕ → ℝ}
    {f : ℝ → ℝ × (P × ℝ) → ℝ³}
    (hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hK : UniqueDiffOn ℝ (familyParams V T A))
    (hσ : σ ∈ Icc 0 A) (hf : IsBoundedFamily n M (familyParams V T A) f) :
    IsBoundedFamily n M (Icc 0 T ×ˢ V) (fun s v ↦ f s (endpointParam σ v)) := by
  let D := Domain (Icc 0 T ×ˢ V)
  let K := Domain (familyParams V T A)
  let E := TubeComparison.endpoint (P := P) σ
  have hm : MapsTo E D K := endpoint_map hσ
  have hnorm : ‖E.contLinear‖ ≤ 1 := endpoint_norm σ
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod hu
  have hK' : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod hK
  refine ⟨hf.smooth.comp E.contDiff.contDiffOn hm,?_⟩
  intro j hj x hx
  change ‖iteratedFDerivWithin ℝ j (uncurry f ∘ E) D x‖ ≤ M j
  have H := affine_iterated_bound (n := j) E hK' hD hm hx (hf.smooth.of_le (by simp))
  exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)).trans
    (hf.bound j hj _ (hm hx)))

set_option maxHeartbeats 500000 in
theorem family_tube_endpoint {L m T A σ : ℝ} {n : ℕ} {M : ℕ → ℝ} {V : Set P}
    {lam : ℝ × (P × ℝ) → ℝ} {γ e₁ e₂ : ℝ → ℝ × (P × ℝ) → ℝ³}
    (hV : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hK : UniqueDiffOn ℝ (familyParams V T A))
    (hσ : σ ∈ Icc 0 A) (h : IsTubeFamily L n M m (familyParams V T A) lam γ e₁ e₂) :
    IsTubeFamily L n M m (Icc 0 T ×ˢ V) (lam ∘ endpointParam σ)
      (fun s v ↦ γ s (endpointParam σ v)) (fun s v ↦ e₁ s (endpointParam σ v))
      (fun s v ↦ e₂ s (endpointParam σ v)) := by
  have hm : MapsTo (endpointParam (P := P) σ) (Icc 0 T ×ˢ V) (familyParams V T A) :=
    fun _ hv ↦ ⟨hv.1,hv.2,hσ⟩
  refine ⟨?_,?_,?_,family_endpoint_bounded hV hK hσ h.curve,
    family_endpoint_bounded hV hK hσ h.fst,family_endpoint_bounded hV hK hσ h.snd⟩
  · intro v hv
    exact h.framed (endpointParam σ v) (hm hv)
  · intro v hv
    exact h.periodic (endpointParam σ v) (hm hv)
  · intro v hv s u hL
    exact h.chord (endpointParam σ v) (hm hv) s u hL

theorem family_endpoint_turn_unique {L T A ρ m : ℝ} {V : Set P} (hL : 0 < L)
    (hρ : 0 < ρ) (hm : 0 < m)
    (hc : Convex ℝ (Icc 0 T ×ˢ V)) (hne : (Icc 0 T ×ˢ V).Nonempty)
    (hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hK : UniqueDiffOn ℝ (familyParams V T A))
    (hσ : (0:ℝ) ∈ Icc 0 A) {M : ℕ → ℝ} {C₀ C₁ : ℝ} {k₀ k₁ : ℕ}
    {lam : (ℝ × (P × ℝ)) → ℝ} {γ e₁ e₂ : ℝ → (ℝ × (P × ℝ)) → ℝ³} {n n₀ : ℤ}
    {Φ : ℝ → (ℝ × (P × ℝ)) → ℝ² → ℝ} {β : ℝ → (ℝ × (P × ℝ)) → ℝ}
    {Φ₀ : ℝ → ℝ × P → ℝ² → ℝ} {β₀ : ℝ → ℝ × P → ℝ}
    (hTube : IsTubeFamily L 7 M m (familyParams V T A) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (familyParams V T A) γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hB : IsPhaseBounded L ρ k₁ C₁ (familyParams V T A) lam γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hΦ₀ : IsRelativePhase L ρ (Icc 0 T ×ˢ V) (fun s t ↦ γ s (endpointParam 0 t))
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpointParam 0 t)) (e₂ · (endpointParam 0 t))).1 s)
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpointParam 0 t)) (e₂ · (endpointParam 0 t))).2 s) Φ₀ β₀)
    (hB₀ : IsPhaseBounded L ρ k₀ C₀ (Icc 0 T ×ˢ V) (lam ∘ endpointParam 0) (fun s t ↦ γ s (endpointParam 0 t))
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpointParam 0 t)) (e₂ · (endpointParam 0 t))).1 s)
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpointParam 0 t)) (e₂ · (endpointParam 0 t))).2 s) Φ₀ β₀) :
    n = n₀ := by
  let q := endpointParam (P := P) 0
  have hmap : MapsTo q (Icc 0 T ×ˢ V) (familyParams V T A) := fun _ h ↦ ⟨h.1,h.2,hσ⟩
  have h₁ := phase_pull q.contDiff hmap hΦ hB
  have h₀ := phase_pull (q := id) contDiff_id (mapsTo_id _) hΦ₀ hB₀
  exact (relative_phase_unique (n := n) (n' := n₀) hL hm hρ hc hne hu (family_tube_endpoint hu hK hσ hTube)
    h₁.1 h₀.1 h₁.2 h₀.2).1

theorem family_turned_endpoint {L σ : ℝ} {b : ℝ → Background} {S : SettingFamily P}
    {X : StageFamily P} {v : ℝ × P}
    {z : ℝ → ℝ × (P × ℝ) → ℝ² × ℝ} {g : ℝ → ℝ × (P × ℝ) → ℝ}
    {lam : ℝ × (P × ℝ) → ℝ}
    (h : ∀ s, chartGeometry L (fun q ↦ b (S.c*q.1)) z g lam s (endpointParam σ v) =
      chartGeometry L (fun q ↦ b (S.c*q.1)) X.z X.g X.lam s v) :
    ∀ s, turnedGeometry L S.n (fun q ↦ b (S.c*q.1)) z g lam s (endpointParam σ v) =
      familyGeometry L b S X s v := by
  intro s
  unfold familyGeometry turnedGeometry
  simp only [h]

def familyTurnGeometry (L : ℝ) (n : ℤ) (Γ : ℝ → (ℝ × (P × ℝ)) → Geometry) (s : ℝ) (v : (ℝ × (P × ℝ))) :
    ℝ³ × ℝ³ × ℝ³ :=
  let e := turnFrame L n (fun u ↦ (Γ u v).2.1.1) (fun u ↦ (Γ u v).2.1.2)
  ((Γ s v).1,e.1 s,e.2 s)

def familyJointDefect (w : ℝ → ℝ) (L A : ℝ) (V : Set P) (S : SettingFamily P)
    (Γ : ℝ → (ℝ × (P × ℝ)) → Geometry) (ls : (ℝ × (P × ℝ)) → ℝ) (s : ℝ) (v : (ℝ × (P × ℝ))) : ℝ² :=
  let f := familyTurnGeometry L S.n Γ
  curveDefect w L (ls v) S.ε (S.δ/S.ε) (fun u ↦ (f u v).1)
    (fun u ↦ (f u v).2.1) (fun u ↦ (f u v).2.2)
    (fun u ↦ familyTimeRate V S.T A S.c (fun u v ↦ (f u v).1) u v) s

theorem family_joint_defect_endpoint {w : ℝ → ℝ} {L A σ : ℝ} {b : ℝ → Background}
    {V : Set P} {S : SettingFamily P} {X : StageFamily P} {Γ : ℝ → (ℝ × (P × ℝ)) → Geometry} {ls : (ℝ × (P × ℝ)) → ℝ}
    (hT : 0 < S.T) (hV : UniqueDiffOn ℝ V) (hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    (hγ : ContDiffOn ℝ ∞ (uncurry fun s v ↦ (Γ s v).1) (Domain (familyParams V S.T A)))
    (h : ∀ t ∈ Icc 0 S.T ×ˢ V, ls (endpointParam σ t) = X.lam t ∧
      ∀ s, Γ s (endpointParam σ t) = chartGeometry L (fun u ↦ b (S.c*u.1)) X.z X.g X.lam s t)
    (s : ℝ) {t : ℝ × P} (ht : t ∈ Icc 0 S.T ×ˢ V) :
    familyJointDefect w L A V S Γ ls s (endpointParam σ t) =
      normalTurn (turnFrequency L S.n*s) (stageDefect w L b (S.member t.2) (X.member t.2) s t.1) := by
  let G := chartGeometry L (fun u ↦ b (S.c*u.1)) X.z X.g X.lam
  have hD (u : ℝ) : familyTimeRate V S.T A S.c (fun u v ↦ (Γ u v).1) u (endpointParam σ t) =
      S.c⁻¹ • derivWithin (fun τ ↦ (G u (τ,t.2)).1) (Icc 0 S.T) t.1 := by
    rw [family_timeRate_eq hT hV hA hγ u (show endpointParam σ t ∈ familyParams V S.T A from ⟨ht.1,ht.2,hσ⟩)]
    congr 1
    exact derivWithin_congr (fun τ hτ ↦ congrArg Prod.fst ((h (τ,t.2) ⟨hτ,ht.2⟩).2 u))
      (congrArg Prod.fst ((h t ht).2 u))
  unfold familyJointDefect familyTurnGeometry stageDefect
  simp only [(h t ht).1,hD,(h t ht).2,curveDefect_turn,G]; rfl

theorem family_turned_defect_change {w : ℝ → ℝ} {L A : ℝ} {b : ℝ → Background}
    {V : Set P} {S : SettingFamily P} {X X' : StageFamily P} {Γ : ℝ → (ℝ × (P × ℝ)) → Geometry} {ls : (ℝ × (P × ℝ)) → ℝ}
    (hT : 0 < S.T) (hV : UniqueDiffOn ℝ V) (hA : 0 < A)
    (hγ : ContDiffOn ℝ ∞ (uncurry fun s v ↦ (Γ s v).1) (Domain (familyParams V S.T A)))
    (h₀ : ∀ t ∈ Icc 0 S.T ×ˢ V, ls (endpointParam 0 t) = X.lam t ∧
      ∀ s, Γ s (endpointParam 0 t) = chartGeometry L (fun u ↦ b (S.c*u.1)) X.z X.g X.lam s t)
    (h₁ : ∀ t ∈ Icc 0 S.T ×ˢ V, ls (endpointParam A t) = X'.lam t ∧
      ∀ s, Γ s (endpointParam A t) = chartGeometry L (fun u ↦ b (S.c*u.1)) X'.z X'.g X'.lam s t)
    (s : ℝ) {t : ℝ × P} (ht : t ∈ Icc 0 S.T ×ˢ V) :
    let F := familyTurnGeometry L S.n Γ
    familyJointDefect w L A V S Γ ls s (endpointParam A t) - familyJointDefect w L A V S Γ ls s (endpointParam 0 t) +
      (2:ℝ) • normalComponents (fun u ↦ (F u (endpointParam 0 t)).2.1)
        (fun u ↦ (F u (endpointParam 0 t)).2.2) s (gradient (fun x ↦ X.a t.2 x t.1) (F s (endpointParam 0 t)).1) =
      normalTurn (turnFrequency L S.n*s) (defectChange w L b (S.member t.2) (X.member t.2) (X'.member t.2) s t.1) := by
  intro F
  rw [family_joint_defect_endpoint hT hV hA ⟨hA.le,le_rfl⟩ hγ h₁ s ht,
    family_joint_defect_endpoint hT hV hA ⟨le_rfl,hA.le⟩ hγ h₀ s ht]
  simp only [F,familyTurnGeometry,(h₀ t ht).2,normalComponents_turn,defectChange,map_add,map_sub,map_smul]; rfl

end GPFilament.CurveStep
