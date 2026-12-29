/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyTransport
import GPFilament.Approximation.TubeStepEndpoints
import GPFilament.Inner.RelativePhaseUnique

public import GPFilament.Approximation.TubeStepPhase
public import GPFilament.Approximation.TubeStepResidual
public import GPFilament.Approximation.TubeStepSize
public import GPFilament.Approximation.InnerFieldMatching

/-! # Identifying the endpoint profiles of the moving tube with stage data -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate TubeComparison WaveResidual InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Q" => ℝ × (ℝ × P)
local notation "Par" => ℝ × (P × ℝ)
open CurveStep

theorem family_endpoint_exponent {w : ℝ → ℝ} {V : Set P} {S : SettingFamily P} {L σ : ℝ} {b : ℝ → Background} {X : StageFamily P}
    {γ e₁ e₂ : ℝ → Par → ℝ³}
    {Φ : ℝ → Par → ℝ² → ℝ} {β : ℝ → Par → ℝ}
    (hGeom : ∀ t ∈ Icc 0 S.T ×ˢ V, ∀ s,
      (γ s (endpointParam σ t), e₁ s (endpointParam σ t), e₂ s (endpointParam σ t)) = familyGeometry L b S X s t) :
    ∀ v ∈ uSet (Icc 0 S.T ×ˢ V), ∀ y,
      stageExponent w L b (S.member v.2.2) (X.member v.2.2)
        (fun s t ↦ Φ s (endpointParam σ (t,v.2.2))) (fun s t ↦ β s (endpointParam σ (t,v.2.2))) (v.1,v.2.1) y =
        innerExponent w S.ε S.R Φ β (TubeComparison.endpoint σ v) y +
          WaveResidual.pulled S.ε γ e₁ e₂
            (fun x p ↦ Complex.I*X.α p.2.1 x p.1-X.β p.2.1 x p.1) (TubeComparison.endpoint σ v) y := by
  intro v hv y
  have hγ : (γ · (endpointParam σ v.2)) = fun s ↦ (familyGeometry L b S X s v.2).1 :=
    funext fun s ↦ congrArg Prod.fst (hGeom v.2 hv.2 s)
  have he₁ : (e₁ · (endpointParam σ v.2)) = fun s ↦ (familyGeometry L b S X s v.2).2.1 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.1) (hGeom v.2 hv.2 s)
  have he₂ : (e₂ · (endpointParam σ v.2)) = fun s ↦ (familyGeometry L b S X s v.2).2.2 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.2) (hGeom v.2 hv.2 s)
  unfold stageExponent stagePoint WaveResidual.pulled
  change _ = _ + (Complex.I * X.α v.2.2
    (tubePoint (γ · (endpointParam σ v.2)) (e₁ · (endpointParam σ v.2))
      (e₂ · (endpointParam σ v.2)) v.1 (S.ε • y)) v.2.1 -
    X.β v.2.2 (tubePoint (γ · (endpointParam σ v.2)) (e₁ · (endpointParam σ v.2))
      (e₂ · (endpointParam σ v.2)) v.1 (S.ε • y)) v.2.1)
  rw [hγ,he₁,he₂]
  rfl

theorem family_endpoint_correction {w : ℝ → ℝ} (hw : IsVortexProfile w) {V : Set P} {S : SettingFamily P} {L σ : ℝ}
    {b : ℝ → Background} {X : StageFamily P} {lam : Par → ℝ}
    {γ e₁ e₂ : ℝ → Par → ℝ³}
    (hGeom : ∀ t ∈ Icc 0 S.T ×ˢ V, lam (endpointParam σ t) = X.lam t ∧ ∀ s,
      (γ s (endpointParam σ t), e₁ s (endpointParam σ t), e₂ s (endpointParam σ t)) = familyGeometry L b S X s t) :
    ∀ v ∈ uSet (Icc 0 S.T ×ˢ V), ∀ y,
      stageCorrection hw L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y =
        cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) lam γ e₁ e₂)
          (TubeComparison.endpoint σ v) y + X.Θ v y := by
  intro v hv y
  have hγ : (γ · (endpointParam σ v.2)) = fun s ↦ (familyGeometry L b S X s v.2).1 :=
    funext fun s ↦ congrArg Prod.fst ((hGeom v.2 hv.2).2 s)
  have he₁ : (e₁ · (endpointParam σ v.2)) = fun s ↦ (familyGeometry L b S X s v.2).2.1 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.1) ((hGeom v.2 hv.2).2 s)
  have he₂ : (e₂ · (endpointParam σ v.2)) = fun s ↦ (familyGeometry L b S X s v.2).2.2 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.2) ((hGeom v.2 hv.2).2 s)
  unfold stageCorrection cutProfile innerCorrection frameDrift frameCurvature
  have hE : TubeComparison.endpoint σ v = (v.1,endpointParam σ v.2) := rfl
  simp only [hE,hγ,he₁,he₂,(hGeom v.2 hv.2).1]; rfl

theorem family_endpoint_point {V : Set P} {S : SettingFamily P} {L σ : ℝ} {b : ℝ → Background} {X : StageFamily P}
    {γ e₁ e₂ : ℝ → Par → ℝ³}
    (hGeom : ∀ t ∈ Icc 0 S.T ×ˢ V, ∀ s,
      (γ s (endpointParam σ t), e₁ s (endpointParam σ t), e₂ s (endpointParam σ t)) = familyGeometry L b S X s t)
    {v : Q} (hv : v ∈ uSet (Icc 0 S.T ×ˢ V)) (y : ℝ²) :
    WaveResidual.pulled S.ε (fun s t ↦ γ s (endpointParam σ t))
      (fun s t ↦ e₁ s (endpointParam σ t)) (fun s t ↦ e₂ s (endpointParam σ t))
      (fun x _ ↦ x) v y = stagePoint L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y := by
  have H := hGeom v.2 hv.2
  have E₀ : (γ · (endpointParam σ v.2)) = (fun s ↦ (familyGeometry L b S X s v.2).1) :=
    funext fun s ↦ congrArg Prod.fst (H s)
  have E₁ : (e₁ · (endpointParam σ v.2)) = (fun s ↦ (familyGeometry L b S X s v.2).2.1) :=
    funext fun s ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.1) (H s)
  have E₂ : (e₂ · (endpointParam σ v.2)) = (fun s ↦ (familyGeometry L b S X s v.2).2.2) :=
    funext fun s ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.2) (H s)
  unfold WaveResidual.pulled stagePoint
  simp only [E₀,E₁,E₂]; rfl

theorem family_old_phase_shift {L m ρ A T : ℝ} {M : ℕ → ℝ} {C₀ : ℝ} {V : Set P}
    {lam : Par → ℝ} {γ e₁ e₂ : ℝ → Par → ℝ³}
    {Φ : ℝ → Par → ℝ² → ℝ} {β : ℝ → Par → ℝ}
    {Φold : ℝ → ℝ × P → ℝ² → ℝ} {βold : ℝ → ℝ × P → ℝ}
    (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ) (hA : 0 < A)
    (hc : Convex ℝ (Icc 0 T ×ˢ V)) (hne : (Icc 0 T ×ˢ V).Nonempty)
    (hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hKu : UniqueDiffOn ℝ (familyParams V T A))
    (hTube : IsTubeFamily L 7 M m (familyParams V T A) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (familyParams V T A) γ e₁ e₂ Φ β)
    (hΦB : IsPhaseBounded L ρ 0 C₀ (familyParams V T A) lam γ e₁ e₂ Φ β)
    (hOld : IsRelativePhase L ρ (Icc 0 T ×ˢ V) (fun s v ↦ γ s (endpointParam 0 v))
      (fun s v ↦ e₁ s (endpointParam 0 v)) (fun s v ↦ e₂ s (endpointParam 0 v)) Φold βold)
    (hOldB : IsPhaseBounded L ρ 0 C₀ (Icc 0 T ×ˢ V) (lam ∘ endpointParam 0)
      (fun s v ↦ γ s (endpointParam 0 v)) (fun s v ↦ e₁ s (endpointParam 0 v))
      (fun s v ↦ e₂ s (endpointParam 0 v)) Φold βold) :
    ∃ j : ℤ, ∀ s, ∀ v ∈ Icc 0 T ×ˢ V, β s (endpointParam 0 v) = βold s v+2*Real.pi*j ∧
        ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ → Φ s (endpointParam 0 v) z = Φold s v z+2*Real.pi*j := by
  have hσ₀ : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have hNew := phase_affine (endpointParam (P := P) 0) (family_endpoint_norm 0)
    (fun v (hv : v ∈ Icc 0 T ×ˢ V) ↦ show endpointParam 0 v ∈ familyParams V T A from ⟨hv.1,hv.2,hσ₀⟩)
    hKu hu hΦ hΦB
  have H := relative_phase_unique (P := ℝ × P) (n := 0) (n' := 0) (M := C₀) (C := C₀)
    (Φ := Φold) (β := βold) (Φ' := fun s v y ↦ Φ s (endpointParam 0 v) y)
    (β' := fun s v ↦ β s (endpointParam 0 v)) hL hm hρ hc hne hu
    (family_tube_endpoint hu hKu hσ₀ hTube)
  exact (H (by simpa [turnFrame] using hOld) (by simpa [turnFrame] using hNew.1)
    (by simpa [turnFrame] using hOldB) (by simpa [turnFrame] using hNew.2)).2

theorem family_endpoint_periodic {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {V : Set P} {L m ρ T A σ ε c R R₁ : ℝ} {n : ℕ} {M : ℕ → ℝ}
    {lam : Par → ℝ} {γ e₁ e₂ : ℝ → Par → ℝ³}
    {Φ : ℝ → Par → ℝ² → ℝ} {β : ℝ → Par → ℝ}
    {F : ℝ³ → Par → ℂ} {Θ : Family (ℝ × P)}
    (hε : 0 < ε) (hR : ε*R ≤ ρ) (hσ : σ ∈ Icc 0 A)
    (hTube : IsTubeFamily L n M m (familyParams V T A) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (familyParams V T A) γ e₁ e₂ Φ β)
    (hΘ : ∀ s t, t ∈ Icc 0 T ×ˢ V → ∀ y, Θ (s+L,t) y = Θ (s,t) y) :
    let E := endpointParam (P := P) σ
    let op := TubeOperator.coefficients ε c (TubeOperator.sample c (Icc 0 T ×ˢ V)
      (fun s v ↦ γ s (E v)) (fun s v ↦ e₁ s (E v)) (fun s v ↦ e₂ s (E v)))
    IsStagePeriodic op (Icc 0 T ×ˢ V) R L
      (fun v y ↦ innerExponent w ε R Φ β (endpoint σ v) y +
        WaveResidual.pulled ε γ e₁ e₂ F (endpoint σ v) y)
      (fun v y ↦ cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (endpoint σ v) y + Θ v y) := by
  intro E op s q hq y hy
  have hv : E q ∈ familyParams V T A := ⟨hq.1,hq.2,hσ⟩
  have hOpP : IsStagePeriodic op (Icc 0 T ×ˢ V) R L 0 0 :=
    TubeOperator.coefficients_periodic (fun (v : ℝ × P) (hv : v ∈ Icc 0 T ×ˢ V) ↦
      hTube.periodic (E v) ⟨hv.1,hv.2,hσ⟩)
  have hO := hOpP s q hq y hy
  obtain ⟨hk,hX⟩ := profiles_periodic (R₁ := R₁) hw hTube hΦ hε hR s hv hy
  obtain ⟨hγ,h₁,h₂⟩ := hTube.periodic _ hv
  have hTpt : tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) (s+L) (ε • y) =
      tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) s (ε • y) := by
    simp only [tubePoint,hγ s,h₁ s,h₂ s]
  refine ⟨hO.1,hO.2.1,hO.2.2.1,hO.2.2.2.1,⟨0,?_⟩,?_⟩
  · change innerExponent w ε R Φ β (s+L,E q) y +
      F (tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) (s+L) (ε • y)) (E q) =
      innerExponent w ε R Φ β (s,E q) y +
      F (tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) s (ε • y)) (E q) + 2*Real.pi*(0:ℤ)*Complex.I
    rw [hk,hTpt]
    simp
  · change cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s+L,E q) y + Θ (s+L,q) y =
      cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,E q) y + Θ (s,q) y
    rw [hX,hΘ s q hq y]

theorem family_endpoint_velocity {T A σ c : ℝ} {V : Set P} {M : ℕ → ℝ} {n : ℕ}
    {f : ℝ → Par → ℝ³}
    (hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hKu : UniqueDiffOn ℝ (familyParams V T A)) (hσ : σ ∈ Icc 0 A)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (familyParams V T A)))
    (h : IsBoundedFamily n M (familyParams V T A)
      (fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (familyParams V T A) v (1,0))) :
    IsBoundedFamily n M (Icc 0 T ×ˢ V)
      (fun s v ↦ c⁻¹ • fderivWithin ℝ (fun p ↦ f s (endpointParam σ p)) (Icc 0 T ×ˢ V) v (1,0)) := by
  let E := endpointParam (P := P) σ
  have hm : MapsTo E (Icc 0 T ×ˢ V) (familyParams V T A) := fun _ hv ↦ ⟨hv.1,hv.2,hσ⟩
  have H := family_endpoint_bounded hu hKu hσ h
  refine CurveStep.family_congr H (fun x hx ↦ ?_)
  have hfS : ContDiffOn ℝ ∞ (f x.1) (familyParams V T A) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨mem_univ _,hz⟩)
  have hf' := (hfS _ (hm hx.2)).differentiableWithinAt (by simp)
  have he := (hf'.hasFDerivWithinAt.comp x.2 E.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
    (hu _ hx.2)
  exact congrArg (fun L : (ℝ × P) →L[ℝ] ℝ³ ↦ c⁻¹ • L (1,0)) he

theorem family_endpoint_velocities {T A σ c : ℝ} {V : Set P} {M : ℕ → ℝ} {n N : ℕ}
    {γ e₁ e₂ : ℝ → Par → ℝ³}
    (hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ V)) (hKu : UniqueDiffOn ℝ (familyParams V T A)) (hσ : σ ∈ Icc 0 A) (hn : n ≤ N)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (familyParams V T A)))
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (uSet (familyParams V T A)))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (uSet (familyParams V T A)))
    (h : ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Par → ℝ³)),
      IsBoundedFamily N M (familyParams V T A)
        (fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (familyParams V T A) v (1,0))) :
    let E := endpointParam (P := P) σ
    ∀ F ∈ ({(fun s v ↦ γ s (E v)), (fun s v ↦ e₁ s (E v)), (fun s v ↦ e₂ s (E v))} :
      Set (ℝ → ℝ × P → ℝ³)),
      IsBoundedFamily n M (Icc 0 T ×ˢ V) fun s v ↦ c⁻¹ • fderivWithin ℝ (F s) (Icc 0 T ×ˢ V) v (1,0) := by
  intro E F hF
  rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hF :
    F = (fun s v ↦ γ s (E v)) ∨ F = (fun s v ↦ e₁ s (E v)) ∨ F = (fun s v ↦ e₂ s (E v)))
    with rfl | rfl | rfl
  · exact family_endpoint_velocity hu hKu hσ hγ (InnerField.boundedFamily_order (h γ (by simp)) hn)
  · exact family_endpoint_velocity hu hKu hσ h₁ (InnerField.boundedFamily_order (h e₁ (by simp)) hn)
  · exact family_endpoint_velocity hu hKu hσ h₂ (InnerField.boundedFamily_order (h e₂ (by simp)) hn)


theorem family_old_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) {V : Set P}
    {L ρ : ℝ} {S : SettingFamily P} {b : ℝ → Background} {X : StageFamily P}
    {lamₛ : Par → ℝ} {γ e₁ e₂ : ℝ → Par → ℝ³}
    {Φ : ℝ → Par → ℝ² → ℝ} {βₐ : ℝ → Par → ℝ}
    {Φold : ℝ → ℝ × P → ℝ² → ℝ} {βold : ℝ → ℝ × P → ℝ}
    (hε : 0 < S.ε) (hR : S.ε*S.R ≤ ρ)
    (hFieldOld : ∀ p ∈ V, IsStageField hw L b (S.member p) (X.member p)
      (fun s t ↦ Φold s (t,p)) (fun s t ↦ βold s (t,p)) (X.U p))
    (hGeom₀ : ∀ t ∈ Icc 0 S.T ×ˢ V, lamₛ (endpointParam 0 t) = X.lam t ∧ ∀ s,
      (γ s (endpointParam 0 t),e₁ s (endpointParam 0 t),e₂ s (endpointParam 0 t)) = familyGeometry L b S X s t)
    {j : ℤ} (hj : ∀ s, ∀ v ∈ Icc 0 S.T ×ˢ V, βₐ s (endpointParam 0 v) = βold s v+2*Real.pi*j ∧
        ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ → Φ s (endpointParam 0 v) z = Φold s v z+2*Real.pi*j) :
    let Tset := Icc 0 S.T ×ˢ V
    let atEnd := TubeComparison.endpoint (P := P) 0
    let κold (v : Q) (y : ℝ²) := innerExponent w S.ε S.R Φ βₐ (atEnd v) y +
      WaveResidual.pulled S.ε γ e₁ e₂ (fun x p ↦ Complex.I*X.α p.2.1 x p.1-X.β p.2.1 x p.1) (atEnd v) y
    let ΞE (v : Q) (y : ℝ²) := cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) lamₛ γ e₁ e₂)
      (atEnd v) y + X.Θ v y
    let Xold := WaveResidual.pulled S.ε (fun s v ↦ γ s (endpointParam 0 v))
      (fun s v ↦ e₁ s (endpointParam 0 v)) (fun s v ↦ e₂ s (endpointParam 0 v)) (fun x _ ↦ x)
    (∀ v ∈ uSet Tset, ∀ y ∈ ball 0 S.R,
      Complex.exp (κold v y + logPart w (ΞE v) y) =
        Complex.exp (stageExponent w L b (S.member v.2.2) (X.member v.2.2)
          (fun s t ↦ Φold s (t,v.2.2)) (fun s t ↦ βold s (t,v.2.2)) (v.1,v.2.1) y +
          logPart w (stageCorrection hw L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1)) y)) ∧
    (∀ v ∈ uSet Tset, ∀ y ∈ ball 0 S.R, X.U v.2.2 (Xold v y) (S.c*v.2.1) =
      Complex.exp (κold v y)*innerFactor w (ΞE v) y) := by
  intro Tset atEnd κold ΞE Xold
  have hPoint₀ {v : Q} (h : v ∈ uSet Tset) (y : ℝ²) :
      Xold v y = stagePoint L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y :=
    family_endpoint_point (σ := 0) (fun t ht ↦ (hGeom₀ t ht).2) h y
  let κStageOld (v : Q) (y : ℝ²) := stageExponent w L b (S.member v.2.2) (X.member v.2.2)
    (fun s t ↦ Φold s (t,v.2.2)) (fun s t ↦ βold s (t,v.2.2)) (v.1,v.2.1) y
  let ΞStageOld (v : Q) (y : ℝ²) := stageCorrection hw L b (S.member v.2.2)
    (X.member v.2.2) (v.1,v.2.1) y
  have hΞold (v : Q) (h : v ∈ uSet Tset) : ΞE v = ΞStageOld v :=
    funext fun y ↦ (family_endpoint_correction hw (σ := 0) hGeom₀ v h y).symm
  have hκold (v : Q) (h : v ∈ uSet Tset) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      κold v y = κStageOld v y + 2*Real.pi*Complex.I*j := by
    have hεy := (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε).trans_le hR
    have H := exp_inner_congr (w := w) (R := S.R) (v := v)
      (Φ := Φold) (Φ' := fun s q z ↦ Φ s (TubeComparison.endpointParam 0 q) z)
      (β := βold) (β' := fun s q ↦ βₐ s (TubeComparison.endpointParam 0 q))
      hε hεy (hj v.1 v.2 h.2).1 (hj v.1 v.2 h.2).2
    change innerExponent w S.ε S.R Φ βₐ (atEnd v) y = innerExponent w S.ε S.R Φold βold v y + _ at H
    change innerExponent w S.ε S.R Φ βₐ (atEnd v) y + (Complex.I*X.α v.2.2 (Xold v y) v.2.1 -
      X.β v.2.2 (Xold v y) v.2.1) = _
    rw [H,hPoint₀ h y]
    unfold κStageOld stageExponent
    change _ = (innerExponent w S.ε S.R Φold βold v y +
      (Complex.I*X.α v.2.2 (stagePoint L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y) v.2.1 -
      X.β v.2.2 (stagePoint L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y) v.2.1)) + _
    ring
  have hjexp : Complex.exp (2*Real.pi*Complex.I*j) = 1 := by
    rw [show (2:ℂ)*Real.pi*Complex.I*j = j*(2*Real.pi*Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I j
  have hκexp (v : Q) (h : v ∈ uSet Tset) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      Complex.exp (κold v y+logPart w (ΞE v) y) =
        Complex.exp (κStageOld v y+logPart w (ΞStageOld v) y) := by
    rw [hκold v h y hy,hΞold v h,add_right_comm,Complex.exp_add,hjexp,mul_one]
  have hField₀ (v : Q) (h : v ∈ uSet Tset) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      X.U v.2.2 (Xold v y) (S.c*v.2.1) = Complex.exp (κold v y)*innerFactor w (ΞE v) y := by
    rw [hκold v h y hy,Complex.exp_add,hjexp,mul_one,hΞold v h,hPoint₀ h y]
    exact hFieldOld v.2.2 h.2.2 (v.1,v.2.1) ⟨mem_univ _,h.2.1⟩ y hy
  exact ⟨hκexp,hField₀⟩


set_option maxHeartbeats 600000 in
theorem family_endpoint_phase {V : Set P} {L ρ A σ : ℝ} {m : ℕ} {S : SettingFamily P}
    {b : ℝ → Background} {Y : StageFamily P} {C₀ : ℕ → ℝ} {lamₛ : Par → ℝ}
    {γ e₁ e₂ : ℝ → Par → ℝ³} {Φ : ℝ → Par → ℝ² → ℝ} {β : ℝ → Par → ℝ}
    (hσ : σ ∈ Icc 0 A) (hKu : UniqueDiffOn ℝ (familyParams V S.T A))
    (hTset : UniqueDiffOn ℝ (Icc 0 S.T ×ˢ V))
    (hΦ : IsRelativePhase L ρ (familyParams V S.T A) γ e₁ e₂ Φ β)
    (hΦB : ∀ k ≤ m, IsPhaseBounded L ρ k (C₀ k) (familyParams V S.T A) lamₛ γ e₁ e₂ Φ β)
    (hGeom : ∀ t ∈ Icc 0 S.T ×ˢ V, lamₛ (endpointParam σ t) = Y.lam t ∧ ∀ s,
      (γ s (endpointParam σ t),e₁ s (endpointParam σ t),e₂ s (endpointParam σ t)) = familyGeometry L b S Y s t) :
    IsFamilyPhase V L ρ b C₀ S m Y (fun s t y ↦ Φ s (endpointParam σ t) y)
      (fun s t ↦ β s (endpointParam σ t)) := by
  let Tset := Icc 0 S.T ×ˢ V
  let E := TubeComparison.endpointParam (P := P) σ
  have hm : MapsTo E Tset (familyParams V S.T A) := fun _ h ↦ ⟨h.1,h.2,hσ⟩
  have hPhase (k : ℕ) (hk : k ≤ m) := phase_affine E (family_endpoint_norm σ)
    hm hKu hTset hΦ (hΦB k hk)
  have hEq : ∀ τ ∈ Tset, Y.lam τ = lamₛ (TubeComparison.endpointParam σ τ) ∧
      (fun s ↦ (familyGeometry L b S Y s τ).1) = (γ · (TubeComparison.endpointParam σ τ)) ∧
      (fun s ↦ (familyGeometry L b S Y s τ).2.1) = (e₁ · (TubeComparison.endpointParam σ τ)) ∧
      (fun s ↦ (familyGeometry L b S Y s τ).2.2) = (e₂ · (TubeComparison.endpointParam σ τ)) := by
    intro τ hτ
    have H := hGeom τ hτ
    exact ⟨H.1.symm,funext fun s ↦ (congrArg Prod.fst (H.2 s)).symm,
      funext fun s ↦ (congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.1) (H.2 s)).symm,
      funext fun s ↦ (congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.2) (H.2 s)).symm⟩
  exact ⟨(phase_congr hEq (hPhase 0 (Nat.zero_le _)).1 (hPhase 0 (Nat.zero_le _)).2).1,
    fun k hk ↦ (phase_congr hEq (hPhase k hk).1 (hPhase k hk).2).2⟩


theorem family_endpoint_geometry {V : Set P} {L σ : ℝ} {S : SettingFamily P}
    {b : ℝ → Background} {X : StageFamily P} {lam : Par → ℝ} {γ e₁ e₂ : ℝ → Par → ℝ³}
    (h : ∀ t ∈ Icc 0 S.T ×ˢ V, lam (endpointParam σ t) = X.lam t ∧ ∀ s,
      (γ s (endpointParam σ t),e₁ s (endpointParam σ t),e₂ s (endpointParam σ t)) = familyGeometry L b S X s t) :
    ∀ v ∈ Icc 0 S.T ×ˢ V, lam (endpointParam σ v) = X.lam v ∧
      (γ · (endpointParam σ v)) = (fun s ↦ (familyGeometry L b S X s v).1) ∧
      (e₁ · (endpointParam σ v)) = (fun s ↦ (familyGeometry L b S X s v).2.1) ∧
      (e₂ · (endpointParam σ v)) = (fun s ↦ (familyGeometry L b S X s v).2.2) := by
  intro v hv
  have H := h v hv
  exact ⟨H.1,funext fun s ↦ congrArg Prod.fst (H.2 s),
    funext fun s ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.1) (H.2 s),
    funext fun s ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.2) (H.2 s)⟩

end GPFilament.TubeStep
