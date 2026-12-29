/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveDefect
public import GPFilament.Approximation.SymbolIncrement
import GPFilament.Approximation.TubeComparisonSlices
public import GPFilament.Approximation.TubeStepCoordinates
import GPFilament.Approximation.TubeStepPhase

/-! # The endpoint and slow-time restrictions for the seed profiles -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve

open InnerField CurveStep ModulationTime PhaseKernel ProfileUpdate TubeComparison TubeStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem turned_snapshot {L : ℝ} {n : ℤ} {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {b : P → Background} {b' : Q → Background} {z : ℝ → P → State} {z' : ℝ → Q → State}
    {g : ℝ → P → ℝ} {g' : ℝ → Q → ℝ} {lam : P → ℝ} {lam' : Q → ℝ} {v : P} {v' : Q}
    (h : ∀ s, chartGeometry L b z g lam s v = chartGeometry L b' z' g' lam' s v') (s : ℝ) :
    turnedGeometry L n b z g lam s v = turnedGeometry L n b' z' g' lam' s v' := by
  have H₁ : (fun s ↦ (chartGeometry L b z g lam s v).2.1.1) =
      fun s ↦ (chartGeometry L b' z' g' lam' s v').2.1.1 :=
    funext fun s ↦ congrArg (fun x : ℝ³ × (ℝ³ × ℝ³) × ℝ ↦ x.2.1.1) (h s)
  have H₂ : (fun s ↦ (chartGeometry L b z g lam s v).2.1.2) =
      fun s ↦ (chartGeometry L b' z' g' lam' s v').2.1.2 :=
    funext fun s ↦ congrArg (fun x : ℝ³ × (ℝ³ × ℝ³) × ℝ ↦ x.2.1.2) (h s)
  have Hγ : (chartGeometry L b z g lam s v).1 = (chartGeometry L b' z' g' lam' s v').1 :=
    congrArg Prod.fst (h s)
  unfold turnedGeometry
  simp only [H₁,H₂,Hγ]

theorem tube_leave {L T m₀ : ℝ} {m : ℕ} {M : ℕ → ℝ} (hT : 0 < T)
    {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    (h : IsTubeFamily L m M m₀ (tubeTimes T) lam γ e₁ e₂)
    {G : ℝ → ℝ → ℝ³ × ℝ³ × ℝ³}
    (he : ∀ s t, (γ s (t,()),e₁ s (t,()),e₂ s (t,())) = G s t) :
    IsTubeFamily L m M m₀ (Icc 0 T) (fun t ↦ lam (t,()))
      (fun s t ↦ (G s t).1) (fun s t ↦ (G s t).2.1) (fun s t ↦ (G s t).2.2) := by
  have hγ : (fun s t ↦ γ s (t,())) = fun s t ↦ (G s t).1 :=
    funext fun s ↦ funext fun t ↦ congrArg Prod.fst (he s t)
  have h₁ : (fun s t ↦ e₁ s (t,())) = fun s t ↦ (G s t).2.1 :=
    funext fun s ↦ funext fun t ↦ congrArg (fun x : ℝ³ × ℝ³ × ℝ³ ↦ x.2.1) (he s t)
  have h₂ : (fun s t ↦ e₂ s (t,())) = fun s t ↦ (G s t).2.2 :=
    funext fun s ↦ funext fun t ↦ congrArg (fun x : ℝ³ × ℝ³ × ℝ³ ↦ x.2.2) (he s t)
  rw [← hγ,← h₁,← h₂]
  let A := addUnit.toContinuousAffineMap
  have hn : ‖A.contLinear‖ ≤ 1 := by
    refine A.contLinear.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖((x,()) : ℝ × Unit)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  have hm : MapsTo A (Icc 0 T) (tubeTimes T) := fun _ hx ↦ ⟨hx,mem_univ _⟩
  have pull {F : ℝ → ℝ × Unit → ℝ³} (hf : IsBoundedFamily m M (tubeTimes T) F) :=
    pull_family A hn hm (uniqueDiffOn_Icc hT) (time_unique hT) hf
  exact ⟨fun _ ht ↦ h.framed _ (hm ht),fun _ ht ↦ h.periodic _ (hm ht),fun _ ht ↦ h.chord _ (hm ht),
    pull h.curve,pull h.fst,pull h.snd⟩


theorem phase_endpoint {L T A σ ρ C : ℝ} {k : ℕ}
    (hT : 0 < T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    {Φ : ℝ → Parameter → ℝ² → ℝ} {β : ℝ → Parameter → ℝ}
    (hΦ : IsRelativePhase L ρ (params T A) γ e₁ e₂ Φ β)
    (hB : IsPhaseBounded L ρ k C (params T A) lam γ e₁ e₂ Φ β) :
    let E := endpointParam (P := Unit) σ
    let γ' := fun s v ↦ γ s (E v)
    let e₁' := fun s v ↦ e₁ s (E v)
    let e₂' := fun s v ↦ e₂ s (E v)
    let Φ' := fun s v y ↦ Φ s (E v) y
    let β' := fun s v ↦ β s (E v)
    IsRelativePhase L ρ (tubeTimes T) γ' e₁' e₂' Φ' β' ∧
      IsPhaseBounded L ρ k C (tubeTimes T) (lam ∘ E) γ' e₁' e₂' Φ' β' := by
  let E := endpointParam (P := Unit) σ
  have hm : MapsTo E (tubeTimes T) (params T A) := fun _ hv ↦ ⟨hv.1,hv.2,hσ⟩
  exact phase_affine E (endpointParam_norm σ) hm (params_unique hT hA) (time_unique hT) hΦ hB

theorem phase_leave {L T ρ C : ℝ} {k : ℕ} (hT : 0 < T)
    {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    {Φ : ℝ → ℝ × Unit → ℝ² → ℝ} {β : ℝ → ℝ × Unit → ℝ}
    (hΦ : IsRelativePhase L ρ (tubeTimes T) γ e₁ e₂ Φ β)
    (hB : IsPhaseBounded L ρ k C (tubeTimes T) lam γ e₁ e₂ Φ β)
    {G : ℝ → ℝ → ℝ³ × ℝ³ × ℝ³}
    (he : ∀ s t, (γ s (t,()),e₁ s (t,()),e₂ s (t,())) = G s t) :
    let γ' := fun s t ↦ (G s t).1
    let e₁' := fun s t ↦ (G s t).2.1
    let e₂' := fun s t ↦ (G s t).2.2
    let Φ' := fun s t y ↦ Φ s (t,()) y
    let β' := fun s t ↦ β s (t,())
    IsRelativePhase L ρ (Icc 0 T) γ' e₁' e₂' Φ' β' ∧
      IsPhaseBounded L ρ k C (Icc 0 T) (fun t ↦ lam (t,())) γ' e₁' e₂' Φ' β' := by
  let A := addUnit.toContinuousAffineMap
  have hn : ‖A.contLinear‖ ≤ 1 := by
    refine A.contLinear.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖((x,()) : ℝ × Unit)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  have hm : MapsTo A (Icc 0 T) (tubeTimes T) := fun _ hx ↦ ⟨hx,mem_univ _⟩
  have H := phase_affine A hn hm (time_unique hT) (uniqueDiffOn_Icc hT) hΦ hB
  refine phase_congr (fun t _ ↦ ⟨rfl,?_,?_,?_⟩) H.1 H.2
  · exact funext fun s ↦ (congrArg Prod.fst (he s t)).symm
  · exact funext fun s ↦ (congrArg (fun x : ℝ³ × ℝ³ × ℝ³ ↦ x.2.1) (he s t)).symm
  · exact funext fun s ↦ (congrArg (fun x : ℝ³ × ℝ³ × ℝ³ ↦ x.2.2) (he s t)).symm

theorem timeRate_one {T A : ℝ} (f : ℝ → Parameter → ℝ³) :
    CurveStep.timeRate T A 1 f = SeedCurve.timeVelocity T (univ ×ˢ Icc 0 A) f := by
  funext s v
  simp only [CurveStep.timeRate,SeedCurve.timeVelocity,CurveStep.tangentTime,inv_one,one_smul]

theorem slow_endpoint_velocities {T A σ : ℝ} {M : ℕ → ℝ} {n N : ℕ}
    {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    (hT : 0 < T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A) (hn : n ≤ N)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (params T A)))
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (uSet (params T A)))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (uSet (params T A)))
    (h : ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Parameter → ℝ³)),
      IsBoundedFamily N M (params T A) (CurveStep.timeRate T A 1 f)) :
    let E := endpointParam (P := Unit) σ
    ∀ F ∈ ({(fun s v ↦ γ s (E v)), (fun s v ↦ e₁ s (E v)), (fun s v ↦ e₂ s (E v))} :
      Set (ℝ → ℝ × Unit → ℝ³)),
      IsBoundedFamily n M (tubeTimes T) (SeedCurve.timeVelocity T univ F) := by
  intro E F hF
  change IsBoundedFamily n M (tubeTimes T) (fun s v ↦ fderivWithin ℝ (F s) (tubeTimes T) v (1,0))
  simpa only [inv_one,one_smul] using endpoint_velocities (c := 1) hT hA hσ hn hγ h₁ h₂ h F hF

theorem slow_time_derivative {T : ℝ} (hT : 0 < T) {f : ℝ × Unit → ℝ³}
    (hF : ContDiffOn ℝ ∞ f (tubeTimes T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderivWithin ℝ f (tubeTimes T) (t,()) (1,0) =
      derivWithin (fun t ↦ f (t,())) (Icc 0 T) t := by
  have H := ((hF (t,()) ⟨ht,mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hI : HasDerivWithinAt (fun t : ℝ ↦ (t,())) ((1,0) : ℝ × Unit) (Icc 0 T) t :=
    ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (hasDerivAt_const t ()).hasDerivWithinAt)
  have hm : MapsTo (fun (t : ℝ) ↦ (t,())) (Icc 0 T) (tubeTimes T) := fun _ hx ↦ ⟨hx,mem_univ _⟩
  exact (H.comp_hasDerivWithinAt t hI hm).derivWithin
    (uniqueDiffOn_Icc hT t ht) |>.symm

theorem tubeDefect_physical {w : ℝ → ℝ} {L ε R₁ T : ℝ} (hT : 0 < T)
    {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (tubeTimes T)))
    {n : ℤ} {b : ℝ → Background} {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {l : ℝ → ℝ}
    (hl : ∀ t, lam (t,()) = l t)
    (hGeom : ∀ s t, (γ s (t,()),e₁ s (t,()),e₂ s (t,())) = turnedGeometry L n b u g l s t)
    {v : ℝ × (ℝ × Unit)} (hv : v ∈ uSet (tubeTimes T)) :
    tubeDefect w L ε R₁ T univ lam γ e₁ e₂ v =
      physicalDefect w L ε R₁ T n b u g l (leave v) := by
  obtain ⟨s,t,⟨⟩⟩ := v
  have hΓ := fun x ↦ congrArg Prod.fst (hGeom x t)
  have hE₁ := fun x ↦ congrArg (fun p : ℝ³ × ℝ³ × ℝ³ ↦ p.2.1) (hGeom x t)
  have hE₂ := fun x ↦ congrArg (fun p : ℝ³ × ℝ³ × ℝ³ ↦ p.2.2) (hGeom x t)
  have hSlice (x : ℝ) : ContDiffOn ℝ ∞ (γ x) (tubeTimes T) :=
    hγ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨mem_univ _,hx⟩)
  have hvel (x : ℝ) : SeedCurve.timeVelocity T univ γ x (t,()) =
      derivWithin (fun t ↦ (turnedGeometry L n b u g l x t).1) (Icc 0 T) t := by
    unfold SeedCurve.timeVelocity
    rw [slow_time_derivative hT (hSlice x) hv.2.1]
    congr 1
    funext t'
    exact congrArg Prod.fst (hGeom x t')
  unfold tubeDefect slowDefect physicalDefect
  rw [leave_apply,hl,show (γ · (t,())) = _ from funext hΓ, show (e₁ · (t,())) = _ from funext hE₁,
    show (e₂ · (t,())) = _ from funext hE₂,show (SeedCurve.timeVelocity T univ γ · (t,())) = _ from funext hvel]


theorem defect_endpoint {w : ℝ → ℝ} {L ε R₁ T A σ : ℝ}
    (hT : 0 < T) (_hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (params T A)))
    (v : ℝ × (ℝ × Unit)) (hv : v ∈ uSet (tubeTimes T)) :
    tubeDefect w L ε R₁ T univ (lam ∘ endpointParam σ)
      (fun s p ↦ γ s (endpointParam σ p)) (fun s p ↦ e₁ s (endpointParam σ p))
      (fun s p ↦ e₂ s (endpointParam σ p)) v =
    tubeDefect w L ε R₁ T (univ ×ˢ Icc 0 A) lam γ e₁ e₂ (TubeComparison.endpoint σ v) := by
  let E := endpointParam (P := Unit) σ
  have hm : MapsTo E (tubeTimes T) (params T A) := fun _ h ↦ ⟨h.1,h.2,hσ⟩
  have hd (s : ℝ) :
      fderivWithin ℝ (fun p ↦ γ s (E p)) (tubeTimes T) v.2 (1,0) =
      fderivWithin ℝ (γ s) (params T A) (E v.2) (1,0) := by
    have H := ((smooth_param_slice hγ s) _ (hm hv.2)).differentiableWithinAt (by simp)
    exact congrArg (fun L : (ℝ × Unit) →L[ℝ] ℝ³ ↦ L (1,0))
      ((H.hasFDerivWithinAt.comp v.2 E.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
        (time_unique hT _ hv.2))
  unfold tubeDefect slowDefect timeVelocity
  have he : (fun s ↦ fderivWithin ℝ (fun p ↦ γ s (E p)) (tubeTimes T) v.2 (1,0)) =
      (fun s ↦ fderivWithin ℝ (γ s) (params T A) (E v.2) (1,0)) := funext hd
  rw [he]
  rfl

theorem slow_remainder_endpoint {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L ε R R₁ T A σ : ℝ} (hT : 0 < T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³}
    {κ Ξ : Family Parameter} {op : TubeCoefficients Parameter} {op' : TubeCoefficients (ℝ × Unit)}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (params T A)))
    (hOp : IsCurveOperator ε 1 R T (univ ×ˢ Icc 0 A) γ e₁ e₂ op)
    (hOp' : IsCurveOperator ε 1 R T univ (fun s v ↦ γ s (endpointParam σ v))
      (fun s v ↦ e₁ s (endpointParam σ v)) (fun s v ↦ e₂ s (endpointParam σ v)) op')
    (hκ : Smooth (params T A) (ball 0 R) κ) (hΞ : Smooth (params T A) (ball 0 R) Ξ)
    {v : ℝ × (ℝ × Unit)} (hv : v ∈ uSet (tubeTimes T)) {y : ℝ²} (hy : y ∈ ball 0 R) :
    slowRemainder w ε R₁ L T univ op' (lam ∘ endpointParam σ)
      (fun s p ↦ γ s (endpointParam σ p)) (fun s p ↦ e₁ s (endpointParam σ p))
      (fun s p ↦ e₂ s (endpointParam σ p))
      (fun x z ↦ κ (TubeComparison.endpoint σ x) z) (fun x z ↦ Ξ (TubeComparison.endpoint σ x) z) v y =
    slowRemainder w ε R₁ L T (univ ×ˢ Icc 0 A) op lam γ e₁ e₂ κ Ξ (TubeComparison.endpoint σ v) y := by
  unfold slowRemainder
  rw [slice_residual hw hσ hOp hOp' hκ hΞ hv hy,defect_endpoint hT hA hσ hγ v hv]

theorem chart_slice {L T A σ ρ₁ : ℝ} {b : ℝ → Background} {u h : ℝ → ℝ → State}
    {g : ℝ → Parameter → ℝ} {lam : Parameter → ℝ} (hσ : σ ∈ Icc 0 A)
    (hChart : IsChartFamily L ρ₁ (params T A) (fun v ↦ b v.1) (interpolate A u h) g lam) :
    IsChartFamily L ρ₁ (Icc 0 T) b (fun s t ↦ u s t + (σ/A) • h s t)
      (fun s t ↦ g s (CurveStep.endpoint σ t)) (fun t ↦ lam (CurveStep.endpoint σ t)) := by
  intro t ht
  exact hChart (CurveStep.endpoint σ t) (endpoint_mem hσ ht)

theorem old_endpoint_agreement {L T A R ρ ρ₁ 𝔞 δ c r N : ℝ} {k : ℕ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background} {u d : ℝ → ℝ → State}
    {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ} {g : ℝ → Parameter → ℝ} {lam : Parameter → ℝ}
    (hA : 0 ≤ A) (hr : r ≤ ρ) (hBg : IsBackgroundFamily L R 𝔞 δ c k N (Icc 0 T) b)
    (hu : IsGraphFamily L r (Icc 0 T) u) (hs : ContDiffOn ℝ ∞ (uncurry u) (Slab T))
    (h₀ : IsChartFamily L ρ₁ (Icc 0 T) b u g₀ lam₀)
    (h : IsChartFamily L ρ₁ (params T A) (fun v ↦ b v.1) (interpolate A u d) g lam) :
    ∀ t ∈ Icc 0 T, lam (CurveStep.endpoint 0 t) = lam₀ t ∧
      ∀ s, chartGeometry L (fun v ↦ b v.1) (interpolate A u d) g lam s (CurveStep.endpoint 0 t) =
        chartGeometry L b u g₀ lam₀ s t := by
  have hc : IsChartFamily L ρ₁ (Icc 0 T) b u
      (fun s t ↦ g s (CurveStep.endpoint 0 t)) (fun t ↦ lam (CurveStep.endpoint 0 t)) := by
    simpa only [zero_div,zero_smul,add_zero] using chart_slice ⟨le_rfl,hA⟩ h
  intro t ht
  have H : ((g · (CurveStep.endpoint 0 t)),lam (CurveStep.endpoint 0 t)) = ((g₀ · t),lam₀ t) :=
    (ChartForcing.chart_slice_unique h𝔾 hBg hr hu hs ht).unique (hc t ht) (h₀ t ht)
  have hG : (g · (CurveStep.endpoint 0 t)) = (g₀ · t) := congrArg Prod.fst H
  have hLam : lam (CurveStep.endpoint 0 t) = lam₀ t := congrArg Prod.snd H
  refine ⟨hLam,fun s ↦ ?_⟩
  unfold chartGeometry
  simp only [interpolate,zero_div,zero_smul,add_zero,hG,hLam]


theorem slice_turn_bound {L T A m : ℝ} (hT : 0 < T) (hA : 0 < A) {M₁ M₂ : ℕ → ℝ}
    {lam : Parameter → ℝ} {γ u₁ u₂ : ℝ → Parameter → ℝ³} {n : ℤ}
    (h₁ : IsTubeFamily L 1 M₁ m (params T A) lam γ u₁ u₂)
    (h₂ : IsTubeFamily L 1 M₂ m (params T A) lam γ
      (fun s v ↦ (turnFrame L n (u₁ · v) (u₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (u₁ · v) (u₂ · v)).2 s)) :
    |RelativePhase.turnFrequency L n| ≤ max 1 (M₁ 1+M₂ 1) :=
  (turn_bound_of_families (params_unique hT hA) ⟨0,params_origin hT.le hA.le⟩ h₁ h₂).trans (le_max_right _ _)

end GPFilament.SeedCurve
