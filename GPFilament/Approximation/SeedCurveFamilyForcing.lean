/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveForcing
public import GPFilament.Approximation.ChartForcingInputs
public import GPFilament.Approximation.SeedCurveFirst
public import GPFilament.Approximation.FamilySolveOperator
import GPFilament.Approximation.CurveStepFamilyDefect
import GPFilament.Approximation.CurveStepFamilyRotation
import GPFilament.Approximation.CurveStepFamilyRates
import GPFilament.Approximation.CurveStepRotation
import GPFilament.Approximation.ChartVelocityData
import GPFilament.Approximation.ChartVelocityNormal
import GPFilament.Approximation.ChartVariation
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Inner.RelativePhaseTurn
import GPFilament.Approximation.ChartForcingOperator
import GPFilament.Approximation.ChartVariationMotion
import GPFilament.Curve.CoordinateLocal

/-! # Chart forcing and the drift for the seed family -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.SeedCurve

open DefectIncrement CurveStep InnerField RelativePhase TubeComparison WaveResidual

open ChartForcing ChartMotion MotionTaylor PhaseKernel FieldRecovery FieldChart FieldMaps Coordinate ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem chart_normal_family_forcing_bound {L R ρ ρ₁ 𝔞 : ℝ} [Fact (0 < L)] (hR : 0 < R)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C ≥ 0,
      ∀ {V : Set Q} {δ c B : ℝ} {b : Q → Background} {u : ℝ → Q → State}
        {g : ℝ → Q → ℝ} {lam : Q → ℝ} {Y : ℝ → Q → ℝ³},
        UniqueDiffOn ℝ V → Convex ℝ V → V.Nonempty → IsBackgroundFamily L R 𝔞 δ c (k+1) N V b →
        IsGraphFamily L r V u → IsBoundedFamily (k+9) (fun _ ↦ N) V u →
        IsChartFamily L ρ₁ V b u g lam →
        JetBound k (Domain V) (uncurry Y) B → PeriodicFamily L V (uncurry Y) →
        let Γ (s : ℝ) (t : Q) := (b t).graph (fun x ↦ (u x t).1) (g · t) s
        (∀ t ∈ V, ∀ s, ⟪deriv (Γ · t) s,Y s t⟫_ℝ = 0) →
        JetBound k (Domain V) (uncurry fun s t ↦ chartForcing L (lam t) (b t) (Γ · t) (Y · t) s)
          (C*B) := by
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,hrσ,hrec⟩ := exists_recoveredGraph S h𝔾 hR hσ
  refine ⟨r,hr,hrρ,?_⟩
  intro k N
  let M := max N 0
  have hM : 0 ≤ M := le_max_right _ _
  let B₀ : NNReal := ⟨M+1,by linarith⟩
  let K := orbitCompact L r R B₀
  let F : Path L InputJet → (Path L ℝ³ →L[ℝ] State) := forcingOperatorAt S (0 : AddCircle L)
  have hKO : K ⊆ chartReady S := fun _ hz ↦ FieldClosed.bounded_ready S hrσ hz.2
  obtain ⟨A,hA,hComp⟩ := compact_composition (F := F) (Z := ℝ × Q) (chartReady_open S)
    (forcingOperatorAt_smooth S 0) (orbitCompact_compact r R B₀) hKO k hM
  refine ⟨(2:ℝ)^k*A,by positivity,?_⟩
  intro V δ c B b u g lam Y hV hVc hVne hb hu hU hChart hY hp Γ hN
  have hS : UniqueDiffOn ℝ (Domain V) := uniqueDiffOn_univ.prod hV
  let Z := Domain V
  let d (x : ℝ × Q) := backgroundJet (b x.2) δ c x.1
  let J := chartInputFamily d u
  let p := circleFamily L J
  have hd := (familyJet hVne hb.jet).mono (le_max_left N 0)
  have hU' := (familyJet hVne hU).mono (le_max_left N 0)
  have hJ : JetBound (k+1) Z J M := inputFamily_jet hV hU' hd
  have hpJ : PeriodicFamily L V J :=
    inputFamily_periodic (fun t ht ↦ (hu t ht).1)
      (backgroundFamily_periodic (fun t ht ↦ (hb.slice t ht).1))
  have hP := circleFamily_bound hVc hV hJ hpJ
  have hMem (x : ℝ × Q) (hx : x ∈ Z) : p x ∈ K :=
    orbit_mem hV hb hu hU.smooth ((hJ.of_le_order (by omega : 1 ≤ k+1)).mono
      (le_add_of_nonneg_right zero_le_one)) hx
  have hSeg (x : ℝ × Q) (hx : x ∈ Z) (t : ℝ) (_ : t ∈ MotionTaylor.unitInterval) : p x + t • (0 : ℝ × Q → Path L InputJet) x ∈ K := by
    simpa only [Pi.zero_apply,smul_zero,add_zero] using hMem x hx
  have hZero : JetBound k Z (0 : (ℝ × Q) → Path L InputJet) 0 :=
    (JetBound.const (N := k) (S := Z) (0 : Path L InputJet)).mono (by simp)
  obtain ⟨hF,_,_,_⟩ := hComp (v := 0) (w := 0) (η := 0) (convex_univ.prod hVc) hS zero_le_one
    (hP.of_le_order (by omega)) hZero hSeg
  have hY' := circleFamily_bound hVc hV hY hp
  have h := jet_eval hF hY' hS
  refine h.congr ?_
  intro x hx
  have hr := recovered_slice (S := S) hb hrec hu hU.smooth hChart hx.2
  have hf := (hChart x.2 hx.2).graph_smooth
  let V₀ := toCircle L (Y · x.2)
  have he (s : ℝ) : V₀ (s : AddCircle L) = Y s x.2 :=
    toCircle_apply (slice_smooth hY.smooth hx.2).continuous (hp _ hx.2) s
  change chartForcing L (lam x.2) (b x.2) (Γ · x.2) (Y · x.2) x.1 =
    forcingOperatorAt S 0 (p x) (circleFamily L (uncurry Y) x)
  rw [show p x = _ from orbit_input hu hJ.smooth hpJ hx,
    show circleFamily L (uncurry Y) x = translateCircle x.1 V₀ from circleFamily_translate hY.smooth hp hx,
    forcingOperatorAt_translate S x.1 hr.loopDomain.1,zero_add,
    forcingOperatorAt_actual S (hb.slice x.2 hx.2).1 hf.1 hf.2 hr]
  congr 1
  funext s
  have hDot : ⟪Y s x.2,deriv (Γ · x.2) s⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hN _ hx.2 s)
  rw [he,real_inner_smul_right,hDot,mul_zero,zero_smul,sub_zero]

theorem frameFamilyForcing_bound {L m₀ : ℝ} {M : ℕ → ℝ} (k : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³}
      {f : ℝ × Q → ℝ²} {B a : ℝ}, UniqueDiffOn ℝ V → IsTubeFamily L k M m₀ V lam γ e₁ e₂ →
      JetBound k (Domain V) f B → PeriodicFamily L V f →
      let Y (s : ℝ) (t : Q) := a • frameField (e₁ · t) (e₂ · t) (fun s ↦ f (s,t)) s
      JetBound k (Domain V) (uncurry Y) (|a| * C * B) ∧ PeriodicFamily L V (uncurry Y) ∧
        ∀ t ∈ V, ∀ s, ⟪deriv (γ · t) s,Y s t⟫_ℝ = 0 ∧
          normalComponents (e₁ · t) (e₂ · t) s (Y s t) = a • f (s,t) := by
  let L₀ := lsmul ℝ ℝ (E := ℝ³)
  let C := 2 * ‖L₀‖ * (2:ℝ)^k * orderBound M k
  refine ⟨C,by dsimp [C]; positivity [orderBound_nonneg M k],?_⟩
  intro V lam γ e₁ e₂ f B a hV hTube hf hp Y
  have hS : UniqueDiffOn ℝ (Domain V) := uniqueDiffOn_univ.prod hV
  let e (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i
  have hProj (i : Fin 2) : ‖e i‖ ≤ 1 :=
    (e i).opNorm_le_bound zero_le_one fun x ↦ by
      change ‖x i‖ ≤ 1*‖x‖
      simpa only [one_mul] using (PiLp.norm_apply_le x i)
  have hFi (i : Fin 2) : JetBound k (Domain V) (fun v ↦ f v i) B :=
    ((hf.clm (e i) hS).mono (mul_le_of_le_one_left hf.nonneg (hProj i)))

  have hOrder {f : ℝ → Q → ℝ³} (hf : IsBoundedFamily k M V f) :
      JetBound k (Domain V) (uncurry f) (orderBound M k) :=
    jet_of_family (orderBound_nonneg M k)
      (finite_family_mono hf le_rfl (fun _ hi ↦ le_orderBound M hi))
  have H₁ := (hFi 0).bilinear L₀ (hOrder hTube.fst) hS
  have H₂ := (hFi 1).bilinear L₀ (hOrder hTube.snd) hS
  have H := scale_jet hS (H₁.add H₂ hS) a
  refine ⟨(H.mono (le_of_eq (by dsimp [C]; ring))),?_ ,?_⟩
  · intro t ht s
    have H₀ := hTube.periodic t ht
    have hf' : f (s+L,t) = f (s,t) := hp t ht s
    have h₁ : e₁ (s+L) t = e₁ s t := H₀.2.1 s
    have h₂ : e₂ (s+L) t = e₂ s t := H₀.2.2 s
    change Y (s+L) t = Y s t
    simp only [Y,frameField,hf',h₁,h₂]
  · intro t ht s
    have H₀ := hTube.framed t ht
    constructor
    · rw [← H₀.tangentB s]
      simp [Y,frameField,inner_add_right,real_inner_smul_right,real_inner_smul_left,
        H₀.inner_tangent_fst s,H₀.inner_tangent_snd s]
    · rw [show Y s t = a • (f (s,t) 0 • e₁ s t+f (s,t) 1 • e₂ s t) from rfl,
        normalComponents_smul,normalComponents_frame H₀]



set_option maxHeartbeats 1500000 in
/-- The normal projection of a chart forcing is stable under a change of state. -/
theorem slow_normal_family_increment {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N D : ℝ), 1 ≤ D → ∃ C ≥ 0,
      ∀ {K : Set Q} {δ c A B : ℝ} {b : Q → Background} {u h F : ℝ → Q → State} {g₀ g₁ θ₀ θ₁ : ℝ → Q → ℝ}
        {lam₀ lam₁ : Q → ℝ} {n : ℤ},
        UniqueDiffOn ℝ K → Convex ℝ K → K.Nonempty → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ → 0 ≤ A → A ≤ 1 → 0 ≤ B →
        |turnFrequency L n| ≤ D →
        IsBackgroundFamily L R 𝔞 δ c (k+1) N (K) b →
        IsGraphFamily L r (K) u → IsGraphFamily L r (K) (u+h) →
        IsBoundedFamily (k+9) (fun _ ↦ N) (K) u →
        IsBoundedFamily (k+9) (fun _ ↦ A) (K) h →
        IsChartFamily L ρ₁ (K) b u g₀ lam₀ → IsChartFamily L ρ₁ (K) b (u+h) g₁ lam₁ →
        (∀ t ∈ K, Periodic (F · t) L ∧ ∀ s, (F s t).2 = (F 0 t).2) →
        IsBoundedFamily (k+9) (fun _ ↦ B) (K) F →
        (∀ t ∈ K, (b t).IsChartVariation L (fun s ↦ (u s t).1) (g₀ · t)
          (fun s ↦ (F s t).1) (F 0 t).2 (θ₀ · t)) →
        (∀ t ∈ K, (b t).IsChartVariation L (fun s ↦ ((u+h) s t).1) (g₁ · t)
          (fun s ↦ (F s t).1) (F 0 t).2 (θ₁ · t)) →
        let G₀ := turnedGeometry L n b u g₀ lam₀
        let G₁ := turnedGeometry L n b (u+h) g₁ lam₁
        let W (θ : ℝ → Q → ℝ) (v : ℝ × Q) := (b v.2).variation (fun s ↦ (F s v.2).1) (θ · v.2) v.1
        let P (G : ℝ → Q → ℝ³ × ℝ³ × ℝ³) (v : ℝ × Q) (u : ℝ³) :=
          normalComponents (fun s ↦ (G s v.2).2.1) (fun s ↦ (G s v.2).2.2) v.1 u
        JetBound k (Domain K) (fun v ↦ P G₁ v (W θ₁ v)-P G₀ v (W θ₀ v)) (C*B*A) := by
  obtain ⟨rG,hrG,hrGρ,_,_,hG⟩ := chart_family (P := Q) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rW,hrW,_,hW⟩ := chart_variation_family (P := Q) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨min rG rW,lt_min hrG hrW,(min_le_left _ _).trans hrGρ,?_⟩
  intro k N D hD
  obtain ⟨Cγ,Hγ⟩ := hG k N
  obtain ⟨Cw,Hw⟩ := hW k N
  let M := max Cγ 0
  let Z := max Cw 0
  let C := rotationBound k D ℝ² * (3 * normalFactor k * M * Z)
  have hM : 0 ≤ M := le_max_right _ _
  have hZ : 0 ≤ Z := le_max_right _ _
  have hRot := rotationBound_nonneg k (zero_le_one.trans hD) ℝ²
  have hNorm := normalFactor_nonneg k
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro K δ c A B b u h F g₀ g₁ θ₀ θ₁ lam₀ lam₁ n hK hKc hKne hδ hc hA hA₁ hB hn hb hu hh huB hhB hg₀ hg₁ hF hFB
    hθ₀ hθ₁ G₀ G₁ W P
  have hS : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  obtain ⟨g,lam,hChart,_,hGeo,_,hInc⟩ := Hγ hδ hc hKc hK hb (graph_small_mono hu (min_le_left _ _)) huB
  have hSame (t : Q) (ht : t ∈ K) : ((g · t),lam t) = ((g₀ · t),lam₀ t) :=
    (chart_slice_unique h𝔾 hb ((min_le_left rG rW).trans hrGρ) hu huB.smooth ht).unique
      (hChart t ht) (hg₀ t ht)
  let Γ₀ := uncurry (chartGeometry L b u g₀ lam₀)
  let Γ₁ := uncurry (chartGeometry L b (u+h) g₁ lam₁)
  have hEq : EqOn Γ₀ (uncurry (chartGeometry L b u g lam)) (Domain K) := by
    intro x hx
    have hg : (g · x.2) = (g₀ · x.2) := congrArg Prod.fst (hSame x.2 hx.2)
    have hl : lam x.2 = lam₀ x.2 := congrArg Prod.snd (hSame x.2 hx.2)
    change chartGeometry L b u g₀ lam₀ x.1 x.2 = chartGeometry L b u g lam x.1 x.2
    unfold chartGeometry
    rw [hg,hl]
  have hΓ₀ : JetBound k (Domain K) Γ₀ M :=
    ((familyJet hKne hGeo).congr hEq).mono (le_max_left _ _)
  have hΓd : JetBound k (Domain K) (Γ₁-Γ₀) (M*A) := by
    have h := (hInc hA hA₁ (graph_small_mono hh (min_le_left _ _)) hhB hg₁).1
    refine ((familyJet hKne h).congr (fun x hx ↦ ?_)).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
    change Γ₁ x-Γ₀ x = Γ₁ x-chartGeometry L b u g lam x.1 x.2
    exact congrArg (fun z ↦ Γ₁ x-z) (hEq hx)
  obtain ⟨hW₀,hWd⟩ := Hw hδ hc hA hA₁ hB hKc hK hb
    (graph_small_mono hu (min_le_right _ _)) (graph_small_mono hh (min_le_right _ _))
    huB hhB hg₀ hg₁ hF hFB hθ₀ hθ₁
  have hW₀' : JetBound k (Domain K) (W θ₀) (Z*B) :=
    (familyJet hKne hW₀).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  have hWd' : JetBound k (Domain K) (W θ₁-W θ₀) (Z*B*A) :=
    (familyJet hKne hWd).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) hA)
  have H := normal_increment hS hA₁ hΓ₀ hΓd hW₀' hWd'
  have H' := family_normal_turn_bound (L := L) (f := fun s t ↦
    projectNormal (Γ₁ (s,t)) (W θ₁ (s,t))-projectNormal (Γ₀ (s,t)) (W θ₀ (s,t))) hK hD hn H
  refine (H'.congr (fun v hv ↦ ?_)).mono (le_of_eq (by dsimp [C]; ring))
  change normalComponents (fun s ↦ (G₁ s v.2).2.1) (fun s ↦ (G₁ s v.2).2.2) v.1 (W θ₁ v) -
    normalComponents (fun s ↦ (G₀ s v.2).2.1) (fun s ↦ (G₀ s v.2).2.2) v.1 (W θ₀ v) = _
  unfold G₀ G₁ turnedGeometry
  rw [normalComponents_turn,normalComponents_turn]
  exact (map_sub (normalTurn (turnFrequency L n*v.1))
    (projectNormal (Γ₁ v) (W θ₁ v)) (projectNormal (Γ₀ v) (W θ₀ v))).symm

theorem slow_chart_velocity_from {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {w : ℝ → ℝ} {T 𝔞 ε R₁ : ℝ} {b : ℝ → Background}
        {u F : ℝ → ℝ → State} {initial : ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < ε → ε < 1 →
      IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) b →
      SolvedStateFrom T |Real.log ε|⁻¹ (coreConstant w R₁) 𝔾 b initial u F →
      IsGraphFamily L r (Icc 0 T) u → IsChartFamily L ρ₁ (Icc 0 T) b u g lam →
      ∃ θ : ℝ → ℝ → ℝ, ∀ t ∈ Icc 0 T,
        (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧
        ∀ n s,
          let Γ := turnedGeometry L n b u g lam
          physicalDefect w L ε R₁ T n b u g lam (s,t) = -|Real.log ε| •
            normalComponents (fun x ↦ (Γ x t).2.1) (fun x ↦ (Γ x t).2.2) s
              ((b t).variation (fun x ↦ (F x t).1) (θ · t) s) := by
  obtain ⟨r,hr,hrρ,hV⟩ := chart_velocity h𝔾
  refine ⟨r,hr,hrρ,?_⟩
  intro w T 𝔞 ε R₁ b u F initial g lam hT hε hε₁ hb hU hGraph hChart
  obtain ⟨_,_,_,θ,hθ⟩ := hV (w := w) (R₁ := R₁) (T' := T) (α := 0)
    hT hε hε₁ zero_lt_one (one_mul T) hb hU.shape.smooth hGraph
    (by simpa only [one_mul] using hChart) contDiffOn_const
  have hb' : (fun t : ℝ ↦ b (1*t)) = b := by funext t; rw [one_mul]
  rw [hb'] at hθ
  refine ⟨θ,fun t ht ↦ ?_⟩
  have hF (s : ℝ) : chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w R₁) T 𝔾 b u g lam 0 s t =
      F s t := hU.defect g lam s t ht
  have ⟨hθ',hEq⟩ := hθ t ht
  simp only [one_mul,hF] at hθ' hEq
  refine ⟨hθ',fun n s ↦ ?_⟩
  let G := chartGeometry L b u g lam
  let γ := fun s ↦ (G s t).1
  let e₁ := fun s ↦ (G s t).2.1.1
  let e₂ := fun s ↦ (G s t).2.1.2
  have hg (x : ℝ³) : gradient ((0 : ℝ³ → ℝ → ℝ) · t) x = 0 := gradient_const x 0
  have he := hEq s
  change curveDefect w L (lam t) ε R₁ γ e₁ e₂
      (fun s ↦ (1:ℝ)⁻¹ • derivWithin (fun t ↦ (G s t).1) (Icc 0 T) t) s =
    -(2:ℝ) • normalComponents e₁ e₂ s (gradient ((0 : ℝ³ → ℝ → ℝ) · t) (γ s)) -
      |Real.log ε| • normalComponents e₁ e₂ s ((b t).variation (fun s ↦ (F s t).1) (θ · t) s) at he
  have hz : normalComponents e₁ e₂ s 0 = 0 := by
    ext i
    fin_cases i <;> simp [normalComponents]
  simp only [inv_one,one_smul,hg,hz,smul_zero,zero_sub] at he
  change curveDefect w L (lam t) ε R₁ γ (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2
      (fun s ↦ derivWithin (fun t ↦ (G s t).1) (Icc 0 T) t) s =
    -|Real.log ε| • normalComponents (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2 s _
  simp only [curveDefect_turn,he,normalComponents_turn,neg_smul,map_neg,map_smul]


/-- Tubular and physical normal defects agree on a fixed member of the family. -/
theorem tubeDefect_family_slice {w : ℝ → ℝ} {L ε R₁ T : ℝ} {V : Set Q}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) {b : ℝ → Background}
    {u : ℝ → ℝ × Q → State} {g : ℝ → ℝ × Q → ℝ} {lam : ℝ × Q → ℝ} {n : ℤ} :
    let Γ := turnedGeometry L n (fun v : ℝ × Q ↦ b v.1) u g lam
    let γ : ℝ → ℝ × Q → ℝ³ := fun s v ↦ (Γ s v).1
    let e₁ : ℝ → ℝ × Q → ℝ³ := fun s v ↦ (Γ s v).2.1
    let e₂ : ℝ → ℝ × Q → ℝ³ := fun s v ↦ (Γ s v).2.2
    ContDiffOn ℝ ∞ (uncurry γ) (Domain (Icc 0 T ×ˢ V)) →
    ∀ v ∈ Domain (Icc 0 T ×ˢ V), tubeDefect w L ε R₁ T V lam γ e₁ e₂ v =
      physicalDefect w L ε R₁ T n b (fun s t ↦ u s (t,v.2.2)) (fun s t ↦ g s (t,v.2.2))
        (fun t ↦ lam (t,v.2.2)) (v.1,v.2.1) := by
  intro Γ γ e₁ e₂ hγ v hv
  have hRate : (timeVelocity T V γ · v.2) =
      fun s ↦ derivWithin (fun t ↦ γ s (t,v.2.2)) (Icc 0 T) v.2.1 :=
    funext fun s ↦ (family_time_deriv_eq hT hV hγ s hv.2.1 hv.2.2).symm
  unfold tubeDefect slowDefect physicalDefect
  rw [hRate]
  rfl

/-- The drift forcing is normal on each slice and its tangential lift is a chart variation. -/
theorem prepare_family_normal_forcing {L 𝔞 δ c ε : ℝ} [Fact (0 < L)] {R : ℝ}
    {b : Q → Background} {u : ℝ → Q → State} {g : ℝ → Q → ℝ} {lam : Q → ℝ}
    {K : Set Q} {n : ℤ} {k : ℕ} {M : ℕ → ℝ} {m₀ B : ℝ} {f : ℝ × Q → ℝ²}
    (hb : IsBackgroundFamily L R 𝔞 δ c k B K b) :
    let Γ := turnedGeometry L n b u g lam
    let γ : ℝ → Q → ℝ³ := fun s t ↦ (Γ s t).1
    let e₁ : ℝ → Q → ℝ³ := fun s t ↦ (Γ s t).2.1
    let e₂ : ℝ → Q → ℝ³ := fun s t ↦ (Γ s t).2.2
    let Y (s : ℝ) (t : Q) := (-|Real.log ε|⁻¹) • frameField (e₁ · t) (e₂ · t) (fun s ↦ f (s,t)) s
    let F (s : ℝ) (t : Q) := chartForcing L (lam t) (b t) (γ · t) (Y · t) s
    IsTubeFamily L k M m₀ K lam γ e₁ e₂ →
    ContDiffOn ℝ ∞ (uncurry Y) (Domain K) → PeriodicFamily L K (uncurry Y) →
    (∀ t ∈ K, ∀ s, ⟪deriv (γ · t) s,Y s t⟫_ℝ = 0 ∧
      normalComponents (e₁ · t) (e₂ · t) s (Y s t) = -|Real.log ε|⁻¹ • f (s,t)) →
    (∀ t ∈ K, Periodic (F · t) L ∧ ∀ s, (F s t).2 = (F 0 t).2) ∧
      (∀ t ∈ K, ∀ s, 0 < |Real.log ε| →
        -|Real.log ε| • normalComponents (e₁ · t) (e₂ · t) s
          (constantSpeedLift L (lam t) (γ · t) (Y · t) s) = f (s,t)) ∧
      ∃ θ : ℝ → Q → ℝ, ∀ t ∈ K, (b t).IsChartVariation L (fun s ↦ (u s t).1)
        (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧
        ∀ s, (b t).variation (fun s ↦ (F s t).1) (θ · t) s = constantSpeedLift L (lam t) (γ · t) (Y · t) s := by
  intro Γ γ e₁ e₂ Y F hFrame hY hYp hN
  have hY₀ (t : Q) (ht : t ∈ K) : IsSmoothPeriodic L (Y · t) :=
    ⟨slice_smooth hY ht,hYp t ht⟩
  have hLift (t : Q) (ht : t ∈ K) :=
    chart_forcing_lift (hb.slice t ht).1 (hY₀ t ht) (hFrame.framed t ht)
      (hFrame.periodic t ht).1 (fun s ↦ (hN t ht s).1)
  refine ⟨fun t ht ↦ ⟨(hLift t ht).1.periodic,(hLift t ht).2.1⟩,?_ ,?_⟩
  · intro t ht s hlog
    rw [constantSpeedLift,normalComponents_add,ChartVelocityData.normal_tangent (hFrame.framed t ht),
      add_zero,(hN t ht s).2,smul_smul,neg_mul_neg,mul_inv_cancel₀ hlog.ne',one_smul]
  · exact ⟨fun s t ↦ ⟪constantSpeedLift L (lam t) (γ · t) (Y · t) s,deriv (b t).c s⟫_ℝ,
      fun t ht ↦ ⟨(hLift t ht).2.2.1,fun s ↦ congrFun (hLift t ht).2.2.2 s⟩⟩

/-- For an unforced solver family the genuine normal defect vanishes on the whole slab. -/
theorem seed_unforced_family_defect {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hR : 0 < R) :
    ∃ r > 0, ∀ {w : ℝ → ℝ} {T 𝔞 ε R₁ : ℝ} {b : ℝ → Background} {V : Set Q}
      {initial : ℝ → Q → State} {u : ℝ → ℝ × Q → State} {g : ℝ → ℝ × Q → ℝ}
      {lam : ℝ × Q → ℝ} {n : ℤ},
      0 < T → 0 < ε → ε < 1 → UniqueDiffOn ℝ V →
      IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) b →
      (∀ q ∈ V, SolvedStateFrom T |Real.log ε|⁻¹ (coreConstant w R₁) 𝔾 b (initial · q)
        (fun s t ↦ u s (t,q)) 0) →
      IsGraphFamily L r (Icc 0 T ×ˢ V) u → IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) (fun v ↦ b v.1) u g lam →
      let Γ := turnedGeometry L n (fun v : ℝ × Q ↦ b v.1) u g lam
      let γ (s : ℝ) (v : ℝ × Q) := (Γ s v).1
      let e₁ (s : ℝ) (v : ℝ × Q) := (Γ s v).2.1
      let e₂ (s : ℝ) (v : ℝ × Q) := (Γ s v).2.2
      ContDiffOn ℝ ∞ (uncurry γ) (Domain (Icc 0 T ×ˢ V)) →
      ∀ v ∈ Domain (Icc 0 T ×ˢ V), tubeDefect w L ε R₁ T V lam γ e₁ e₂ v = 0 := by
  obtain ⟨rV,hrV,_,hVelocity⟩ := slow_chart_velocity_from h𝔾
  obtain ⟨rU,hrU,_,hUnique⟩ := slow_variation_unique h𝔾 hR
  refine ⟨min rV rU,lt_min hrV hrU,?_⟩
  intro w T 𝔞 ε R₁ b V initial u g lam n hT hε hε₁ hV hb hU hGraph hChart Γ γ e₁ e₂ hγ v hv
  let q := v.2.2
  have hq : q ∈ V := hv.2.2
  let u' (s t : ℝ) := u s (t,q)
  let g' (s t : ℝ) := g s (t,q)
  let lam' (t : ℝ) := lam (t,q)
  have hu' := hU q hq
  have hG' : IsGraphFamily L (min rV rU) (Icc 0 T) u' := fun t ht ↦ hGraph (t,q) ⟨ht,hq⟩
  have hC' : IsChartFamily L ρ₁ (Icc 0 T) b u' g' lam' := fun t ht ↦ hChart (t,q) ⟨ht,hq⟩
  obtain ⟨θ,hθ⟩ := hVelocity hT hε hε₁ hb hu' (graph_small_mono hG' (min_le_left _ _)) hC'
  have hZero := unforced_defect_zero (fun t ht ↦ by simpa only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] using hθ t ht)
    (fun θ' hθ' ↦ hUnique (F := 0) hb.slice (graph_small_mono hG' (min_le_right _ _))
      hu'.shape.smooth hC' contDiffOn_const
      (fun t ht ↦ by simpa only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] using (hθ t ht).1) hθ')
  exact (tubeDefect_family_slice hT hV hγ v hv).trans (hZero n ⟨mem_univ _,hv.2.1⟩)

end GPFilament.SeedCurve

end
