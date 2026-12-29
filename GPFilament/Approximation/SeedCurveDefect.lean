/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveForcing
public import GPFilament.Approximation.SeedCurveGeometry
public import GPFilament.Approximation.SeedCurveInner
public import GPFilament.Approximation.SeedCurveSolve
import GPFilament.Approximation.ChartVariation
import GPFilament.Approximation.ChartVelocity
import GPFilament.Approximation.DefectIncrementBounds

/-! # The change of the curve defect under the seed forcing -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.SeedCurve

open CurveStep ChartForcing ChartMotion ModulationTime MotionTaylor PhaseKernel DefectIncrement
  RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

def physicalDefect (w : ℝ → ℝ) (L ε R₁ T : ℝ) (n : ℤ)
    (b : ℝ → Background) (u : ℝ → ℝ → State) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (v : ℝ × ℝ) : ℝ² :=
  let Γ := turnedGeometry L n b u g lam
  let γ (s : ℝ) := (Γ s v.2).1
  let e₁ (s : ℝ) := (Γ s v.2).2.1
  let e₂ (s : ℝ) := (Γ s v.2).2.2
  curveDefect w L (lam v.2) ε R₁ γ e₁ e₂
    (fun s ↦ derivWithin (fun t ↦ (Γ s t).1) (Icc 0 T) v.2) v.1

theorem slow_chart_velocity {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {w : ℝ → ℝ} {T 𝔞 ε R₁ : ℝ} {b : ℝ → Background}
        {u F : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < ε → ε < 1 →
      IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) b →
      SolvedState T |Real.log ε|⁻¹ (coreConstant w R₁) 𝔾 b u F →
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
  intro w T 𝔞 ε R₁ b u F g lam hT hε hε₁ hb hU hGraph hChart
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

theorem slow_variation_unique {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hR : 0 < R) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {K : Set ℝ} {a δ c : ℝ} {b : ℝ → Background} {u F : ℝ → ℝ → State}
      {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {θ θ' : ℝ → ℝ → ℝ},
      (∀ t ∈ K, (b t).IsSmooth L a ∧ (b t).IsBounded L R δ c) → IsGraphFamily L r K u →
      ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ K) → IsChartFamily L ρ₁ K b u g lam →
      ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) →
      (∀ t ∈ K, (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t)
        (fun s ↦ (F s t).1) (F 0 t).2 (θ · t)) →
      (∀ t ∈ K, (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t)
        (fun s ↦ (F s t).1) (F 0 t).2 (θ' · t)) →
      ∀ t ∈ K, (θ · t) = (θ' · t) := by
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,_,hrec⟩ := Coordinate.exists_recoveredGraph S h𝔾 hR hσ
  refine ⟨r,hr,hrρ,?_⟩
  intro K a δ c b u F g lam θ θ' hb hu huS hChart hF hθ hθ' t ht
  have hs := state_small huS (fun v hv ↦ (hu v hv).2.2) 1 (by norm_num) ht
  have H := hrec (hb t ht).1 (hb t ht).2 (hChart t ht)
    (fun s i hi ↦ by simpa only [one_smul] using hs.1 s i hi) (by simpa only [one_mul] using hs.2)
  exact ChartVariation.variation_unique (hb t ht).1 (hb t ht).2 H.framed.framed.smooth H.near
    (contDiff_fst.comp (slice_smooth hF ht)) (hθ t ht) (hθ' t ht)

theorem frameForcing_bound {L T m₀ : ℝ} {M : ℕ → ℝ} (k : ℕ) :
    ∃ C ≥ 0, ∀ {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
      {f : ℝ × ℝ → ℝ²} {B a : ℝ}, 0 < T → IsTubeFamily L k M m₀ (Icc 0 T) lam γ e₁ e₂ →
      JetBound k (Slab T) f B → PeriodicFamily L (Icc 0 T) f →
      let Y (s t : ℝ) := a • frameField (e₁ · t) (e₂ · t) (fun s ↦ f (s,t)) s
      JetBound k (Slab T) (uncurry Y) (|a| * C * B) ∧ PeriodicFamily L (Icc 0 T) (uncurry Y) ∧
        ∀ t ∈ Icc 0 T, ∀ s, ⟪deriv (γ · t) s,Y s t⟫_ℝ = 0 ∧
          normalComponents (e₁ · t) (e₂ · t) s (Y s t) = a • f (s,t) := by
  let L₀ := lsmul ℝ ℝ (E := ℝ³)
  let C := 2 * ‖L₀‖ * (2:ℝ)^k * orderBound M k
  refine ⟨C,by dsimp [C]; positivity [orderBound_nonneg M k],?_⟩
  intro lam γ e₁ e₂ f B a hT hTube hf hp Y
  have hS := unique hT
  let e (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i
  have hProj (i : Fin 2) : ‖e i‖ ≤ 1 :=
    (e i).opNorm_le_bound zero_le_one fun x ↦ by
      change ‖x i‖ ≤ 1*‖x‖
      simpa only [one_mul] using (PiLp.norm_apply_le x i)
  have hFi (i : Fin 2) : JetBound k (Slab T) (fun v ↦ f v i) B :=
    ((hf.clm (e i) hS).mono (mul_le_of_le_one_left hf.nonneg (hProj i)))
  have H₁ := (hFi 0).bilinear L₀ (family_orderBound hTube.fst) hS
  have H₂ := (hFi 1).bilinear L₀ (family_orderBound hTube.snd) hS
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
theorem slow_normal_increment {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N D : ℝ), 1 ≤ D → ∃ C ≥ 0,
      ∀ {T δ c A B : ℝ} {b : ℝ → Background} {u h F : ℝ → ℝ → State} {g₀ g₁ θ₀ θ₁ : ℝ → ℝ → ℝ}
        {lam₀ lam₁ : ℝ → ℝ} {n : ℤ},
        0 < T → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ → 0 ≤ A → A ≤ 1 → 0 ≤ B →
        |turnFrequency L n| ≤ D →
        IsBackgroundFamily L R 𝔞 δ c (k+1) N (Icc 0 T) b →
        IsGraphFamily L r (Icc 0 T) u → IsGraphFamily L r (Icc 0 T) (u+h) →
        IsBoundedFamily (k+9) (fun _ ↦ N) (Icc 0 T) u →
        IsBoundedFamily (k+9) (fun _ ↦ A) (Icc 0 T) h →
        IsChartFamily L ρ₁ (Icc 0 T) b u g₀ lam₀ → IsChartFamily L ρ₁ (Icc 0 T) b (u+h) g₁ lam₁ →
        (∀ t ∈ Icc 0 T, Periodic (F · t) L ∧ ∀ s, (F s t).2 = (F 0 t).2) →
        IsBoundedFamily (k+9) (fun _ ↦ B) (Icc 0 T) F →
        (∀ t ∈ Icc 0 T, (b t).IsChartVariation L (fun s ↦ (u s t).1) (g₀ · t)
          (fun s ↦ (F s t).1) (F 0 t).2 (θ₀ · t)) →
        (∀ t ∈ Icc 0 T, (b t).IsChartVariation L (fun s ↦ ((u+h) s t).1) (g₁ · t)
          (fun s ↦ (F s t).1) (F 0 t).2 (θ₁ · t)) →
        let G₀ := turnedGeometry L n b u g₀ lam₀
        let G₁ := turnedGeometry L n b (u+h) g₁ lam₁
        let W (θ : ℝ → ℝ → ℝ) (v : ℝ × ℝ) := (b v.2).variation (fun s ↦ (F s v.2).1) (θ · v.2) v.1
        let P (G : ℝ → ℝ → ℝ³ × ℝ³ × ℝ³) (v : ℝ × ℝ) (u : ℝ³) :=
          normalComponents (fun s ↦ (G s v.2).2.1) (fun s ↦ (G s v.2).2.2) v.1 u
        JetBound k (Slab T) (fun v ↦ P G₁ v (W θ₁ v)-P G₀ v (W θ₀ v)) (C*B*A) := by
  obtain ⟨rG,hrG,hrGρ,_,_,hG⟩ := chart_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rW,hrW,_,hW⟩ := chart_variation_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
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
  intro T δ c A B b u h F g₀ g₁ θ₀ θ₁ lam₀ lam₁ n hT hδ hc hA hA₁ hB hn hb hu hh huB hhB hg₀ hg₁ hF hFB
    hθ₀ hθ₁ G₀ G₁ W P
  let K := Icc (0:ℝ) T
  have hK := uniqueDiffOn_Icc hT
  have hKc : Convex ℝ K := convex_Icc _ _
  have hS := unique hT
  have hKne : K.Nonempty := ⟨0,le_rfl,hT.le⟩
  obtain ⟨g,lam,hChart,_,hGeo,_,hInc⟩ := Hγ hδ hc hKc hK hb (graph_small_mono hu (min_le_left _ _)) huB
  have hSame (t : ℝ) (ht : t ∈ K) : ((g · t),lam t) = ((g₀ · t),lam₀ t) :=
    (chart_slice_unique h𝔾 hb ((min_le_left rG rW).trans hrGρ) hu huB.smooth ht).unique
      (hChart t ht) (hg₀ t ht)
  let Γ₀ := uncurry (chartGeometry L b u g₀ lam₀)
  let Γ₁ := uncurry (chartGeometry L b (u+h) g₁ lam₁)
  have hEq : EqOn Γ₀ (uncurry (chartGeometry L b u g lam)) (Slab T) := by
    intro x hx
    have hg : (g · x.2) = (g₀ · x.2) := congrArg Prod.fst (hSame x.2 hx.2)
    have hl : lam x.2 = lam₀ x.2 := congrArg Prod.snd (hSame x.2 hx.2)
    change chartGeometry L b u g₀ lam₀ x.1 x.2 = chartGeometry L b u g lam x.1 x.2
    unfold chartGeometry
    rw [hg,hl]
  have hΓ₀ : JetBound k (Slab T) Γ₀ M :=
    ((familyJet hKne hGeo).congr hEq).mono (le_max_left _ _)
  have hΓd : JetBound k (Slab T) (Γ₁-Γ₀) (M*A) := by
    have h := (hInc hA hA₁ (graph_small_mono hh (min_le_left _ _)) hhB hg₁).1
    refine ((familyJet hKne h).congr (fun x hx ↦ ?_)).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
    change Γ₁ x-Γ₀ x = Γ₁ x-chartGeometry L b u g lam x.1 x.2
    exact congrArg (fun z ↦ Γ₁ x-z) (hEq hx)
  obtain ⟨hW₀,hWd⟩ := Hw hδ hc hA hA₁ hB hKc hK hb
    (graph_small_mono hu (min_le_right _ _)) (graph_small_mono hh (min_le_right _ _))
    huB hhB hg₀ hg₁ hF hFB hθ₀ hθ₁
  have hW₀' : JetBound k (Slab T) (W θ₀) (Z*B) :=
    (familyJet hKne hW₀).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  have hWd' : JetBound k (Slab T) (W θ₁-W θ₀) (Z*B*A) :=
    (familyJet hKne hWd).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) hA)
  have H := normal_increment hS hA₁ hΓ₀ hΓd hW₀' hWd'
  have H' := normal_turn_bound (f := fun s t ↦
    projectNormal (Γ₁ (s,t)) (W θ₁ (s,t))-projectNormal (Γ₀ (s,t)) (W θ₀ (s,t))) hT hD hn H
  refine (H'.congr (fun v hv ↦ ?_)).mono (le_of_eq (by dsimp [C]; ring))
  change normalComponents (fun s ↦ (G₁ s v.2).2.1) (fun s ↦ (G₁ s v.2).2.2) v.1 (W θ₁ v) -
    normalComponents (fun s ↦ (G₀ s v.2).2.1) (fun s ↦ (G₀ s v.2).2.2) v.1 (W θ₀ v) = _
  unfold G₀ G₁ turnedGeometry
  rw [normalComponents_turn,normalComponents_turn]
  exact (map_sub (normalTurn (turnFrequency L n*v.1))
    (projectNormal (Γ₁ v) (W θ₁ v)) (projectNormal (Γ₀ v) (W θ₀ v))).symm

end GPFilament.SeedCurve
