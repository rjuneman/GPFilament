/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveInner
public import GPFilament.Approximation.SeedCurveBatch
public import GPFilament.Approximation.SeedCurveCancel
public import GPFilament.Approximation.SeedCurveFamilyForcing

/-! # The unforced tube residual and its translation moments -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open InnerField WaveResidual TubeOperator ProfileUpdate PhaseKernel SymbolCalculus MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Every residual bound uses the same unforced profile and the same sampled operator. -/
theorem seed_unforced_family_inner {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ ρ₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) (M C₀ : ℕ → ℝ) :
    ∃ d > 0, ∃ (C : ℕ → ℝ) (p : ℕ → ℕ), (∀ n, 0 < C n) ∧
      ∀ {ε R R₁ T G : ℝ} {V : Set P} {lam : ℝ × P → ℝ}
        {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ},
        0 < T → Convex ℝ V → UniqueDiffOn ℝ V → ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ →
        ε*R₁ ≤ d → IsStageScale G ε R (Icc 0 T ×ˢ V) →
        (∀ k, IsTubeFamily L k M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂ ∧
          IsPhaseBounded L ρ₀ k (C₀ k) (Icc 0 T ×ˢ V) lam γ e₁ e₂ Φ β ∧
          ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
            IsBoundedFamily k M (Icc 0 T ×ˢ V) (timeVelocity T V f)) →
        IsRelativePhase L ρ₀ (Icc 0 T ×ˢ V) γ e₁ e₂ Φ β →
        (∀ v ∈ uSet (Icc 0 T ×ˢ V), tubeDefect w L ε R₁ T V lam γ e₁ e₂ v = 0) →
        let K := Icc 0 T ×ˢ V
        let κ := innerExponent w ε R Φ β
        let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
        let op := coefficients ε 1 (sample 1 K γ e₁ e₂)
        let E := stageResidual w op K κ Ξ
        IsCurveOperator ε 1 R T V γ e₁ e₂ op ∧
        Smooth K (ball 0 R) E ∧ EllipticBatch.PeriodicOn K (ball 0 R) L E ∧
        ∀ n, IsFieldSymbol w n (C n*G^p n*ε^2) (-2) 0 (uSet K) R E := by
  obtain ⟨d,hd,_,hInner⟩ := slow_inner_data (P := P) hw hL hm₀ hρ₀ M C₀
  choose k p C hk hC hI using hInner
  refine ⟨d,hd,C,p,hC,?_⟩
  intro ε R R₁ T G V lam γ e₁ e₂ Φ β hT hVc hV hε₁ hl hRR₁ hRadius hs hTube hΦ hZero K κ Ξ op E
  have H (n : ℕ) := hI n hT hVc hV hε₁ hl hRR₁ hRadius hs
    (hTube (k n)).1 (hTube (k n)).2.2 hΦ (fun i _ ↦ (hTube i).2.1)
  have hErr (n : ℕ) : IsFieldSymbol w n (C n*G^p n*ε^2) (-2) 0 (uSet K) R E := by
    obtain ⟨op',rfl,_,_,_,_,_,hErr⟩ := H n
    exact residual_of_zero_defect (by linarith [hs.scales.2.2.2.1]) hZero hErr
  obtain ⟨op',rfl,hOp,_,_,hBg,hPer,_⟩ := H 0
  let d₀ : ProfileUpdate.Input := ⟨ℝ × P,K,G,ε,R,1,op,κ,Ξ,0,hs,zero_le_one⟩
  refine ⟨hOp,EllipticBatch.smooth_full (d := d₀) (f := E) hw (hErr 0),?_,hErr⟩
  exact EllipticBatch.periodic_stage hw hBg.smooth (background_smooth hw hBg) hPer

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem seed_family_drift_periodic {w : ℝ → ℝ} {K : Set (ℝ × P)} {ε R L : ℝ}
    (hR : 0 < R) {E : Family (ℝ × P)}
    (hPer : EllipticBatch.PeriodicOn K (ball 0 R) L E) :
    MotionTaylor.PeriodicFamily L K (fun v ↦ cancelDrift w ε R (E v)) := by
  intro t ht s
  have H (i : Fin 2) : cutoffMoment w R (E (s+L,t)) i = cutoffMoment w R (E (s,t)) i :=
    cutoffMoment_congr hR (fun y hy ↦ hPer (x := ((s,t),y)) ⟨⟨mem_univ _,ht⟩,hy⟩) i
  simp only [cancelDrift,H]

/-- Uniform forcing bounds, including the higher orders needed by the slow family solver. -/
theorem seed_family_moment_forcing {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L R ρ ρ₁ 𝔞 : ℝ} [Fact (0 < L)] (hR : 0 < R)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {m₀ : ℝ} :
    ∃ r > 0, ∀ (M N C : ℕ → ℝ) (p : ℕ → ℕ), (∀ j, 0 ≤ C j) →
      ∃ (B : ℕ → ℝ) (D : ℝ), (∀ j, 0 < B j) ∧ 0 ≤ D ∧
      ∀ {K : Set (ℝ × P)} {b : ℝ × P → Background}
        {u : ℝ → ℝ × P → State} {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ}
        {Rₜ ε G δ c : ℝ} {n : ℤ} {E : Family (ℝ × P)},
        K.Nonempty → Convex ℝ K → UniqueDiffOn ℝ K → 1 ≤ |Real.log ε| →
        IsStageScale G ε Rₜ K →
        (∀ j, IsBackgroundFamily L R 𝔞 δ c (j+1) (N j) K b) →
        IsGraphFamily L r K u → (∀ j, IsBoundedFamily (j+9) (fun _ ↦ N j) K u) →
        IsChartFamily L ρ₁ K b u g lam →
        let Γ := turnedGeometry L n b u g lam
        let γ (s : ℝ) (t : ℝ × P) := (Γ s t).1
        let e₁ (s : ℝ) (t : ℝ × P) := (Γ s t).2.1
        let e₂ (s : ℝ) (t : ℝ × P) := (Γ s t).2.2
        (∀ j, IsTubeFamily L j M m₀ K lam γ e₁ e₂) →
        Smooth K (ball 0 Rₜ) E → EllipticBatch.PeriodicOn K (ball 0 Rₜ) L E →
        (∀ j, IsFieldSymbol w j (C j*G^p j*ε^2) (-2) 0 (uSet K) Rₜ E) →
        let d (v : ℝ × (ℝ × P)) := cancelDrift w ε Rₜ (E v)
        let Y (s : ℝ) (t : ℝ × P) := (-|Real.log ε|⁻¹) • frameField (e₁ · t) (e₂ · t) (fun s ↦ d (s,t)) s
        let F (s : ℝ) (t : ℝ × P) := chartForcing L (lam t) (b t) (γ · t) (Y · t) s
        (∀ t ∈ K, Periodic (F · t) L ∧ ∀ s, (F s t).2 = (F 0 t).2) ∧
        (∀ j, JetBound j (uSet K) d (D*(C j*G^p j*ε^2)/ε) ∧
          IsBoundedFamily j (fun _ ↦ B j*G^p j*ε) K F) ∧
        (∀ t ∈ K, ∀ s, -|Real.log ε| • normalComponents (e₁ · t) (e₂ · t) s
          (constantSpeedLift L (lam t) (γ · t) (Y · t) s) = d (s,t)) ∧
        ∃ θ : ℝ → ℝ × P → ℝ, ∀ t ∈ K, (b t).IsChartVariation L (fun s ↦ (u s t).1)
          (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧
          ∀ s, (b t).variation (fun s ↦ (F s t).1) (θ · t) s = constantSpeedLift L (lam t) (γ · t) (Y · t) s := by
  obtain ⟨r,hr,_,hF⟩ := chart_normal_family_forcing_bound (Q := ℝ × P) (𝔞 := 𝔞) hR h𝔾
  refine ⟨r,hr,?_⟩
  intro M N C p hC
  choose A hA hForce using fun j ↦ hF j (N j)
  choose H hH hFrame using fun j ↦ frameFamilyForcing_bound (Q := ℝ × P) (L := L) (m₀ := m₀) (M := M) j
  obtain ⟨D,hD,hDrift⟩ := cancelDrift_bound (Q := ℝ × (ℝ × P)) hw
  let B (j : ℕ) := 1 + A j * H j * D * C j
  have hB (j : ℕ) : 0 < B j := by dsimp [B]; positivity [hA j,hH j,hC j]
  refine ⟨B,D,hB,hD,?_⟩
  intro K b u g lam Rₜ ε G δ c n E hKn hKc hK hlog hs hb hu hU hChart Γ γ e₁ e₂ hTube hEs hEp hE d Y F
  have hG := hs.scales.1
  have hε := hs.scales.2.1
  have hRₜ := hs.scales.2.2.2.1
  have hD' (j : ℕ) : JetBound j (uSet K) d (D*(C j*G^p j*ε^2)/ε) :=
    hDrift (convex_univ.prod hKc) (uniqueDiffOn_univ.prod hK) hRₜ hε (by positivity [hC j]) hEs (hE j)
  have hdp := seed_family_drift_periodic (w := w) (ε := ε) (by linarith : 0 < Rₜ) hEp
  have hY (j : ℕ) := hFrame j (a := -|Real.log ε|⁻¹) hK (hTube j) (hD' j) hdp
  have hAbs : |(-|Real.log ε|⁻¹)| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
    exact inv_le_one_of_one_le₀ hlog
  obtain ⟨hFp,hNormal,hLift⟩ := prepare_family_normal_forcing (n := n) (ε := ε) (hb 0)
    (hTube 1) (hY 0).1.smooth (hY 0).2.1 (hY 0).2.2
  refine ⟨hFp,fun j ↦ ⟨hD' j,?_⟩,
    fun t ht s ↦ hNormal t ht s (zero_lt_one.trans_le hlog),hLift⟩
  have hFj := hForce j hK hKc hKn (hb j) hu (hU j) hChart (hY j).1 (hY j).2.1
    (fun t ht s ↦ ((hY j).2.2 t ht s).1)
  apply ModulationTime.family_of_jet
  refine hFj.mono ?_
  calc
    _ ≤ A j * (1 * H j * (D*(C j*G^p j*ε^2)/ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAbs (hH j)) (hD' j).nonneg) (hA j)
    _ = (A j * H j * D * C j) * G^p j * ε := by field_simp [hε.ne']
    _ ≤ B j * G^p j * ε := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith)
        (pow_nonneg (zero_le_one.trans hG) _)) hε.le

end GPFilament.SeedCurve

end
