/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
import GPFilament.Approximation.CurveStepTransport
import GPFilament.Approximation.CurveStepUpdate
import GPFilament.Inner.RelativePhase
import GPFilament.Phase.IntegratedRest

/-! # The change of the curve and its defect in one step of the iteration -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open CurveStep ModulationTime MotionTaylor PhaseKernel RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A7 (Lemma 6.4), first part of one step: the new curve. The states with the parameter `σ ∈ [0, A]` join the old curve to the new one. The defect of the curve equation changes by minus twice the
gradient of the new phase on the old curve, up to terms of size `ε A`. -/
theorem curve_step {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∀ m : ℕ, ∃ (m' p : ℕ) (C : ℝ), ∀ {S : StageSetting} {G A : ℝ} {X : StageData},
      IsStageSetting L T₀ r₀ ρ₁ N b m' G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ (X' : StageData) (gₛ : ℝ → ℝ × (Unit × ℝ) → ℝ) (lamₛ : ℝ × (Unit × ℝ) → ℝ) (Φ : ℝ → ℝ × (Unit × ℝ) → ℝ² → ℝ) (β : ℝ → ℝ × (Unit × ℝ) → ℝ),
        IsStageBase w L r₀ ρ₁ 𝔾 b S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧ X'.Θ = X.Θ ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T) (X'.z - X.z) ∧ IsBoundedFamily m (fun _ ↦ C * S.c * A) (Icc 0 S.T) (fun s ↦ derivWithin ((X'.z - X.z) s) (Icc 0 S.T)) ∧
        let K : Set (ℝ × (Unit × ℝ)) := Icc 0 S.T ×ˢ (univ ×ˢ Icc 0 A)
        let 𝒢 := turnedGeometry L S.n (fun v : ℝ × (Unit × ℝ) ↦ b (S.c * v.1)) (fun s v ↦ X.z s v.1 + (v.2.2 / A) • (X'.z s v.1 - X.z s v.1)) gₛ lamₛ
        let γ : ℝ → ℝ × (Unit × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).1
        let e₁ : ℝ → ℝ × (Unit × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).2.1
        let e₂ : ℝ → ℝ × (Unit × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).2.2
        let f : ℝ → ℝ × (Unit × ℝ) → ℝ² := fun s v ↦ curveDefect w L (lamₛ v) S.ε (S.δ / S.ε) (γ · v) (e₁ · v) (e₂ · v) (fun s ↦ S.c⁻¹ • fderivWithin ℝ (γ s) K v (1, 0)) s
        (∀ τ ∈ Icc 0 S.T, (lamₛ (τ, ((), 0)) = X.lam τ ∧ lamₛ (τ, ((), A)) = X'.lam τ) ∧ ∀ s, 𝒢 s (τ, ((), 0)) = stageGeometry L b S X s τ ∧ 𝒢 s (τ, ((), A)) = stageGeometry L b S X' s τ) ∧
        IsTubeFamily L m M m₀ K lamₛ γ e₁ e₂ ∧ (∀ h ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × (Unit × ℝ) → ℝ³)), IsBoundedFamily m M K fun s v ↦ S.c⁻¹ • fderivWithin ℝ (h s) K v (1, 0)) ∧
        IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β ∧ (∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) K lamₛ γ e₁ e₂ Φ β) ∧
        IsBoundedFamily m (fun _ ↦ C * G ^ p * S.ε * A) (Icc 0 S.T) fun s τ ↦ f s (τ, ((), A)) - f s (τ, ((), 0)) +
          (2 : ℝ) • normalComponents (e₁ · (τ, ((), 0))) (e₂ · (τ, ((), 0))) s (gradient (X.a · τ) (γ s (τ, ((), 0)))) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rU,hrU,hU⟩ := build_stage hT₀ h𝔾 hb hc₀
  obtain ⟨rC,hrC,m₀,hm₀,hChart⟩ := interpolate_chart hT₀ h𝔾 hb hc₀
  refine ⟨min rU rC,lt_min hrU hrC,?_⟩
  intro r₀ hr₀ N
  obtain ⟨l,J,hJ,hBuild⟩ := hU r₀ ⟨hr₀.1,hr₀.2.trans (min_le_left _ _)⟩ N
  obtain ⟨M₁,hM₁,hFamily⟩ := hChart N J hJ
  obtain ⟨ρₘ,hρₘ,M₂,C₁,hPhase⟩ := relative_phase (P := Parameter) hL hm₀ M₁
  let D := max 1 (M₁ 1 + M₂ 1)
  let M (k : ℕ) := max (M₂ k) (max (M₁ k) (rotationBound k D ℝ³ * orderBound M₁ k))
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨m₀,hm₀,M,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀C₁ m
  let n := m+18
  let m' := max n ((Finset.range (n+1)).sup l)
  have hn : n ≤ m' := le_max_left _ _
  have hl (k : ℕ) (hk : k ≤ n) : l k ≤ m' :=
    (Finset.le_sup (f := l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  obtain ⟨Q,hQ,E,hE,hStep⟩ := hBuild m n le_rfl
  let C := max Q (max (J m) (rotationBound m D ℝ² * E))
  have hC₀ : Q ≤ C := le_max_left _ _
  have hC₁ : J m ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : rotationBound m D ℝ² * E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m',2,C,?_⟩
  intro S G A X hS hs hA hA' hX
  rcases hX.wave.2.2 with ⟨B,β₀,hB,hB',hBA,hβ₀,hβ₀',hβB,hβ,ha⟩
  obtain ⟨g,X',hZ,hα,hβ',hΘ,hBase,hg,hDef⟩ := hStep hn hl hC₀ hS hs hA hA'
    hX.toIsStageBase ha.smooth.1 ha.smooth.2 ha.value
  have hT := hS.scale.2.2.1
  obtain ⟨gs,ls,hTube,hγR,h₁R,h₂R,hEnd₀,hEnd₁⟩ := hFamily
    (hr₀.2.trans (min_le_right _ _)) (show (m+7)+10 ≤ n by omega) hA hA' (setting_mono hS hn)
    (base_mono hX.toIsStageBase hn) (base_mono hBase (Nat.zero_le _)) hZ hg
  let Γ := chartGeometry L (fun v : Parameter ↦ b (S.c*v.1)) (interpolate A X.z g) gs ls
  let γ (s : ℝ) (v : Parameter) := (Γ s v).1
  let u₁ (s : ℝ) (v : Parameter) := (Γ s v).2.1.1
  let u₂ (s : ℝ) (v : Parameter) := (Γ s v).2.1.2
  let K := params S.T A
  have hKne : K.Nonempty := ⟨0,params_origin hT.le hA.le⟩
  have hKu := params_unique hT hA
  obtain ⟨k,Φ,β,hΦ,hΦB⟩ := hPhase hKne (params_convex S.T A) hKu
    (IsTubeFamily.of_le hTube (by omega : 7 ≤ m+7))
  have hTurn₀ := hΦB 0 (IsTubeFamily.of_le hTube (by omega : 0+7 ≤ m+7))
  have hTurn := hΦB m hTube
  have hPhase₀ := phase_restrict hΦ hTurn₀.2 hρ₀.2 (hC₀C₁ 0)
  have hPhaseₘ (j : ℕ) (hj : j ≤ m) :=
    (phase_restrict hΦ (hΦB j (IsTubeFamily.of_le hTube (by omega : j+7 ≤ m+7))).2 hρ₀.2 (hC₀C₁ j)).2
  let f₁ (s : ℝ) (v : Parameter) := (turnFrame L k (u₁ · v) (u₂ · v)).1 s
  let f₂ (s : ℝ) (v : Parameter) := (turnFrame L k (u₁ · v) (u₂ · v)).2 s
  have hkB : |turnFrequency L k| ≤ D :=
    (turn_bound_of_families hKu hKne (IsTubeFamily.of_le hTube (by omega : 1 ≤ m+7))
      (IsTubeFamily.of_le hTurn.1 (by omega : 1 ≤ m+7))).trans (le_max_right _ _)
  obtain ⟨Φ₀,βₐ,hΦ₀,_⟩ := hX.tube
  have hOld := phase_congr_zero
    (lam' := ls ∘ endpoint 0) (γ' := fun s t ↦ γ s (endpoint 0 t))
    (e₁' := fun s t ↦ (turnFrame L S.n (u₁ · (endpoint 0 t)) (u₂ · (endpoint 0 t))).1 s)
    (e₂' := fun s t ↦ (turnFrame L S.n (u₁ · (endpoint 0 t)) (u₂ · (endpoint 0 t))).2 s)
    (fun t ht ↦ by
      refine ⟨(hEnd₀ t ht).1,?_,?_,?_⟩ <;> funext s
      · exact congrArg Prod.fst ((hEnd₀ t ht).2 s)
      · exact congrArg (fun V : ℝ³ × ℝ³ × ℝ³ ↦ V.2.1) (turned_endpoint t (hEnd₀ t ht).2 s)
      · exact congrArg (fun V : ℝ³ × ℝ³ × ℝ³ ↦ V.2.2) (turned_endpoint t (hEnd₀ t ht).2 s))
    hΦ₀.1 (hΦ₀.2 0 (Nat.zero_le _))
  have hk : k = S.n := endpoint_turn_unique hL hT hA hρ₀.1 hm₀
    (IsTubeFamily.of_le hTube (by omega : 7 ≤ m+7)) hPhase₀.1 hPhase₀.2 hOld.1 hOld.2
  subst k
  let F := turnGeometry L S.n Γ
  have hM₂ (i : ℕ) : M₂ i ≤ M i := le_max_left _ _
  have hMγ (i : ℕ) : M₁ i ≤ M i := (le_max_left _ _).trans (le_max_right _ _)
  have hMR (i : ℕ) : rotationBound i D ℝ³ * orderBound M₁ i ≤ M i :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hTube' : IsTubeFamily L m M m₀ K ls γ f₁ f₂ :=
    ⟨hTurn.1.framed,hTurn.1.periodic,hTurn.1.chord,
      finite_family_mono hTurn.1.curve (by omega : m ≤ m+7) (fun i _ ↦ hM₂ i),
      finite_family_mono hTurn.1.fst (by omega : m ≤ m+7) (fun i _ ↦ hM₂ i),
      finite_family_mono hTurn.1.snd (by omega : m ≤ m+7) (fun i _ ↦ hM₂ i)⟩
  have hRates := turned_rate_bounds hT hA hD hkB hTube.fst.smooth hTube.snd.smooth h₁R h₂R
  have hRate : ∀ h ∈ ({γ,f₁,f₂} : Set (ℝ → Parameter → ℝ³)), IsBoundedFamily m M K
      (timeRate S.T A S.c h) := by
    intro h hh
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hh : h = γ ∨ h = f₁ ∨ h = f₂)
      with rfl | rfl | rfl
    · exact finite_family_mono hγR (by omega : m ≤ m+7) (fun i _ ↦ hMγ i)
    · exact finite_family_mono hRates.1 (by omega : m ≤ m+7) (fun i _ ↦ hMR i)
    · exact finite_family_mono hRates.2 (by omega : m ≤ m+7) (fun i _ ↦ hMR i)
  have hgEq : X'.z-X.z = g := by rw [hZ]; exact add_sub_cancel_left _ _
  have hG := (hg m (by omega)).1.mono (mul_le_mul_of_nonneg_right hC₁ hA.le)
  have hRc : 0 ≤ S.c := (curve_scales hS).1.le
  have hGR := (hg m (by omega)).2.mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hRc) hA.le)
  have hDef' := normal_turn_bound hT hD hkB hDef
  have hBig : rotationBound m D ℝ² * (E*G^2*S.ε*A) ≤ C*G^2*S.ε*A := by
    calc
      _ = (rotationBound m D ℝ²*E)*G^2*S.ε*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)) hS.scale.1.le) hA.le
  have hDef'' := (hDef'.mono hBig).congr (fun p hp ↦ turned_defect_change hT hA hTube.curve.smooth
    hEnd₀ hEnd₁ p.1 hp.2)
  have hEnd : ∀ t ∈ Icc 0 S.T, (ls (endpoint 0 t) = X.lam t ∧ ls (endpoint A t) = X'.lam t) ∧
      ∀ s, F s (endpoint 0 t) = stageGeometry L b S X s t ∧ F s (endpoint A t) = stageGeometry L b S X' s t :=
    fun t ht ↦ ⟨⟨(hEnd₀ t ht).1,(hEnd₁ t ht).1⟩,fun s ↦
      ⟨turned_endpoint t (hEnd₀ t ht).2 s,turned_endpoint t (hEnd₁ t ht).2 s⟩⟩
  refine ⟨X',gs,ls,Φ,β,hBase,hα,hβ',hΘ,?_,?_,?_⟩
  · rw [hgEq]
    exact family_of_jet hG
  · rw [hgEq]
    exact family_of_jet hGR
  · have H (s t : ℝ) : X'.z s t-X.z s t = g s t := congrFun (congrFun hgEq s) t
    simp only [H]
    exact ⟨hEnd,hTube',hRate,hPhase₀.1,hPhaseₘ,family_of_jet hDef''⟩

end GPFilament
