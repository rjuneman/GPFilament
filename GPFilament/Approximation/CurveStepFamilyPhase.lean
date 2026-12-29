/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyUpdate
public import GPFilament.Approximation.CurveStepFamilyRotation
public import GPFilament.Approximation.CurveStepFamilyTransport
import GPFilament.Approximation.CurveStepTransport
import GPFilament.Inner.RelativePhase
import GPFilament.Phase.IntegratedRest

/-! # Moving a family of curves and choosing its relative phase -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open CurveStep ModulationTime MotionTaylor PhaseKernel RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A11 (Lemma 6.4), first part of a step for a family of curves. The states with the parameter `σ ∈ [0, A]` join the old curve to the new one. The defect of the curve equation changes by minus twice the
gradient of the new phase on the old curve, up to terms of size `ε A`. -/
theorem curve_step_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∀ m : ℕ, ∃ (m' p : ℕ) (C : ℝ), ∀ {V : Set P} {S : SettingFamily P} {G A : ℝ} {X : StageFamily P} {j : ℕ},
      m' ≤ j → IsOpen V → Convex ℝ V → V.Nonempty →
      IsSettingFamily V L T₀ r₀ ρ₁ N b j G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S j G A X →
      ∃ (X' : StageFamily P) (gₛ : ℝ → ℝ × (P × ℝ) → ℝ) (lamₛ : ℝ × (P × ℝ) → ℝ) (Φ : ℝ → ℝ × (P × ℝ) → ℝ² → ℝ) (β : ℝ → ℝ × (P × ℝ) → ℝ),
        IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧ X'.Θ = X.Θ ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T ×ˢ V) (X'.z - X.z) ∧ IsBoundedFamily m (fun _ ↦ C * S.c * A) (Icc 0 S.T ×ˢ V) (fun s v ↦ derivWithin (fun t ↦ (X'.z - X.z) s (t,v.2)) (Icc 0 S.T) v.1) ∧
        let K : Set (ℝ × (P × ℝ)) := familyParams V S.T A
        let 𝒢 := turnedGeometry L S.n (fun v : ℝ × (P × ℝ) ↦ b (S.c * v.1)) (fun s v ↦ X.z s (v.1,v.2.1) + (v.2.2 / A) • (X'.z s (v.1,v.2.1) - X.z s (v.1,v.2.1))) gₛ lamₛ
        let γ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).1
        let e₁ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).2.1
        let e₂ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).2.2
        let f : ℝ → ℝ × (P × ℝ) → ℝ² := fun s v ↦ curveDefect w L (lamₛ v) S.ε (S.δ / S.ε) (γ · v) (e₁ · v) (e₂ · v) (fun s ↦ S.c⁻¹ • fderivWithin ℝ (γ s) K v (1, 0)) s
        (∀ τ ∈ Icc 0 S.T ×ˢ V, (lamₛ (τ.1,τ.2,0) = X.lam τ ∧ lamₛ (τ.1,τ.2,A) = X'.lam τ) ∧ ∀ s, 𝒢 s (τ.1,τ.2,0) = familyGeometry L b S X s τ ∧ 𝒢 s (τ.1,τ.2,A) = familyGeometry L b S X' s τ) ∧
        IsTubeFamily L m M m₀ K lamₛ γ e₁ e₂ ∧ (∀ h ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × (P × ℝ) → ℝ³)), IsBoundedFamily m M K fun s v ↦ S.c⁻¹ • fderivWithin ℝ (h s) K v (1, 0)) ∧
        IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β ∧ (∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) K lamₛ γ e₁ e₂ Φ β) ∧
        IsBoundedFamily m (fun _ ↦ C * G ^ p * S.ε * A) (Icc 0 S.T ×ˢ V) fun s τ ↦ f s (τ.1,τ.2,A) - f s (τ.1,τ.2,0) +
          (2 : ℝ) • normalComponents (e₁ · (τ.1,τ.2,0)) (e₂ · (τ.1,τ.2,0)) s (gradient (fun x ↦ X.a τ.2 x τ.1) (γ s (τ.1,τ.2,0))) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rU,hrU,hU⟩ := build_family_stage (P := P) hT₀ h𝔾 hb hc₀
  obtain ⟨rC,hrC,m₀,hm₀,hChart⟩ := interpolate_family_chart (P := P) hT₀ h𝔾 hb hc₀
  refine ⟨min rU rC,lt_min hrU hrC,?_⟩
  intro r₀ hr₀ N
  obtain ⟨l,J,hJ,hBuild⟩ := hU r₀ ⟨hr₀.1,hr₀.2.trans (min_le_left _ _)⟩ N
  obtain ⟨M₁,hM₁,hFamily⟩ := hChart N J hJ
  obtain ⟨ρₘ,hρₘ,M₂,C₁,hPhase⟩ := relative_phase (P := (ℝ × (P × ℝ))) hL hm₀ M₁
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
  intro V S G A X j hj ho hv hne hS hs hA hA' hX
  obtain ⟨p,hp⟩ := hne
  have hsₚ := hS.member p hp
  rcases hX.wave with ⟨B,β₀,hB,hB',hBA,hβ₀,hβ₀',hβB,hβ,hSm,ha⟩
  obtain ⟨g,X',hZ,hα,hβ',hΘ,hBase,hg,hDef⟩ := hStep ho hv ⟨p,hp⟩ (hn.trans hj) (fun k hk ↦ (hl k hk).trans hj) hC₀ hS hs hA hA'
    hX.toIsFamilyBase (hSm _ (by simp)) (hSm _ (by simp)) (fun j hj p hp v hv ↦ (ha j hj p hp v hv).value)
  have hT := hsₚ.scale.2.2.1
  obtain ⟨gs,ls,hTube,hγR,h₁R,h₂R,hEnd₀,hEnd₁⟩ := hFamily
    ho hv ⟨p,hp⟩ (hr₀.2.trans (min_le_right _ _)) (show (m+7)+10 ≤ n by omega) hA hA' (family_setting_mono hS (hn.trans hj))
    (family_base_mono hX.toIsFamilyBase (hn.trans hj)) (family_base_mono hBase (Nat.zero_le _)) hZ hg
  let Γ := chartGeometry L (fun v : (ℝ × (P × ℝ)) ↦ b (S.c*v.1)) (familyInterpolate A X.z g) gs ls
  let γ (s : ℝ) (v : (ℝ × (P × ℝ))) := (Γ s v).1
  let u₁ (s : ℝ) (v : (ℝ × (P × ℝ))) := (Γ s v).2.1.1
  let u₂ (s : ℝ) (v : (ℝ × (P × ℝ))) := (Γ s v).2.1.2
  let K := familyParams V S.T A
  let V₀ := Icc 0 S.T ×ˢ V
  have hV₀ := (convex_Icc 0 S.T).prod hv
  have hV₀u : UniqueDiffOn ℝ V₀ := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hV₀ne : V₀.Nonempty := ⟨(0,p),⟨le_rfl,hT.le⟩,hp⟩
  have hKne : K.Nonempty := ⟨(0,p,0),⟨le_rfl,hT.le⟩,hp,⟨le_rfl,hA.le⟩⟩
  have hKu := (uniqueDiffOn_Icc hT).prod (ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hA))
  have hKc := (convex_Icc 0 S.T).prod (hv.prod (convex_Icc 0 A))
  let endAt (σ : ℝ) := TubeComparison.endpointParam (P := P) σ
  obtain ⟨k,Φ,β,hΦ,hΦB⟩ := hPhase hKne hKc hKu
    (IsTubeFamily.of_le hTube (by omega : 7 ≤ m+7))
  have hTurn₀ := hΦB 0 (IsTubeFamily.of_le hTube (by omega : 0+7 ≤ m+7))
  have hTurn := hΦB m hTube
  have hPhase₀ := phase_restrict hΦ hTurn₀.2 hρ₀.2 (hC₀C₁ 0)
  have hPhaseₘ (j : ℕ) (hj : j ≤ m) :=
    (phase_restrict hΦ (hΦB j (IsTubeFamily.of_le hTube (by omega : j+7 ≤ m+7))).2 hρ₀.2 (hC₀C₁ j)).2
  let f₁ (s : ℝ) (v : (ℝ × (P × ℝ))) := (turnFrame L k (u₁ · v) (u₂ · v)).1 s
  let f₂ (s : ℝ) (v : (ℝ × (P × ℝ))) := (turnFrame L k (u₁ · v) (u₂ · v)).2 s
  have hkB : |turnFrequency L k| ≤ D :=
    (turn_bound_of_families hKu hKne (IsTubeFamily.of_le hTube (by omega : 1 ≤ m+7))
      (IsTubeFamily.of_le hTurn.1 (by omega : 1 ≤ m+7))).trans (le_max_right _ _)
  obtain ⟨Φ₀,βₐ,hΦ₀,_⟩ := hX.tube
  have hOld := phase_congr_zero
    (lam' := ls ∘ endAt 0) (γ' := fun s t ↦ γ s (endAt 0 t))
    (e₁' := fun s t ↦ (turnFrame L S.n (u₁ · (endAt 0 t)) (u₂ · (endAt 0 t))).1 s)
    (e₂' := fun s t ↦ (turnFrame L S.n (u₁ · (endAt 0 t)) (u₂ · (endAt 0 t))).2 s)
    (fun t ht ↦ by
      refine ⟨(hEnd₀ t ht).1,?_,?_,?_⟩ <;> funext s
      · exact congrArg Prod.fst ((hEnd₀ t ht).2 s)
      · exact congrArg (fun V : ℝ³ × ℝ³ × ℝ³ ↦ V.2.1) (family_turned_endpoint (hEnd₀ t ht).2 s)
      · exact congrArg (fun V : ℝ³ × ℝ³ × ℝ³ ↦ V.2.2) (family_turned_endpoint (hEnd₀ t ht).2 s))
    hΦ₀.1 (hΦ₀.2 0 (Nat.zero_le _))
  have hk : k = S.n := family_endpoint_turn_unique hL hρ₀.1 hm₀ hV₀ hV₀ne hV₀u hKu (show (0:ℝ) ∈ Icc 0 A from ⟨le_rfl,hA.le⟩)
    (IsTubeFamily.of_le hTube (by omega : 7 ≤ m+7)) hPhase₀.1 hPhase₀.2 hOld.1 hOld.2
  subst k
  let F := familyTurnGeometry L S.n Γ
  have hM₂ (i : ℕ) : M₂ i ≤ M i := le_max_left _ _
  have hMγ (i : ℕ) : M₁ i ≤ M i := (le_max_left _ _).trans (le_max_right _ _)
  have hMR (i : ℕ) : rotationBound i D ℝ³ * orderBound M₁ i ≤ M i :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hTube' : IsTubeFamily L m M m₀ K ls γ f₁ f₂ :=
    ⟨hTurn.1.framed,hTurn.1.periodic,hTurn.1.chord,
      finite_family_mono hTurn.1.curve (by omega : m ≤ m+7) (fun i _ ↦ hM₂ i),
      finite_family_mono hTurn.1.fst (by omega : m ≤ m+7) (fun i _ ↦ hM₂ i),
      finite_family_mono hTurn.1.snd (by omega : m ≤ m+7) (fun i _ ↦ hM₂ i)⟩
  have hRates := family_turned_rate_bounds (K := K) (e := (1,0)) hKu hD hkB hTube.fst.smooth hTube.snd.smooth h₁R h₂R
  have hRate : ∀ h ∈ ({γ,f₁,f₂} : Set (ℝ → (ℝ × (P × ℝ)) → ℝ³)), IsBoundedFamily m M K
      (familyTimeRate V S.T A S.c h) := by
    intro h hh
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hh : h = γ ∨ h = f₁ ∨ h = f₂)
      with rfl | rfl | rfl
    · exact finite_family_mono hγR (by omega : m ≤ m+7) (fun i _ ↦ hMγ i)
    · exact finite_family_mono hRates.1 (by omega : m ≤ m+7) (fun i _ ↦ hMR i)
    · exact finite_family_mono hRates.2 (by omega : m ≤ m+7) (fun i _ ↦ hMR i)
  have hgEq : X'.z-X.z = g := by rw [hZ]; exact add_sub_cancel_left _ _
  have hG := (hg m (by omega)).1.mono (mul_le_mul_of_nonneg_right hC₁ hA.le)
  have hRc : 0 ≤ S.c := (curve_scales hsₚ).1.le
  have hGR := (hg m (by omega)).2.mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hRc) hA.le)
  have hDef' := family_normal_turn_bound hV₀u hD hkB hDef
  have hBig : rotationBound m D ℝ² * (E*G^2*S.ε*A) ≤ C*G^2*S.ε*A := by
    calc
      _ = (rotationBound m D ℝ²*E)*G^2*S.ε*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)) hsₚ.scale.1.le) hA.le
  have hDef'' := (hDef'.mono hBig).congr (fun p hp ↦ family_turned_defect_change hT ho.uniqueDiffOn hA hTube.curve.smooth
    hEnd₀ hEnd₁ p.1 hp.2)
  have hEnd : ∀ t ∈ Icc 0 S.T ×ˢ V, (ls (endAt 0 t) = X.lam t ∧ ls (endAt A t) = X'.lam t) ∧
      ∀ s, F s (endAt 0 t) = familyGeometry L b S X s t ∧ F s (endAt A t) = familyGeometry L b S X' s t :=
    fun t ht ↦ ⟨⟨(hEnd₀ t ht).1,(hEnd₁ t ht).1⟩,fun s ↦
      ⟨family_turned_endpoint (hEnd₀ t ht).2 s,family_turned_endpoint (hEnd₁ t ht).2 s⟩⟩
  refine ⟨X',gs,ls,Φ,β,hBase,hα,hβ',hΘ,?_,?_,?_⟩
  · rw [hgEq]
    exact family_of_jet hG
  · rw [hgEq]
    exact family_of_jet hGR
  · have H (s : ℝ) (t : ℝ × P) : X'.z s t-X.z s t = g s t := congrFun (congrFun hgEq s) t
    simp only [H]
    exact ⟨hEnd,hTube',hRate,hPhase₀.1,hPhaseₘ,family_of_jet hDef''⟩

end GPFilament
