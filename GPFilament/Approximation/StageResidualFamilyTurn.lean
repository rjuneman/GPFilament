/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyChart
public import GPFilament.Approximation.StageResidualGeometry
public import GPFilament.Approximation.CurveStepFamilyRotation
import GPFilament.Approximation.CurveStepBase

/-! # The stage tube and normalized rates after the normal turn -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel CurveStep RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem stage_turn_frequency_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {M M' : ℕ → ℝ} {K' : Set ℝ} {v₀ : ℝ} {v : P} (hv : v ∈ K) (hv₀ : v₀ ∈ K') (hK' : UniqueDiffOn ℝ K') {n : ℤ}
    (hK : UniqueDiffOn ℝ K)
    (h₀ : IsTubeFamily L 1 M m K lam γ e₁ e₂)
    {f : ℝ → ℝ → ℝ³} (h₁ : IsBoundedFamily 1 M' K' f)
    (hf : (f · v₀) = (turnFrame L n (e₁ · v) (e₂ · v)).1) :
    |turnFrequency L n| ≤ M 1 + M' 1 := by
  have he₀ : ‖e₂ 0 v‖ = 1 := ((h₀.framed v hv).orthonormal 0).norm_eq_one 1
  have he₁ : ‖(turnFrame L n (e₁ · v) (e₂ · v)).2 0‖ = 1 :=
    ((turnFrame_framed n (h₀.framed v hv)).orthonormal 0).norm_eq_one 1
  have hconn := turnFrame_connection (L := L) n (h₀.framed v hv) 0
  have H₀ := PhaseKernel.slice_bound hK h₀.fst hv (le_rfl : 1 ≤ 1) 0
  have H₁ := PhaseKernel.slice_bound hK' h₁ hv₀ (le_rfl : 1 ≤ 1) 0
  rw [iteratedDeriv_one] at H₀ H₁
  rw [hf] at H₁
  have h₀' : |frameConnection (e₁ · v) (e₂ · v) 0| ≤ M 1 := by
    exact (abs_real_inner_le_norm ..).trans (by rw [he₀,mul_one]; exact H₀)
  have h₁' : |frameConnection (turnFrame L n (e₁ · v) (e₂ · v)).1
      (turnFrame L n (e₁ · v) (e₂ · v)).2 0| ≤ M' 1 := by
    exact (abs_real_inner_le_norm ..).trans (by rw [he₁,mul_one]; exact H₁)
  have hq : turnFrequency L n = frameConnection (turnFrame L n (e₁ · v) (e₂ · v)).1
       (turnFrame L n (e₁ · v) (e₂ · v)).2 0 - frameConnection (e₁ · v) (e₂ · v) 0 := by
    rw [hconn,turnFrequency]
    ring
  rw [hq]
  exact (abs_sub _ _).trans (by linarith)

theorem stage_turned_chart_rates {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {V : Set P} {S : SettingFamily P} {X : StageFamily P} {G A r₀ ρ₀ : ℝ}
      {C₀ : ℕ → ℝ} {m n : ℕ} {hw : IsVortexProfile w},
      IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r → 0 < ρ₀ → 7 ≤ n → n+10 ≤ m →
      IsSettingFamily V L T₀ r₀ ρ₁ N b m G S →
      HasSlowVariation V T₀ m (S.ε*G) S.u →
      IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      let K := Icc 0 S.T ×ˢ V
      let F := familyGeometry L b S X
      let γ (s : ℝ) (q : ℝ × P) := (F s q).1
      let e₁ (s : ℝ) (q : ℝ × P) := (F s q).2.1
      let e₂ (s : ℝ) (q : ℝ × P) := (F s q).2.2
      IsTubeFamily L n M m₀ K X.lam γ e₁ e₂ ∧
      ∀ e : ℝ × P, ‖e‖ ≤ 1 →
        IsBoundedFamily n M K (familyDirectionalRate K (S.ε*G) e γ) ∧
        IsBoundedFamily n M K (familyDirectionalRate K (S.ε*G) e e₁) ∧
        IsBoundedFamily n M K (familyDirectionalRate K (S.ε*G) e e₂) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := stage_chart_rates (P := P) hT₀ h𝔾 hb hc₀
  obtain ⟨r',hr',m₀',hm₀',hGeo⟩ := StageResidual.geometry hT₀ h𝔾 hb hc₀
  refine ⟨min r r',lt_min hr hr',m₀,hm₀,?_⟩
  intro N
  obtain ⟨M,hM,H⟩ := hChart N
  obtain ⟨M',hM',H'⟩ := hGeo N
  let D := max 1 (M 1 + M' 1)
  let W (j : ℕ) := max (turnedBounds D M j) (rotationBound j D ℝ³ * orderBound M j)
  refine ⟨W,(fun j ↦ (hM j).trans ((le_max_left _ _).trans (le_max_left _ _))),?_⟩
  intro V S X G A r₀ ρ₀ C₀ m n hw ho hv hne hr₀ hρ₀ hn hm hS hSlow hX K F γ e₁ e₂
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  have hT : 0 < S.T := hs.scale.2.2.1
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hp₀ : (0,p) ∈ K := ⟨⟨le_rfl,hT.le⟩,hp⟩
  obtain ⟨hTube,hRate⟩ := H ho hv ⟨p,hp⟩ (hr₀.trans (min_le_left _ _)) hm hS hSlow hX.toIsFamilyBase
  have hXs := hX.member p hp
  obtain ⟨Φ,βₐ,hPhase,_⟩ := hXs.tube
  have hGeo := H' (C₀ := C₀) (n := n) (hr₀.trans (min_le_right _ _)) hρ₀ hn
    (setting_mono hs hm) (base_mono hXs.toIsStageBase hm)
    ⟨hPhase.1,fun j hj ↦ hPhase.2 j (hj.trans hm)⟩
  have hFreq := stage_turn_frequency_bound hp₀ (show (0:ℝ) ∈ Icc 0 S.T from hp₀.1)
    (uniqueDiffOn_Icc hT) hK (IsTubeFamily.of_le hTube (by omega : 1 ≤ n))
    (finite_family_mono hGeo.2.1.fst (by omega : 1 ≤ n) (fun _ _ ↦ le_rfl)) (by
      funext s
      rfl)
  have hD : 1 ≤ D := le_max_left _ _
  have hnD := hFreq.trans (le_max_right 1 _)
  have htube := turn_tube_family (Fact.out : 0 < L) hD hnD hK hTube
  refine ⟨⟨htube.framed,htube.periodic,htube.chord,?_,?_,?_⟩,?_⟩
  · exact finite_family_mono htube.curve le_rfl (fun _ _ ↦ le_max_left _ _)
  · exact finite_family_mono htube.fst le_rfl (fun _ _ ↦ le_max_left _ _)
  · exact finite_family_mono htube.snd le_rfl (fun _ _ ↦ le_max_left _ _)
  · intro e he
    obtain ⟨hγ,h₁,h₂⟩ := hRate e he
    have Hₜ := family_turned_rate_bounds hK hD hnD hTube.fst.smooth hTube.snd.smooth h₁ h₂
    exact ⟨finite_family_mono hγ le_rfl (fun _ _ ↦ (le_max_left _ _).trans (le_max_left _ _)),
      finite_family_mono Hₜ.1 le_rfl (fun _ _ ↦ le_max_right _ _),
      finite_family_mono Hₜ.2 le_rfl (fun _ _ ↦ le_max_right _ _)⟩

end GPFilament.StageResidualFamily

end
