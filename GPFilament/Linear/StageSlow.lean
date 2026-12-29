/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Linear.LiftData
import GPFilament.Linear.StageSlowChart
import GPFilament.Linear.StageSlowPhase
import GPFilament.Linear.StageSlowTransfer
import GPFilament.Inner.RelativePhase
import GPFilament.Inner.RelativePhaseFamily
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.CurveStepEndpoint

/-! # Slow-time bounds for the curve and the phase of a filament stage -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open StageSlow PhaseKernel CurveStep ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

set_option maxHeartbeats 2600000 in
/-- L6, first part: the curve of a stage and its relative phase in the slow time `t = c τ`. The state is a slow one plus `h` with `h = O(ε^(5/4))`, `h_τ = O(c ε^(5/4))`, so two derivatives in `t` are bounded. -/
theorem stage_slow {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ M : ℕ → ℝ, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {S : StageSetting} {G A : ℝ} {X : StageData},
      IsStageSetting L T₀ r₀ ρ₁ N b m G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        let 𝒢 := fun s t ↦ stageGeometry L b S X s (t / S.c)
        (∀ f ∈ ({fun s t ↦ (𝒢 s t).1, fun s t ↦ (𝒢 s t).2.1, fun s t ↦ (𝒢 s t).2.2} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ n, ∀ q ≤ 2, ∀ s, ∀ t ∈ Icc 0 T₀,
          ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 T₀) t‖ ≤ M n) ∧
        ∀ {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}, IsStagePhase L ρ₀ b C₀ S m X Φ βₐ →
          (∀ k ≤ n, ∀ q ≤ 2, 1 ≤ k + q → ∀ s, ∀ t ∈ Icc 0 T₀, |iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ βₐ s (t / S.c)) s) (Icc 0 T₀) t| ≤ M n) ∧
          ∀ i k q, i + k ≤ n → q ≤ 2 → ∀ s, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → ∀ t ∈ Icc 0 T₀,
            ‖tubeJet T₀ (fun s z t ↦ Φ s (t / S.c) z - βₐ s (t / S.c)) i k q s z t‖ ≤ M n * ‖z‖ ^ (1 - i : ℝ) * (if i ≤ 1 then 1 + |Real.log ‖z‖| else 1) := by
  classical
  have hL : 0 < L := Fact.out
  have h₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨r,hr,hrρ,m₀,hm₀,hChart⟩ := chart_box_orders (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,?_⟩
  intro r₀ hr₀ N
  choose B hB hBg using fun j ↦ box_background hT₀ hb h₀ (j+1)
  let D (j : ℕ) := B j + stateBound (j+9) (orderBound N (j+9))
  have hD (j : ℕ) : B j ≤ D j := le_add_of_nonneg_right (by
    unfold stateBound offsetBound
    positivity [orderBound_nonneg N (j+9)])
  obtain ⟨M₁,hM₁,hChart⟩ := hChart D
  obtain ⟨ρp,hρp,M₂,Cp,hPhase⟩ := relative_phase (P := StageSlow.Parameter) hL hm₀ M₁
  refine ⟨min ρp 1,lt_min hρp zero_lt_one,?_⟩
  intro ρ₀ hρ₀ C₀
  have hρ' : ρ₀ ≤ ρp := hρ₀.2.trans (min_le_left _ _)
  have hρ₁' : ρ₀ ≤ 1 := hρ₀.2.trans (min_le_right _ _)
  choose Bgeo hBgeo hGeoBound using fun n ↦ boundedFamily_jetBound
    (H := StageSlow.Parameter) (E := ℝ³) (n+3) M₂
  choose Bjet hBjet hJetBound using fun n ↦ phaseJet_bounds (P := StageSlow.Parameter) (L := L) hm₀ M₂ (n+3)
  let Axis (n : ℕ) := max (Cp (n+3)) 0 * (L+T₀+2)
  let Tail (n : ℕ) := max (Cp (n+3)) 0 + Bjet n
  let M (n : ℕ) := 2*(Bgeo n + Axis n + Tail n)
  have axis₀ (n : ℕ) : 0 ≤ Axis n := mul_nonneg (le_max_right _ _) (by linarith)
  have tail₀ (n : ℕ) : 0 ≤ Tail n := add_nonneg (le_max_right _ _) (hBjet n)
  let a := min 1 (r/(8*(offsetBound 3+1)))
  have ha : 0 < a := lt_min zero_lt_one (div_pos hr (by unfold offsetBound; positivity))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haSize : a*offsetBound 3 < r/4 := by
    have H₀ : 0 ≤ offsetBound 3 := by unfold offsetBound; positivity
    have H₁ : 0 < 8*(offsetBound 3+1) := by positivity
    have H := (le_div_iff₀ H₁).mp (min_le_right (1:ℝ) (r/(8*(offsetBound 3+1))))
    nlinarith only [H,ha,hr]
  let C := max 3 (max a⁻¹ (4/r))
  refine ⟨M,fun n ↦ ⟨n+20,1,C,?_⟩⟩
  intro S G A X hS hGate hX 𝒢
  let c := S.c
  let η := S.ε^(5/4:ℝ)*G
  let σ := c*η
  let h (s τ : ℝ) : State := X.z s τ-S.u s (c*τ)
  have hT := hS.scale.2.2.1
  have hTc : c*S.T = T₀ := hS.scale.2.2.2.1
  have hT₀N := uniqueDiffOn_Icc hT₀
  obtain ⟨hc,hc₁,_,_,_,_,_,_,_,_⟩ := curve_scales hS
  obtain ⟨hσ,hσa,hσc,hηr,hη₁⟩ := stage_small_gate hS ha hr hGate
  have hH : JetBound (n+20) (Slab S.T) (uncurry h) η :=
    jet_of_family (mul_nonneg (Real.rpow_nonneg hS.scale.1.le _) (zero_le_one.trans hS.logs.1)) hX.near.1
  have hRate : JetBound (n+19) (Slab S.T)
      (uncurry fun s ↦ derivWithin (h s) (Icc 0 S.T)) σ := by
    refine jet_of_family hσ.le (finite_family_mono hX.near.2 (by omega) (fun _ _ ↦ ?_))
    change S.c * S.ε^(5/4:ℝ) * G ≤ S.c * (S.ε^(5/4:ℝ)*G)
    rw [mul_assoc]
  have hPerU (t : ℝ) (ht : t ∈ Icc 0 T₀) :
      Periodic (S.u · t) L ∧ ∀ s, (S.u s t).2 = (S.u 0 t).2 :=
    ⟨(hS.graph.1 t ht).1,(hS.graph.1 t ht).2.1⟩
  have hPerH (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) :
      Periodic (h · τ) L ∧ ∀ s, (h s τ).2 = (h 0 τ).2 := by
    obtain ⟨hu₁,hu₂⟩ := hPerU (c*τ) (mul_mem hc hTc hτ)
    have hZ := hX.chart.1 τ hτ
    refine ⟨hZ.1.sub hu₁,fun s ↦ ?_⟩
    change (X.z s τ).2-(S.u s (c*τ)).2 = (X.z 0 τ).2-(S.u 0 (c*τ)).2
    rw [hZ.2.1,hu₂]
  let Γs := chartGeometry L (fun τ ↦ b (c*τ)) X.z X.g X.lam
  have local_bounds (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T₀)
      {Φs : ℝ → ℝ → ℝ² → ℝ} {βs : ℝ → ℝ → ℝ}
      (hPs : IsStagePhase L ρ₀ b C₀ S (n+20) X Φs βs) :
      (∀ f ∈ ({fun s t ↦ (𝒢 s t).1,fun s t ↦ (𝒢 s t).2.1,fun s t ↦ (𝒢 s t).2.2} :
          Set (ℝ → ℝ → ℝ³)), ∀ k ≤ n, ∀ q ≤ 2, ∀ s,
        ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 T₀) t₀‖ ≤ M n) ∧
      (∀ k ≤ n, ∀ q ≤ 2, 1 ≤ k+q → ∀ s,
        |iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun x ↦ βs x (t/c)) s) (Icc 0 T₀) t₀| ≤ M n) ∧
      ∀ i k q, i+k ≤ n → q ≤ 2 → ∀ s, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ →
        ‖tubeJet T₀ (fun s z t ↦ Φs s (t/c) z-βs s (t/c)) i k q s z t₀‖ ≤
          M n * normalWeight i ‖z‖ := by
    let τ₀ := t₀/c
    let I := localInterval S.T τ₀ 1
    let J := Icc 0 T₀
    let V := localInterval T₀ t₀ c
    let K := box J I a
    let u := boxState σ τ₀ S.u h
    let b' : StageSlow.Parameter → Background := fun v ↦ b v.1
    have hτ₀ : τ₀ ∈ Icc 0 S.T := div_mem hc hTc ht₀
    have hτI : τ₀ ∈ I := local_mem hτ₀ zero_le_one
    have hVt : t₀ ∈ V := local_mem ht₀ hc.le
    have hIu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (local_nontrivial hT hτ₀ zero_lt_one)
    have hIc : Convex ℝ I := convex_Icc _ _
    have hVu : UniqueDiffOn ℝ V := uniqueDiffOn_Icc (local_nontrivial hT₀ ht₀ hc)
    have hKu : UniqueDiffOn ℝ K := box_unique hT₀N hIu ha
    have hKc : Convex ℝ K := box_convex (convex_Icc 0 T₀) hIc a
    have hMapTime : ∀ t ∈ V, t ∈ J ∧ t/c ∈ I := fun _ ht ↦ local_time_maps hc hTc ht
    have hKne : K.Nonempty := ⟨(0,τ₀,0),⟨le_rfl,hT₀.le⟩,hτI,le_rfl,ha.le⟩
    have hOff (j : ℕ) (hj : j ≤ n+19) := offset_jet hT hτ₀ hσ hH.smooth (hRate.of_le_order hj)
    have hLow : JetBound 3 (Slab T₀) (uncurry S.u) (r₀/2) :=
      jet_of_family (div_nonneg hr₀.1.le (by norm_num)) (finite_family_mono hS.small (by omega) (fun _ _ ↦ le_rfl))
    have hGraph : IsGraphFamily L r K u :=
      boxState_graph hT hT₀ hτ₀ ha hr₀.2 hηr haSize hLow (hH.of_le_order (by omega)) (hOff 3 (by omega)) hPerU hPerH
    have hBackground (j : ℕ) : IsBackgroundFamily L R 𝔞 0 0 (j+1) (D j) K b' := by
      have H := hBg j hIu ha
      exact ⟨H.slice,finite_family_mono H.jet le_rfl (fun _ _ ↦ hD j),
        finite_family_mono H.curve le_rfl (fun _ _ ↦ hD j)⟩
    have hState (j : ℕ) (hj : j ≤ n+10) : IsBoundedFamily (j+9) (fun _ ↦ D j) K u := by
      have hU := family_orderBound (finite_family_mono hS.slow (show j+9 ≤ n+20 by omega) (fun _ _ ↦ le_rfl))
      have hh := (hH.of_le_order (show j+9 ≤ n+20 by omega)).mono hη₁
      have H := boxState_jet hT hT₀ hτ₀ ha ha₁ hU hh (hOff (j+9) (by omega))
      exact family_of_jet (H.mono (le_add_of_nonneg_left (hB j)))
    obtain ⟨g,lam,hCl,hTube⟩ := hChart hKc hKu h₀ hGraph (fun j _ ↦ hBackground j) hState
    let Z := chartGeometry L b' u g lam
    let γ : ℝ → StageSlow.Parameter → ℝ³ := fun s v ↦ (Z s v).1
    let e₁ : ℝ → StageSlow.Parameter → ℝ³ := fun s v ↦ (Z s v).2.1.1
    let e₂ : ℝ → StageSlow.Parameter → ℝ³ := fun s v ↦ (Z s v).2.1.2
    let Aτ := line (c,1,0) (0,0,σ)
    have heA (τ : ℝ) : Aτ τ = (c*τ,τ,σ) := by
      change (τ*c+0,τ*1+0,τ*0+σ) = _
      simp [mul_comm]
    have hAτ : ‖Aτ.contLinear‖ ≤ 1 := (line_norm _ _).trans (by
      change max |c| (max |(1:ℝ)| |(0:ℝ)|) ≤ 1
      rw [abs_of_pos (show 0 < c from hc),abs_one,abs_zero,max_eq_left zero_le_one,
        max_eq_right (show c ≤ 1 from hc₁)])
    have hAm : MapsTo Aτ I K := fun τ hτ ↦ by
      rw [heA]
      exact ⟨mul_mem hc hTc (local_subset hτ),hτ,hσa⟩
    have hGeom (τ : ℝ) (hτ : τ ∈ I) :
        lam (Aτ τ) = X.lam τ ∧ (Z · (Aτ τ)) = (Γs · τ) := by
      have huEq : (X.z · τ) = (u · (Aτ τ)) := by
        funext s
        rw [heA]
        change X.z s τ = boxState σ τ₀ S.u h s (c*τ,τ,σ)
        rw [boxState_diagonal hσ]
        unfold h
        abel
      have H := same_chart_slice h𝔾 (hBackground 0) hrρ hGraph (hState 0 (by omega)).smooth
        hCl hX.chart.2 (hAm hτ) (local_subset hτ) (by
          change b (c*τ) = b (Aτ τ).1
          rw [heA]) huEq
      exact ⟨(congrArg Prod.snd H.1).symm,H.2.symm⟩
    have hFreeze (t : ℝ) (ht : t ∈ J) (τ : ℝ) (hτ : τ ∈ I) :
        lam (t,τ₀,0) = lam (t,τ,0) ∧ (Z · (t,τ₀,0)) = (Z · (t,τ,0)) := by
      have huEq : (u · (t,τ₀,0)) = (u · (t,τ,0)) := by
        funext s
        exact (boxState_zero σ τ₀ S.u h s t τ₀).trans (boxState_zero σ τ₀ S.u h s t τ).symm
      have H := same_chart_slice h𝔾 (hBackground 0) hrρ hGraph (hState 0 (by omega)).smooth
        hCl hCl (show (t,τ,0) ∈ K from ⟨ht,hτ,le_rfl,ha.le⟩)
        (show (t,τ₀,0) ∈ K from ⟨ht,hτI,le_rfl,ha.le⟩) rfl huEq
      exact ⟨congrArg Prod.snd H.1,H.2⟩
    obtain ⟨j,Φ,β,hΦ,hΦB⟩ := hPhase hKne hKc hKu (IsTubeFamily.of_le hTube (by omega))
    let f₁ (s : ℝ) (v : StageSlow.Parameter) := (turnFrame L j (e₁ · v) (e₂ · v)).1 s
    let f₂ (s : ℝ) (v : StageSlow.Parameter) := (turnFrame L j (e₁ · v) (e₂ · v)).2 s
    obtain ⟨hTurn,hBound⟩ := hΦB (n+3) (IsTubeFamily.of_le hTube (by omega))
    have hΦ' := (phase_restrict hΦ hBound hρ' le_rfl).1
    have hBound' := (phase_restrict hΦ hBound hρ' le_rfl).2
    have hB₀ := (phase_restrict hΦ (hΦB 0 (IsTubeFamily.of_le hTube (by omega))).2 hρ' le_rfl).2
    have hFlatGeom (t : ℝ) (ht : t ∈ J) (τ : ℝ) (hτ : τ ∈ I) :
        lam (t,τ₀,0) = lam (t,τ,0) ∧ (γ · (t,τ₀,0)) = (γ · (t,τ,0)) ∧
          (e₁ · (t,τ₀,0)) = (e₁ · (t,τ,0)) ∧ (e₂ · (t,τ₀,0)) = (e₂ · (t,τ,0)) := by
      obtain ⟨hl,hh⟩ := hFreeze t ht τ hτ
      exact ⟨hl,funext (fun s ↦ congrArg Prod.fst (congrFun hh s)),
        funext (fun s ↦ congrArg (fun x ↦ x.2.1.1) (congrFun hh s)),
        funext (fun s ↦ congrArg (fun x ↦ x.2.1.2) (congrFun hh s))⟩
    have hFlat := phase_flat hL hm₀ hρ₀.1 hKu hIc hIu hτI ha.le
      (IsTubeFamily.of_le hTube (by omega)) hΦ' hB₀ hFlatGeom
    let γs : ℝ → ℝ → ℝ³ := fun s τ ↦ (Γs s τ).1
    let e₁s : ℝ → ℝ → ℝ³ := fun s τ ↦ (Γs s τ).2.1.1
    let e₂s : ℝ → ℝ → ℝ³ := fun s τ ↦ (Γs s τ).2.1.2
    have hGeomA (τ : ℝ) (hτ : τ ∈ I) : X.lam τ = lam (Aτ τ) ∧
        (γs · τ) = (γ · (Aτ τ)) ∧ (e₁s · τ) = (e₁ · (Aτ τ)) ∧ (e₂s · τ) = (e₂ · (Aτ τ)) := by
      obtain ⟨hl,hh⟩ := hGeom τ hτ
      exact ⟨hl.symm,funext (fun s ↦ congrArg Prod.fst (congrFun hh.symm s)),
        funext (fun s ↦ congrArg (fun x ↦ x.2.1.1) (congrFun hh.symm s)),
        funext (fun s ↦ congrArg (fun x ↦ x.2.1.2) (congrFun hh.symm s))⟩
    have hPs₀ := phase_pull (V := I) (q := fun x : ℝ ↦ x) contDiff_id (fun _ hτ ↦ local_subset hτ)
      hPs.1 (hPs.2 0 (Nat.zero_le _))
    obtain ⟨hj,jump,hJump⟩ := phase_identify hL hm₀ hρ₀.1
      (n := j) (n' := S.n) (lam' := X.lam) (γ' := γs) (e₁' := e₁s) (e₂' := e₂s)
      hKu hIc ⟨τ₀,hτI⟩ hIu Aτ hAτ hAm (IsTubeFamily.of_le hTube (by omega))
      hGeomA hΦ' hB₀ hPs₀.1 hPs₀.2
    have hTurnA (t : ℝ) (ht : t ∈ V) (s : ℝ) :
        𝒢 s t = (γ s (t,t/c,σ), f₁ s (t,t/c,σ), f₂ s (t,t/c,σ)) := by
      have hτ := (hMapTime t ht).2
      obtain ⟨hl,hγ,h₁,h₂⟩ := hGeomA (t/c) hτ
      have hA' : Aτ (t/c) = (t,t/c,σ) := by rw [heA,mul_div_cancel₀ _ hc.ne']
      rw [hA'] at hγ h₁ h₂
      change (γs s (t/c), (turnFrame L S.n (e₁s · (t/c)) (e₂s · (t/c))).1 s,
        (turnFrame L S.n (e₁s · (t/c)) (e₂s · (t/c))).2 s) = _
      rw [← hj,h₁,h₂,congrFun hγ s]
    have hJump' (t : ℝ) (ht : t ∈ V) (s : ℝ) :
        βs s (t/c) = β s (t,t/c,σ)+2*Real.pi*jump ∧
        ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ →
          Φs s (t/c) z = Φ s (t,t/c,σ) z+2*Real.pi*jump := by
      have H := hJump s (t/c) (hMapTime t ht).2
      have ht' : c*(t/c) = t := mul_div_cancel₀ t (show c ≠ 0 from hc.ne')
      simpa only [heA,ht'] using H
    have hGeo (f : ℝ → ℝ → ℝ³) (F : ℝ → StageSlow.Parameter → ℝ³) (k q : ℕ) (s : ℝ)
        (hk : k ≤ n) (hq : q ≤ 2)
        (hF : IsBoundedFamily (n+3) M₂ K F)
        (he : ∀ t ∈ V, (f · t) = (F · (t,t/c,σ)))
        (hf : ∀ t ∈ J, ∀ τ ∈ I, (F · (t,τ,0)) = (F · (t,τ₀,0))) :
        ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 T₀) t₀‖ ≤ M n := by
      have hEq : EqOn (fun t ↦ iteratedDeriv k (f · t) s)
          (fun t ↦ iteratedDeriv k (fun x ↦ F x (t,t/c,σ)) s) V := fun t ht ↦ congrArg
        (fun g ↦ iteratedDeriv k g s) (he t ht)
      rw [time_localize hc,iteratedDerivWithin_congr hEq hVt]
      have hF' := (hGeoBound n hF).of_le_order (show 3+k ≤ n+3 by omega)
      exact (mixed_time_pull_bound (convex_Icc 0 T₀) hIc hT₀N hIu hVu ha hc hc₁ hσa
        hσc hτI hVt hMapTime hF' (fun s t ht τ hτ ↦ congrFun (hf t ht τ hτ) s) hq).trans
        (by dsimp [M]; linarith [axis₀ n,tail₀ n])
    refine ⟨?_,?_,?_⟩
    · intro f hf k hk q hq s
      rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf :
        f = (fun s t ↦ (𝒢 s t).1) ∨ f = (fun s t ↦ (𝒢 s t).2.1) ∨
          f = (fun s t ↦ (𝒢 s t).2.2)) with rfl|rfl|rfl
      · exact hGeo _ γ k q s hk hq (finite_family_mono hTurn.curve (by omega) (fun _ _ ↦ le_rfl))
          (fun t ht ↦ funext (fun s ↦ congrArg Prod.fst (hTurnA t ht s)))
          (fun t ht τ hτ ↦ (hFlatGeom t ht τ hτ).2.1.symm)
      · exact hGeo _ f₁ k q s hk hq (finite_family_mono hTurn.fst (by omega) (fun _ _ ↦ le_rfl))
          (fun t ht ↦ funext (fun s ↦ congrArg (fun X ↦ X.2.1) (hTurnA t ht s))) (by
            intro t ht τ hτ
            obtain ⟨_,_,h₁,h₂⟩ := hFlatGeom t ht τ hτ
            change (turnFrame L j (e₁ · (t,τ,0)) (e₂ · (t,τ,0))).1 = _
            rw [← h₁,← h₂])
      · exact hGeo _ f₂ k q s hk hq (finite_family_mono hTurn.snd (by omega) (fun _ _ ↦ le_rfl))
          (fun t ht ↦ funext (fun s ↦ congrArg (fun X ↦ X.2.2) (hTurnA t ht s))) (by
            intro t ht τ hτ
            obtain ⟨_,_,h₁,h₂⟩ := hFlatGeom t ht τ hτ
            change (turnFrame L j (e₁ · (t,τ,0)) (e₂ · (t,τ,0))).2 = _
            rw [← h₁,← h₂])
    · intro k hk q hq hkq s
      let F (s : ℝ) (v : StageSlow.Parameter) := β s v-β 0 (0,τ₀,0)
      have hF : JetBound (3+k) (univ ×ˢ K) (uncurry F) (Axis n) :=
        (axis_anchored_jet (n := n+3) hL hT₀ hT hτ₀ ha ha₁ hΦ'.smooth_axis
          (fun v hv s ↦ (hΦ'.periodic v hv s).1)
          (fun i hi hi' p hp ↦ hBound'.axis i hi (by omega) p hp)).of_le_order (by omega : 3+k ≤ n+2+1)
      have hE := mixed_congr_const (s := s) (a := β 0 (0,τ₀,0)+2*Real.pi*jump) hVt hkq
        (f := fun s t ↦ βs s (t/c)) (g := fun s t ↦ F s (t,t/c,σ))
        (fun s t ht ↦ by rw [(hJump' t ht s).1]; dsimp [F]; ring)
      rw [time_localize hc,hE,← Real.norm_eq_abs]
      exact (mixed_time_pull_bound (convex_Icc 0 T₀) hIc hT₀N hIu hVu ha hc hc₁ hσa
        hσc hτI hVt hMapTime hF (fun s t ht τ hτ ↦ by
          change β s (t,τ,0)-_ = β s (t,τ₀,0)-_
          rw [(hFlat t ht s τ hτ).1]) hq).trans (by dsimp [M]; linarith [hBgeo n,tail₀ n])
    · intro i k q hik hq s z hz hzρ
      let F (s : ℝ) (v : StageSlow.Parameter) := iteratedFDeriv ℝ i (fun y ↦ Φ s v y-β s v) z
      have hJ := hJetBound n hKc hKu (IsTubeFamily.of_le hTurn (by omega)) i (by omega) z hz
      have hJs := RelativePhase.phaseJet_family_smooth hL hm₀ hKc hKu hTurn ρ₀
      have hF : JetBound (3+k) (univ ×ˢ K) (uncurry F) (Tail n * normalWeight i ‖z‖) :=
        (phase_normal_bound hKu hρ₁' hBound' (by omega) hz hzρ hJ hJs).of_le_order (by omega)
      rw [StageSlow.tubeJet_localize hc]
      have hCong : EqOn (fun t ↦ iteratedDeriv k
          (fun x ↦ iteratedFDeriv ℝ i (fun y ↦ Φs x (t/c) y-βs x (t/c)) z) s)
          (fun t ↦ iteratedDeriv k (fun x ↦ F x (t,t/c,σ)) s) V := by
        intro t ht
        refine congrArg (fun g ↦ iteratedDeriv k g s) (funext fun x ↦ ?_)
        apply normal_jet_congr hz hzρ
        intro y hy hyρ
        rw [(hJump' t ht x).2 y hy hyρ,(hJump' t ht x).1]
        ring
      rw [iteratedDerivWithin_congr hCong hVt]
      have H := mixed_time_pull_bound (s := s) (convex_Icc 0 T₀) hIc hT₀N hIu hVu ha hc hc₁ hσa
        hσc hτI hVt hMapTime hF (fun x t ht τ hτ ↦ by
          apply normal_jet_congr hz hzρ
          intro y hy hyρ
          obtain ⟨hβ,hφ⟩ := hFlat t ht x τ hτ
          rw [hβ,hφ y hy hyρ]) hq
      exact H.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [hBgeo n,axis₀ n]) (normalWeight_nonneg i hz.le))
  obtain ⟨Φ₀,β₀,hPhase₀,_⟩ := hX.tube
  refine ⟨?_,fun {Φ} {β} hΦβ ↦ ⟨?_,?_⟩⟩
  · intro f hf k hk q hq s t ht
    exact (local_bounds t ht hPhase₀).1 f hf k hk q hq s
  · intro k hk q hq hkq s t ht
    exact (local_bounds t ht hΦβ).2.1 k hk q hq hkq s
  · intro i k q hik hq s z hz hzρ t ht
    simpa only [normalWeight,mul_assoc] using (local_bounds t ht hΦβ).2.2 i k q hik hq s z hz hzρ

end GPFilament
