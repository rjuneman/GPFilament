/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleGeometry
public import GPFilament.Approximation.CurveStepFamily

/-! # Chart comparison at the old, new, and slow curves -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.Cycle

open PhaseKernel CurveStep ModulationTime MotionTaylor ChartForcing RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

set_option maxHeartbeats 1500000 in
theorem stage_motion {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∃ ρmax > 0, ∀ {S : StageSetting} {r₀ G H A A' η ρ₀ C : ℝ} {n : ℕ} {X Y : StageData}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ},
        r₀ ≤ r → ρ₀ ∈ Ioc 0 ρmax → 7 ≤ n → G ≤ H → S.ε*H ≤ 1 → 0 ≤ η → η ≤ 1 →
        IsStageSetting L T₀ r₀ ρ₁ N b (n+10) G S →
        IsStageBase w L r₀ ρ₁ 𝔾 b S (n+10) G A X → IsStageBase w L r₀ ρ₁ 𝔾 b S (n+10) H A' Y →
        IsStagePhase L ρ₀ b (fun _ ↦ C) S 0 Y Φ βₐ →
        IsBoundedFamily (n+10) (fun _ ↦ η) (Icc 0 S.T) (Y.z-X.z) →
        IsBoundedFamily (n+10) (fun _ ↦ S.c*η) (Icc 0 S.T)
          (fun s t ↦ derivWithin ((Y.z-X.z) s) (Icc 0 S.T) t) →
        let Γ := chartGeometry L b S.u S.gᵤ S.lamᵤ
        let γ₀ (s t : ℝ) := (stageGeometry L b S X s t).1
        let γ (s t : ℝ) := (stageGeometry L b S Y s t).1
        let e₁ (s t : ℝ) := (stageGeometry L b S Y s t).2.1
        let e₂ (s t : ℝ) := (stageGeometry L b S Y s t).2.2
        let g := γ-γ₀
        IsTubeFamily L n M m₀ (Icc 0 T₀) S.lamᵤ (fun s t ↦ (Γ s t).1)
          (fun s t ↦ (Γ s t).2.1.1) (fun s t ↦ (Γ s t).2.1.2) ∧
        IsTubeFamily L n M m₀ (Icc 0 S.T) Y.lam γ e₁ e₂ ∧
        (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³)), IsBoundedFamily n M (Icc 0 S.T) (physicalRate S.T S.c f)) ∧
        (∀ t ∈ Icc 0 S.T, Periodic (γ₀ · t) L ∧ Periodic (g · t) L) ∧
        IsBoundedFamily n M (Icc 0 S.T) γ₀ ∧ IsBoundedFamily n M (Icc 0 S.T) (physicalRate S.T S.c γ₀) ∧
        IsBoundedFamily n (fun j ↦ M j*η) (Icc 0 S.T) g ∧
        IsBoundedFamily n (fun j ↦ M j*η) (Icc 0 S.T) (physicalRate S.T S.c g) ∧
        ∀ s, ∀ t ∈ Icc 0 S.T,
          ‖γ₀ s t - (Γ s (S.c*t)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*H) ∧
          ‖γ s t - (Γ s (S.c*t)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*H) := by
  have hL : 0 < L := Fact.out
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := unturned_chart_controls (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose B hB hBack using fun j ↦ fast_background hT₀ hb hc₀' (j+1)
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  let Q (j : ℕ) := B j + (orderBound N (j+10)+1)
  obtain ⟨M₁,hM₁,hFam⟩ := hChart Q
  obtain ⟨ρmax,hρmax,M₂,C₂,hPhase⟩ := relative_phase (P := ℝ) hL hm₀ M₁
  let D := max 1 (M₁ 1+M₂ 1)
  let M (j : ℕ) := max (M₁ j) (max (M₂ j) (rotationBound j D ℝ³ * orderBound M₁ j))
  refine ⟨M,fun j ↦ (hM₁ j).trans (le_max_left _ _),ρmax,hρmax,?_⟩
  intro S r₀ G H A A' η ρ₀ C n X Y Φ βₐ hr₀ hρ hn hGH hεH hη hη₁ hS hX hY hPhaseY hZ hZ' Γ γ₀ γ e₁ e₂ g
  let T := S.T
  let c := S.c
  let K := Icc 0 T
  let u (s t : ℝ) := S.u s (c*t)
  let b₁ (t : ℝ) := b (c*t)
  let d := coreConstant w (S.δ/S.ε)
  let δ := |Real.log S.ε|⁻¹
  have hS' := stage_setting_enlarge hS hGH hεH
  obtain ⟨hc,hc₁,hε,hε₁,hratio,_,hδ,_,_,hp⟩ := curve_scales hS
  have hT := hS.scale.2.2.1
  have he := hS.scale.2.2.2.1
  have hd := hc₀ _ hratio
  have Hε : S.ε^(5/4:ℝ)*H ≤ 1 := (mul_le_mul_of_nonneg_right hp (by linarith [hS.logs.1])).trans hεH
  have Gε : S.ε^(5/4:ℝ)*G ≤ S.ε^(5/4:ℝ)*H :=
    mul_le_mul_of_nonneg_left hGH (Real.rpow_nonneg hε.le _)
  have hQ (j : ℕ) : B j ≤ Q j := le_add_of_nonneg_right (add_nonneg (orderBound_nonneg N _) zero_le_one)
  have hQ' (j : ℕ) : orderBound N (j+10)+1 ≤ Q j := le_add_of_nonneg_left (hB j)
  have hBounds (k j : ℕ) (hk : k ≤ j+10) : orderBound N k ≤ orderBound N (j+10) := by
    unfold orderBound
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  have hb₁ (j : ℕ) (hj : j ≤ n) : IsBackgroundFamily L R 𝔞 δ d (j+1) (Q j) K b₁ :=
    let H := (hBack j hc hc₁ he hδ hd).1
    ⟨H.slice,finite_family_mono H.jet le_rfl (fun _ _ ↦ hQ j),finite_family_mono H.curve le_rfl (fun _ _ ↦ hQ j)⟩
  have hb₀ (j : ℕ) (_hj : j ≤ n) : IsBackgroundFamily L R 𝔞 δ d (j+1) (Q j) (Icc 0 T₀) b := by
    have H := (hBack j one_pos le_rfl (one_mul T₀) hδ hd).1
    simp only [one_mul] at H
    exact ⟨H.slice,finite_family_mono H.jet le_rfl (fun _ _ ↦ hQ j),finite_family_mono H.curve le_rfl (fun _ _ ↦ hQ j)⟩
  have hbR (j : ℕ) : IsBoundedFamily (j+1) (fun _ ↦ Q j) K
      (physicalRate T c fun s t ↦ (backgroundJet (b₁ t) δ d s,(b₁ t).c s)) :=
    finite_family_mono (hBack j hc hc₁ he hδ hd).2 le_rfl (fun _ _ ↦ hQ j)
  have hSlow (j : ℕ) (hj : j ≤ n) : IsBoundedFamily (j+9) (fun _ ↦ Q j) (Icc 0 T₀) S.u :=
    finite_family_mono hS.slow (by omega) (fun i hi ↦
      (le_orderBound N (show i ≤ j+10 by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (hQ' j)))
  have hu (j : ℕ) (hj : j ≤ n) := family_rescale hT₀ hT hc hc₁ he
    (le_trans (hB j) (hQ j)) (hSlow j hj)
  have hGraph : IsGraphFamily L r K u := graph_small_mono
    (fun t ht ↦ hS.graph.1 _ (mul_mem hc he ht)) hr₀
  have hCh : IsChartFamily L ρ₁ K b₁ u (fun s t ↦ S.gᵤ s (c*t)) (fun t ↦ S.lamᵤ (c*t)) :=
    fun t ht ↦ hS.graph.2 _ (mul_mem hc he ht)
  have h0 := hFam (c := 1) hT₀ hδ hd (graph_small_mono hS.graph.1 hr₀) hS.graph.2 hb₀ hSlow
  have hSlowFast := hFam (c := c) hT hδ hd hGraph hCh hb₁ hu
  have stageJets {Z : StageData} {W A₀ : ℝ} (hSW : IsStageSetting L T₀ r₀ ρ₁ N b (n+10) W S)
      (hZ : IsStageBase w L r₀ ρ₁ 𝔾 b S (n+10) W A₀ Z) (hW : S.ε^(5/4:ℝ)*W ≤ 1)
      (j : ℕ) (hj : j ≤ n) :
      IsBoundedFamily (j+9) (fun _ ↦ Q j) K Z.z ∧
      IsBoundedFamily (j+9) (fun _ ↦ Q j) K (physicalRate T c Z.z) :=
    ⟨family_of_jet ((state_bound hT₀ hSW hZ (by omega : j+9 ≤ n+10)).mono
      ((add_le_add (hBounds _ _ (by omega)) hW).trans (hQ' j))),
      family_of_jet ((graph_physical_rate hT₀ hSW hZ (by omega : j+9+1 ≤ n+10)).mono
        ((add_le_add le_rfl hW).trans (hQ' j)))⟩
  have hXj := stageJets hS hX (Gε.trans Hε)
  have hYj := stageJets hS' hY Hε
  have hOld := hFam (c := c) hT hδ hd (graph_small_mono hX.chart.1 hr₀) hX.chart.2 hb₁ (fun j hj ↦ (hXj j hj).1)
  have hNew := hFam (c := c) hT hδ hd (graph_small_mono hY.chart.1 hr₀) hY.chart.2 hb₁ (fun j hj ↦ (hYj j hj).1)
  have hNewR := hNew.2.1 fun j hj ↦ ⟨hbR j,(hYj j hj).2⟩
  have hOldR := hOld.2.1 fun j hj ↦ ⟨hbR j,(hXj j hj).2⟩
  have hEq : X.z + (Y.z-X.z) = Y.z := by abel
  have hMove := hOld.2.2 hη hη₁ (hEq.symm ▸ graph_small_mono hY.chart.1 hr₀) (hEq.symm ▸ hY.chart.2)
    (finite_family_mono hZ (by omega) (fun _ _ ↦ le_rfl))
  rw [hEq] at hMove
  have hMover := hMove.2 (fun j hj ↦ ⟨hbR j,(hXj j hj).2⟩)
    (scaled_difference_rate hT hc hη (finite_family_mono hZ' (by omega) (fun _ _ ↦ le_rfl)))
  let γ₁ (s t : ℝ) := (chartGeometry L b₁ Y.z Y.g Y.lam s t).1
  let E₁ (s t : ℝ) := (chartGeometry L b₁ Y.z Y.g Y.lam s t).2.1.1
  let E₂ (s t : ℝ) := (chartGeometry L b₁ Y.z Y.g Y.lam s t).2.1.2
  have hNewT : IsTubeFamily L n M₁ m₀ K Y.lam γ₁ E₁ E₂ := hNew.1
  obtain ⟨turn,Φ',β',hPh,hBnd⟩ := hPhase (show K.Nonempty from ⟨0,le_rfl,hT.le⟩)
    (convex_Icc 0 T) (uniqueDiffOn_Icc hT) (IsTubeFamily.of_le hNewT hn)
  have hBP := (hBnd 0 (IsTubeFamily.of_le hNewT hn)).2
  have hPh' := phase_restrict hPh hBP hρ.2 (le_rfl (a := C₂ 0))
  have hTurn : turn = S.n :=
    (relative_phase_unique hL hm₀ hρ.1 (convex_Icc 0 T) ⟨0,le_rfl,hT.le⟩ (uniqueDiffOn_Icc hT)
      (IsTubeFamily.of_le hNewT hn) hPh'.1 hPhaseY.1 hPh'.2 (hPhaseY.2 0 le_rfl)).1
  subst turn
  have htube : IsTubeFamily L n M₂ m₀ K Y.lam γ e₁ e₂ := by
    have HH := (hBnd (n-7) (IsTubeFamily.of_le hNewT (by omega))).1
    exact IsTubeFamily.of_le HH (by omega)
  have hD : 1 ≤ D := le_max_left _ _
  have hnB : |turnFrequency L S.n| ≤ D :=
    (turn_bound_of_families (uniqueDiffOn_Icc hT) ⟨0,le_rfl,hT.le⟩
      (IsTubeFamily.of_le hNewT (by omega)) (IsTubeFamily.of_le htube (by omega))).trans (le_max_right _ _)
  have hRateT := cycle_turn_rates hT hD hnB hNewT.fst.smooth hNewT.snd.smooth hNewR.2.1 hNewR.2.2
  have hM0 (j : ℕ) : M₁ j ≤ M j := le_max_left _ _
  have hM2 (j : ℕ) : M₂ j ≤ M j := (le_max_left _ _).trans (le_max_right _ _)
  have hMR (j : ℕ) : rotationBound j D ℝ³ * orderBound M₁ j ≤ M j :=
    (le_max_right _ _).trans (le_max_right _ _)
  have widen {F : ℝ → ℝ → ℝ³} {V : Set ℝ} (h : IsBoundedFamily n M₁ V F) :=
    finite_family_mono h le_rfl (fun j _ ↦ hM0 j)
  have hA₁ := h0.1
  have hγold : IsBoundedFamily n M₁ K γ₀ := hOld.1.curve
  have hγoldr : IsBoundedFamily n M₁ K (physicalRate T c γ₀) := hOldR.1
  refine ⟨⟨hA₁.framed,hA₁.periodic,hA₁.chord,widen hA₁.curve,widen hA₁.fst,widen hA₁.snd⟩,
    ⟨htube.framed,htube.periodic,htube.chord,finite_family_mono htube.curve le_rfl (fun j _ ↦ hM2 j),
      finite_family_mono htube.fst le_rfl (fun j _ ↦ hM2 j),finite_family_mono htube.snd le_rfl (fun j _ ↦ hM2 j)⟩,
    ?_,?_,widen hγold,widen hγoldr,?_,?_,?_⟩
  · intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ ∨ f = e₁ ∨ f = e₂)
      with rfl | rfl | rfl
    · exact widen hNewR.1
    · exact finite_family_mono hRateT.1 le_rfl (fun j _ ↦ hMR j)
    · exact finite_family_mono hRateT.2 le_rfl (fun j _ ↦ hMR j)
  · intro t ht
    exact ⟨(hOld.1.periodic t ht).1,(htube.periodic t ht).1.sub (hOld.1.periodic t ht).1⟩
  · exact finite_family_mono hMove.1 le_rfl (fun j _ ↦ mul_le_mul_of_nonneg_right (hM0 j) hη)
  · exact finite_family_mono hMover le_rfl (fun j _ ↦ mul_le_mul_of_nonneg_right (hM0 j) hη)
  · have closer {Z : StageData} {W A₀ : ℝ}
        (hZ : IsStageBase w L r₀ ρ₁ 𝔾 b S (n+10) W A₀ Z) (hW : 1 ≤ W)
        (hW' : S.ε^(5/4:ℝ)*W ≤ S.ε^(5/4:ℝ)*H) :
        ∀ s, ∀ t ∈ K, ‖(stageGeometry L b S Z s t).1-(Γ s (c*t)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*H) := by
      let z (s t : ℝ) := Z.z s t - u s t
      have hEqZ : u+z = Z.z := by
        funext s t
        change u s t+(Z.z s t-u s t) = Z.z s t
        abel
      have hW₀ : 0 ≤ S.ε^(5/4:ℝ)*W := by positivity
      have hE := hSlowFast.2.2 hW₀ (hW'.trans Hε)
        (hEqZ.symm ▸ graph_small_mono hZ.chart.1 hr₀) (hEqZ.symm ▸ hZ.chart.2)
        (finite_family_mono hZ.near.1 (by omega) (fun _ _ ↦ le_rfl))
      rw [hEqZ] at hE
      intro s t ht
      have H := hE.1.bound 0 (Nat.zero_le _) (s,t) ⟨mem_univ _,ht⟩
      rw [norm_iteratedFDerivWithin_zero] at H
      exact H.trans (mul_le_mul (hM0 0) hW' hW₀ ((hM₁ 0).trans (hM0 0)))
    intro s t ht
    exact ⟨closer hX hS.logs.1 Gε s t ht,closer hY hS'.logs.1 le_rfl s t ht⟩

end GPFilament.Cycle
