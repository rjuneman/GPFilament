/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilyChart
public import GPFilament.Approximation.CurveStepFamilyRotation
public import GPFilament.Approximation.CycleGeometry
public import GPFilament.Approximation.CycleFinish
import GPFilament.Inner.RelativePhase
import GPFilament.Inner.RelativePhaseUnique
import GPFilament.Approximation.DefectIncrementBounds
public import GPFilament.Approximation.CurveStepFamilySource

/-! # The curves, velocities and displacement of a family of stages -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.CycleFamily

open PhaseKernel CurveStep ModulationTime MotionTaylor ChartForcing RelativePhase GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def physicalFamilyRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T c : ℝ) (u : ℝ → ℝ × P → E) (s : ℝ) (t : ℝ × P) : E :=
  c⁻¹ • derivWithin (fun τ ↦ u s (τ,t.2)) (Icc 0 T) t.1

theorem physical_family_rate_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set P} {T c : ℝ} {u : ℝ → ℝ × P → E} (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    (hs : ContDiffOn ℝ ∞ (uncurry u) (Domain (Icc 0 T ×ˢ V))) (s : ℝ) {v : ℝ × P}
    (hv : v ∈ Icc 0 T ×ˢ V) :
    physicalFamilyRate T c u s v = familyDirectionalRate (Icc 0 T ×ˢ V) c (1,0) u s v :=
  congrArg (c⁻¹ • ·) (family_time_deriv_eq hT hu hs s hv.1 hv.2)

theorem family_setting_enlarge {L T r ρ G H : ℝ} {V : Set P} {S : SettingFamily P} {b : ℝ → Background}
    {N : ℕ → ℝ} {m : ℕ} (h : IsSettingFamily V L T r ρ N b m G S) (hGH : G ≤ H)
    (hH : S.ε*H ≤ 1) (he : 0 ≤ S.ε) : IsSettingFamily V L T r ρ N b m H S :=
  ⟨fun p hp ↦ stage_setting_enlarge (h.member p hp) hGH hH,h.small,h.slow,
    finite_family_mono h.forcing le_rfl (fun _ _ ↦ mul_le_mul_of_nonneg_left hGH he)⟩

theorem family_base_enlarge {w : ℝ → ℝ} {L r₀ ρ₁ G H A : ℝ} [Fact (0 < L)]
    {V : Set P} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {b : ℝ → Background} {S : SettingFamily P} {X : StageFamily P} {m : ℕ}
    (hε : 0 ≤ S.ε) (hc : 0 ≤ S.c) (hA : 0 ≤ A) (hGH : G ≤ H)
    (h : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X) : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m H A X := by
  have Hη := mul_le_mul_of_nonneg_left hGH (Real.rpow_nonneg hε (5/4:ℝ))
  exact ⟨fun p hp ↦ stage_base_enlarge hε hc hA hGH (h.base p hp),
    ⟨finite_family_mono h.near.1 le_rfl (fun _ _ ↦ Hη),
      finite_family_mono h.near.2 le_rfl (fun _ _ ↦ by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left Hη hc)⟩,
    finite_family_mono h.rest le_rfl (fun _ _ ↦ mul_le_mul_of_nonneg_left hGH (mul_nonneg hε hA)),
    ⟨h.outer.1,fun j hj hj' x hx ↦ (h.outer.2 j hj hj' x hx).trans Hη⟩,
    TubeComparison.field_mono h.correction le_rfl (mul_le_mul_of_nonneg_left hGH (sq_nonneg _))⟩

set_option maxHeartbeats 1500000 in
theorem stage_family_motion {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∃ ρmax > 0, ∀ {V : Set P} {S : SettingFamily P} {r₀ G H A A' η ρ₀ C : ℝ} {n : ℕ} {X Y : StageFamily P}
        {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ},
        IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r → ρ₀ ∈ Ioc 0 ρmax → 7 ≤ n → G ≤ H → S.ε*H ≤ 1 → 0 ≤ η → η ≤ 1 →
        IsSettingFamily V L T₀ r₀ ρ₁ N b (n+10) G S →
        IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (n+10) G A X → IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (n+10) H A' Y →
        IsFamilyPhase V L ρ₀ b (fun _ ↦ C) S 0 Y Φ βₐ →
        IsBoundedFamily (n+10) (fun _ ↦ η) (Icc 0 S.T ×ˢ V) (Y.z-X.z) →
        IsBoundedFamily (n+10) (fun _ ↦ S.c*η) (Icc 0 S.T ×ˢ V)
          (fun s t ↦ derivWithin (fun τ ↦ (Y.z-X.z) s (τ,t.2)) (Icc 0 S.T) t.1) →
        let Γ := chartGeometry L (fun v ↦ b v.1) S.u S.gᵤ S.lamᵤ
        let γ₀ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S X s t).1
        let γ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).1
        let e₁ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).2.1
        let e₂ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).2.2
        let g := γ-γ₀
        IsTubeFamily L n M m₀ (Icc 0 T₀ ×ˢ V) S.lamᵤ (fun s t ↦ (Γ s t).1)
          (fun s t ↦ (Γ s t).2.1.1) (fun s t ↦ (Γ s t).2.1.2) ∧
        IsTubeFamily L n M m₀ (Icc 0 S.T ×ˢ V) Y.lam γ e₁ e₂ ∧
        (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily n M (Icc 0 S.T ×ˢ V) (familyDirectionalRate (Icc 0 S.T ×ˢ V) S.c (1,0) f)) ∧
        (∀ t ∈ Icc 0 S.T ×ˢ V, Periodic (γ₀ · t) L ∧ Periodic (g · t) L) ∧
        IsBoundedFamily n M (Icc 0 S.T ×ˢ V) γ₀ ∧ IsBoundedFamily n M (Icc 0 S.T ×ˢ V) (familyDirectionalRate (Icc 0 S.T ×ˢ V) S.c (1,0) γ₀) ∧
        IsBoundedFamily n (fun j ↦ M j*η) (Icc 0 S.T ×ˢ V) g ∧
        IsBoundedFamily n (fun j ↦ M j*η) (Icc 0 S.T ×ˢ V) (familyDirectionalRate (Icc 0 S.T ×ˢ V) S.c (1,0) g) ∧
        ∀ s, ∀ t ∈ Icc 0 S.T ×ˢ V,
          ‖γ₀ s t - (Γ s (S.c*t.1,t.2)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*H) ∧
          ‖γ s t - (Γ s (S.c*t.1,t.2)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*H) := by
  have hL : 0 < L := Fact.out
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := unturned_family_chart_controls (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose B hB hBack using fun j ↦ fast_background hT₀ hb hc₀' (j+1)
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  let Q (j : ℕ) := B j + (orderBound N (j+10)+1)
  obtain ⟨M₁,hM₁,hFam⟩ := hChart Q
  obtain ⟨ρmax,hρmax,M₂,C₂,hPhase⟩ := relative_phase (P := ℝ × P) hL hm₀ M₁
  let D := max 1 (M₁ 1+M₂ 1)
  let M (j : ℕ) := max (M₁ j) (max (M₂ j) (rotationBound j D ℝ³ * orderBound M₁ j))
  refine ⟨M,fun j ↦ (hM₁ j).trans (le_max_left _ _),ρmax,hρmax,?_⟩
  intro V S r₀ G H A A' η ρ₀ C n X Y Φ βₐ ho hv hne hr₀ hρ hn hGH hεH hη hη₁ hS hX hY hPhaseY hZ hZ' Γ γ₀ γ e₁ e₂ g
  let T := S.T
  let c := S.c
  let K := Icc 0 T ×ˢ V
  let u (s : ℝ) (t : ℝ × P) := S.u s (c*t.1,t.2)
  let b₁ (t : ℝ × P) := b (c*t.1)
  let d := coreConstant w (S.δ/S.ε)
  let δ := |Real.log S.ε|⁻¹
  obtain ⟨p,hpV⟩ := hne
  have hs := hS.member p hpV
  obtain ⟨hc,hc₁,hε,hε₁,hratio,_,hδ,_,_,hp⟩ := curve_scales hs
  have hT : 0 < T := hs.scale.2.2.1
  have he : c*T = T₀ := hs.scale.2.2.2.1
  change 0 < S.ε at hε
  change S.ε^(5/4:ℝ) ≤ S.ε at hp
  have hc' : 0 < c := hc
  have hS' := family_setting_enlarge hS hGH hεH hε.le
  have hKu := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKc := (convex_Icc 0 T).prod hv
  have hKu₀ := (uniqueDiffOn_Icc hT₀).prod ho.uniqueDiffOn
  have hKc₀ := (convex_Icc 0 T₀).prod hv
  have hd := hc₀ _ hratio
  have Hε : S.ε^(5/4:ℝ)*H ≤ 1 := (mul_le_mul_of_nonneg_right hp (by linarith [hs.logs.1])).trans hεH
  have Gε : S.ε^(5/4:ℝ)*G ≤ S.ε^(5/4:ℝ)*H :=
    mul_le_mul_of_nonneg_left hGH (Real.rpow_nonneg hε.le _)
  have hQ (j : ℕ) : B j ≤ Q j := le_add_of_nonneg_right (add_nonneg (orderBound_nonneg N _) zero_le_one)
  have hQ' (j : ℕ) : orderBound N (j+10)+1 ≤ Q j := le_add_of_nonneg_left (hB j)
  have hBounds (k j : ℕ) (hk : k ≤ j+10) : orderBound N k ≤ orderBound N (j+10) := by
    unfold orderBound
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  have hb₁ (j : ℕ) : IsBackgroundFamily L R 𝔞 δ d (j+1) (Q j) K b₁ :=
    let H := background_family_adjoin hT ho.uniqueDiffOn (hB j) (hBack j hc hc₁ he hδ hd).1
    ⟨H.slice,finite_family_mono H.jet le_rfl (fun _ _ ↦ hQ j),finite_family_mono H.curve le_rfl (fun _ _ ↦ hQ j)⟩
  have hb₀ (j : ℕ) (_hj : j ≤ n) : IsBackgroundFamily L R 𝔞 δ d (j+1) (Q j) (Icc 0 T₀ ×ˢ V) (fun v ↦ b v.1) := by
    have H := (hBack j one_pos le_rfl (one_mul T₀) hδ hd).1
    simp only [one_mul] at H
    have H' := background_family_adjoin hT₀ ho.uniqueDiffOn (hB j) H
    exact ⟨H'.slice,finite_family_mono H'.jet le_rfl (fun _ _ ↦ hQ j),finite_family_mono H'.curve le_rfl (fun _ _ ↦ hQ j)⟩
  have hbR (j : ℕ) : IsBoundedFamily (j+1) (fun _ ↦ Q j) K
      (familyDirectionalRate K c (1,0) fun s t ↦ (backgroundJet (b₁ t) δ d s,(b₁ t).c s)) := by
    let f (s t : ℝ) := (backgroundJet (b (c*t)) δ d s,(b (c*t)).c s)
    have h₀ := (hBack j hc hc₁ he hδ hd)
    have hm : MapsTo (ContinuousLinearMap.fst ℝ ℝ P) K (Icc 0 T) := fun _ hz ↦ hz.1
    have hf : ContDiffOn ℝ ∞ (uncurry fun s (v : ℝ × P) ↦ f s v.1) (Domain K) :=
      (hb₁ j).jet.smooth.prodMk (hb₁ j).curve.smooth
    refine family_congr (family_comp (ContinuousLinearMap.fst ℝ ℝ P) (ContinuousLinearMap.norm_fst_le ..)
      hm (uniqueDiffOn_Icc hT) hKu ((hB j).trans (hQ j))
      (finite_family_mono h₀.2 le_rfl (fun _ _ ↦ hQ j))) ?_
    intro z hz
    exact (physical_family_rate_eq hT ho.uniqueDiffOn hf z.1 hz.2).symm
  have hSlow (j : ℕ) (hj : j ≤ n) : IsBoundedFamily (j+9) (fun _ ↦ Q j) (Icc 0 T₀ ×ˢ V) S.u :=
    finite_family_mono hS.slow (by omega) (fun i hi ↦
      (le_orderBound N (show i ≤ j+10 by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (hQ' j)))
  have hu (j : ℕ) (hj : j ≤ n) := rescale_family_time hT₀ hT hc' hc₁ he ho.uniqueDiffOn
    (le_trans (hB j) (hQ j)) (hSlow j hj)
  have hGraph : IsGraphFamily L r K u := graph_small_mono
    (fun t ht ↦ (hS.member t.2 ht.2).graph.1 _ (mul_mem hc he ht.1)) hr₀
  have hCh : IsChartFamily L ρ₁ K b₁ u (fun s t ↦ S.gᵤ s (c*t.1,t.2)) (fun t ↦ S.lamᵤ (c*t.1,t.2)) :=
    fun t ht ↦ (hS.member t.2 ht.2).graph.2 _ (mul_mem hc he ht.1)
  have h0 := hFam (c := 1) (e := (1,0)) hKc₀ hKu₀ hδ hd
    (graph_small_mono (fun t ht ↦ (hS.member t.2 ht.2).graph.1 t.1 ht.1) hr₀)
    (fun t ht ↦ (hS.member t.2 ht.2).graph.2 t.1 ht.1) hb₀ hSlow
  have hSlowFast := hFam (c := c) (e := (1,0)) hKc hKu hδ hd hGraph hCh (fun j _ ↦ hb₁ j) hu
  have stageJets {Z : StageFamily P} {W A₀ : ℝ} (hSW : IsSettingFamily V L T₀ r₀ ρ₁ N b (n+10) W S)
      (hZ : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (n+10) W A₀ Z) (hW : S.ε^(5/4:ℝ)*W ≤ 1)
      (j : ℕ) (hj : j ≤ n) :
      IsBoundedFamily (j+9) (fun _ ↦ Q j) K Z.z ∧
      IsBoundedFamily (j+9) (fun _ ↦ Q j) K (familyDirectionalRate K c (1,0) Z.z) := by
    have H := (stage_family_state_bound hT₀ ho.uniqueDiffOn ⟨p,hpV⟩ hSW hZ (by omega : j+9 ≤ n+10)).mono
      ((add_le_add (hBounds _ _ (by omega)) hW).trans (hQ' j))
    refine ⟨family_of_jet H, family_congr (family_of_jet ((stage_family_physical_rate hT₀ ho.uniqueDiffOn
      ⟨p,hpV⟩ hSW hZ (by omega : j+9+1 ≤ n+10)).mono ((add_le_add le_rfl hW).trans (hQ' j)))) ?_⟩
    exact fun z hz ↦ (physical_family_rate_eq hT ho.uniqueDiffOn H.smooth z.1 hz.2).symm
  have hXj := stageJets hS hX (Gε.trans Hε)
  have hYj := stageJets hS' hY Hε
  have graph {Z : StageFamily P} {W A₀ : ℝ}
      (h : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (n+10) W A₀ Z) : IsGraphFamily L r K Z.z :=
    graph_small_mono (fun t ht ↦ (h.base t.2 ht.2).chart.1 t.1 ht.1) hr₀
  have chart {Z : StageFamily P} {W A₀ : ℝ}
      (h : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (n+10) W A₀ Z) : IsChartFamily L ρ₁ K b₁ Z.z Z.g Z.lam :=
    fun t ht ↦ (h.base t.2 ht.2).chart.2 t.1 ht.1
  have hOld := hFam (c := c) (e := (1,0)) hKc hKu hδ hd (graph hX) (chart hX) (fun j _ ↦ hb₁ j) (fun j hj ↦ (hXj j hj).1)
  have hNew := hFam (c := c) (e := (1,0)) hKc hKu hδ hd (graph hY) (chart hY) (fun j _ ↦ hb₁ j) (fun j hj ↦ (hYj j hj).1)
  have hNewR := hNew.2.1 fun j hj ↦ ⟨hbR j,(hYj j hj).2⟩
  have hOldR := hOld.2.1 fun j hj ↦ ⟨hbR j,(hXj j hj).2⟩
  have hEq : X.z + (Y.z-X.z) = Y.z := by abel
  have hMove := hOld.2.2 hη hη₁ (hEq.symm ▸ graph hY) (hEq.symm ▸ chart hY)
    (finite_family_mono hZ (by omega) (fun _ _ ↦ le_rfl))
  rw [hEq] at hMove
  have hZR := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hKu)
    (jet_of_family (mul_nonneg hc'.le hη) (finite_family_mono hZ' (by omega : n+9 ≤ n+10) (fun _ _ ↦ le_rfl))) c⁻¹
  rw [abs_of_pos (inv_pos.mpr hc'),← mul_assoc,inv_mul_cancel₀ hc'.ne',one_mul] at hZR
  have hZR' : IsBoundedFamily (n+9) (fun _ ↦ η) K (physicalFamilyRate T c (Y.z-X.z)) :=
    family_of_jet (f := physicalFamilyRate T c (Y.z-X.z)) hZR
  have hMover := hMove.2 (fun j hj ↦ ⟨hbR j,(hXj j hj).2⟩)
    (family_congr hZR' (fun v hv ↦ (physical_family_rate_eq (c := c) hT ho.uniqueDiffOn hZ.smooth v.1 hv.2).symm))
  let γ₁ (s : ℝ) (t : ℝ × P) := (chartGeometry L b₁ Y.z Y.g Y.lam s t).1
  let E₁ (s : ℝ) (t : ℝ × P) := (chartGeometry L b₁ Y.z Y.g Y.lam s t).2.1.1
  let E₂ (s : ℝ) (t : ℝ × P) := (chartGeometry L b₁ Y.z Y.g Y.lam s t).2.1.2
  have hNewT : IsTubeFamily L n M₁ m₀ K Y.lam γ₁ E₁ E₂ := hNew.1
  obtain ⟨turn,Φ',β',hPh,hBnd⟩ := hPhase (show K.Nonempty from ⟨(0,p),⟨le_rfl,hT.le⟩,hpV⟩)
    hKc hKu (IsTubeFamily.of_le hNewT hn)
  have hBP := (hBnd 0 (IsTubeFamily.of_le hNewT hn)).2
  have hPh' := phase_restrict hPh hBP hρ.2 (le_rfl (a := C₂ 0))
  have hTurn : turn = S.n :=
    (relative_phase_unique hL hm₀ hρ.1 hKc ⟨(0,p),⟨le_rfl,hT.le⟩,hpV⟩ hKu
      (IsTubeFamily.of_le hNewT hn) hPh'.1 hPhaseY.1 hPh'.2 (hPhaseY.2 0 le_rfl)).1
  subst turn
  have htube : IsTubeFamily L n M₂ m₀ K Y.lam γ e₁ e₂ := by
    have HH := (hBnd (n-7) (IsTubeFamily.of_le hNewT (by omega))).1
    exact IsTubeFamily.of_le HH (by omega)
  have hD : 1 ≤ D := le_max_left _ _
  have hnB : |turnFrequency L S.n| ≤ D :=
    (turn_bound_of_families hKu ⟨(0,p),⟨le_rfl,hT.le⟩,hpV⟩
      (IsTubeFamily.of_le hNewT (by omega)) (IsTubeFamily.of_le htube (by omega))).trans (le_max_right _ _)
  have hRateT := family_turned_rate_bounds (K := K) (e := (1,0)) hKu hD hnB hNewT.fst.smooth hNewT.snd.smooth hNewR.2.1 hNewR.2.2
  have hM0 (j : ℕ) : M₁ j ≤ M j := le_max_left _ _
  have hM2 (j : ℕ) : M₂ j ≤ M j := (le_max_left _ _).trans (le_max_right _ _)
  have hMR (j : ℕ) : rotationBound j D ℝ³ * orderBound M₁ j ≤ M j :=
    (le_max_right _ _).trans (le_max_right _ _)
  have widen {F : ℝ → ℝ × P → ℝ³} {V : Set (ℝ × P)} (h : IsBoundedFamily n M₁ V F) :=
    finite_family_mono h le_rfl (fun j _ ↦ hM0 j)
  have hA₁ := h0.1
  have hγold : IsBoundedFamily n M₁ K γ₀ := hOld.1.curve
  have hγoldr : IsBoundedFamily n M₁ K (familyDirectionalRate K c (1,0) γ₀) := hOldR.1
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
  · have closer {Z : StageFamily P} {W A₀ : ℝ}
        (hZ : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S (n+10) W A₀ Z) (hW : 1 ≤ W)
        (hW' : S.ε^(5/4:ℝ)*W ≤ S.ε^(5/4:ℝ)*H) :
        ∀ s, ∀ t ∈ K, ‖(familyGeometry L b S Z s t).1-(Γ s (c*t.1,t.2)).1‖ ≤ M 0*(S.ε^(5/4:ℝ)*H) := by
      let z (s : ℝ) (t : ℝ × P) := Z.z s t - u s t
      have hEqZ : u+z = Z.z := by
        funext s t
        change u s t+(Z.z s t-u s t) = Z.z s t
        abel
      have hW₀ : 0 ≤ S.ε^(5/4:ℝ)*W := by positivity
      have hE := hSlowFast.2.2 hW₀ (hW'.trans Hε)
        (hEqZ.symm ▸ graph hZ) (hEqZ.symm ▸ chart hZ)
        (finite_family_mono hZ.near.1 (by omega) (fun _ _ ↦ le_rfl))
      rw [hEqZ] at hE
      intro s t ht
      have H := hE.1.bound 0 (Nat.zero_le _) (s,t) ⟨mem_univ _,ht⟩
      rw [norm_iteratedFDerivWithin_zero] at H
      exact H.trans (mul_le_mul (hM0 0) hW' hW₀ ((hM₁ 0).trans (hM0 0)))
    intro s t ht
    exact ⟨closer hX hs.logs.1 Gε s t ht,closer hY (hs.logs.1.trans hGH) le_rfl s t ht⟩

end GPFilament.CycleFamily
