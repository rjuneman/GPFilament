/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyChartBackground
public import GPFilament.Approximation.StageResidualFamilyGeometry
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CurveStepFamilyRotation

/-! # Joint geometry of the unturned chart of a stage -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel CurveStep ModulationTime ChartMotion ChartForcing
open StageResidualFamily (stage_background_time_rate)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem stage_chart_geometry {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ}
    [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {V : Set P} {S : SettingFamily P} {X : StageFamily P} {G A r₀ : ℝ} {m n : ℕ},
      IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r → n+10 ≤ m →
      IsSettingFamily V L T₀ r₀ ρ₁ N b m G S →
      IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X →
      let K := Icc 0 S.T ×ˢ V
      let Γ := chartGeometry L (fun q ↦ b (S.c*q.1)) X.z X.g X.lam
      let γ (s : ℝ) (q : ℝ × P) := (Γ s q).1
      let e₁ (s : ℝ) (q : ℝ × P) := (Γ s q).2.1.1
      let e₂ (s : ℝ) (q : ℝ × P) := (Γ s q).2.1.2
      IsTubeFamily L n M m₀ K X.lam γ e₁ e₂ := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := family_chart_orders (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  have hc₀' := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  choose B hB hBack using fun k ↦ stage_background_time_rate (P := P) hT₀ hb hc₀' (k+1)
  refine ⟨min r ρ,lt_min hr h𝔾.pos.1,m₀,hm₀,?_⟩
  intro N
  let J (k : ℕ) := orderBound N (k+10)+1
  let F (k : ℕ) := B k + J k
  obtain ⟨M,hM,H⟩ := hChart F
  refine ⟨M,hM,?_⟩
  intro V S X G A r₀ m n ho hv hne hr₀ hm hS hX K Γ γ e₁ e₂
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,_,_,hRatio,_,hδ,hηe,hq₁,_⟩ := curve_scales hs
  have hT : 0 < S.T := hs.scale.2.2.1
  have hce : S.c*S.T = T₀ := hs.scale.2.2.2.1
  have hη := hηe.trans hq₁
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  let d := coreConstant w (S.δ/S.ε)
  let b₀ (v : ℝ × P) := b (S.c*v.1)
  let δ := |Real.log S.ε|⁻¹
  have hJ (k : ℕ) : 0 ≤ J k := add_nonneg (orderBound_nonneg _ _) zero_le_one
  have hBF k : B k ≤ F k := by dsimp [F]; linarith [hJ k]
  have hJF k : J k ≤ F k := le_add_of_nonneg_left (hB k)
  have hBG (k : ℕ) := hBack k ho.uniqueDiffOn hc hc₁ hce hδ (hc₀ _ hRatio)
  have hBn (k : ℕ) : IsBackgroundFamily L R 𝔞 δ d (k+1) (F k) K b₀ :=
    ⟨(hBG k).1.slice, finite_family_mono (hBG k).1.jet le_rfl (fun _ _ ↦ hBF k),
      finite_family_mono (hBG k).1.curve le_rfl (fun _ _ ↦ hBF k)⟩
  have hz (k : ℕ) (hk : k ≤ n) : JetBound (k+9) (univ ×ˢ K) (uncurry X.z) (J k) := by
    refine (stage_family_state_bound hT₀ ho.uniqueDiffOn ⟨p,hp⟩ hS hX
      (by omega : k+9 ≤ m)).mono (add_le_add ?_ hη)
    unfold orderBound
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  have hGraph : IsGraphFamily L r₀ K X.z :=
    fun v hq ↦ (hX.base v.2 hq.2).chart.1 v.1 hq.1
  have zeroRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (k j : ℕ) (u : ℝ → ℝ × P → E) :
      IsBoundedFamily j (fun _ ↦ F k) K (familyDirectionalRate K 1 0 u) := by
    have hF : 0 ≤ F k := (hJ k).trans (hJF k)
    have hZero : JetBound j ((univ : Set ℝ) ×ˢ K) (fun _ ↦ (0:E)) 0 := by
      simpa only [norm_zero] using JetBound.const (N := j) (S := (univ : Set ℝ) ×ˢ K) (0:E)
    refine family_of_jet ((hZero.mono hF).congr ?_)
    intro x _
    change (1:ℝ)⁻¹ • fderivWithin ℝ (u x.1) K x.2 (0 : ℝ × P) = 0
    simp
  obtain ⟨g,lam,hc₁',hTube,_,_,_⟩ :=
    H (c := 1) (e := 0) ((convex_Icc 0 S.T).prod hv) hK
      (show K.Nonempty from ⟨(0,p),⟨le_rfl,hT.le⟩,hp⟩)
      hδ (hc₀ _ hRatio) (graph_small_mono hGraph (hr₀.trans (min_le_left _ _)))
      (fun k _ ↦ hBn k) (fun k hk ↦ family_of_jet ((hz k hk).mono (hJF k)))
      (fun k _ ↦ zeroRate k (k+1) _)
      (fun k _ ↦ zeroRate k (k+9) X.z)
  let Γ' := chartGeometry L b₀ X.z g lam
  have hSame (v : ℝ × P) (hq : v ∈ K) : ((g · v),lam v) = ((X.g · v),X.lam v) :=
    (chart_slice_unique h𝔾 (hBn 0) (hr₀.trans (min_le_right _ _)) hGraph (hz n le_rfl).smooth hq).unique
      (hc₁' v hq) ((hX.base v.2 hq.2).chart.2 v.1 hq.1)
  have EqΓ (s : ℝ) (v : ℝ × P) (hq : v ∈ K) : Γ' s v = Γ s v := by
    have h₁' : (g · v) = (X.g · v) := congrArg Prod.fst (hSame v hq)
    have h₂' : lam v = X.lam v := congrArg Prod.snd (hSame v hq)
    simp only [Γ',Γ,chartGeometry,b₀,h₁',h₂']
  have Eqγ s v hv₀ := congrArg Prod.fst (EqΓ s v hv₀)
  have Eq₁ s v hv₀ := congrArg (fun z : GeometryValue ↦ z.2.1.1) (EqΓ s v hv₀)
  have Eq₂ s v hv₀ := congrArg (fun z : GeometryValue ↦ z.2.1.2) (EqΓ s v hv₀)
  have eqFun (u u' : ℝ → ℝ × P → ℝ³) (hEq : ∀ s v, v ∈ K → u' s v = u s v)
      (v : ℝ × P) (hv₀ : v ∈ K) : (u' · v) = (u · v) := funext (fun s ↦ hEq s v hv₀)
  refine ⟨?_,?_,?_,family_congr hTube.curve (fun z hz₀ ↦ (Eqγ z.1 z.2 hz₀.2).symm),
    family_congr hTube.fst (fun z hz₀ ↦ (Eq₁ z.1 z.2 hz₀.2).symm),
    family_congr hTube.snd (fun z hz₀ ↦ (Eq₂ z.1 z.2 hz₀.2).symm)⟩
  · intro v hv₀
    rw [← eqFun _ _ Eqγ v hv₀,← eqFun _ _ Eq₁ v hv₀,← eqFun _ _ Eq₂ v hv₀,
      ← (show lam v = X.lam v from congrArg Prod.snd (hSame v hv₀))]
    exact hTube.framed v hv₀
  · intro v hv₀
    rw [← eqFun _ _ Eqγ v hv₀,← eqFun _ _ Eq₁ v hv₀,← eqFun _ _ Eq₂ v hv₀]
    exact hTube.periodic v hv₀
  · intro v hv₀ s a ha
    change m₀ * |a| ≤ ‖(Γ (s+a) v).1 - (Γ s v).1‖
    rw [← Eqγ (s+a) v hv₀,← Eqγ s v hv₀]
    exact hTube.chord v hv₀ s a ha

end GPFilament.TerminalStageFamily

end
