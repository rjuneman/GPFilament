/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyChartBackground
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.MotionFamilyModel

/-! # The joint distance from the reference chart -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel CurveStep ModulationTime ChartMotion ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At fixed time, the jet in the curve variable and the parameter retains the joint bound. -/
theorem freeze_time_bound {V : Set P} {T B : ℝ} {n : ℕ} {u : ℝ → ℝ × P → F}
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hu : JetBound n (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry u) B) :
    IsBoundedFamily n (fun _ ↦ B) V (fun s p ↦ u s (τ,p)) := by
  let L : (ℝ × P) →L[ℝ] (ℝ × (ℝ × P)) :=
    (fst ℝ ℝ P).prod ((inr ℝ ℝ P).comp (snd ℝ ℝ P))
  let A := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × P) (0,τ,0)
  have he (z : ℝ × P) : A z = (z.1,τ,z.2) := by
    change (z.1+0,0+τ,z.2+0) = _
    simp
  have hn : ‖A.contLinear‖ ≤ 1 := by
    change ‖L+0‖ ≤ 1
    rw [add_zero]
    refine L.opNorm_le_bound zero_le_one fun z ↦ ?_
    change ‖(z.1,(0:ℝ),z.2)‖ ≤ 1*‖z‖
    simp [Prod.norm_def]
  refine family_of_jet ((hu.affine A (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV))
    (uniqueDiffOn_univ.prod hV) (fun z hz ↦ by rw [he]; exact ⟨hz.1,hτ,hz.2⟩) hn).congr ?_)
  intro z _
  change u z.1 (τ,z.2) = uncurry u (A z)
  rw [he]
  rfl

theorem chart_distance {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∀ N : ℕ → ℝ, ∀ n : ℕ, ∃ C ≥ 0,
      ∀ {V : Set P} {S : SettingFamily P} {X : StageFamily P} {G A r₀ : ℝ} {m : ℕ}
        {u₀ : ℝ → ℝ × P → ℝ² × ℝ} {g₀ : ℝ → ℝ × P → ℝ} {lam₀ : ℝ × P → ℝ},
      IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r → n+9 ≤ m → 2*G*S.ε ≤ 1 →
      IsSettingFamily V L T₀ r₀ ρ₁ N b m G S →
      IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X →
      IsGraphFamily L r₀ (Icc 0 T₀ ×ˢ V) u₀ →
      IsChartFamily L ρ₁ (Icc 0 T₀ ×ˢ V) (fun v ↦ b v.1) u₀ g₀ lam₀ →
      IsBoundedFamily m N (Icc 0 T₀ ×ˢ V) u₀ →
      IsBoundedFamily m (fun _ ↦ G*S.ε) (Icc 0 T₀ ×ˢ V) (S.u-u₀) →
      ∀ t ∈ Icc 0 T₀, IsBoundedFamily n (fun _ ↦ C*G*S.ε) V
        (fun s p ↦ (familyGeometry L b S X s (t/S.c,p)).1 -
          (chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s (t,p)).1) := by
  obtain ⟨r,hr,hrρ,m₀,hm₀,hChart⟩ := chart_family (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,?_⟩
  intro N n
  have hc₀' := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨B,hB,hBack⟩ := backgrounds_rescaled hT₀ hc₀' hb (n+1)
  let J := B+orderBound N (n+9)
  obtain ⟨C,H⟩ := hChart n J
  refine ⟨2*max 0 C,by positivity,?_⟩
  intro V S X G A r₀ m u₀ g₀ lam₀ ho hv hne hr₀ hm hSmall hS hX hu₀ hg₀ hb₀ hDiff
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  obtain ⟨hc,hc₁,he,_,hRatio,_,hδ,_,_,hePow⟩ := curve_scales hs
  have hT : 0 < S.T := hs.scale.2.2.1
  have hce : S.c*S.T = T₀ := hs.scale.2.2.2.1
  have hG₀ : 0 ≤ G := zero_le_one.trans hs.logs.1
  have hε₀ : 0 ≤ S.ε := he.le
  let K := Icc 0 S.T ×ˢ V
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKc : Convex ℝ K := (convex_Icc 0 S.T).prod hv
  have hm₀' (q : ℝ × P) (hq : q ∈ K) : (S.c*q.1,q.2) ∈ Icc 0 T₀ ×ˢ V :=
    ⟨mul_mem hc hce hq.1,hq.2⟩
  let B₀ (q : ℝ × P) := b (S.c*q.1)
  let u (s : ℝ) (q : ℝ × P) := u₀ s (S.c*q.1,q.2)
  let g (s : ℝ) (q : ℝ × P) := g₀ s (S.c*q.1,q.2)
  let lam (q : ℝ × P) := lam₀ (S.c*q.1,q.2)
  let η := 2*G*S.ε
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hGε : 0 ≤ G*S.ε := by positivity
  have hη' : 0 ≤ S.ε^(5/4:ℝ)*G := by positivity
  have hJ : 0 ≤ J := add_nonneg hB (orderBound_nonneg _ _)
  have hBJ : B ≤ J := le_add_of_nonneg_right (orderBound_nonneg _ _)
  have hBkg := background_family_adjoin hT ho.uniqueDiffOn hB (hBack hδ (hc₀ _ hRatio) hc hc₁ hce)
  have hBkg' : IsBackgroundFamily L R 𝔞 |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε)) (n+1) J K B₀ :=
    ⟨hBkg.slice,finite_family_mono hBkg.jet le_rfl (fun _ _ ↦ hBJ),
      finite_family_mono hBkg.curve le_rfl (fun _ _ ↦ hBJ)⟩
  have hU : IsGraphFamily L r K u := graph_small_mono (fun q hq ↦ hu₀ _ (hm₀' q hq)) hr₀
  have hC : IsChartFamily L ρ₁ K B₀ u g lam := fun q hq ↦ hg₀ _ (hm₀' q hq)
  have hu : IsBoundedFamily (n+9) (fun _ ↦ J) K u :=
    rescale_family_time hT₀ hT hc hc₁ hce ho.uniqueDiffOn hJ
      (finite_family_mono hb₀ hm (fun i hi ↦ (le_orderBound N hi).trans (le_add_of_nonneg_left hB)))
  let v (s : ℝ) (q : ℝ × P) := S.u s (S.c*q.1,q.2)
  let h := X.z-u
  have hNear := jet_of_family hη' (finite_family_mono hX.near.1 hm (fun _ _ ↦ le_rfl))
  have hDiff' := jet_of_family hGε (rescale_family_time hT₀ hT hc hc₁ hce ho.uniqueDiffOn hGε
    (finite_family_mono hDiff hm (fun _ _ ↦ le_rfl)))
  have hInc : IsBoundedFamily (n+9) (fun _ ↦ η) K h := by
    refine family_of_jet (((hNear.add hDiff' (uniqueDiffOn_univ.prod hKu)).mono ?_).congr ?_)
    · have hpow : S.ε^(5/4:ℝ)*G ≤ S.ε*G := mul_le_mul_of_nonneg_right hePow hG₀
      dsimp [η]
      linarith only [hpow]
    · intro z _
      change X.z z.1 z.2 - u z.1 z.2 = X.z z.1 z.2-v z.1 z.2+(v z.1 z.2-u z.1 z.2)
      abel
  have hEq : u+h = X.z := by dsimp [h]; abel
  have hXg : IsGraphFamily L r K (u+h) :=
    hEq.symm ▸ graph_small_mono (fun q hq ↦ (hX.base q.2 hq.2).chart.1 q.1 hq.1) hr₀
  have hXc : IsChartFamily L ρ₁ K B₀ (u+h) X.g X.lam :=
    hEq.symm ▸ (fun q hq ↦ (hX.base q.2 hq.2).chart.2 q.1 hq.1)
  obtain ⟨g',lam',hC',_,_,_,hBound⟩ := H hδ (hc₀ _ hRatio) hKc hKu hBkg' hU hu
  have hSame (q : ℝ × P) (hq : q ∈ K) : ((g' · q),lam' q) = ((g · q),lam q) :=
    (chart_slice_unique h𝔾 hBkg' hrρ hU hu.smooth hq).unique (hC' q hq) (hC q hq)
  have hComp := (hBound hη hSmall hXg hInc hXc).1
  let F' (s : ℝ) (q : ℝ × P) :=
    (chartGeometry L B₀ X.z X.g X.lam s q).1 - (chartGeometry L B₀ u g lam s q).1
  have hL : ‖fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)‖ ≤ 1 := norm_fst_le ..
  have hCη : C*η ≤ max 0 C*η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  have hJ' := jet_of_family (show 0 ≤ max 0 C*η by positivity)
    (finite_family_mono hComp le_rfl (fun _ _ ↦ hCη))
  have hF : JetBound n (univ ×ˢ K) (uncurry F') (2*max 0 C*G*S.ε) := by
    refine ((hJ'.clm (fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)) (uniqueDiffOn_univ.prod hKu)).mono ?_).congr ?_
    · exact (mul_le_of_le_one_left hJ'.nonneg hL).trans_eq (by dsimp [η]; ring)
    · intro z hz
      have hg' : (g' · z.2) = (g · z.2) := congrArg Prod.fst (hSame z.2 hz.2)
      change F' z.1 z.2 = (chartGeometry L B₀ (u+h) X.g X.lam z.1 z.2).1 -
        (chartGeometry L B₀ u g' lam' z.1 z.2).1
      rw [hEq]
      dsimp [F',chartGeometry]
      rw [hg']
  intro t ht
  have hτ : t/S.c ∈ Icc 0 S.T := div_mem hc hce ht
  have hct : S.c*(t/S.c) = t := mul_div_cancel₀ _ hc.ne'
  refine family_congr (freeze_time_bound ho.uniqueDiffOn hT hτ hF) ?_
  intro z hz
  change (chartGeometry L B₀ X.z X.g X.lam z.1 (t/S.c,z.2)).1 -
    (chartGeometry L (fun q : ℝ × P ↦ b q.1) u₀ g₀ lam₀ z.1 (t,z.2)).1 = _
  change _ = (chartGeometry L B₀ X.z X.g X.lam z.1 (t/S.c,z.2)).1 -
    (chartGeometry L B₀ u g lam z.1 (t/S.c,z.2)).1
  have H' : (chartGeometry L B₀ u g lam z.1 (t/S.c,z.2)).1 =
      (chartGeometry L (fun q : ℝ × P ↦ b q.1) u₀ g₀ lam₀ z.1 (t,z.2)).1 := by
    change (b (S.c*(t/S.c))).graph (fun s ↦ (u₀ s (S.c*(t/S.c),z.2)).1)
      (fun s ↦ g₀ s (S.c*(t/S.c),z.2)) z.1 = _
    rw [hct]
    rfl
  rw [H']

end GPFilament.TerminalStageFamily

end
