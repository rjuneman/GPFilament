/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepSolver
import GPFilament.Approximation.ChartForcing
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.DefectIncrementBounds

/-! # The stage forcing and order-by-order estimates for a single increment -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel MotionTaylor FieldChart ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def stageForcing (L δ : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData)
    (a : ℝ³ → ℝ → ℝ) (s τ : ℝ) : State :=
  phaseForcing L (X.lam τ) (b (S.c*τ))
    ((b (S.c*τ)).graph (fun x ↦ (X.z x τ).1) (X.g · τ)) (fun x ↦ 2*δ*a x τ) s

def stageSource (L δ : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) :
    ℝ → ℝ → State :=
  stageForcing L δ b S X X.a - X.D

theorem state_bound {L T r ρ₁ G A : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {N : ℕ → ℝ} {S : StageSetting} {b : ℝ → Background}
    {U : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {X : StageData} {n k : ℕ} (hT : 0 < T) (hS : IsStageSetting L T r ρ₁ N b n G S)
    (hX : IsStageBase w L r ρ₁ U b S n G A X) (hk : k ≤ n) :
    JetBound k (Slab S.T) (uncurry X.z) (orderBound N k + S.ε^(5/4:ℝ)*G) := by
  obtain ⟨hc,hc₁,he,he',_,_,_,_,_,_⟩ := curve_scales hS
  have hslow := family_rescale hT hS.scale.2.2.1 hc hc₁ hS.scale.2.2.2.1
    (orderBound_nonneg N k) (family_of_jet (family_orderBound (finite_family_mono hS.slow hk (fun _ _ ↦ le_rfl))))
  have hη : 0 ≤ S.ε^(5/4:ℝ)*G := mul_nonneg (Real.rpow_nonneg he.le _) ((by norm_num : (0:ℝ) ≤ 1).trans hS.logs.1)
  have heq : EqOn (uncurry X.z)
      (fun p ↦ S.u p.1 (S.c*p.2) + (X.z p.1 p.2 - S.u p.1 (S.c*p.2))) (Slab S.T) :=
    fun p _ ↦ (add_sub_cancel _ _).symm
  exact ((jet_of_family (orderBound_nonneg N k) hslow).add
    ((jet_of_family hη hX.near.1).of_le_order hk) (unique hS.scale.2.2.1)).congr heq

theorem stage_increment {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ d > 0, ∀ N : ℕ → ℝ, ∃ (l : ℕ → ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {w : ℝ → ℝ} {r₀ : ℝ} {S : StageSetting} {X : StageData} {A G : ℝ} {n j : ℕ},
      0 ≤ A → r₀ ≤ r → (∀ k ≤ n, l k ≤ j) → IsStageSetting L T r₀ ρ₁ N b j G S →
      IsStageBase w L r₀ ρ₁ 𝔾 b S j G A X →
      |Real.log S.ε|⁻¹ ≤ d → |coreConstant w (S.δ/S.ε)| ≤ c₀ →
      ContDiffOn ℝ ∞ (uncurry X.a) (univ ×ˢ Icc 0 S.T) → HasSlabBound S.T j A X.a →
      ∃ g : ℝ → ℝ → State,
        SmoothState L S.T g ∧ (∀ s, g s 0 = 0) ∧
        (∀ τ ∈ Icc 0 S.T, ∀ s, S.c⁻¹ • derivWithin (g s) (Icc 0 S.T) τ =
          fderiv ℝ 𝔾 (chartJet L |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε))
            (b (S.c*τ)) (S.u · (S.c*τ))) (directionJet L (g · τ)) (s : AddCircle L) +
            stageSource L |Real.log S.ε|⁻¹ b S X s τ) ∧
        ∀ k ≤ n, JetBound k (Slab S.T) (uncurry g) (C k*A) ∧
          JetBound k (Slab S.T) (uncurry fun s ↦ derivWithin (g s) (Icc 0 S.T)) (C k*S.c*A) := by
  classical
  obtain ⟨rS,hrS,dS,hdS,hSolve⟩ := solve_fast_increment hT h𝔾 hb
  obtain ⟨rI,hrI,dI,hdI,hUnique⟩ := increment_unique hT h𝔾 hb hc₀
  obtain ⟨rF,hrF,_,hF⟩ := forcing_increment (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose order hSolve' using hSolve
  choose B hB hBack using fun k ↦ backgrounds_rescaled hT hc₀ hb (k+1)
  let r := min rS (min rI rF)
  have hr : 0 < r := lt_min hrS (lt_min hrI hrF)
  let d := min dS dI
  refine ⟨r,hr,d,lt_min hdS hdI,?_⟩
  intro N
  choose Cₛ hCₛ hSolve'' using fun k ↦ hSolve' k (orderBound N (order k)) (orderBound_nonneg N _)
  let M (k : ℕ) := orderBound N (k+9) + B k + 1
  have hM (k : ℕ) : 0 ≤ M k := by
    have := orderBound_nonneg N (k+9)
    have := hB k
    unfold M
    positivity
  choose C𝒱 h𝒱 using fun k ↦ hF k (M k)
  let Q (k : ℕ) := 2*max (C𝒱 k) 0 + 1
  have hQ (k : ℕ) : 0 ≤ Q k := by unfold Q; positivity
  let C (k : ℕ) := Cₛ k*Q (order k)
  have hC (k : ℕ) : 0 ≤ C k := mul_nonneg (hCₛ k) (hQ _)
  refine ⟨fun k ↦ order k+9,C,hC,?_⟩
  intro w r₀ S X A G n j hA hr₀ hj hS hX hd' h𝔠 ha haB
  obtain ⟨hc,hc₁,he,he₁,_,hδp,hδ,hte,ht₁,_⟩ := curve_scales hS
  have hT' := hS.scale.2.2.1
  have heT := hS.scale.2.2.2.1
  have hK := uniqueDiffOn_Icc hT'
  have hKc : Convex ℝ (Icc 0 S.T) := convex_Icc 0 S.T
  let δ := |Real.log S.ε|⁻¹
  let 𝔠 := coreConstant w (S.δ/S.ε)
  let F := stageSource L δ b S X
  have hzF := graph_small_mono hX.chart.1 (hr₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hfB (k : ℕ) (hk : k+9 ≤ j) : JetBound k (Slab S.T) (uncurry F) (Q k*A) := by
    have hbg := hBack k hδ h𝔠 hc hc₁ heT
    have hBM : B k ≤ M k := by dsimp [M]; linarith [orderBound_nonneg N (k+9)]
    have hBg : IsBackgroundFamily L R 𝔞 δ 𝔠 (k+1) (M k) (Icc 0 S.T) (fun τ ↦ b (S.c*τ)) :=
      ⟨hbg.slice,family_of_jet ((jet_of_family (hB k) hbg.jet).mono hBM),
        family_of_jet ((jet_of_family (hB k) hbg.curve).mono hBM)⟩
    have hzB : IsBoundedFamily (k+9) (fun _ ↦ M k) (Icc 0 S.T) X.z :=
      family_of_jet ((state_bound hT hS hX hk).mono (by dsimp [M]; linarith [hB k]))
    have hzero : IsBoundedFamily (k+9) (fun _ ↦ (0:ℝ)) (Icc 0 S.T) (0 : ℝ → ℝ → State) := by
      apply family_of_jet
      change JetBound (k+9) (Slab S.T) (fun _ ↦ (0:State)) 0
      simpa only [norm_zero] using JetBound.const (N := k+9) (S := Slab S.T) (0 : State)
    have H := (h𝒱 k (η := 0) (a := 2*δ*A) (h := 0) (A := fun x τ ↦ 2*δ*X.a x τ)
      hδ h𝔠 le_rfl zero_le_one (by positivity) hKc hK hBg hzF (by simpa only [add_zero] using hzF)
      hzB hzero hX.chart.2 (by simpa only [add_zero] using hX.chart.2) (contDiffOn_const.mul ha)
      (fun i hi hi' p hp ↦ positive_jets_smul hT' (by positivity) ha hp
        (haB.2 i (by omega) p.1 p.2 hp.2))).1
    have hV : JetBound k (Slab S.T) (uncurry (stageForcing L δ b S X X.a))
        (2*max (C𝒱 k) 0*A) := by
      refine ⟨by positivity,H.smooth,fun i hi p hp ↦ (H.bound i hi p hp).trans ?_⟩
      calc
        _ ≤ max (C𝒱 k) 0 * (2*δ*A) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := by
          have HH := mul_le_mul_of_nonneg_right hδ.2 hA
          nlinarith only [mul_le_mul_of_nonneg_left HH (le_max_right (C𝒱 k) 0)]
    have hDB : JetBound k (Slab S.T) (uncurry X.D) A :=
      ((jet_of_family (by have := hS.logs.1; positivity) hX.rest.1).of_le_order (by omega : k ≤ j)).mono
        (by
          rw [mul_right_comm]
          exact mul_le_of_le_one_left hA hS.logs.2.2.2.2.2.2)
    have HS := hV.add (jet_const_smul hDB (unique hT') (show |(-1:ℝ)| ≤ 1 by norm_num)) (unique hT')
    convert HS using 1
    · funext p
      simp only [F,stageSource,uncurry,Pi.add_apply,Pi.neg_apply,neg_one_smul,sub_eq_add_neg]
    · dsimp [Q]; ring
  have hfP : PeriodicState L S.T F := by
    intro τ hτ
    have hbg := (hBack 0 hδ h𝔠 hc hc₁ heT).slice τ hτ
    have hchart := hX.chart.2 τ hτ
    let Γ := (b (S.c*τ)).graph (fun x ↦ (X.z x τ).1) (X.g · τ)
    have hΓ : IsSmoothPeriodic L Γ := ⟨graph_smooth hbg.1 hchart.graph_smooth.1 hchart.smooth.smooth,
      graph_periodic hbg.1 hchart.graph_smooth.2 hchart.smooth.periodic⟩
    have ha' : ContDiff ℝ ∞ (fun x ↦ 2*δ*X.a x τ) := contDiff_const.mul (space_slice ha hτ)
    have hY := normalGradient_smooth (lam := X.lam τ) hΓ ha'
    have hV : Periodic (stageForcing L δ b S X X.a · τ) L :=
      forcing_periodic hbg.1 hΓ hY
    have hD := hX.rest.2 τ hτ
    refine ⟨hV.sub hD.1,fun s ↦ ?_⟩
    change (stageForcing L δ b S X X.a s τ).2 - (X.D s τ).2 =
      (stageForcing L δ b S X X.a 0 τ).2 - (X.D 0 τ).2
    rw [show (stageForcing L δ b S X X.a s τ).2 = (stageForcing L δ b S X X.a 0 τ).2 from rfl,hD.2.1 s]
  have huP : PeriodicState L T S.u := fun t ht ↦
    ⟨(hS.graph.1 t ht).1,(hS.graph.1 t ht).2.1⟩
  have hr₀p : 0 ≤ r₀/2 := (norm_nonneg _).trans
    (hS.small.bound 0 (by decide) (0,0) ⟨mem_univ _,le_rfl,hT.le⟩)
  have hU₀ : JetBound 60 (Slab T) (uncurry S.u) r :=
    (jet_of_family hr₀p hS.small).mono (by linarith)
  have hGet (k : ℕ) (hk : k ≤ n) :
      ∃ g : ℝ → ℝ → State, LinearIncrement L T δ 𝔠 𝔾 b S.u (fun s t ↦ F s (t/S.c)) g ∧
        JetBound k (Slab S.T) (uncurry fun s τ ↦ g s (S.c*τ)) (C k*A) ∧
        JetBound k (Slab S.T)
          (uncurry fun s τ ↦ derivWithin (g s) (Icc 0 T) (S.c*τ)) (C k*A) := by
    have hjk : order k+9 ≤ j := hj k hk
    have hu := finite_family_mono hS.slow (show order k ≤ j by omega) (fun _ _ ↦ le_rfl)
    obtain ⟨g,hg,hGB,hGR⟩ := hSolve'' k hc hc₁ heT hδp
      (hd'.trans (min_le_left _ _)) h𝔠 (hU₀.mono (min_le_left _ _)) (family_orderBound hu)
      huP (hfB (order k) hjk) hfP
    refine ⟨g,hg,hGB.mono ?_,hGR.mono ?_⟩ <;> dsimp only [C] <;> rw [mul_assoc]
  obtain ⟨g,hg,_,_⟩ := hGet n le_rfl
  let v (s τ : ℝ) := g s (S.c*τ)
  have hVs : SmoothState L S.T v :=
    ⟨smooth_mul hc heT hg.state.smooth,fun t ht ↦ hg.state.periodic _ (mul_mem hc heT ht)⟩
  have hRate (s τ : ℝ) (hτ : τ ∈ Icc 0 S.T) :
      derivWithin (v s) (Icc 0 S.T) τ = S.c • derivWithin (g s) (Icc 0 T) (S.c*τ) :=
    rate_mul hc hT' heT hτ ((time_slice hg.state.smooth s).differentiableOn (by simp) _ (mul_mem hc heT hτ))
  refine ⟨v,hVs,fun s ↦ by simpa only [v,mul_zero] using hg.initial s,?_,?_⟩
  · intro τ hτ s
    rw [hRate s τ hτ,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    have H := hg.equation (S.c*τ) (mul_mem hc heT hτ) s
    simpa only [v,mul_div_cancel_left₀ _ hc.ne'] using H
  · intro k hk
    obtain ⟨g',hg',hG,hR⟩ := hGet k hk
    have hFs : SmoothState L T (fun s t ↦ F s (t/S.c)) :=
      ⟨smooth_div hc heT (hfB (order n) (hj n le_rfl)).smooth,
        fun t ht ↦ hfP _ (div_mem hc heT ht)⟩
    have hSame := hUnique hδp (hd'.trans (min_le_right _ _)) h𝔠
      (hU₀.mono ((min_le_right _ _).trans (min_le_left _ _))) huP hFs hg hg'
    have hEq (s τ : ℝ) (ht : τ ∈ Icc 0 S.T) : v s τ = g' s (S.c*τ) :=
      hSame (show (s,S.c*τ) ∈ Slab T from ⟨mem_univ _,mul_mem hc heT ht⟩)
    refine ⟨hG.congr (fun x hx ↦ hEq x.1 x.2 hx.2),?_⟩
    have H := DefectIncrement.scale_jet (unique hT') hR S.c
    refine (H.mono (le_of_eq (by rw [abs_of_pos hc]; ring))).congr ?_
    intro x hx
    rw [show
      (uncurry (fun s ↦ derivWithin (v s) (Icc 0 S.T))) x =
        S.c • derivWithin (g x.1) (Icc 0 T) (S.c*x.2) from hRate x.1 x.2 hx.2]
    congr 1
    exact derivWithin_congr (fun t ht ↦ hSame (show (x.1,t) ∈ Slab T from ⟨mem_univ _,ht⟩))
      (hSame (show (x.1,S.c*x.2) ∈ Slab T from ⟨mem_univ _,mul_mem hc heT hx.2⟩))

end GPFilament.CurveStep
