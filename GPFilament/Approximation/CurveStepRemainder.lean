/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepIncrement
import GPFilament.Approximation.Motion
import GPFilament.Approximation.ChartForcing
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.DefectIncrementBounds

/-! # The chart residual after inserting the wave and solving the linear equation -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel MotionTaylor FieldChart ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem chart_family_exists {L R ρ ρ₁ 𝔞 δ d : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {b : P → Background}
    {z : ℝ → P → State} (hb : ∀ t ∈ K, (b t).IsSmooth L 𝔞 ∧ (b t).IsBounded L R δ d)
    (hz : ContDiffOn ℝ ∞ (uncurry z) (univ ×ˢ K)) (hG : IsGraphFamily L ρ K z) :
    ∃ (g : ℝ → P → ℝ) (lam : P → ℝ), IsChartFamily L ρ₁ K b z g lam := by
  classical
  have H (t : P) (ht : t ∈ K) : ∃ q : (ℝ → ℝ) × ℝ,
      (b t).IsChart L ρ₁ (fun s ↦ (z s t).1) (z 0 t).2 q.1 q.2 := by
    have hh := state_small hz (fun t ht ↦ (hG t ht).2.2) 1 (by norm_num) ht
    exact (h𝔾.chart (hb t ht).1 (hb t ht).2 (contDiff_fst.comp (slice_smooth hz ht))
      (fun s ↦ congrArg Prod.fst ((hG t ht).1 s))
      (fun s i hi ↦ by
        change ‖iteratedDeriv i (fun x ↦ (z x t).1) s‖ < ρ
        simpa only [one_smul] using hh.1 s i hi)
      (by simpa only [one_mul] using hh.2)).2.exists
  let Q (t : P) := if ht : t ∈ K then (H t ht).choose else (0,0)
  exact ⟨fun s t ↦ (Q t).1 s,fun t ↦ (Q t).2,fun t ht ↦ by
    dsimp only [Q]
    rw [dite_eq_left ht]
    exact (H t ht).choose_spec⟩

theorem stage_remainder {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, r ≤ ρ/4 ∧ ∀ (k : ℕ) (N : ℕ → ℝ), ∃ C ≥ 0,
      ∀ {w : ℝ → ℝ} {S : StageSetting} {X : StageData} {r₀ G A H : ℝ}
        {g : ℝ → ℝ → State} {g₁ : ℝ → ℝ → ℝ} {lam₁ : ℝ → ℝ},
      0 < r₀ → r₀ ≤ r → 0 ≤ A → 0 ≤ H → H ≤ 1 → H ≤ r₀/4 →
      IsStageSetting L T r₀ ρ₁ N b (k+9) G S → IsStageBase w L r₀ ρ₁ 𝔾 b S (k+9) G A X →
      S.ε^(5/4:ℝ)*G ≤ r₀/4 → |coreConstant w (S.δ/S.ε)| ≤ c₀ →
      SmoothState L S.T g → JetBound (k+9) (Slab S.T) (uncurry g) H →
      IsGraphFamily L r₀ (Icc 0 S.T) (X.z+g) →
      IsChartFamily L ρ₁ (Icc 0 S.T) (fun τ ↦ b (S.c*τ)) (X.z+g) g₁ lam₁ →
      ContDiffOn ℝ ∞ (uncurry X.a) (univ ×ˢ Icc 0 S.T) → HasSlabBound S.T (k+9) A X.a →
      let δ := |Real.log S.ε|⁻¹
      let d := coreConstant w (S.δ/S.ε)
      let u := fun s τ ↦ S.u s (S.c*τ)
      (∀ τ ∈ Icc 0 S.T, ∀ s, S.c⁻¹ • derivWithin (g s) (Icc 0 S.T) τ =
        fderiv ℝ 𝔾 (chartJet L δ d (b (S.c*τ)) (u · τ)) (directionJet L (g · τ)) (s : AddCircle L) +
          stageSource L δ b S X s τ) →
      JetBound k (Slab S.T) (uncurry fun s τ ↦
        chartDefect L S.c δ d S.T 𝔾 b (X.z+g) g₁ lam₁ (X.α+X.a) s τ - S.r s (S.c*τ))
        (C*(S.ε^(5/4:ℝ)*G + A + H)*H) := by
  obtain ⟨rF,hrF,_,hF⟩ := forcing_increment (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  let r := min rF (ρ/4)
  refine ⟨r,lt_min hrF (by linarith [h𝔾.pos.1]),min_le_right _ _,?_⟩
  intro k N
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀ hb (k+1)
  let M := orderBound N (k+9) + B + 1
  obtain ⟨C₀,hField⟩ := field_increment (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾 k M
  obtain ⟨C₁,hForce⟩ := hF k M
  let C := max C₀ 0 + 2*max C₁ 0
  refine ⟨C,by positivity,?_⟩
  intro w S X r₀ G A H g g₁ lam₁ hr₀ hr₀' hA hH hH₁ hHr hS hX hηr h𝔠 hg hgB hGraph hChart ha haB δ d u hEq
  obtain ⟨hc,hc₁,he,he₁,_,_,hδ,hte,ht₁,_⟩ := curve_scales hS
  have hT' := hS.scale.2.2.1
  have heT := hS.scale.2.2.2.1
  have hK := uniqueDiffOn_Icc hT'
  have hKc : Convex ℝ (Icc 0 S.T) := convex_Icc 0 S.T
  have hZ := unique hT'
  let η := S.ε^(5/4:ℝ)*G
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg he.le _) ((by norm_num : (0:ℝ) ≤ 1).trans hS.logs.1)
  have hη₁ : η ≤ 1 := hte.trans ht₁
  let h := X.z-u
  let bs (τ : ℝ) := b (S.c*τ)
  have hZeq : u+h = X.z := by simp [h]
  have hUs : PeriodicState L S.T u := fun τ ht ↦
    ⟨(hS.graph.1 _ (mul_mem hc heT ht)).1,(hS.graph.1 _ (mul_mem hc heT ht)).2.1⟩
  have hZs : PeriodicState L S.T X.z := fun τ ht ↦ ⟨(hX.chart.1 τ ht).1,(hX.chart.1 τ ht).2.1⟩
  have hHs : PeriodicState L S.T h := by
    intro τ ht
    refine ⟨(hZs τ ht).1.sub (hUs τ ht).1,fun s ↦ ?_⟩
    change (X.z s τ).2 - (u s τ).2 = (X.z 0 τ).2 - (u 0 τ).2
    rw [(hZs τ ht).2 s,(hUs τ ht).2 s]
  have hPer : ∀ f ∈ ({u,h,g} : Set (ℝ → ℝ → State)), ∀ τ ∈ Icc 0 S.T,
      Periodic (f · τ) L ∧ ∀ s, (f s τ).2 = (f 0 τ).2 := by
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = u ∨ f = h ∨ f = g)
      with rfl | rfl | rfl
    · exact hUs
    · exact hHs
    · exact hg.periodic
  have hU₀ := family_rescale hT hT' hc hc₁ heT (show 0 ≤ r₀/2 by positivity) hS.small
  have hUj := family_rescale hT hT' hc hc₁ heT (orderBound_nonneg N (k+9))
    (family_of_jet (family_orderBound hS.slow))
  have hU : IsBoundedFamily (k+9) (fun _ ↦ M) (Icc 0 S.T) u :=
    finite_family_mono hUj le_rfl (fun _ _ ↦ by dsimp [M]; linarith)
  have hHj : IsBoundedFamily (k+9) (fun _ ↦ η) (Icc 0 S.T) h := hX.near.1
  have hZj : IsBoundedFamily (k+9) (fun _ ↦ M) (Icc 0 S.T) X.z :=
    family_of_jet ((state_bound hT hS hX le_rfl).mono (by dsimp [M,η] at *; linarith))
  have hSmall : ∀ f ∈ ({u,h,g} : Set (ℝ → ℝ → State)), ∀ τ ∈ Icc 0 S.T,
      ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · τ) s‖ < ρ/3 := by
    intro f hf τ ht s i hi
    have hRρ : r₀ ≤ ρ/4 := hr₀'.trans (min_le_right _ _)
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = u ∨ f = h ∨ f = g)
      with rfl | rfl | rfl
    · exact (slice_bound hK hU₀ ht (hi.trans (by decide : 3 ≤ 60)) s).trans_lt (by linarith)
    · exact (slice_bound hK hHj ht (hi.trans (by omega)) s).trans_lt (by linarith)
    · exact (slice_bound hK (family_of_jet hgB) ht (hi.trans (by omega)) s).trans_lt (by linarith)
  have hbg := hBg hδ h𝔠 hc hc₁ heT
  have hBM : B ≤ M := by dsimp [M]; linarith [orderBound_nonneg N (k+9)]
  have hBg' : IsBackgroundFamily L R 𝔞 δ d (k+1) M (Icc 0 S.T) bs :=
    ⟨hbg.slice,family_of_jet ((jet_of_family hB hbg.jet).mono hBM),
      family_of_jet ((jet_of_family hB hbg.curve).mono hBM)⟩
  let J (z : ℝ → ℝ → State) (τ : ℝ) := chartJet L δ d (bs τ) (z · τ)
  let lin (s τ : ℝ) := fderiv ℝ 𝔾 (J u τ) (directionJet L (g · τ)) (s : AddCircle L)
  let R₀ (s τ : ℝ) := 𝔾 (J (X.z+g) τ) (s : AddCircle L) - 𝔾 (J X.z τ) (s : AddCircle L) - lin s τ
  let V (z : ℝ → ℝ → State) (g₀ : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (a : ℝ³ → ℝ → ℝ) (s τ : ℝ) :=
    phaseForcing L (lam τ) (bs τ) ((bs τ).graph (fun x ↦ (z x τ).1) (g₀ · τ)) (fun x ↦ 2*δ*a x τ) s
  let R₁ := V (X.z+g) g₁ lam₁ (X.α+X.a) - V X.z X.g X.lam (X.α+X.a)
  have hR₀ : IsBoundedFamily k (fun _ ↦ C₀*(η+H)*H) (Icc 0 S.T) R₀ := by
    have HH := hField hδ h𝔠 hKc hK hBg'.slice hBg'.jet hPer hSmall hU hHj
      (family_of_jet hgB) hη₁ hH₁
    dsimp only at HH
    rw [hZeq] at HH
    exact HH
  have hα := hX.outer.1.1
  have hαa : ContDiffOn ℝ ∞ (uncurry (X.α+X.a)) (univ ×ˢ Icc 0 S.T) := hα.add ha
  have hrF : r₀ ≤ rF := hr₀'.trans (min_le_left _ _)
  have hR₁ : IsBoundedFamily k (fun _ ↦ C₁*(2*δ*(η+A))*H) (Icc 0 S.T) R₁ :=
    (hForce (a := 2*δ*(η+A)) (A := fun x τ ↦ 2*δ*(X.α+X.a) x τ) hδ h𝔠 hH hH₁
      (by positivity) hKc hK hBg' (graph_small_mono hX.chart.1 hrF) (graph_small_mono hGraph hrF)
      hZj (family_of_jet hgB) hX.chart.2 hChart (contDiffOn_const.mul hαa)
      (fun i hi hi' p hp ↦ positive_jets_smul hT' (by positivity) hαa hp
        (positive_jets_add hT' hα ha hp (hX.outer.2 i hi (by omega) p hp)
          (haB.2 i (by omega) p.1 p.2 hp.2)))).2
  have hR₀' : JetBound k (Slab S.T) (uncurry R₀) (max C₀ 0*(η+A+H)*H) := by
    refine ⟨by positivity,hR₀.smooth,fun n hn p hp ↦ (hR₀.bound n hn p hp).trans ?_⟩
    gcongr
    · exact le_max_left _ _
    · linarith
  have hR₁' : JetBound k (Slab S.T) (uncurry R₁) (2*max C₁ 0*(η+A+H)*H) := by
    refine ⟨by positivity,hR₁.smooth,fun n hn p hp ↦ (hR₁.bound n hn p hp).trans ?_⟩
    calc
      _ ≤ max C₁ 0*(2*δ*(η+A))*H := by gcongr; exact le_max_left _ _
      _ ≤ max C₁ 0*(2*(η+A+H))*H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          calc
            2*δ*(η+A) ≤ 2*(η+A) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hδ.2) (by norm_num)
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
          (le_max_right _ _)) hH
      _ = _ := by ring
  refine (((DefectIncrement.scale_jet hZ hR₀' (-1)).add
    (DefectIncrement.scale_jet hZ hR₁' (-1)) hZ).mono ?_).congr ?_
  · simp only [abs_neg,abs_one,one_mul,C]
    exact le_of_eq (by ring)
  · rintro ⟨s,t⟩ hx
    have ht := hx.2
    have hΓ : IsSmoothPeriodic L ((bs t).graph (fun s ↦ (X.z s t).1) (X.g · t)) :=
      ⟨graph_smooth (hbg.slice t ht).1 (hX.chart.2 t ht).graph_smooth.1 (hX.chart.2 t ht).smooth.smooth,
        graph_periodic (hbg.slice t ht).1 (hX.chart.2 t ht).graph_smooth.2 (hX.chart.2 t ht).smooth.periodic⟩
    have hαs : ContDiff ℝ ∞ (fun x ↦ 2*δ*X.α x t) := contDiff_const.mul (space_slice hα ht)
    have has : ContDiff ℝ ∞ (fun x ↦ 2*δ*X.a x t) := contDiff_const.mul (space_slice ha ht)
    have hVadd : V X.z X.g X.lam (X.α+X.a) s t = V X.z X.g X.lam X.α s t + V X.z X.g X.lam X.a s t := by
      have hE : (fun x ↦ 2*δ*(X.α+X.a) x t) =
          (fun x ↦ 2*δ*X.α x t) + (fun x ↦ 2*δ*X.a x t) :=
        funext fun _ ↦ mul_add _ _ _
      change chartForcing L (X.lam t) (bs t) _ (normalGradient _ _ _) s = _
      rw [hE,normalGradient_add hαs has]
      exact chartForcing_add (hbg.slice t ht).1 hΓ (normalGradient_smooth hΓ hαs).smooth.continuous
        (normalGradient_smooth hΓ has).smooth.continuous s
    have hDadd : derivWithin ((X.z+g) s) (Icc 0 S.T) t =
        derivWithin (X.z s) (Icc 0 S.T) t + derivWithin (g s) (Icc 0 S.T) t :=
      derivWithin_add ((time_slice hZj.smooth s).differentiableOn (by simp) _ ht)
        ((time_slice hg.smooth s).differentiableOn (by simp) _ ht)
    have hOld := (hX.rest.2 t ht).2.2 s
    change S.c⁻¹ • derivWithin (X.z s) (Icc 0 S.T) t - 𝔾 (J X.z t) (s : AddCircle L) -
      V X.z X.g X.lam X.α s t = _ at hOld
    change (S.c⁻¹ • derivWithin ((X.z+g) s) (Icc 0 S.T) t - 𝔾 (J (X.z+g) t) (s : AddCircle L) -
      V (X.z+g) g₁ lam₁ (X.α+X.a) s t) - S.r s (S.c*t) = (-1:ℝ) • R₀ s t + (-1:ℝ) • R₁ s t
    have hL := hEq t ht s
    change S.c⁻¹ • derivWithin (g s) (Icc 0 S.T) t = lin s t +
      (V X.z X.g X.lam X.a s t - X.D s t) at hL
    rw [hDadd,smul_add,hL,neg_one_smul,neg_one_smul]
    change _ = -(𝔾 (J (X.z+g) t) (s : AddCircle L) - 𝔾 (J X.z t) (s : AddCircle L) - lin s t) +
      -(V (X.z+g) g₁ lam₁ (X.α+X.a) s t - V X.z X.g X.lam (X.α+X.a) s t)
    have H : S.r s (S.c*t) = S.c⁻¹ • derivWithin (X.z s) (Icc 0 S.T) t -
        𝔾 (J X.z t) (s : AddCircle L) - V X.z X.g X.lam X.α s t - X.D s t := by
      rw [hOld,add_sub_cancel_right]
    rw [hVadd,H]
    abel

end GPFilament.CurveStep
