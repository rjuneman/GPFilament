/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyRemainder
public import GPFilament.Approximation.CurveStepUpdate
public import GPFilament.Approximation.TubeStepFamilyFinish
import GPFilament.Approximation.FamilySolveParameter
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ChartVelocity
import GPFilament.Approximation.DefectIncrementBounds

import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.ParamJetCalculus
import GPFilament.Linear.StageSlowState

/-! # Constructing the next stage and comparing the unturned defects -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartForcing FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_base_mono {L r ρ₁ G A : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {V : Set P} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {b : ℝ → Background} {S : SettingFamily P} {X : StageFamily P} {n l : ℕ}
    (h : IsFamilyBase w V L r ρ₁ 𝔾 b S n G A X) (hl : l ≤ n) :
    IsFamilyBase w V L r ρ₁ 𝔾 b S l G A X :=
  ⟨fun p hp ↦ base_mono (h.base p hp) hl,
    ⟨finite_family_mono h.near.1 hl (fun _ _ ↦ le_rfl),
      finite_family_mono h.near.2 hl (fun _ _ ↦ le_rfl)⟩,
    finite_family_mono h.rest hl (fun _ _ ↦ le_rfl),
    ⟨h.outer.1,fun i hi hi' ↦ h.outer.2 i hi (hi'.trans hl)⟩,
    TubeComparison.field_mono h.correction hl le_rfl⟩

def updatedFamilyStage (X : StageFamily P) (g : ℝ → ℝ × P → State)
    (g₁ : ℝ → ℝ × P → ℝ) (lam₁ : ℝ × P → ℝ) (D : ℝ → ℝ × P → State) : StageFamily P :=
  {X with z := X.z+g, g := g₁, lam := lam₁, D := D, α := X.α+X.a, β := X.β+X.b}

def familyDefectChange (w : ℝ → ℝ) (L : ℝ) (b : ℝ → Background) (S : SettingFamily P)
    (X Y : StageFamily P) (s : ℝ) (v : ℝ × P) : ℝ² :=
  defectChange w L b (S.member v.2) (X.member v.2) (Y.member v.2) s v.1

set_option maxHeartbeats 2500000 in
theorem build_family_stage {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    {w : ℝ → ℝ} (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∀ r₀ ∈ Ioc 0 r, ∀ N : ℕ → ℝ, ∃ l : ℕ → ℕ, ∃ J : ℕ → ℝ, (∀ k, 0 ≤ J k) ∧
      ∀ m n : ℕ, m+18 ≤ n → ∃ Q ≥ 1, ∃ E ≥ 0,
        ∀ {V : Set P} {S : SettingFamily P} {X : StageFamily P} {G A W : ℝ} {j : ℕ},
        IsOpen V → Convex ℝ V → V.Nonempty → n ≤ j → (∀ k ≤ n, l k ≤ j) → Q ≤ W →
        IsSettingFamily V L T r₀ ρ₁ N b j G S → W*G^2*S.ε^(1/4:ℝ) ≤ 1 →
        0 < A → A ≤ S.ε^(5/4:ℝ) → IsFamilyBase w V L r₀ ρ₁ 𝔾 b S j G A X →
        IsSmoothSlabFamily V S.T X.a →
        IsSmoothSlabFamily V S.T X.b →
        OnJets V j X.a (HasSlabBound S.T j A) →
        ∃ (g : ℝ → ℝ × P → State) (X' : StageFamily P),
          X'.z = X.z+g ∧ X'.α = X.α+X.a ∧ X'.β = X.β+X.b ∧ X'.Θ = X.Θ ∧
          IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m (W*G^2) (S.ε^(1/4:ℝ)*A) X' ∧
          (∀ k ≤ n, JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry g) (J k*A) ∧
            JetBound k (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry fun s v ↦ derivWithin (fun t ↦ g s (t,v.2)) (Icc 0 S.T) v.1) (J k*S.c*A)) ∧
          JetBound m (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry (familyDefectChange w L b S X X')) (E*G^2*S.ε*A) := by
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨rI,hrI,dI,hdI,lI,hInc⟩ := family_increment_slow (P := P) hT h𝔾 hb hc₀'
  obtain ⟨rS,hrS,hSrc⟩ := stage_family_source (P := P) hT h𝔾 hb hc₀'
  obtain ⟨rR,hrR,hrRρ,hRem⟩ := stage_family_remainder (P := P) hT h𝔾 hb hc₀'
  obtain ⟨rD,hrD,_,hDef⟩ := family_defect_increment (P := P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rV,hrV,hrVρ,hVel⟩ := chart_velocity h𝔾
  let r := min (min rI rS) (min rR (min rD rV))
  refine ⟨r,lt_min (lt_min hrI hrS) (lt_min hrR (lt_min hrD hrV)),?_⟩
  intro r₀ hr₀ N
  have hr₀I : r₀ ≤ rI := hr₀.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀S : r₀ ≤ rS := hr₀.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀R : r₀ ≤ rR := hr₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀D : r₀ ≤ rD := hr₀.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₀V : r₀ ≤ rV := hr₀.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Csrc,hCsrc,hSource⟩ := hSrc N
  obtain ⟨J,hJ,hSolve⟩ := hInc N (fun k ↦ Csrc (lI k)) (fun k ↦ hCsrc (lI k))
  let l (k : ℕ) := lI k+9
  refine ⟨l,J,hJ,?_⟩
  intro m n hmn
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀' hb (m+1)
  let N' := B+orderBound N (m+9)+1
  obtain ⟨CD,hD⟩ := hDef m N'
  obtain ⟨CR,hCR,hR⟩ := hRem (m+9) N
  let H₀ := 1+J n+(2:ℝ)^(m+2)
  let KR := CR*(2+H₀)*H₀
  let K₀ : ℝ := 2
  let K₁ := KR+1
  let Q := 1 + Real.exp (1/dI) + (8/r₀)*H₀ + H₀ + K₀ + K₁
  let E := max CD 0*(K₁+K₀*H₀+(1+H₀)*H₀)
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith [hJ n, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m+2)]
  have hKR : 0 ≤ KR := mul_nonneg (mul_nonneg hCR (by linarith)) (by linarith)
  have hK₀ : 1 ≤ K₀ := by norm_num [K₀]
  have hK₁ : 1 ≤ K₁ := by dsimp [K₁]; linarith
  have h₈ : 0 ≤ 8/r₀ := div_nonneg (by norm_num) hr₀.1.le
  have h₈H := le_mul_of_one_le_right h₈ hH₀
  have h₈' := h₈.trans h₈H
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    linarith [Real.exp_pos (1/dI)]
  have hH₀' : 0 ≤ H₀ := zero_le_one.trans hH₀
  have hK₀' : 0 ≤ K₀ := zero_le_one.trans hK₀
  have hK₁' : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hE : 0 ≤ E := mul_nonneg (le_max_right _ _)
    (add_nonneg (add_nonneg hK₁' (mul_nonneg hK₀' hH₀')) (mul_nonneg (by linarith) hH₀'))
  refine ⟨Q,hQ,E,hE,?_⟩
  intro V S X G A W j hVo hVc hVne hj hl hW hS hs hA hA' hX ha hb' haB
  obtain ⟨p,hp⟩ := hVne
  have hs₀' := hS.member p hp
  obtain ⟨hc,hc₁,he,he₁,hRatio,_,hδ,hηe,hq₁,he₅⟩ := curve_scales hs₀'
  have hc' : 0 < S.c := hc
  change 0 < S.ε at he
  change S.ε < 1 at he₁
  change S.ε^(5/4:ℝ)*G ≤ S.ε^(1/4:ℝ) at hηe
  change S.ε^(5/4:ℝ) ≤ S.ε at he₅
  have he' : 0 < S.ε := he
  let K := Icc 0 S.T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hs₀'.scale.2.2.1).prod hVo.uniqueDiffOn
  have hSdom : UniqueDiffOn ℝ (univ ×ˢ K : Set (ℝ × (ℝ × P))) := uniqueDiffOn_univ.prod hK
  have hτ := hs₀'.scale.2.2.1
  have hce := hs₀'.scale.2.2.2.1
  have hG := hs₀'.logs.1
  have hGp : 0 < G := zero_lt_one.trans_le hG
  have hGsq : G ≤ G^2 := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hG hGp.le
  let δ := |Real.log S.ε|⁻¹
  let d := coreConstant w (S.δ/S.ε)
  let η := S.ε^(5/4:ℝ)*G
  let H := H₀*A
  have hH : 0 ≤ H := mul_nonneg (by linarith) hA.le
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg he.le _) hGp.le
  have hη₁ : η ≤ 1 := hηe.trans hq₁
  have heq : S.ε^(5/4:ℝ) = S.ε * S.ε^(1/4:ℝ) := by
    rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add he,Real.rpow_one]
  have hAq : A ≤ S.ε^(1/4:ℝ) := hA'.trans
    (by rw [heq]; exact mul_le_of_le_one_left (Real.rpow_nonneg he.le _) he₁.le)
  have hAε : A ≤ S.ε := hA'.trans he₅
  have hAW : A ≤ H := by change A ≤ H₀*A; exact le_mul_of_one_le_left hA.le hH₀
  have hs₀ {a q : ℝ} (ha : 0 ≤ a) (haW : a ≤ Q) (hq : q ≤ S.ε^(1/4:ℝ)) : a*q ≤ 1 :=
    small_le hG (Real.rpow_nonneg he.le _) ha (haW.trans hW) hq hs
  have hExp : Real.exp (1/dI) ≤ Q := by
    dsimp [Q]; linarith
  have hdI' := inverse_log_small he he₁ hG hdI (hExp.trans hW) hs
  have h₈HQ : 8/r₀*H₀ ≤ Q := by dsimp [Q]; linarith [Real.exp_pos (1/dI)]
  have hηr : η ≤ r₀/8 := by
    have H' := hs₀ h₈ (h₈H.trans h₈HQ) hηe
    rw [div_mul_eq_mul_div₀,div_le_iff₀ hr₀.1] at H'
    dsimp [η]
    linarith
  have hHr : H ≤ r₀/8 := by
    have H' := hs₀ (h₈.trans h₈H) h₈HQ hAq
    have H'' : (8/r₀)*H ≤ 1 := by simpa only [H,mul_assoc] using H'
    rw [div_mul_eq_mul_div₀,div_le_iff₀ hr₀.1] at H''
    linarith
  have hH₁ : H ≤ 1 := hs₀ (by linarith) (by dsimp [Q]; linarith [Real.exp_pos (1/dI),h₈HQ,h₈.trans h₈H]) hAq
  have h𝔠 := hc₀ _ hRatio
  have hb₀ := hb δ hδ d h𝔠
  have haB' {i : ℕ} (hi : i ≤ j) : OnJets V i X.a (HasSlabBound S.T i A) :=
    fun k hk p hp v hv ↦ ⟨(haB k (hk.trans hi) p hp v hv).1,
      fun l hl x t ht ↦ (haB k (hk.trans hi) p hp v hv).2 l (hl.trans hi) x t ht⟩
  let F := familyStageSource L δ b S X
  obtain ⟨hFB,hFP⟩ := hSource hVo hVc ⟨p,hp⟩ hA.le hr₀S hS hX h𝔠 ha haB
  let f (s : ℝ) (v : ℝ × P) := F s (v.1/S.c,v.2)
  have heμ : S.c⁻¹*T = S.T := by
    change S.c * S.T = T at hce
    rw [← hce,← mul_assoc,inv_mul_cancel₀ hc'.ne',one_mul]
  have hFast (k : ℕ) (hk : k ≤ n) :
      IsBoundedFamily (lI k) (fun _ ↦ Csrc (lI k)*A) (Icc 0 (S.c⁻¹*T) ×ˢ V)
        (fun s v ↦ f s (v.1/S.c⁻¹,v.2)) := by
    rw [heμ]
    refine family_congr (hFB _ (hl k hk)) (fun x _ ↦ ?_)
    change F x.1 (x.2.1/S.c⁻¹/S.c,x.2.2) = F x.1 x.2
    rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hc'.ne',Prod.eta]
  have hμ : 1 ≤ S.c⁻¹ := (one_le_inv₀ hc').mpr hc₁
  have hLow (p : P) (hp : p ∈ V) :
      IsBoundedFamily 60 (fun _ ↦ rI) (Icc 0 T) (fun s t ↦ S.u s (t,p)) :=
    finite_family_mono (hS.member p hp).small le_rfl (fun _ _ ↦ by linarith [hr₀.1,hr₀I])
  have hPer : ∀ h ∈ ({S.u,f} : Set (ℝ → ℝ × P → State)), ∀ v ∈ Icc 0 T ×ˢ V,
      Periodic (h · v) L ∧ ∀ s, (h s v).2 = (h 0 v).2 := by
    intro h hh v hv
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hh : h = S.u ∨ h = f) with rfl | rfl
    · exact ⟨((hS.member v.2 hv.2).graph.1 v.1 hv.1).1,((hS.member v.2 hv.2).graph.1 v.1 hv.1).2.1⟩
    · exact hFP (v.1/S.c,v.2) ⟨div_mem hc' hce hv.1,hv.2⟩
  obtain ⟨u,hu,huP,hu₀,huEq,huB⟩ := hSolve (δ := δ) (inv_pos.mpr (abs_pos.mpr (Real.log_neg he he₁).ne))
    hdI' h𝔠 hμ hA.le hVc hVo.uniqueDiffOn hPer hLow
    (fun k hk ↦ finite_family_mono hS.slow (show lI k ≤ j by have := hl k hk; dsimp [l] at this; omega) (fun _ _ ↦ le_rfl))
    hFast
  let g (s : ℝ) (v : ℝ × P) := u s (S.c*v.1,v.2)
  have hPg : ∀ v ∈ K, Periodic (g · v) L ∧ ∀ s, (g s v).2 = (g 0 v).2 :=
    fun v hv ↦ huP (S.c*v.1,v.2) ⟨mul_mem hc' hce hv.1,hv.2⟩
  have hg₀ : ∀ s p, p ∈ V → g s (0,p) = 0 := by
    intro s p hp
    simpa [g] using hu₀ s p hp
  have hRate (s : ℝ) (v : ℝ × P) (hv : v ∈ K) :
      derivWithin (fun τ ↦ g s (τ,v.2)) (Icc 0 S.T) v.1 =
      S.c • derivWithin (fun t ↦ u s (t,v.2)) (Icc 0 T) (S.c*v.1) :=
    rate_mul hc' hτ hce hv.1
      ((time_slice (family_slab_slice hu hv.2) s).differentiableOn (by simp) _ (mul_mem hc' hce hv.1))
  have hgB (k : ℕ) (hk : k ≤ n) :
      JetBound k (univ ×ˢ K) (uncurry g) (J k*A) ∧
        JetBound k (univ ×ˢ K) (uncurry fun s v ↦ derivWithin (fun τ ↦ g s (τ,v.2)) (Icc 0 S.T) v.1)
          (J k*S.c*A) := by
    obtain ⟨hu₁,hu₂⟩ := huB k hk
    rw [heμ] at hu₁ hu₂
    have hu₁' := jet_of_family (mul_nonneg (hJ k) hA.le) hu₁
    have hu₂' := jet_of_family (mul_nonneg (hJ k) hA.le) hu₂
    refine ⟨hu₁'.congr (fun x _ ↦ ?_),((DefectIncrement.scale_jet hSdom hu₂' S.c).mono (by
      rw [abs_of_pos hc']; exact le_of_eq (by ring))).congr (fun x hx ↦ ?_)⟩
    · change u x.1 (S.c*x.2.1,x.2.2) = u x.1 (x.2.1/S.c⁻¹,x.2.2)
      rw [div_inv_eq_mul,mul_comm S.c]
    · rw [show (uncurry fun s v ↦ derivWithin (fun τ ↦ g s (τ,v.2)) (Icc 0 S.T) v.1) x =
        _ from hRate x.1 x.2 hx.2]
      simp only [div_inv_eq_mul,mul_comm S.c]; rfl
  have hEq : ∀ τ ∈ K, ∀ s, S.c⁻¹ • derivWithin (fun t ↦ g s (t,τ.2)) (Icc 0 S.T) τ.1 =
      fderiv ℝ 𝔾 (chartJet L δ d (b (S.c*τ.1)) (fun s ↦ S.u s (S.c*τ.1,τ.2)))
        (directionJet L (g · τ)) (s : AddCircle L) + F s τ := by
    intro τ hτ s
    rw [hRate s τ hτ,smul_smul,inv_mul_cancel₀ hc'.ne',one_smul]
    exact (huEq (S.c*τ.1,τ.2) ⟨mul_mem hc' hce hτ.1,hτ.2⟩ s).trans (by
      simp only [chartJet,directionJet,f,g,mul_div_cancel_left₀ _ hc'.ne']; rfl)
  have hgN : JetBound n (univ ×ˢ K) (uncurry g) H :=
    (hgB n le_rfl).1.mono (mul_le_mul_of_nonneg_right (by dsimp [H₀]; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m+2)]) hA.le)
  have hGraph : IsGraphFamily L r₀ K (X.z+g) := by
    intro v hv
    have hslice := SeedCurve.slabFamily_point hτ hVo.uniqueDiffOn hgN.nonneg (family_of_jet hgN) hv.2
    exact increment_graph hr₀.1 (hS.member v.2 hv.2) (base_mono (hX.base v.2 hv.2) hj)
      (by omega : 3 ≤ n) (hηr.trans (by linarith [hr₀.1])) (lt_of_le_of_lt hHr (by linarith [hr₀.1]))
      ⟨hslice.smooth,fun t ht ↦ hPg (t,v.2) ⟨ht,hv.2⟩⟩ hslice v.1 hv.1
  have hZs : ContDiffOn ℝ ∞ (uncurry (X.z+g)) (univ ×ˢ K) :=
    (stage_family_state_bound hT hVo.uniqueDiffOn ⟨p,hp⟩ hS hX le_rfl).smooth.add hgN.smooth
  obtain ⟨g₁,lam₁,hChart⟩ := chart_family_exists h𝔾
    (fun (τ : ℝ × P) (hτ : τ ∈ K) ↦ hb₀.slice _ (mul_mem hc' hce hτ.1)) hZs
    (graph_small_mono hGraph (hr₀V.trans hrVρ))
  let F₀ := familyChartDefect L S.c δ d S.T 𝔾 b X.z X.g X.lam (ambientPhase X.α)
  let F₁ := familyChartDefect L S.c δ d S.T 𝔾 b (X.z+g) g₁ lam₁ (ambientPhase (X.α+X.a))
  let Rₛ (s : ℝ) (τ : ℝ × P) := S.r s (S.c*τ.1,τ.2)
  let D := F₁ - Rₛ
  let X' := updatedFamilyStage X g g₁ lam₁ D
  have hD₀ : JetBound (m+9) (univ ×ˢ K) (uncurry D) (CR*(η+A+H)*H) :=
    hR hVo hVc ⟨p,hp⟩ hr₀.1 hr₀R hA.le hH hH₁ (hHr.trans (by linarith [hr₀.1]))
      (family_setting_mono hS (by omega)) (family_base_mono hX (by omega))
      (hηr.trans (by linarith [hr₀.1])) h𝔠 hPg (hgN.of_le_order (by omega)) hGraph hChart ha
      (haB' (by omega)) hEq
  have hHE : H ≤ H₀*S.ε^(5/4:ℝ)*G := by
    calc
      H ≤ H₀*S.ε^(5/4:ℝ) := mul_le_mul_of_nonneg_left hA' (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hG
  have hAE : A ≤ η := hA'.trans (le_mul_of_one_le_right (Real.rpow_nonneg he.le _) hG)
  have hD₁ : JetBound (m+9) (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry D) (KR*S.ε^(5/4:ℝ)*G*A) := by
    refine hD₀.mono ?_
    have H' : η+A+H ≤ (2+H₀)*η := by dsimp only [η] at *; linarith
    calc
      CR*(η+A+H)*H ≤ CR*((2+H₀)*η)*H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' hCR) hH
      _ = _ := by dsimp [KR,η,H]; ring
  have hOld := family_base_mono hX (show m ≤ j by omega)
  have hFper (v : ℝ × P) (hv : v ∈ K) : Periodic (F₁ · v) L ∧ ∀ s, (F₁ s v).2 = (F₁ 0 v).2 := by
    have hα := (hX.base v.2 hv.2).outer.1.1.add (ha.slice hv.2)
    exact (hVel (w := w) (α := X.α v.2 + X.a v.2) hT he he₁ hc hce hb₀
      (family_slab_slice hZs hv.2) (fun t ht ↦ graph_small_mono hGraph hr₀V (t,v.2) ⟨ht,hv.2⟩)
      (fun t ht ↦ hChart (t,v.2) ⟨ht,hv.2⟩) hα).2.2.1 v.1 hv.1
  have hRper (v : ℝ × P) (hv : v ∈ K) : Periodic (Rₛ · v) L ∧ ∀ s, (Rₛ s v).2 = (Rₛ 0 v).2 :=
    (hS.member v.2 hv.2).forcing.2 _ (mul_mem hc' hce hv.1)
  have hRest (τ : ℝ × P) (hτ : τ ∈ K) :
      Periodic (D · τ) L ∧ (∀ s, (D s τ).2 = (D 0 τ).2) ∧ ∀ s, F₁ s τ = Rₛ s τ+D s τ := by
    refine ⟨(hFper τ hτ).1.sub (hRper τ hτ).1,fun s ↦ ?_,fun s ↦ ?_⟩
    · change (F₁ s τ).2-(Rₛ s τ).2 = (F₁ 0 τ).2-(Rₛ 0 τ).2
      rw [(hFper τ hτ).2 s,(hRper τ hτ).2 s]
    · change F₁ s τ = Rₛ s τ+(F₁ s τ-Rₛ s τ)
      abel
  have hW₀ : 1+H₀ ≤ W := by dsimp [Q] at hW; linarith [Real.exp_pos (1/dI),h₈.trans h₈H]
  have hWG : G ≤ W*G^2 := hGsq.trans (le_mul_of_one_le_left (sq_nonneg _) (hQ.trans hW))
  have hGmul : (1+H₀)*G ≤ W*G^2 := mul_le_mul hW₀ hGsq hGp.le (by linarith)
  have hGH : η+H ≤ S.ε^(5/4:ℝ)*(W*G^2) := by
    calc
      η+H ≤ S.ε^(5/4:ℝ)*((1+H₀)*G) := by dsimp only [η]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hGmul (Real.rpow_nonneg he.le _)
  have hWD : KR*G ≤ W*G^2 := mul_le_mul (by dsimp [K₁,Q] at hW; linarith [Real.exp_pos (1/dI),h₈.trans h₈H])
    hGsq hGp.le (by linarith)
  have hDnew : JetBound m (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry D) (S.ε*(S.ε^(1/4:ℝ)*A)*(W*G^2)) := by
    refine (hD₁.of_le_order (by omega : m ≤ m+9)).mono ?_
    rw [heq]
    calc
      KR*(S.ε*S.ε^(1/4:ℝ))*G*A = (KR*G)*(S.ε*(S.ε^(1/4:ℝ)*A)) := by ring
      _ ≤ _ := by
        rw [mul_comm (KR*G)]
        exact mul_le_mul_of_nonneg_left hWD (by positivity)
  have hrg : JetBound m (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry fun s v ↦ derivWithin (fun t ↦ g s (t,v.2)) (Icc 0 S.T) v.1) (S.c*H) :=
    ((hgB n le_rfl).2.of_le_order (by omega)).mono (by
      dsimp [H,H₀]
      nlinarith only [mul_nonneg (mul_nonneg hc'.le hA.le) zero_le_one,
        mul_nonneg (mul_nonneg hc'.le hA.le) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m+2))])
  have haFast := family_wave_jet hτ hVo hA.le ha (n := m+2) (haB' (by omega))
  have hHigh : (2:ℝ)^(m+2)*A ≤ H := by
    exact mul_le_mul_of_nonneg_right (by dsimp [H₀]; linarith [hJ n]) hA.le
  have hα : ContDiffOn ℝ ∞ (uncurry (ambientPhase X.α)) (univ ×ˢ K) :=
    hX.outer.1.1.comp ((contDiff_snd.snd.prodMk (contDiff_fst.prodMk contDiff_snd.fst)).contDiffOn)
      (fun _ hx ↦ ⟨hx.2.2,hx.1,hx.2.1⟩)
  have hαB := ambient_phase_positive hτ hVo.uniqueDiffOn hX.outer.1.1
    (n := m+2) (fun i hi hi' p hp ↦ hX.outer.2 i hi (by omega) p hp)
  have hBase : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m (W*G^2) (S.ε^(1/4:ℝ)*A) X' := by
    refine ⟨?_,?_,family_of_jet hDnew,?_,?_⟩
    · intro p hp
      have hgs := SeedCurve.slabFamily_point hτ hVo.uniqueDiffOn hH (family_of_jet (hgN.of_le_order (by omega : m ≤ n))) hp
      have hgr := SeedCurve.slabFamily_point hτ hVo.uniqueDiffOn hrg.nonneg (family_of_jet hrg) hp
      have hd := SeedCurve.slabFamily_point hτ hVo.uniqueDiffOn hDnew.nonneg (family_of_jet hDnew) hp
      exact updated_base (hS.member p hp) (hOld.base p hp) hWG hGH
        ((add_le_add (show η ≤ η from le_rfl) hAW).trans hGH)
        ⟨hgs.smooth,fun t ht ↦ hPg (t,p) ⟨ht,hp⟩⟩ (fun s ↦ hg₀ s p hp) hgs hgr
        (fun t ht ↦ hGraph (t,p) ⟨ht,hp⟩) (fun t ht ↦ hChart (t,p) ⟨ht,hp⟩)
        (family_of_jet hd) (fun t ht ↦ hRest (t,p) ⟨ht,hp⟩) (ha.slice hp) (hb'.slice hp)
        (by
          have E : paramJet V X.a 0 Fin.elim0 p = X.a p := by
            funext x t
            simp [paramJet,iteratedFDerivWithin_zero_apply]
          change HasSlabBound S.T m A (X.a p)
          simpa only [E] using
            haB' (show m ≤ j by omega) 0 (Nat.zero_le _) p hp Fin.elim0 (fun i ↦ Fin.elim0 i))
    · let v (s : ℝ) (p : ℝ × P) := X.z s p - S.u s (S.c*p.1,p.2)
      have hNear : IsBoundedFamily m (fun _ ↦ S.c*η) K
          (fun s q ↦ derivWithin (fun t ↦ v s (t,q.2)) (Icc 0 S.T) q.1) := by
        simpa only [η,mul_assoc] using hOld.near.2
      have hnear := (jet_of_family hη hOld.near.1).add (hgN.of_le_order (by omega : m ≤ n)) hSdom
      have hRate := (jet_of_family (mul_nonneg hc'.le hη) hNear).add hrg hSdom
      refine ⟨family_of_jet ((hnear.mono hGH).congr ?_),family_of_jet ((hRate.mono ?_).congr ?_)⟩
      · intro x _
        change X.z x.1 x.2 + g x.1 x.2 - S.u x.1 (S.c*x.2.1,x.2.2) = v x.1 x.2 + g x.1 x.2
        unfold v
        abel
      · rw [← mul_add]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGH hc'.le
      · intro x hx
        have hSame : (fun t ↦ X'.z x.1 (t,x.2.2) - S.u x.1 (S.c*t,x.2.2)) =
            (fun t ↦ v x.1 (t,x.2.2)) + (fun t ↦ g x.1 (t,x.2.2)) := by
          funext t
          change X.z x.1 (t,x.2.2) + g x.1 (t,x.2.2) - S.u x.1 (S.c*t,x.2.2) =
            X.z x.1 (t,x.2.2) - S.u x.1 (S.c*t,x.2.2) + g x.1 (t,x.2.2)
          abel
        change derivWithin (fun t ↦ X'.z x.1 (t,x.2.2) - S.u x.1 (S.c*t,x.2.2)) (Icc 0 S.T) x.2.1 = _
        rw [hSame, derivWithin_add
          ((time_slice (family_slab_slice hOld.near.1.smooth hx.2.2) x.1).differentiableOn (by simp) _ hx.2.1)
          ((time_slice (family_slab_slice hgN.smooth hx.2.2) x.1).differentiableOn (by simp) _ hx.2.1)]
        rfl
    · refine ⟨⟨hOld.outer.1.1.add ha,hOld.outer.1.2.add hb'⟩,fun i hi hi' x hx ↦ ?_⟩
      have hAJ := TubeStep.joint_jet_of_onJets hVo hτ ha (m+2) hA.le (haB' (by omega))
      change ‖iteratedFDerivWithin ℝ i
        ((fun z : P × ℝ³ × ℝ ↦ X.α z.1 z.2.1 z.2.2) + fun z ↦ X.a z.1 z.2.1 z.2.2)
        (V ×ˢ univ ×ˢ Icc 0 S.T) x‖ ≤ _
      rw [iteratedFDerivWithin_add_apply ((hOld.outer.1.1 x hx).of_le (by simp))
        ((ha x hx).of_le (by simp)) (hVo.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hτ))) hx]
      exact ((norm_add_le _ _).trans (add_le_add (hOld.outer.2 i hi hi' x hx) (hAJ.bound i (by omega) x hx))).trans
        ((add_le_add le_rfl hHigh).trans hGH)
    · exact ⟨symbol_mono hOld.correction.core le_rfl (mul_le_mul_of_nonneg_left hWG (sq_nonneg _)),
        symbol_mono hOld.correction.phase le_rfl (mul_le_mul_of_nonneg_left hWG (sq_nonneg _)),
        symbol_mono hOld.correction.amplitude le_rfl (mul_le_mul_of_nonneg_left hWG (sq_nonneg _))⟩
  refine ⟨g,X',rfl,rfl,rfl,rfl,hBase,hgB,?_⟩
  have hZ : IsBoundedFamily (m+9) (fun _ ↦ N') K X.z :=
    family_of_jet ((stage_family_state_bound hT hVo.uniqueDiffOn ⟨p,hp⟩ hS hX (by omega : m+9 ≤ j)).mono (by dsimp [N']; linarith))
  have hBg₀ := background_family_adjoin hτ hVo.uniqueDiffOn hB (hBg hδ h𝔠 hc hc₁ hce)
  have hBN : B ≤ N' := by dsimp [N']; linarith [orderBound_nonneg N (m+9)]
  have hBN' : IsBackgroundFamily L R 𝔞 δ d (m+1) N' K (fun τ ↦ b (S.c*τ.1)) :=
    ⟨hBg₀.slice,family_of_jet ((jet_of_family hB hBg₀.jet).mono hBN),
    family_of_jet ((jet_of_family hB hBg₀.curve).mono hBN)⟩
  have hrSize : 0 ≤ S.ε*G := mul_nonneg he.le hGp.le
  have hRₛ : JetBound (m+9) (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry Rₛ) (S.ε*G) :=
    jet_of_family hrSize (rescale_family_time hT hτ hc' hc₁ hce hVo.uniqueDiffOn hrSize
      (finite_family_mono hS.forcing (by omega) (fun _ _ ↦ le_rfl)))
  have hDX : JetBound (m+9) (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry X.D) (S.ε*A*G) :=
    jet_of_family (by positivity) (finite_family_mono hX.rest (by omega) (fun _ _ ↦ le_rfl))
  have hF₀ : JetBound (m+9) (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry F₀) (K₀*S.ε*G) := by
    refine ((hRₛ.add hDX hSdom).mono ?_).congr (fun p hp ↦ ((hX.base p.2.2 hp.2.2).rest.2 _ hp.2.1).2.2 p.1)
    dsimp [K₀]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAε.trans he₁.le) he.le) hGp.le]
  have hΔD := DefectIncrement.scale_jet hSdom hDX (-1)
  have hΔ : JetBound (m+9) (univ ×ˢ (Icc 0 S.T ×ˢ V)) (uncurry (F₁-F₀)) (K₁*S.ε*A*G) := by
    refine ((hD₁.add hΔD hSdom).mono ?_).congr ?_
    · have hJ' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₅ hKR) hGp.le) hA.le
      dsimp [K₁]
      simp only [abs_neg,abs_one,one_mul]
      linarith
    · intro p hp
      change F₁ p.1 p.2 - F₀ p.1 p.2 = D p.1 p.2 + (-1:ℝ) • X.D p.1 p.2
      have hF : F₀ p.1 p.2 = Rₛ p.1 p.2 + X.D p.1 p.2 := ((hX.base p.2.2 hp.2.2).rest.2 _ hp.2.1).2.2 p.1
      rw [hF,neg_one_smul]
      dsimp [D,Rₛ]
      abel
  have hFb {a : ℝ} (ha₀ : 0 ≤ a) (haW : a ≤ Q) : a*S.ε*G ≤ 1 := by
    have heG : S.ε*G ≤ S.ε^(1/4:ℝ)*G^2 := by
      have hεq : S.ε ≤ S.ε^(1/4:ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he he₁.le
          (by norm_num : (1/4:ℝ) ≤ 1)
      exact mul_le_mul hεq hGsq hGp.le (Real.rpow_nonneg he.le _)
    calc
      _ = a*(S.ε*G) := by ring
      _ ≤ W*(S.ε^(1/4:ℝ)*G^2) := mul_le_mul (haW.trans hW) heG (by positivity) (by linarith [hQ])
      _ ≤ 1 := by rw [mul_comm (S.ε^(1/4:ℝ)),← mul_assoc]; exact hs
  have hB₀₁ := hFb (by linarith : 0 ≤ K₀) (by dsimp [Q]; linarith [Real.exp_pos (1/dI),h₈.trans h₈H])
  have hB₁₁ : K₁*S.ε*A*G ≤ 1 := by
    rw [mul_right_comm _ A G]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ K₁*S.ε*G) (hAε.trans he₁.le)).trans
      (hFb (by linarith) (by dsimp [Q]; linarith [Real.exp_pos (1/dI),h₈.trans h₈H]))
  have hDefect := hD (w := w) (R₁ := S.δ/S.ε) (z := X.z) (g := g) (α := ambientPhase X.α) (a := ambientPhase X.a) hVo hVc hT he hs₀'.scale.2.1 hc hce h𝔠 hη hη₁ hH hH₁ hF₀.nonneg hB₀₁ hΔ.nonneg hB₁₁
    hb₀ hBN' (graph_small_mono (fun v hv ↦ (hX.base v.2 hv.2).chart.1 v.1 hv.1) hr₀D) (graph_small_mono hGraph hr₀D) hZ
    (family_of_jet (hgN.of_le_order (by omega))) (fun v hv ↦ (hX.base v.2 hv.2).chart.2 v.1 hv.1) hChart hα haFast.smooth
    (fun i hi hi' p hp ↦ ⟨hαB i hi hi' p hp,(haFast.bound i hi' p hp).trans hHigh⟩)
    (family_of_jet hF₀) (family_of_jet hΔ)
  have hCoeff :
      |Real.log S.ε| * (K₁*S.ε*A*G + K₀*S.ε*G*H) + (η+H)*H ≤
        (K₁+K₀*H₀+(1+H₀)*H₀)*G^2*S.ε*A := by
    have hLog : |Real.log S.ε| ≤ G := hs₀'.logs.2.1
    have h₁ := mul_le_mul_of_nonneg_right hLog
      (show 0 ≤ K₁*S.ε*A*G + K₀*S.ε*G*H from add_nonneg hΔ.nonneg (mul_nonneg hF₀.nonneg hH))
    have h₂ : η+H ≤ (1+H₀)*G*S.ε := by
      have hη' := mul_le_mul_of_nonneg_right he₅ hGp.le
      have hH' := mul_le_mul (show H₀ ≤ H₀*G from le_mul_of_one_le_right (by linarith) hG)
        hAε hA.le (by positivity : 0 ≤ H₀*G)
      dsimp only [η,H] at *
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hH
    have h₄ := mul_le_mul_of_nonneg_right hGsq
      (show 0 ≤ (1+H₀)*H₀*S.ε*A from mul_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) he.le) hA.le)
    dsimp only [H] at *
    linarith only [h₁,h₃,h₄]
  have hRaw : IsBoundedFamily m (fun _ ↦ CD*(|Real.log S.ε| * (K₁*S.ε*A*G+K₀*S.ε*G*H)+(η+H)*H))
      K (familyDefectChange w L b S X X') := hDefect
  have hIn : 0 ≤ |Real.log S.ε| * (K₁*S.ε*A*G+K₀*S.ε*G*H)+(η+H)*H :=
    add_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hΔ.nonneg (mul_nonneg hF₀.nonneg hH)))
      (mul_nonneg (add_nonneg hη hH) hH)
  exact jet_of_family (mul_nonneg (mul_nonneg (mul_nonneg hE (sq_nonneg _)) he.le) hA.le)
    (finite_family_mono hRaw le_rfl (fun _ _ ↦ by
    calc
      _ ≤ max CD 0*(|Real.log S.ε| * (K₁*S.ε*A*G+K₀*S.ε*G*H)+(η+H)*H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hIn
      _ ≤ _ := by
        dsimp [E]
        calc
          _ ≤ max CD 0*((K₁+K₀*H₀+(1+H₀)*H₀)*G^2*S.ε*A) :=
            mul_le_mul_of_nonneg_left hCoeff (le_max_right _ _)
          _ = _ := by ring))

end GPFilament.CurveStep
