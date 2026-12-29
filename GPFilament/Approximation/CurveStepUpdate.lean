/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepBase
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.DefectIncrement
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Approximation.ChartVelocity

/-! # Constructing the next stage and comparing the unturned defects -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem one_le_sq {G : ℝ} (hG : 1 ≤ G) : 1 ≤ G^2 :=
  one_le_pow₀ hG

theorem small_le {C G e a q : ℝ} (hG : 1 ≤ G) (he : 0 ≤ e)
    (ha : 0 ≤ a) (haC : a ≤ C) (hq : q ≤ e) (hC : C*G^2*e ≤ 1) : a*q ≤ 1 := by
  calc
    a*q ≤ a*e := mul_le_mul_of_nonneg_left hq ha
    _ ≤ C*G^2*e := mul_le_mul_of_nonneg_right
      (haC.trans (le_mul_of_one_le_right (ha.trans haC) (one_le_sq hG))) he
    _ ≤ 1 := hC

theorem inverse_log_small {C G e d : ℝ} (he : 0 < e) (he₁ : e < 1)
    (hG : 1 ≤ G) (hd : 0 < d) (hC : Real.exp (1/d) ≤ C)
    (hs : C*G^2*e^(1/4:ℝ) ≤ 1) : |Real.log e|⁻¹ ≤ d := by
  have heq : e ≤ e^(1/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he he₁.le
      (by norm_num : (1/4:ℝ) ≤ 1)
  have hc := small_le hG (Real.rpow_nonneg he.le _) (Real.exp_pos _).le hC heq hs
  have hle : e ≤ Real.exp (-(1/d)) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    rwa [mul_comm]
  have hl := Real.strictMonoOn_log.monotoneOn (show e ∈ Ioi (0:ℝ) from he)
    (show Real.exp (-(1/d)) ∈ Ioi (0:ℝ) from Real.exp_pos _) hle
  rw [Real.log_exp,one_div] at hl
  have hlog := Real.log_neg he he₁
  rw [abs_of_neg hlog,inv_le_comm₀ (neg_pos.mpr hlog) hd]
  linarith

set_option maxHeartbeats 1300000 in
theorem build_stage {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    {w : ℝ → ℝ} (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∀ r₀ ∈ Ioc 0 r, ∀ N : ℕ → ℝ, ∃ l : ℕ → ℕ, ∃ J : ℕ → ℝ, (∀ k, 0 ≤ J k) ∧
      ∀ m n : ℕ, m+18 ≤ n → ∃ Q ≥ 1, ∃ E ≥ 0,
        ∀ {S : StageSetting} {X : StageData} {G A W : ℝ} {j : ℕ},
        n ≤ j → (∀ k ≤ n, l k ≤ j) → Q ≤ W →
        IsStageSetting L T r₀ ρ₁ N b j G S → W*G^2*S.ε^(1/4:ℝ) ≤ 1 →
        0 < A → A ≤ S.ε^(5/4:ℝ) → IsStageBase w L r₀ ρ₁ 𝔾 b S j G A X →
        ContDiffOn ℝ ∞ (uncurry X.a) (univ ×ˢ Icc 0 S.T) →
        ContDiffOn ℝ ∞ (uncurry X.b) (univ ×ˢ Icc 0 S.T) →
        HasSlabBound S.T j A X.a →
        ∃ (g : ℝ → ℝ → State) (X' : StageData),
          X'.z = X.z+g ∧ X'.α = X.α+X.a ∧ X'.β = X.β+X.b ∧ X'.Θ = X.Θ ∧
          IsStageBase w L r₀ ρ₁ 𝔾 b S m (W*G^2) (S.ε^(1/4:ℝ)*A) X' ∧
          (∀ k ≤ n, JetBound k (Slab S.T) (uncurry g) (J k*A) ∧
            JetBound k (Slab S.T) (uncurry fun s ↦ derivWithin (g s) (Icc 0 S.T)) (J k*S.c*A)) ∧
          JetBound m (Slab S.T) (uncurry (defectChange w L b S X X')) (E*G^2*S.ε*A) := by
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨rI,hrI,dI,hdI,hInc⟩ := stage_increment hT h𝔾 hb hc₀'
  obtain ⟨rR,hrR,hrRρ,hRem⟩ := stage_remainder hT h𝔾 hb hc₀'
  obtain ⟨rD,hrD,_,hDef⟩ := defect_increment (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rV,hrV,hrVρ,hVel⟩ := chart_velocity h𝔾
  let r := min rI (min rR (min rD rV))
  refine ⟨r,lt_min hrI (lt_min hrR (lt_min hrD hrV)),?_⟩
  intro r₀ hr₀ N
  have hr₀I : r₀ ≤ rI := hr₀.2.trans (min_le_left _ _)
  have hr₀R : r₀ ≤ rR := hr₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀D : r₀ ≤ rD := hr₀.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₀V : r₀ ≤ rV := hr₀.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨l,J,hJ,hSolve⟩ := hInc N
  refine ⟨l,J,hJ,?_⟩
  intro m n hmn
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀' hb (m+1)
  let N' := B+orderBound N (m+9)+1
  obtain ⟨CD,hD⟩ := hDef m N'
  obtain ⟨CR,hCR,hR⟩ := hRem (m+9) N
  let H₀ := 1+J n
  let KR := CR*(2+H₀)*H₀
  let K₀ : ℝ := 2
  let K₁ := KR+1
  let Q := 1 + Real.exp (1/dI) + (8/r₀)*H₀ + H₀ + K₀ + K₁
  let E := max CD 0*(K₁+K₀*H₀+(1+H₀)*H₀)
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith [hJ n]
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
  intro S X G A W j hj hl hW hS hs hA hA' hX ha hb' haB
  obtain ⟨hc,hc₁,he,he₁,hRatio,_,hδ,hηe,hq₁,he₅⟩ := curve_scales hS
  have hτ := hS.scale.2.2.1
  have hce := hS.scale.2.2.2.1
  have hG := hS.logs.1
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
    linarith
  have hHr : H ≤ r₀/8 := by
    have H' := hs₀ (h₈.trans h₈H) h₈HQ hAq
    have H'' : (8/r₀)*H ≤ 1 := by simpa only [H,mul_assoc] using H'
    rw [div_mul_eq_mul_div₀,div_le_iff₀ hr₀.1] at H''
    linarith
  have hH₁ : H ≤ 1 := hs₀ (by linarith) (by dsimp [Q]; linarith [Real.exp_pos (1/dI),h₈HQ,h₈.trans h₈H]) hAq
  have h𝔠 := hc₀ _ hRatio
  have hb₀ := hb δ hδ d h𝔠
  have haB' {i : ℕ} (hi : i ≤ j) : HasSlabBound S.T i A X.a :=
    ⟨haB.1,fun k hk ↦ haB.2 k (hk.trans hi)⟩
  obtain ⟨g,hg,hg₀,hEq,hgB⟩ := hSolve hA.le hr₀I hl hS hX hdI' h𝔠 ha haB
  have hgN : JetBound n (Slab S.T) (uncurry g) H :=
    (hgB n le_rfl).1.mono (mul_le_mul_of_nonneg_right (by dsimp [H₀]; linarith) hA.le)
  have hGraph := increment_graph hr₀.1 hS (base_mono hX hj) (by omega : 3 ≤ n)
    (hηr.trans (by linarith [hr₀.1])) (lt_of_le_of_lt hHr (by linarith [hr₀.1])) hg hgN
  have hZs : ContDiffOn ℝ ∞ (uncurry (X.z+g)) (Slab S.T) :=
    (state_bound hT hS hX le_rfl).smooth.add hg.smooth
  obtain ⟨g₁,lam₁,hChart⟩ := chart_family_exists h𝔾
    (fun τ hτ ↦ hb₀.slice _ (mul_mem hc hce hτ)) hZs (graph_small_mono hGraph (hr₀V.trans hrVρ))
  let F₀ := chartDefect L S.c δ d S.T 𝔾 b X.z X.g X.lam X.α
  let F₁ := chartDefect L S.c δ d S.T 𝔾 b (X.z+g) g₁ lam₁ (X.α+X.a)
  let Rₛ (s τ : ℝ) := S.r s (S.c*τ)
  let D := F₁ - Rₛ
  let X' := updatedStage X g g₁ lam₁ D
  have hD₀ : JetBound (m+9) (Slab S.T) (uncurry D) (CR*(η+A+H)*H) :=
    hR hr₀.1 hr₀R hA.le hH hH₁ (hHr.trans (by linarith [hr₀.1])) (setting_mono hS (by omega))
      (base_mono hX (by omega))
      (hηr.trans (by linarith [hr₀.1])) h𝔠 hg (hgN.of_le_order (by omega)) hGraph hChart ha
      (haB' (by omega)) hEq
  have hHE : H ≤ H₀*S.ε^(5/4:ℝ)*G := by
    calc
      H ≤ H₀*S.ε^(5/4:ℝ) := mul_le_mul_of_nonneg_left hA' (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hG
  have hAE : A ≤ η := hA'.trans (le_mul_of_one_le_right (Real.rpow_nonneg he.le _) hG)
  have hD₁ : JetBound (m+9) (Slab S.T) (uncurry D) (KR*S.ε^(5/4:ℝ)*G*A) := by
    refine hD₀.mono ?_
    have H' : η+A+H ≤ (2+H₀)*η := by dsimp only [η] at *; linarith
    calc
      CR*(η+A+H)*H ≤ CR*((2+H₀)*η)*H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' hCR) hH
      _ = _ := by dsimp [KR,η,H]; ring
  have hOld := base_mono hX (show m ≤ j by omega)
  have hFper : PeriodicState L S.T F₁ := (hVel (w := w) (α := X.α+X.a) hT he he₁ hc hce hb₀ hZs
    (graph_small_mono hGraph hr₀V) hChart (hX.outer.1.1.add ha)).2.2.1
  have hRper : PeriodicState L S.T Rₛ := fun _ h ↦ hS.forcing.2 _ (mul_mem hc hce h)
  have hRest (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) :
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
  have hDnew : JetBound m (Slab S.T) (uncurry D) (S.ε*(S.ε^(1/4:ℝ)*A)*(W*G^2)) := by
    refine (hD₁.of_le_order (by omega : m ≤ m+9)).mono ?_
    rw [heq]
    calc
      KR*(S.ε*S.ε^(1/4:ℝ))*G*A = (KR*G)*(S.ε*(S.ε^(1/4:ℝ)*A)) := by ring
      _ ≤ _ := by
        rw [mul_comm (KR*G)]
        exact mul_le_mul_of_nonneg_left hWD (by positivity)
  have hrg : JetBound m (Slab S.T) (uncurry fun s ↦ derivWithin (g s) (Icc 0 S.T)) (S.c*H) :=
    ((hgB n le_rfl).2.of_le_order (by omega)).mono (by
      dsimp [H,H₀]
      nlinarith only [mul_nonneg (mul_nonneg hc.le hA.le) zero_le_one])
  refine ⟨g,X',rfl,rfl,rfl,rfl,updated_base hS hOld hWG hGH
    ((add_le_add (show η ≤ η from le_rfl) hAW).trans hGH) hg hg₀ (hgN.of_le_order (by omega)) hrg hGraph hChart
    (family_of_jet hDnew) hRest ha hb' (haB' (by omega)),hgB,?_⟩
  have hZ : IsBoundedFamily (m+9) (fun _ ↦ N') (Icc 0 S.T) X.z :=
    family_of_jet ((state_bound hT hS hX (by omega : m+9 ≤ j)).mono (by dsimp [N']; linarith))
  have hBg₀ := hBg hδ h𝔠 hc hc₁ hce
  have hBN : B ≤ N' := by dsimp [N']; linarith [orderBound_nonneg N (m+9)]
  have hBN' : IsBackgroundFamily L R 𝔞 δ d (m+1) N' (Icc 0 S.T) (fun τ ↦ b (S.c*τ)) :=
    ⟨hBg₀.slice,family_of_jet ((jet_of_family hB hBg₀.jet).mono hBN),
    family_of_jet ((jet_of_family hB hBg₀.curve).mono hBN)⟩
  have hrSize : 0 ≤ S.ε*G := mul_nonneg he.le hGp.le
  have hRₛ : JetBound (m+9) (Slab S.T) (uncurry Rₛ) (S.ε*G) :=
    jet_of_family hrSize (family_rescale hT hτ hc hc₁ hce hrSize
      (finite_family_mono hS.forcing.1 (by omega) (fun _ _ ↦ le_rfl)))
  have hDX : JetBound (m+9) (Slab S.T) (uncurry X.D) (S.ε*A*G) :=
    jet_of_family (by positivity) (finite_family_mono hX.rest.1 (by omega) (fun _ _ ↦ le_rfl))
  have hF₀ : JetBound (m+9) (Slab S.T) (uncurry F₀) (K₀*S.ε*G) := by
    refine ((hRₛ.add hDX (unique hτ)).mono ?_).congr (fun p hp ↦ (hX.rest.2 _ hp.2).2.2 p.1)
    dsimp [K₀]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAε.trans he₁.le) he.le) hGp.le]
  have hΔD := DefectIncrement.scale_jet (unique hτ) hDX (-1)
  have hΔ : JetBound (m+9) (Slab S.T) (uncurry (F₁-F₀)) (K₁*S.ε*A*G) := by
    refine ((hD₁.add hΔD (unique hτ)).mono ?_).congr ?_
    · have hJ' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₅ hKR) hGp.le) hA.le
      dsimp [K₁]
      simp only [abs_neg,abs_one,one_mul]
      linarith
    · intro p hp
      change F₁ p.1 p.2 - F₀ p.1 p.2 = D p.1 p.2 + (-1:ℝ) • X.D p.1 p.2
      have hF : F₀ p.1 p.2 = Rₛ p.1 p.2 + X.D p.1 p.2 := (hX.rest.2 _ hp.2).2.2 p.1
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
  have hDefect := hD (w := w) (R₁ := S.δ/S.ε) (z := X.z) (g := g) (α := X.α) (a := X.a) hT he hS.scale.2.1 hc hce h𝔠 hη hη₁ hH hH₁ hF₀.nonneg hB₀₁ hΔ.nonneg hB₁₁
    hb₀ hBN' (graph_small_mono hX.chart.1 hr₀D) (graph_small_mono hGraph hr₀D) hZ
    (family_of_jet (hgN.of_le_order (by omega))) hX.chart.2 hChart hX.outer.1.1 ha
    (fun i hi hi' p hp ↦ ⟨hX.outer.2 i hi (by omega) p hp,
      (haB.2 i (by omega) p.1 p.2 hp.2).trans hAW⟩)
    (family_of_jet hF₀) (family_of_jet hΔ)
  have hCoeff :
      |Real.log S.ε| * (K₁*S.ε*A*G + K₀*S.ε*G*H) + (η+H)*H ≤
        (K₁+K₀*H₀+(1+H₀)*H₀)*G^2*S.ε*A := by
    have h₁ := mul_le_mul_of_nonneg_right hS.logs.2.1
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
      (Icc 0 S.T) (defectChange w L b S X X') := hDefect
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
