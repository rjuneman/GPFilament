/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepInterpolation
import GPFilament.Approximation.ChartMotion
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ChartMotionFamilyRates
import GPFilament.Inner.RelativePhaseTurn
import GPFilament.Phase.Geometry

/-! # One chart family with bounds at each available order -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.CurveStep

open ChartMotion ChartForcing ModulationTime MotionTaylor PhaseKernel RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem orderwise_family {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {M : ℕ → ℝ} {K : Set P} {f : ℝ → P → E}
    (h : ∀ j ≤ n, IsBoundedFamily j (fun _ ↦ M j) K f) : IsBoundedFamily n M K f :=
  ⟨(h n le_rfl).smooth,fun j hj p hp ↦ (h j hj).bound j le_rfl p hp⟩

theorem chart_all_orders {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {T A c δ d : ℝ} {b : Parameter → Background} {z : ℝ → Parameter → ℝ² × ℝ} {n : ℕ},
      0 < T → 0 < A → δ ∈ Icc (0:ℝ) 1 → |d| ≤ c₀ → IsGraphFamily L r (params T A) z →
      (∀ j ≤ n, IsBackgroundFamily L R 𝔞 δ d (j+1) (N j) (params T A) b) →
      (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ N j) (params T A) z) →
      (∀ j ≤ n, IsBoundedFamily (j+1) (fun _ ↦ N j) (params T A)
        (timeRate T A c (fun s v ↦ (backgroundJet (b v) δ d s,(b v).c s)))) →
      (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ N j) (params T A) (timeRate T A c z)) →
      ∃ (g : ℝ → Parameter → ℝ) (lam : Parameter → ℝ), IsChartFamily L ρ₁ (params T A) b z g lam ∧
        let Γ := chartGeometry L b z g lam
        let γ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).1
        let e₁ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).2.1.1
        let e₂ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).2.1.2
        IsTubeFamily L n M m₀ (params T A) lam γ e₁ e₂ ∧
        IsBoundedFamily n M (params T A) (timeRate T A c γ) ∧
        IsBoundedFamily n M (params T A) (timeRate T A c e₁) ∧
        IsBoundedFamily n M (params T A) (timeRate T A c e₂) := by
  obtain ⟨r,hr,hrρ,m₀,hm₀,hG⟩ := chart_family (P := Parameter) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  choose C hC using fun j ↦ hG j (N j)
  let M (j : ℕ) := max (C j) 0
  have hM (j : ℕ) : 0 ≤ M j := le_max_right _ _
  refine ⟨M,hM,?_⟩
  intro T A c δ d b z n hT hA hδ hd hz hb hZ hbR hzR
  let K := params T A
  have hK := params_unique hT hA
  have hKc := params_convex T A
  have hdom : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  obtain ⟨g,lam,hc,hTube,hGeo,_,_⟩ := hC n hδ hd hKc hK (hb n le_rfl) hz (hZ n le_rfl)
  let Γ := chartGeometry L b z g lam
  have H (j : ℕ) (hj : j ≤ n) : IsBoundedFamily j (fun _ ↦ M j) K Γ ∧
      IsBoundedFamily j (fun _ ↦ M j) K (timeRate T A c Γ) := by
    obtain ⟨g',lam',hc',_,hg',hR',_⟩ := hC j hδ hd hKc hK (hb j hj) hz (hZ j hj)
    let Γ' := chartGeometry L b z g' lam'
    have hSame (v : Parameter) (hv : v ∈ K) : ((g' · v),lam' v) = ((g · v),lam v) :=
      (chart_slice_unique h𝔾 (hb j hj) hrρ hz (hZ j hj).smooth hv).unique (hc' v hv) (hc v hv)
    have hE (s : ℝ) (v : Parameter) (hv : v ∈ K) : Γ' s v = Γ s v := by
      have h₁ : (g' · v) = (g · v) := congrArg Prod.fst (hSame v hv)
      have h₂ : lam' v = lam v := congrArg Prod.snd (hSame v hv)
      simp only [Γ',Γ,chartGeometry,h₁,h₂]
    have hr' : IsBoundedFamily j (fun _ ↦ C j) K (timeRate T A c Γ') :=
      hR' c⁻¹ tangentTime ⟨hbR j hj,hzR j hj⟩
    refine ⟨family_congr (finite_family_mono hg' le_rfl (fun _ _ ↦ le_max_left _ _))
      (fun p hp ↦ (hE p.1 p.2 hp.2).symm),
      family_congr (finite_family_mono hr' le_rfl (fun _ _ ↦ le_max_left _ _)) (fun p hp ↦ ?_)⟩
    change timeRate T A c Γ p.1 p.2 = timeRate T A c Γ' p.1 p.2
    unfold timeRate
    rw [fderivWithin_congr (fun v hv ↦ (hE p.1 v hv).symm) (hE p.1 p.2 hp.2).symm]
  have hKne : K.Nonempty := ⟨(0:Parameter),params_origin hT.le hA.le⟩
  have hVal (j : ℕ) (hj : j ≤ n) := familyJet hKne (H j hj).1
  have hRate (j : ℕ) (hj : j ≤ n) := familyJet hKne (H j hj).2
  have hRate' (j : ℕ) (hj : j ≤ n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (P : GeometryValue →L[ℝ] E) (hP : ‖P‖ ≤ 1) :
      IsBoundedFamily j (fun _ ↦ M j) K (timeRate T A c (fun s v ↦ P (Γ s v))) := by
    refine family_of_jet ((jet_clm hdom (hRate j hj) P hP).congr ?_)
    intro x hx
    have Hs := smooth_param_slice hGeo.smooth x.1
    change c⁻¹ • fderivWithin ℝ (P ∘ Γ x.1) K x.2 tangentTime =
      P (c⁻¹ • fderivWithin ℝ (Γ x.1) K x.2 tangentTime)
    rw [P.fderivWithin_comp_left ((Hs x.2 hx.2).differentiableWithinAt (by simp)) (hK x.2 hx.2),
      ContinuousLinearMap.comp_apply,map_smul]
  let P₀ := fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)
  let P₁ := (fst ℝ ℝ³ ℝ³).comp ((fst ℝ (ℝ³ × ℝ³) ℝ).comp
    (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)))
  let P₂ := (snd ℝ ℝ³ ℝ³).comp ((fst ℝ (ℝ³ × ℝ³) ℝ).comp
    (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)))
  have comp_le {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : F →L[ℝ] G) (g : E →L[ℝ] F) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
      ‖f.comp g‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul hf hg (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hp₁ : ‖P₁‖ ≤ 1 := comp_le _ _ (ContinuousLinearMap.norm_fst_le ..)
    (comp_le _ _ (ContinuousLinearMap.norm_fst_le ..) (ContinuousLinearMap.norm_snd_le ..))
  have hp₂ : ‖P₂‖ ≤ 1 := comp_le _ _ (ContinuousLinearMap.norm_snd_le ..)
    (comp_le _ _ (ContinuousLinearMap.norm_fst_le ..) (ContinuousLinearMap.norm_snd_le ..))
  exact ⟨g,lam,hc,⟨hTube.framed,hTube.periodic,hTube.chord,
    orderwise_family (fun j hj ↦ family_clm_fst hdom (hVal j hj)),
    orderwise_family (fun j hj ↦ family_clm_snd_fst_fst hdom (hVal j hj)),
    orderwise_family (fun j hj ↦ family_clm_snd_fst_snd hdom (hVal j hj))⟩,
    orderwise_family (fun j hj ↦ hRate' j hj P₀ (norm_fst_le ..)),
    orderwise_family (fun j hj ↦ hRate' j hj P₁ hp₁),orderwise_family (fun j hj ↦ hRate' j hj P₂ hp₂)⟩

theorem turn_bound_of_families {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {M M' : ℕ → ℝ} {n : ℤ}
    (hK : UniqueDiffOn ℝ K) (hKn : K.Nonempty)
    (h₀ : IsTubeFamily L 1 M m K lam γ e₁ e₂)
    (h₁ : IsTubeFamily L 1 M' m K lam γ (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s)) :
    |turnFrequency L n| ≤ M 1 + M' 1 := by
  obtain ⟨v,hv⟩ := hKn
  have he₀ : ‖e₂ 0 v‖ = 1 := ((h₀.framed v hv).orthonormal 0).norm_eq_one 1
  have he₁ : ‖(turnFrame L n (e₁ · v) (e₂ · v)).2 0‖ = 1 :=
    ((h₁.framed v hv).orthonormal 0).norm_eq_one 1
  have hconn := turnFrame_connection (L := L) n (h₀.framed v hv) 0
  have H₀ := PhaseKernel.slice_bound hK h₀.fst hv (le_rfl : 1 ≤ 1) 0
  have H₁ := PhaseKernel.slice_bound hK h₁.fst hv (le_rfl : 1 ≤ 1) 0
  rw [iteratedDeriv_one] at H₀ H₁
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

end GPFilament.CurveStep
