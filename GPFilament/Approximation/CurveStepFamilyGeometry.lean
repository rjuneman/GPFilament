/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepGeometry
public import GPFilament.Approximation.CurveStepFamilyInterpolation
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

def familyDirectionalRate {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set P) (c : ℝ) (e : P)
    (f : ℝ → P → E) (s : ℝ) (v : P) : E :=
  c⁻¹ • fderivWithin ℝ (f s) K v e

theorem family_chart_orders {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {c δ d : ℝ} {K : Set P} {e : P} {b : P → Background} {z : ℝ → P → ℝ² × ℝ} {n : ℕ},
      Convex ℝ K → UniqueDiffOn ℝ K → K.Nonempty → δ ∈ Icc (0:ℝ) 1 → |d| ≤ c₀ → IsGraphFamily L r K z →
      (∀ j ≤ n, IsBackgroundFamily L R 𝔞 δ d (j+1) (N j) K b) →
      (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ N j) K z) →
      (∀ j ≤ n, IsBoundedFamily (j+1) (fun _ ↦ N j) K
        (familyDirectionalRate K c e (fun s v ↦ (backgroundJet (b v) δ d s,(b v).c s)))) →
      (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ N j) K (familyDirectionalRate K c e z)) →
      ∃ (g : ℝ → P → ℝ) (lam : P → ℝ), IsChartFamily L ρ₁ K b z g lam ∧
        let Γ := chartGeometry L b z g lam
        let γ : ℝ → P → ℝ³ := fun s v ↦ (Γ s v).1
        let e₁ : ℝ → P → ℝ³ := fun s v ↦ (Γ s v).2.1.1
        let e₂ : ℝ → P → ℝ³ := fun s v ↦ (Γ s v).2.1.2
        IsTubeFamily L n M m₀ K lam γ e₁ e₂ ∧
        IsBoundedFamily n M K (familyDirectionalRate K c e γ) ∧
        IsBoundedFamily n M K (familyDirectionalRate K c e e₁) ∧
        IsBoundedFamily n M K (familyDirectionalRate K c e e₂) := by
  obtain ⟨r,hr,hrρ,m₀,hm₀,hG⟩ := chart_family (P := P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  choose C hC using fun j ↦ hG j (N j)
  let M (j : ℕ) := max (C j) 0
  have hM (j : ℕ) : 0 ≤ M j := le_max_right _ _
  refine ⟨M,hM,?_⟩
  intro c δ d K e b z n hKc hK hKne hδ hd hz hb hZ hbR hzR
  have hdom : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  obtain ⟨g,lam,hc,hTube,hGeo,_,_⟩ := hC n hδ hd hKc hK (hb n le_rfl) hz (hZ n le_rfl)
  let Γ := chartGeometry L b z g lam
  have H (j : ℕ) (hj : j ≤ n) : IsBoundedFamily j (fun _ ↦ M j) K Γ ∧
      IsBoundedFamily j (fun _ ↦ M j) K (familyDirectionalRate K c e Γ) := by
    obtain ⟨g',lam',hc',_,hg',hR',_⟩ := hC j hδ hd hKc hK (hb j hj) hz (hZ j hj)
    let Γ' := chartGeometry L b z g' lam'
    have hSame (v : P) (hv : v ∈ K) : ((g' · v),lam' v) = ((g · v),lam v) :=
      (chart_slice_unique h𝔾 (hb j hj) hrρ hz (hZ j hj).smooth hv).unique (hc' v hv) (hc v hv)
    have hE (s : ℝ) (v : P) (hv : v ∈ K) : Γ' s v = Γ s v := by
      have h₁ : (g' · v) = (g · v) := congrArg Prod.fst (hSame v hv)
      have h₂ : lam' v = lam v := congrArg Prod.snd (hSame v hv)
      simp only [Γ',Γ,chartGeometry,h₁,h₂]
    have hr' : IsBoundedFamily j (fun _ ↦ C j) K (familyDirectionalRate K c e Γ') :=
      hR' c⁻¹ e ⟨hbR j hj,hzR j hj⟩
    refine ⟨family_congr (finite_family_mono hg' le_rfl (fun _ _ ↦ le_max_left _ _))
      (fun p hp ↦ (hE p.1 p.2 hp.2).symm),
      family_congr (finite_family_mono hr' le_rfl (fun _ _ ↦ le_max_left _ _)) (fun p hp ↦ ?_)⟩
    change familyDirectionalRate K c e Γ p.1 p.2 = familyDirectionalRate K c e Γ' p.1 p.2
    unfold familyDirectionalRate
    rw [fderivWithin_congr (fun v hv ↦ (hE p.1 v hv).symm) (hE p.1 p.2 hp.2).symm]
  have hVal (j : ℕ) (hj : j ≤ n) := familyJet hKne (H j hj).1
  have hRate (j : ℕ) (hj : j ≤ n) := familyJet hKne (H j hj).2
  have hRate' (j : ℕ) (hj : j ≤ n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (proj : GeometryValue →L[ℝ] E) (hP : ‖proj‖ ≤ 1) :
      IsBoundedFamily j (fun _ ↦ M j) K (familyDirectionalRate K c e (fun s v ↦ proj (Γ s v))) := by
    refine family_of_jet ((jet_clm hdom (hRate j hj) proj hP).congr ?_)
    intro x hx
    have Hs : ContDiffOn ℝ ∞ (Γ x.1) K := hGeo.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun v hv ↦ show (x.1,v) ∈ Domain K from ⟨mem_univ _,hv⟩)
    change c⁻¹ • fderivWithin ℝ (proj ∘ Γ x.1) K x.2 e =
      proj (c⁻¹ • fderivWithin ℝ (Γ x.1) K x.2 e)
    rw [proj.fderivWithin_comp_left ((Hs x.2 hx.2).differentiableWithinAt (by simp)) (hK x.2 hx.2),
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

end GPFilament.CurveStep
