/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StageSlowState
import GPFilament.Approximation.ChartMotion
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CurveStepGeometry
import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.TubeStepPhase

/-! # Uniform charts over the three parameters of a stage -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageSlow

open PhaseKernel CurveStep ChartForcing ModulationTime MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem box_background {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    (hc₀ : 0 ≤ c₀) (n : ℕ) :
    ∃ B ≥ 0, ∀ {I : Set ℝ} {a : ℝ}, UniqueDiffOn ℝ I → 0 < a →
      IsBackgroundFamily L R 𝔞 0 0 n B (box (Icc 0 T) I a) (fun v ↦ b v.1) := by
  obtain ⟨B,hB,H⟩ := backgrounds_rescaled hT hc₀ hb n
  have H' := H (𝔠 := 0) ⟨le_rfl,zero_le_one⟩ (by simpa using hc₀) zero_lt_one le_rfl (one_mul T)
  refine ⟨B,hB,?_⟩
  intro I a hI ha
  let A := (fst ℝ ℝ (ℝ × ℝ)).toContinuousAffineMap
  have hAeq (v : StageSlow.Parameter) : A v = v.1 := rfl
  have hK := box_unique (uniqueDiffOn_Icc hT) hI ha
  have hMap : MapsTo A (box (Icc 0 T) I a) (Icc 0 T) := fun _ hv ↦ hv.1
  refine ⟨fun v hv ↦ by simpa only [one_mul] using H'.slice v.1 hv.1,?_,?_⟩
  · have H := pull_family_affine (uniqueDiffOn_Icc hT) hK A (norm_fst_le ..) hMap (jet_of_family hB H'.jet)
    simpa only [one_mul,hAeq] using family_of_jet H
  · have H := pull_family_affine (uniqueDiffOn_Icc hT) hK A (norm_fst_le ..) hMap (jet_of_family hB H'.curve)
    simpa only [one_mul,hAeq] using family_of_jet H

theorem same_chart_slice {P Q : Type} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedSpace ℝ P] [NormedSpace ℝ Q] {L R ρ ρ₁ 𝔞 δ d r : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {K : Set P} {V : Set Q} {b : P → Background} {b' : Q → Background}
    {u : ℝ → P → State} {u' : ℝ → Q → State} {g : ℝ → P → ℝ} {g' : ℝ → Q → ℝ}
    {lam : P → ℝ} {lam' : Q → ℝ} {n : ℕ} {B : ℝ}
    (hb : IsBackgroundFamily L R 𝔞 δ d n B K b) (hr : r ≤ ρ) (hG : IsGraphFamily L r K u)
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ K))
    (hC : IsChartFamily L ρ₁ K b u g lam) (hC' : IsChartFamily L ρ₁ V b' u' g' lam')
    {v : P} {v' : Q} (hv : v ∈ K) (hv' : v' ∈ V)
    (heb : b' v' = b v) (heu : (u' · v') = (u · v)) :
    ((g' · v'),lam' v') = ((g · v),lam v) ∧
      (chartGeometry L b' u' g' lam' · v') = (chartGeometry L b u g lam · v) := by
  have E := congrFun heu
  have H : ((g' · v'),lam' v') = ((g · v),lam v) :=
    (chart_slice_unique h𝔾 hb hr hG hu hv).unique
      (by simpa only [heb,E] using hC' v' hv') (hC v hv)
  refine ⟨H,funext fun s ↦ ?_⟩
  have hg : (g' · v') = (g · v) := congrArg Prod.fst H
  have hl : lam' v' = lam v := congrArg Prod.snd H
  simp only [chartGeometry,heb,E,hg,hl]

set_option maxHeartbeats 850000 in
theorem chart_box_orders {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∃ m₀ > 0, ∀ D : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {K : Set Parameter} {b : Parameter → Background} {z : ℝ → Parameter → State} {n : ℕ},
        Convex ℝ K → UniqueDiffOn ℝ K → (0:ℝ) ≤ c₀ →
        IsGraphFamily L r K z →
        (∀ j ≤ n, IsBackgroundFamily L R 𝔞 0 0 (j+1) (D j) K b) →
        (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ D j) K z) →
        ∃ (g : ℝ → Parameter → ℝ) (lam : Parameter → ℝ), IsChartFamily L ρ₁ K b z g lam ∧
          let Γ := chartGeometry L b z g lam
          IsTubeFamily L n M m₀ K lam (fun s v ↦ (Γ s v).1)
            (fun s v ↦ (Γ s v).2.1.1) (fun s v ↦ (Γ s v).2.1.2) := by
  obtain ⟨r,hr,hrρ,m₀,hm₀,hChart⟩ := chart_family (P := Parameter) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,hrρ,m₀,hm₀,?_⟩
  intro D
  choose C hC using fun j ↦ hChart j (D j)
  let M := fun j ↦ max 0 (C j)
  refine ⟨M,fun j ↦ le_max_left _ _,?_⟩
  intro K b z n hK hu hc hG hB hZ
  obtain ⟨g,l,hcl,hTube,hGeo,_,_⟩ := hC n ⟨le_rfl,zero_le_one⟩ (by simpa using hc)
    hK hu (hB n le_rfl) hG (hZ n le_rfl)
  let Γ := chartGeometry L b z g l
  have H (j : ℕ) (hj : j ≤ n) : IsBoundedFamily j (fun _ ↦ M j) K Γ := by
    obtain ⟨g',l',hcl',_,hGeo',_,_⟩ := hC j ⟨le_rfl,zero_le_one⟩ (by simpa using hc)
      hK hu (hB j hj) hG (hZ j hj)
    exact family_congr (finite_family_mono hGeo' le_rfl (fun _ _ ↦ le_max_right _ _))
      (fun p hp ↦ congrFun ((same_chart_slice h𝔾 (hB j hj) hrρ hG (hZ j hj).smooth hcl'
        hcl hp.2 hp.2 rfl rfl).2) p.1)
  have project (A : (ℝ³ × (ℝ³ × ℝ³) × ℝ) →L[ℝ] ℝ³) (hA : ‖A‖ ≤ 1) :
      IsBoundedFamily n M K (fun s v ↦ A (Γ s v)) :=
    orderwise_family (fun j hj ↦ family_of_jet (jet_clm (uniqueDiffOn_univ.prod hu)
      (jet_of_family (le_max_left _ _) (H j hj)) A hA))
  let p₀ := fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)
  let p := (fst ℝ (ℝ³ × ℝ³) ℝ).comp (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ))
  have comp_norm {A B C : Type} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
      [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ C]
      (f : B →L[ℝ] C) (g : A →L[ℝ] B) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) : ‖f.comp g‖ ≤ 1 :=
    (opNorm_comp_le ..).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg g)).trans (by simpa only [one_mul] using hg))
  have hp : ‖p‖ ≤ 1 := comp_norm _ _ (norm_fst_le ..) (norm_snd_le ..)
  exact ⟨g,l,hcl,hTube.framed,hTube.periodic,hTube.chord,project p₀ (norm_fst_le ..),
    project ((fst ℝ ℝ³ ℝ³).comp p) (comp_norm _ _ (norm_fst_le ..) hp),
    project ((snd ℝ ℝ³ ℝ³).comp p) (comp_norm _ _ (norm_snd_le ..) hp)⟩

end GPFilament.StageSlow
