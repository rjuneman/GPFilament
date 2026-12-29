/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateSystem
public import GPFilament.Curve.CoordinateDomain
public import GPFilament.Curve.CoordinateEquationReal

/-! # The linear equation in the coordinates of the loop -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament

open Coordinate FieldChart FieldRecovery

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

set_option maxHeartbeats 1300000 in
/-- The linear chart equation with reality of the three coefficient matrices on actual graph paths. -/
theorem linear_chart_real {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, LinearJet)) (𝒮 𝒮' 𝒬 : C(AddCircle L, LinearJet) → OpMatrix ℂ³), IsOpen W ∧
      F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒮 W ∧ ContDiffOn ℝ ∞ 𝒮' W ∧ ContDiffOn ℝ ∞ 𝒬 W ∧
      (∀ a : ℝ, ∀ u ∈ W, translateCircle a u ∈ W ∧ OpMatrix.IsTranslate L a (𝒮 u) (𝒮 (translateCircle a u)) ∧
        OpMatrix.IsTranslate L a (𝒮' u) (𝒮' (translateCircle a u)) ∧ OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (translateCircle a u))) ∧
      (∀ u ∈ W, ∀ V : ℤ → ℂ³, IsRapid V → HasMeanMode V → HasMeanMode ((𝒮 u).apply V) ∧ HasMeanMode ((𝒮' u).apply V) ∧
        HasMeanMode ((𝒬 u).apply V) ∧ (𝒮 u).apply ((𝒮' u).apply V) = V ∧ (𝒮' u).apply ((𝒮 u).apply V) = V) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < δ →
        IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam →
        let u := fun t ↦ toCircle L (linearJet T δ 𝔠 b f β t)
        (∀ t ∈ Icc 0 T, u t ∈ F ∧
          (∀ {y : ℝ → ℝ²} {βy : ℝ} {η : ℝ → ℝ}, ContDiff ℝ ∞ y → Periodic y L →
            (b t).IsChartVariation L (f · t) (g · t) y βy η →
            (b t).loopCoeff L (lam t) (f · t) (g · t) y η = (𝒮 (u t)).apply (directionCoeff L y βy)) ∧
          IsRealMatrix (𝒮 (u t)) ∧ IsRealMatrix (𝒮' (u t)) ∧ IsRealMatrix (𝒬 (u t))) ∧
        ∀ {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ}, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, βy p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Periodic (y · t) L) → ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (r p.1 p.2, βr p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Periodic (r · t) L) →
          (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin βy (Icc 0 T) t)) =
            fderiv ℝ 𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s)) (toCircle L fun s ↦ (stateJet (y · t) (βy t) s, 0))
              + toCircle L fun s ↦ (r s t, βr t)) →
          ∀ t ∈ Icc 0 T, ∀ n : ℤ,
            HasDerivWithinAt (fun τ ↦ (𝒮 (u τ)).apply (directionCoeff L (y · τ) (βy τ)) n)
              ((chartSystem L δ 𝔠 b f g lam fun τ ↦ 𝒬 (u τ)).apply δ⁻¹ t ((𝒮 (u t)).apply (directionCoeff L (y · t) (βy t))) n
                + (𝒮 (u t)).apply (directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t := by
  by_cases hR : 0 < R
  · obtain ⟨r,_,σ,hσ,K,⟨S⟩⟩ := exists_solver (L := L) (show 0 < R+1 by linarith)
    obtain ⟨ε,hε,heρ,_,hgeom,F,hF,hFW,hFtr,hactual⟩ := exists_linearReserve S h𝔾 hR hσ
    let W := linearRemainderDomain S
    let A := toLoop S ∘ coordinatePathInput (L := L)
    let B := toBackground S ∘ coordinatePathInput (L := L)
    let Q := linearRemainder S (NormalKernel.normalRemainder (L := L))
    obtain ⟨hW,hA,hB,hQ,htr,hInv⟩ := linearRemainder_coordinate_data S
    refine ⟨ε,hε,heρ,W,F,A,B,Q,hW,hFW,hF,fun a u h ↦ hFtr a h,hA,hB,hQ,htr,hInv,?_⟩
    intro T a δ 𝔠 b f β g lam hT hδ hb hg u
    have hpath : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ (f w.1 w.2,β w.2)) (univ ×ˢ Icc 0 T) :=
      hg.smooth.fst.prodMk hg.smooth.snd.fst
    have hp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (f · t) L := (hg.chart t ht).graph_smooth.2
    have hstate (t : ℝ) (ht : t ∈ Icc 0 T) :
        stateBackground L (u t) = input L (b t) (f · t) (β t) δ 𝔠 :=
      stateBackground_linearJet hT hb hpath hp ht
    have hpD (t : ℝ) (ht : t ∈ Icc 0 T) : coordinatePathInput (u t) ∈ coordinateDomain S :=
      (hFW (hactual hT hb hg t ht).1).1.1.2.1
    constructor
    · intro t ht
      obtain ⟨hF₀,hrec⟩ := hactual hT hb hg t ht
      refine ⟨hF₀,fun hy hy' hη ↦ ?_,coordinate_path_real S h𝔾 heρ hR hgeom hT hb hg
        (fun τ hτ ↦ hFW (hactual hT hb hg τ hτ).1) ht⟩
      have h := congrArg coordinateInput (hstate t ht)
      change coordinatePathInput (u t) = _ at h
      have hf : IsSmoothPeriodic L (f · t) := ⟨(hg.chart t ht).graph_smooth.1,hp t ht⟩
      change _ = (toLoop S (coordinatePathInput (u t))).apply _
      rw [h]
      exact toLoop_chartVariation S (hb.slice t ht).1 hf ⟨hy,hy'⟩ hrec hη (h ▸ hpD t ht)
    · intro y r βy βr hy hyp hr hrp hEq t ht n
      have hys : IsSmoothPeriodic L (y · t) := by
        let j : ℝ → ℝ × ℝ := fun s ↦ (s,t)
        have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
        have hys : ContDiffOn ℝ ∞ ((fun p : ℝ × ℝ ↦ y p.1 p.2) ∘ j) univ :=
          hy.fst.comp hj.contDiffOn (fun s _ ↦ ⟨mem_univ s,ht⟩)
        exact ⟨contDiffOn_univ.mp hys,hyp t ht⟩
      have hrs : IsSmoothPeriodic L (r · t) := by
        let j : ℝ → ℝ × ℝ := fun s ↦ (s,t)
        have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
        have hrs : ContDiffOn ℝ ∞ ((fun p : ℝ × ℝ ↦ r p.1 p.2) ∘ j) univ :=
          hr.fst.comp hj.contDiffOn (fun s _ ↦ ⟨mem_univ s,ht⟩)
        exact ⟨contDiffOn_univ.mp hrs,hrp t ht⟩
      have hder := coordinate_direction_equation S hT hb hpath hp hy hyp ht hrs (hpD t ht) (hEq t ht) n
      have hmain := coordinate_equation_at S h𝔾 heρ hR hgeom (hb.slice t ht).1 (hb.slice t ht).2
        (hg.chart t ht) (hg.small t ht).1 (hg.small t ht).2 (hstate t ht) (hFW (hactual hT hb hg t ht).1)
        hys (βy := βy t) n
      have heq : perturbationJet L (y · t) (βy t) = toCircle L fun s ↦ (stateJet (y · t) (βy t) s,0) := rfl
      rw [heq] at hmain
      exact hder.congr_deriv (congrArg (· + (toLoop S (coordinatePathInput (u t))).apply
        (directionCoeff L (r · t) (βr t)) n) hmain)
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,∅,∅,fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0,isOpen_empty,Subset.rfl,isClosed_empty,
      (fun _ _ h ↦ False.elim h),contDiffOn_empty,contDiffOn_empty,contDiffOn_empty,
      (fun _ _ h ↦ False.elim h),(fun _ h ↦ False.elim h),?_⟩
    intro T a δ 𝔠 b f β g lam hT _ hb
    have hb' := hb.slice 0 ⟨le_rfl,hT.le⟩
    exact False.elim (hR ((zero_lt_one : (0 : ℝ) < 1).trans (background_bound_one hb'.1 hb'.2)))

/-- C8, the exact linear equation on a closed reserve of small graph paths. -/
theorem linear_chart_equation {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, LinearJet)) (𝒮 𝒮' 𝒬 : C(AddCircle L, LinearJet) → OpMatrix ℂ³), IsOpen W ∧
      F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒮 W ∧ ContDiffOn ℝ ∞ 𝒮' W ∧ ContDiffOn ℝ ∞ 𝒬 W ∧
      (∀ a : ℝ, ∀ u ∈ W, translateCircle a u ∈ W ∧ OpMatrix.IsTranslate L a (𝒮 u) (𝒮 (translateCircle a u)) ∧
        OpMatrix.IsTranslate L a (𝒮' u) (𝒮' (translateCircle a u)) ∧ OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (translateCircle a u))) ∧
      (∀ u ∈ W, ∀ V : ℤ → ℂ³, IsRapid V → HasMeanMode V → HasMeanMode ((𝒮 u).apply V) ∧ HasMeanMode ((𝒮' u).apply V) ∧
        HasMeanMode ((𝒬 u).apply V) ∧ (𝒮 u).apply ((𝒮' u).apply V) = V ∧ (𝒮' u).apply ((𝒮 u).apply V) = V) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < δ →
        IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam →
        let u := fun t ↦ toCircle L (linearJet T δ 𝔠 b f β t)
        (∀ t ∈ Icc 0 T, u t ∈ F ∧ ∀ {y : ℝ → ℝ²} {βy : ℝ} {η : ℝ → ℝ}, ContDiff ℝ ∞ y → Periodic y L →
          (b t).IsChartVariation L (f · t) (g · t) y βy η →
          (b t).loopCoeff L (lam t) (f · t) (g · t) y η = (𝒮 (u t)).apply (directionCoeff L y βy)) ∧
        ∀ {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ}, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, βy p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Periodic (y · t) L) → ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (r p.1 p.2, βr p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Periodic (r · t) L) →
          (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin βy (Icc 0 T) t)) =
            fderiv ℝ 𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s)) (toCircle L fun s ↦ (stateJet (y · t) (βy t) s, 0))
              + toCircle L fun s ↦ (r s t, βr t)) →
          ∀ t ∈ Icc 0 T, ∀ n : ℤ,
            HasDerivWithinAt (fun τ ↦ (𝒮 (u τ)).apply (directionCoeff L (y · τ) (βy τ)) n)
              ((chartSystem L δ 𝔠 b f g lam fun τ ↦ 𝒬 (u τ)).apply δ⁻¹ t ((𝒮 (u t)).apply (directionCoeff L (y · t) (βy t))) n
                + (𝒮 (u t)).apply (directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t := by
  obtain ⟨ε,hε,he,W,F,S,S',Q,hW,hFW,hF,hFtr,hS,hS',hQ,htr,hInv,hpath⟩ := linear_chart_real h𝔾
  refine ⟨ε,hε,he,W,F,S,S',Q,hW,hFW,hF,hFtr,hS,hS',hQ,htr,hInv,?_⟩
  intro T a δ 𝔠 b f β g lam hT hδ hb hg
  obtain ⟨hcoords,heq⟩ := hpath hT hδ hb hg
  exact ⟨fun t ht ↦ ⟨(hcoords t ht).1,(hcoords t ht).2.1⟩,heq⟩

end GPFilament
