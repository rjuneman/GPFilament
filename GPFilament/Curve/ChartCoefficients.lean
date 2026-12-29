/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartCoefficientsActual
public import GPFilament.Curve.CoordinateSystem

/-! # The chart system coefficients as smooth maps of linear jets -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

open Coordinate FieldChart FieldRecovery FieldMaps ChartCoefficients

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

set_option maxHeartbeats 1300000 in
/-- C19: the transport and the logarithmic coefficient of `chartSystem`, the length `ℓ = L λ` and the total connection `ϑ` are smooth functions of the
jets of C8, compatible with translations. The first two are matrices that do not depend on the column. -/
theorem chart_coefficients {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, LinearJet)) (𝒜 ℳ : C(AddCircle L, LinearJet) → OpMatrix ℂ³) (ℓ ϑ : C(AddCircle L, LinearJet) → ℝ),
      IsOpen W ∧ F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒜 W ∧ ContDiffOn ℝ ∞ ℳ W ∧ ContDiffOn ℝ ∞ ℓ W ∧ ContDiffOn ℝ ∞ ϑ W ∧ (∀ u ∈ W, 0 < ℓ u) ∧
      (∀ a : ℝ, ∀ u ∈ W, translateCircle a u ∈ W ∧ OpMatrix.IsTranslate L a (𝒜 u) (𝒜 (translateCircle a u)) ∧
        OpMatrix.IsTranslate L a (ℳ u) (ℳ (translateCircle a u)) ∧ ℓ (translateCircle a u) = ℓ u ∧ ϑ (translateCircle a u) = ϑ u) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Q : ℝ → OpMatrix ℂ³}, 0 < T → 0 < δ →
        IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam → ∀ t ∈ Icc 0 T,
          let u := toCircle L (linearJet T δ 𝔠 b f β t)
          u ∈ F ∧ ℓ u = L * lam t ∧
          ϑ u = L * frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1 ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0 ∧
          ∀ j k, 𝒜 u j k = (chartSystem L δ 𝔠 b f g lam Q).A t j ∧ ℳ u j k = (chartSystem L δ 𝔠 b f g lam Q).M t j := by
  by_cases hR : 0 < R
  · obtain ⟨r,_,σ,hσ,K,⟨S⟩⟩ := exists_solver (L := L) (show 0 < R+1 by linarith)
    obtain ⟨ε,hε,heρ,_,_,F,hF,hFW,hFtr,hactual⟩ := exists_linearReserve S h𝔾 hR hσ
    let W := linearRemainderDomain S
    let v := remainderInput ∘ stateBackground L
    let A := multiplierMatrix (transportField S) ∘ v
    let M := multiplierMatrix (logarithmicField S) ∘ v
    let ℓ := fun u ↦ L * S.speed (read L (stateBackground L u))
    let ϑ := fun u ↦ L * frameRate L (frameInput S (stateBackground L u))
    have hv : ContDiff ℝ ∞ v := remainderInput_smooth.comp (stateBackground L).contDiff
    have hvtr (a : ℝ) (u : Path L LinearJet) : v (translateCircle a u) = translateCoordinateInput a (v u) := by
      change remainderInput (stateBackground L (translateCircle a u)) =
        translateCoordinateInput a (remainderInput (stateBackground L u))
      rw [stateBackground_translate,remainderInput_translate]
    have hlocal : MapsTo (stateBackground L) W (localVelocityDomain S) := fun _ hu ↦ hu.1.1.1
    have hframe : MapsTo (stateBackground L) W (loopFrameDomain S) := fun _ hu ↦ (hlocal hu).2
    have hchart : MapsTo (read L ∘ stateBackground L) W (chartDomain L σ (R+1)) :=
      fun _ hu ↦ (hlocal hu).1.1.1
    have hvlocal (u : Path L LinearJet) (hu : u ∈ W) : (v u).1 ∈ localVelocityDomain S :=
      localDomain_retained S (by decide : 4 ≤ 6) (hlocal hu)
    have hAtr (a : ℝ) : MapsTo (translateCircle a) (ready S) (ready S) :=
      fun _ hu ↦ ready_translate S finitePart_translate a hu
    have hMtr (a : ℝ) : MapsTo (translateCircle a) (loopFrameDomain S) (loopFrameDomain S) :=
      fun _ hu ↦ loopFrameDomain_translate S a hu
    have hA := multiplierMatrix_smooth (ready_open S finitePart_domain_open) (transportField_built S)
    have hM := multiplierMatrix_smooth (loopFrameDomain_open S) (logarithmicField_built S)
    have hℓ : ContDiffOn ℝ ∞ ℓ W := contDiffOn_const.mul
      (S.speed_smooth.comp ((read_smooth L).comp (stateBackground L).contDiff).contDiffOn hchart)
    have hϑ : ContDiffOn ℝ ∞ ϑ W := contDiffOn_const.mul
      (frameRate_smooth.comp ((frameInput_built S).1.comp (stateBackground L).contDiff.contDiffOn
        (fun _ hu ↦ (hlocal hu).1.1)) (fun _ hu ↦ (hframe hu).2))
    refine ⟨ε,hε,heρ,W,F,A,M,ℓ,ϑ,linearRemainderDomain_open S,hFW,hF,fun a _ hu ↦ hFtr a hu,
      hA.comp hv.contDiffOn (fun u hu ↦ (hvlocal u hu).1),
      hM.comp hv.contDiffOn (fun u hu ↦ (hvlocal u hu).2), hℓ,hϑ,
      fun _ hu ↦ mul_pos (Fact.out : 0 < L) (hlocal hu).1.1.2.1,?_,?_⟩
    · intro a u hu
      refine ⟨linearRemainderDomain_translate S a hu,?_,?_,?_,?_⟩
      · simpa only [A,comp_apply,hvtr] using
          multiplierMatrix_translate (ready_open S finitePart_domain_open) (transportField_built S)
            hAtr a (hvlocal u hu).1
      · simpa only [M,comp_apply,hvtr] using
          multiplierMatrix_translate (loopFrameDomain_open S) (logarithmicField_built S)
            hMtr a (hvlocal u hu).2
      · simp only [ℓ,stateBackground_translate,read_translate]
        rw [S.speed_translate a (read L (stateBackground L u)) (hchart hu)]
      · simp only [ϑ,stateBackground_translate,(frameInput_built S).2 a _ (hlocal hu).1.1,
          frameRate_translate a (hframe hu).2]
    · intro T a δ 𝔠 b f β g lam Q hT _ hb hg t ht u
      obtain ⟨hu,hrec⟩ := hactual hT hb hg t ht
      have hpath : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ (f w.1 w.2,β w.2)) (univ ×ˢ Icc 0 T) :=
        hg.smooth.fst.prodMk hg.smooth.snd.fst
      have hp (τ : ℝ) (hτ : τ ∈ Icc 0 T) : Periodic (f · τ) L := (hg.chart τ hτ).graph_smooth.2
      have hstate : stateBackground L u = input L (b t) (f · t) (β t) δ 𝔠 :=
        stateBackground_linearJet hT hb hpath hp ht
      refine ⟨hu,?_,?_,?_⟩
      · simp only [ℓ,hstate,hrec.speed]
      · simp only [ϑ,hstate,(loop_frame_actual S (hb.slice t ht).1 hrec).1]
      · intro j k
        have hf : IsSmoothPeriodic L (f · t) := ⟨(hg.chart t ht).graph_smooth.1,hp t ht⟩
        simp only [A,M,v,comp_apply,hstate]
        exact ⟨transportMatrix_eval S hR (hb.slice t ht).1 hf (hg.chart t ht).smooth hrec j k,
          logarithmicMatrix_eval S (hb.slice t ht).1 hf hrec j k⟩
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,∅,∅,fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0,
      isOpen_empty,Subset.rfl,isClosed_empty,(fun _ _ h ↦ False.elim h),
      contDiffOn_empty,contDiffOn_empty,contDiffOn_empty,contDiffOn_empty,
      (fun _ h ↦ False.elim h),(fun _ _ h ↦ False.elim h),?_⟩
    intro T a δ 𝔠 b f β g lam Q hT _ hb
    have hb' := hb.slice 0 ⟨le_rfl,hT.le⟩
    exact False.elim (hR ((zero_lt_one : (0 : ℝ) < 1).trans (background_bound_one hb'.1 hb'.2)))

end GPFilament
