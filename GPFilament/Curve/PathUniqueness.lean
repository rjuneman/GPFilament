/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathUniquenessGraph
public import GPFilament.Curve.PathUniquenessRemainder
public import GPFilament.Curve.PathUniquenessFreeze

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

namespace PathUniqueness

open CurveMap LinearInverse
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1500000 in
/-- The Taylor remainder of the reduced field satisfies a quadratic Fourier bound. -/
theorem field_has_quadratic_remainder {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) : HasQuadraticRemainder L R ρ 𝔾 := by
  intro T 𝔞 δ c b z z' w hT hb hw hz hz'
  have hL : 0 < L := Fact.out
  have hb₀ : IsBackgroundPath L T R 𝔞 0 0 b := by
    refine ⟨hb.smooth, fun t ht ↦ ⟨(hb.slice t ht).1, ?_, (hb.slice t ht).2.2⟩, hb.rate⟩
    intro s
    exact (by simp [backgroundJet,Prod.norm_def] : ‖backgroundJet (b t) 0 0 s‖ ≤
      ‖backgroundJet (b t) δ c s‖).trans_lt ((hb.slice t ht).2.1 s)
  obtain ⟨F,hFU,hF,hFt,hFmem⟩ := h𝔾.closed
  let U₀ := decodeCircle (L := L) ⁻¹' U
  let F₀ := decodeCircle (L := L) ⁻¹' F
  let G := packState (L := L) ∘ 𝔾 ∘ decodeCircle
  have hU₀ : IsOpen U₀ := h𝔾.isOpen.preimage decodeCircle.continuous
  have hF₀ : IsClosed F₀ := hF.preimage decodeCircle.continuous
  have hF₀U : F₀ ⊆ U₀ := fun _ h ↦ hFU h
  have hdec (s : ℝ) (p : C(AddCircle L,Input)) :
      decodeCircle (translateCircle s p) = translateCircle s (decodeCircle p) := by
    apply ContinuousMap.ext
    intro a
    rfl
  have hF₀t (s : ℝ) (p : C(AddCircle L,Input)) (hp : p ∈ F₀) :
      translateCircle s p ∈ F₀ := by
    change decodeCircle (translateCircle s p) ∈ F
    rw [hdec]
    exact hFt s _ hp
  have hG : ContDiffOn ℝ ∞ G U₀ :=
    packState.contDiff.comp_contDiffOn
      (h𝔾.smooth.comp decodeCircle.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hGt : TranslationEquivariant U₀ G := by
    intro s p hp
    obtain ⟨hm,he⟩ := h𝔾.equivariant s _ hp
    refine ⟨?_,?_⟩
    · change decodeCircle (translateCircle s p) ∈ U
      rw [hdec]
      exact hm
    · change packState (𝔾 (decodeCircle (translateCircle s p))) = _
      rw [hdec,he]
      ext x
      rfl
  let x := inputPath hT hb₀ δ c z
  let x' := inputPath hT hb₀ δ c z'
  have hblend (t τ : ℝ) :
      (1-τ) • circleAt x t + τ • circleAt x' t =
        circleAt (inputPath hT hb₀ δ c ((1-τ) • z + τ • z')) t := by
    rw [← circleAt_smul,← circleAt_smul,← circleAt_add]
    exact congrArg (fun p ↦ circleAt p t) (inputPath_segment hT hb₀ δ c τ z z')
  have hblend_small (t : ℝ) (ht : t ∈ Icc 0 T) (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
      let u := (1-τ) • z + τ • z'
      (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf u t) s‖ < ρ) ∧ |meanOf u t| < ρ := by
    let u := (1-τ) • z + τ • z'
    have hcomp (s : ℝ) : (graphOf u t s,meanOf u t) =
        (1-τ) • (graphOf z t s,meanOf z t) + τ • (graphOf z' t s,meanOf z' t) := by
      simp only [← split_graph]
      change split ((1-τ) • (z.1 : ℝ → ℝ → StateValue) s t +
        τ • (z'.1 : ℝ → ℝ → StateValue) s t) = _
      rw [map_add,map_smul,map_smul]
    have hn : graphOf u t = (1-τ) • graphOf z t + τ • graphOf z' t :=
      funext fun s ↦ congrArg Prod.fst (hcomp s)
    have hm : meanOf u t = (1-τ)*meanOf z t + τ*meanOf z' t :=
      congrArg Prod.snd (hcomp 0)
    change (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (graphOf u t) s‖ < ρ) ∧ |meanOf u t| < ρ
    rw [hn,hm]
    exact component_segment_small (graphOf_smooth z t).smooth (graphOf_smooth z' t).smooth
      (hz t ht).1 (hz' t ht).1 (hz t ht).2 (hz' t ht).2 hτ
  have hseg (t : ℝ) (ht : t ∈ Icc 0 T) (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
      (1-τ) • circleAt x t + τ • circleAt x' t ∈ F₀ := by
    let u := (1-τ) • z + τ • z'
    change decodeCircle ((1-τ) • circleAt x t + τ • circleAt x' t) ∈ F
    rw [hblend,inputCircle_decode hT hb₀ δ c u ht]
    exact hFmem (hb.slice t ht).1 (hb.slice t ht).2
      (graphOf_smooth u t).smooth (graphOf_smooth u t).periodic
      (hblend_small t ht τ hτ).1 (hblend_small t ht τ hτ).2
  obtain ⟨r,hr⟩ := smooth_remainder_on_segment hT hU₀ hF₀ hF₀U hF₀t hG hGt x x' hseg
  have hscalar (t : ℝ) (ht : t ∈ Icc 0 T) (τ : ℝ) (hτ : τ ∈ Icc 0 1)
      (a a' : AddCircle L) :
      G ((1-τ) • circleAt x t + τ • circleAt x' t) a 2 =
        G ((1-τ) • circleAt x t + τ • circleAt x' t) a' 2 := by
    let u := (1-τ) • z + τ • z'
    have hs := hblend_small t ht τ hτ
    have hu := graphOf_smooth u t
    obtain ⟨_,⟨p,hp,_⟩⟩ := h𝔾.chart (hb.slice t ht).1 (hb.slice t ht).2 hu.smooth hu.periodic hs.1 hs.2
    have H := h𝔾.eq (hb.slice t ht).1 (hb.slice t ht).2 hs.1 hs.2 hp
    rw [hblend]
    change packState (𝔾 (decodeCircle (circleAt (inputPath hT hb₀ δ c u) t))) a 2 =
      packState (𝔾 (decodeCircle (circleAt (inputPath hT hb₀ δ c u) t))) a' 2
    rw [inputCircle_decode hT hb₀ δ c u ht]
    simp only [jetOf]
    rw [H]
    let F (s : ℝ) := ((reducedField L δ c p.2 (b t) (graphOf u t) p.1).1 s,
      (reducedField L δ c p.2 (b t) (graphOf u t) p.1).2)
    change packState (toCircle L F) a 2 = packState (toCircle L F) a' 2
    by_cases h : Continuous F ∧ Periodic F L
    · have hval (a : AddCircle L) : packState (toCircle L F) a 2 =
          (reducedField L δ c p.2 (b t) (graphOf u t) p.1).2 := by
        induction a using QuotientAddGroup.induction_on with
        | H s =>
          change (toCircle L F (s : AddCircle L)).2 = _
          rw [toCircle_apply h.1 h.2]
      exact (hval a).trans (hval a').symm
    · rw [toCircle,dite_eq_right h,map_zero]
      rfl
  let rG : graphSpace L T := ⟨r,fun s s' t ↦ by
    by_cases ht : t ∈ Icc 0 T
    · let A : C(AddCircle L,StateValue) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 2).comp (ContinuousMap.evalCLM ℝ (s : AddCircle L) -
          ContinuousMap.evalCLM ℝ (s' : AddCircle L))
      let X := circleAt x t
      let D := circleAt x' t - X
      have hX : X ∈ U₀ := hF₀U (by simpa using hseg t ht 0 ⟨le_rfl,zero_le_one⟩)
      have hs (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : A (G (X+τ • D)) = 0 := by
        have hE : X+τ • D = (1-τ) • circleAt x t + τ • circleAt x' t := by dsimp [X,D]; module
        rw [hE]
        exact sub_eq_zero.mpr (hscalar t ht τ hτ _ _)
      have H := remainder_in_ker hU₀ hG hX A hs
      have hXD : X+D = circleAt x' t := by dsimp [D]; abel
      rw [hXD,← hr t ht] at H
      apply sub_eq_zero.mp
      change EuclideanSpace.proj 2 ((r : ℝ → ℝ → StateValue) s t) -
        EuclideanSpace.proj 2 ((r : ℝ → ℝ → StateValue) s' t) = 0
      simpa only [A,ContinuousLinearMap.comp_apply,sub_apply,map_sub,
        ContinuousMap.evalCLM_apply,circleAt_apply] using H
    · rw [pathSpace.zero_outside r ht,pathSpace.zero_outside r ht]⟩
  have hw_sub : w = z' - z := by
    apply Subtype.ext
    apply Subtype.ext
    funext s t
    by_cases ht : t ∈ Icc 0 T
    · apply split.injective
      change split ((w.1 : ℝ → ℝ → StateValue) s t) =
        split ((z'.1 : ℝ → ℝ → StateValue) s t - (z.1 : ℝ → ℝ → StateValue) s t)
      rw [map_sub,split_graph,split_graph,split_graph]
      exact hw t ht s
    · change (w.1 : ℝ → ℝ → StateValue) s t =
        (z'.1 : ℝ → ℝ → StateValue) s t - (z.1 : ℝ → ℝ → StateValue) s t
      rw [pathSpace.zero_outside w.1 ht,pathSpace.zero_outside z'.1 ht,
        pathSpace.zero_outside z.1 ht,sub_zero]
  have hxsub : x' - x = directionPath hT w := by
    have H := inputPath_add hT hb₀ δ c z w
    have he : z + w = z' := by rw [hw_sub]; abel
    rw [he] at H
    exact sub_eq_of_eq_add (by simpa only [x,x',add_comm] using H)
  have hfreezeD (t τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      circleAt (directionPath hT (freezeGraph w t)) τ = circleAt (directionPath hT w) t := by
    have hf (s : ℝ) : graphOf (freezeGraph w t) τ s = graphOf w t s := by
      have H := freeze_apply w.1 t hτ s
      exact congrArg (fun a : StateValue ↦ (split a).1) H
    have hm : meanOf (freezeGraph w t) τ = meanOf w t :=
      congrArg (fun a : StateValue ↦ a 2) (freeze_apply w.1 t hτ 0)
    apply ContinuousMap.ext
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      rw [circleAt_apply,circleAt_apply]
      apply inputModel.symm.injective
      rw [directionPath_decode,directionPath_decode]
      simp only [jetOf,funext hf,hm]
  let B := (pathIndices 4).card *
    (pathSeminorm hL hT 4 x + pathSeminorm hL hT 4 x')
  obtain ⟨C,hC,hquad⟩ := segment_quadratic_bound hT hU₀ hF₀ hF₀U hF₀t hG hGt
    (B := B) (by dsimp [B]; positivity)
  obtain ⟨D,hD,hDb⟩ := frozen_direction_bound (L := L) hT
  let K := ((2:ℝ)^2 * (Real.sqrt L)⁻¹ * (1+L^2))
  refine ⟨rG,12,K*3*C*D^2,by norm_num,by dsimp [K]; positivity,?_,?_⟩
  · intro t ht
    dsimp only
    have hx : circleAt x t ∈ U₀ := hF₀U (by simpa using hseg t ht 0 ⟨le_rfl,zero_le_one⟩)
    have hdiff := ((h𝔾.smooth _ hx).contDiffAt (h𝔾.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have H := packState.hasFDerivAt.comp (circleAt x t)
      (hdiff.hasFDerivAt.comp (circleAt x t) decodeCircle.hasFDerivAt)
    have hder := congrArg (fun A : C(AddCircle L,Input) →L[ℝ] C(AddCircle L,StateValue) ↦
      A (circleAt x' t - circleAt x t)) H.fderiv
    have he := hr t ht
    change _ = _ - _ - fderiv ℝ G _ _ at he
    rw [show fderiv ℝ G (circleAt x t) (circleAt x' t - circleAt x t) =
      packState (fderiv ℝ 𝔾 (decodeCircle (circleAt x t))
        (decodeCircle (circleAt x' t - circleAt x t))) from hder] at he
    have h := congrArg (unpackState (L := L)) he
    change unpackState (circleAt rG.1 t) = _ at h
    rw [unpackState_circleAt,map_sub,map_sub] at h
    change _ = unpackState (packState (𝔾 _)) - unpackState (packState (𝔾 _)) -
      unpackState (packState (fderiv ℝ 𝔾 _ _)) at h
    simp only [unpackState_packState] at h
    have hdecD : decodeCircle (circleAt x' t - circleAt x t) =
        toCircle L fun s ↦ (jetOf w t s, (0 : BackgroundJet)) := by
      rw [← circleAt_sub,hxsub,directionCircle_decode]
    rw [hdecD,inputCircle_decode hT hb₀ δ c z ht,inputCircle_decode hT hb₀ δ c z' ht] at h
    exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)
  · intro t ht
    let d := directionPath hT (freezeGraph w t)
    have hbase : pathSeminorm hL hT 4 (freeze x t) +
        pathSeminorm hL hT 4 (freeze x' t) ≤ B := by
      dsimp [B]
      rw [mul_add]
      exact add_le_add (freeze_bound hT x ht 4) (freeze_bound hT x' ht 4)
    obtain ⟨rₜ,hrt,hrb⟩ := hquad (freeze x t) (freeze x' t) d hbase (fun τ hτ σ hσ ↦ by
      rw [circleAt_freeze x t hτ,circleAt_freeze x' t hτ]
      exact hseg t ht σ hσ)
    have hsame : circleAt rₜ t = circleAt r t := by
      rw [hrt t ht,circleAt_freeze x t ht,circleAt_freeze x' t ht,
        hfreezeD t t ht,← hxsub,circleAt_sub,segment_integral_eq_remainder hU₀ hG
          (fun σ hσ ↦ hF₀U (hseg t ht σ hσ)),hr t ht]
    have hs : ((rₜ : ℝ → ℝ → StateValue) · t) = ((r : ℝ → ℝ → StateValue) · t) :=
      funext fun s ↦ by
        have h := congrArg (fun x : C(AddCircle L,StateValue) ↦ x (s : AddCircle L)) hsame
        simpa only [circleAt_apply] using h
    let rt : initialSpace L := ⟨((r : ℝ → ℝ → StateValue) · t),
      pathSpace.smooth_space r t,fun s s' ↦ rG.2 s s' t⟩
    have hbnd := state_fourier_le_circleNorm rt 2
    change seqNorm 2 (stateFourier L ((rG.1 : ℝ → ℝ → StateValue) · t)) ≤
      K * circleNorm L 2 ((r : ℝ → ℝ → StateValue) · t) at hbnd
    rw [graphCoeff_eq,← hs] at hbnd
    have hDₜ := hDb w t
    have hn := slice_circleNorm_two_le hT rₜ ht
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ ≤ K * circleNorm L 2 ((rₜ : ℝ → ℝ → StateValue) · t) := hbnd
      _ ≤ K * (3 * pathSeminorm hL hT 2 rₜ) := mul_le_mul_of_nonneg_left hn hK
      _ ≤ K * (3 * (C * pathSeminorm hL hT 4 d ^ 2)) := by gcongr
      _ ≤ K * (3 * (C * (D * seqNorm 12 (graphCoeff w t)) ^ 2)) := by gcongr
      _ = _ := by ring

end PathUniqueness

open PathUniqueness

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- C16 from C8 and C19. The common smallness radius is independent of the
time interval and of the correction parameter. -/
theorem graph_path_unique_of_chart {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (h₈ : HasChartEquation L R ρ ρ₁ 𝔾) (h₁₉ : HasChartCoefficients L R ρ ρ₁) :
    HasPathUniqueness L R ρ ρ₁ 𝔾 :=
  graph_path_unique_of_chart_of_remainder h₈ h₁₉ (field_has_quadratic_remainder h𝔾)

end GPFilament
