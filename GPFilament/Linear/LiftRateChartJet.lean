/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateChartTime
public import GPFilament.Linear.StaticLiftScaledDirections
public import GPFilament.Linear.LiftRateTimeBound

/-! # Spatial jets at a chart point, before and after the first time derivative -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- A spatial chart jet and the spatial jet of its time derivative, at one time and point. -/
structure ChartJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (D : Set Q) (t : ℝ) (p : Q) (n : ℕ) (f : Q → ℝ → E) (A : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)
  value : JetAt n (f · t) p A
  rate : JetAt n (fun q ↦ derivWithin (f q) (Icc 0 T) t) p A

namespace ChartJet

variable {T t A B C : ℝ} {D : Set Q} {p : Q} {m n : ℕ}
  {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : Q → ℝ → E}

theorem congr (h : ChartJet T D t p m f A) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    (he : EqOn (uncurry g) (uncurry f) (D ×ˢ Icc 0 T)) : ChartJet T D t p m g A := by
  refine ⟨h.smooth.congr he,h.value.congr_nhds ?_,h.rate.congr_nhds ?_⟩
  · exact Filter.Eventually.mono (hD.mem_nhds hp) (fun q hq ↦ he (x := (q,t)) ⟨hq,ht⟩)
  · exact Filter.Eventually.mono (hD.mem_nhds hp) (fun q hq ↦
      derivWithin_congr (fun r hr ↦ he (x := (q,r)) ⟨hq,hr⟩) (he (x := (q,t)) ⟨hq,ht⟩))

theorem mono (hf : ChartJet T D t p m f A) (hm : n ≤ m) (h : A ≤ B) : ChartJet T D t p n f B :=
  ⟨hf.smooth,hf.value.mono hm h,hf.rate.mono hm h⟩

theorem time_differentiable (hf : ChartJet T D t p m f A) {q : Q} (hq : q ∈ D) (ht : t ∈ Icc 0 T) :
    DifferentiableWithinAt ℝ (f q) (Icc 0 T) t := by
  have h := hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr ↦ ⟨hq,hr⟩)
  exact (h t ht).differentiableWithinAt (by simp)

theorem timeBound (hf : ChartJet T D t p m f A) (hp : p ∈ D) (ht : t ∈ Icc 0 T) :
    TimeBound (Icc 0 T) t (f p) A :=
  ⟨hf.value.value,_,(hf.time_differentiable hp ht).hasDerivWithinAt,hf.rate.value⟩

theorem add (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    (hf : ChartJet T D t p m f A) (hg : ChartJet T D t p m g B) :
    ChartJet T D t p m (fun q r ↦ f q r+g q r) (A+B) := by
  refine ⟨hf.smooth.add hg.smooth,hf.value.add hg.value,(hf.rate.add hg.rate).congr_nhds ?_⟩
  filter_upwards [hD.mem_nhds hp] with q hq
  have hF := hf.time_differentiable hq ht
  have hG := hg.time_differentiable hq ht
  exact (hF.hasDerivWithinAt.add hG.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem map (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T) (L : E →L[ℝ] F)
    (hf : ChartJet T D t p m f A) : ChartJet T D t p m (fun q r ↦ L (f q r)) (‖L‖*A) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.smooth,hf.value.clm L,(hf.rate.clm L).congr_nhds ?_⟩
  filter_upwards [hD.mem_nhds hp] with q hq
  have hF := hf.time_differentiable hq ht
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t hF.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem bilinear (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    (L : E →L[ℝ] F →L[ℝ] W) {g : Q → ℝ → F} (hf : ChartJet T D t p m f A) (hg : ChartJet T D t p m g B) :
    ChartJet T D t p m (fun q r ↦ L (f q r) (g q r)) (2*(‖L‖*(2:ℝ)^m*A*B)) := by
  have h₀ := hf.value.bilinear hg.value L
  have h₁ := hf.rate.bilinear hg.value L
  have h₂ := hf.value.bilinear hg.rate L
  refine ⟨(L.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth,
    h₀.mono le_rfl (by nlinarith only [h₀.nonneg]),?_⟩
  refine ((h₁.add h₂).mono le_rfl (by ring_nf; exact le_rfl)).congr_nhds ?_
  filter_upwards [hD.mem_nhds hp] with q hq
  have hF := hf.time_differentiable hq ht
  have hG := hg.time_differentiable hq ht
  have h := (L.hasFDerivAt.comp_hasDerivWithinAt t hF.hasDerivWithinAt).clm_apply hG.hasDerivWithinAt
  simpa only [add_comm,Function.comp_apply,Pi.add_apply] using h.derivWithin (uniqueDiffOn_Icc hT t ht)

theorem smul (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    {g : Q → ℝ → ℝ} (hg : ChartJet T D t p m g B) (hf : ChartJet T D t p m f A) :
    ChartJet T D t p m (fun q r ↦ g q r • f q r) (2*(2:ℝ)^m*B*A) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  refine (hg.bilinear hT hD hp ht L hf).mono le_rfl ?_
  have hA := hf.value.nonneg
  have hB := hg.value.nonneg
  calc
    _ ≤ 2*(1*(2:ℝ)^m*B*A) := by gcongr
    _ = _ := by ring

theorem along (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    {X : Q → ℝ → Q} (hf : ChartJet T D t p (m+1) f A) (hX : ChartJet T D t p m X B) :
    ChartJet T D t p m (fun q r ↦ LiftStatic.along (X · r) (f · r) q) (2*(2:ℝ)^m*A*B) := by
  have h₀ := hf.value.along hX.value
  have h₁ := hf.rate.along hX.value
  have h₂ := hf.value.along hX.rate
  refine ⟨chart_along_smooth hT hD hf.smooth hX.smooth,h₀.mono le_rfl (by nlinarith only [h₀.nonneg]),?_⟩
  refine ((h₁.add h₂).mono le_rfl (by ring_nf; exact le_rfl)).congr_nhds ?_
  filter_upwards [hD.mem_nhds hp] with q hq
  have hX' := hX.time_differentiable hq ht
  exact (chart_time_along hT hD hf.smooth hq ht hX'.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

end ChartJet

end GPFilament.LiftRate

end
