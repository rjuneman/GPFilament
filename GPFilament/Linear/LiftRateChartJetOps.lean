/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateChartJet

/-! # Algebra of the first chart jets of the moving tube coefficients -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate.ChartJet

open StaticLift LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

variable {T t A B : ℝ} {D : Set Q} {p : Q} {m : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Q → ℝ → E} {g : Q → ℝ → F}

theorem stationary {f₀ : Q → E} (h : JetAt m f₀ p A) (hf₀ : ContDiffOn ℝ ∞ f₀ D) :
    ChartJet T D t p m (fun q _ ↦ f₀ q) A := by
  refine ⟨hf₀.comp contDiff_fst.contDiffOn (fun q hq ↦ hq.1),h,?_⟩
  refine ((JetAt.const (0:E) p m).mono le_rfl (by simpa only [norm_zero] using h.nonneg)).congr_nhds
    (Filter.Eventually.of_forall fun q ↦ ?_)
  exact congrFun (derivWithin_const (Icc 0 T) (f₀ q)) t

theorem const (v : E) : ChartJet T D t p m (fun _ _ ↦ v) ‖v‖ :=
  stationary (JetAt.const v p m) contDiffOn_const

theorem of_axial (hT : 0 < T) (ht : t ∈ Icc 0 T) {g : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T)) (s : ℝ)
    (h₀ : TimeBound (Icc 0 T) t (g s) A)
    (h₁ : TimeBound (Icc 0 T) t (fun r ↦ deriv (g · r) s) A) :
    ChartJet T D t (s,0) 1 (fun q r ↦ g q.1 r) A := by
  let S := Icc 0 T
  have hg₀ : ContDiff ℝ ∞ (g · t) := contDiffOn_univ.mp <| hg.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun v _ ↦ ⟨mem_univ _,ht⟩)
  have hg₁ : ContDiff ℝ ∞ (fun u ↦ derivWithin (g u) S t) := contDiffOn_univ.mp <|
    (chart_time_smooth hT isOpen_univ hg).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun v _ ↦ ⟨mem_univ _,ht⟩)
  refine ⟨hg.comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn (fun q hq ↦ ⟨mem_univ _,hq.2⟩),
    lifted_scalar_jet hg₀ h₀.value h₁.value,lifted_scalar_jet hg₁ ?_ ?_⟩
  · obtain ⟨z,hz,hzB⟩ := h₀.rate
    rwa [hz.derivWithin (uniqueDiffOn_Icc hT t ht)]
  · obtain ⟨z,hz,hzB⟩ := h₁.rate
    let L : (ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E 1
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t (chart_time_fderiv (x := s) hT isOpen_univ hg (mem_univ _) ht)
    have hEq (r : ℝ) (_hr : r ∈ S) : deriv (g · r) s = L (fderiv ℝ (g · r) s) := rfl
    have he := (h.congr hEq (hEq t ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
    change derivWithin (fun r ↦ deriv (g · r) s) S t = deriv (fun u ↦ derivWithin (g u) S t) s at he
    rwa [← he,hz.derivWithin (uniqueDiffOn_Icc hT t ht)]

theorem mul (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    {f g : Q → ℝ → ℝ} (hf : ChartJet T D t p m f A) (hg : ChartJet T D t p m g B) :
    ChartJet T D t p m (fun q r ↦ f q r*g q r) (2*(2:ℝ)^m*A*B) :=
  hf.smul hT hD hp ht hg

theorem inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    {f g : Q → ℝ → V} (hf : ChartJet T D t p m f A) (hg : ChartJet T D t p m g B) :
    ChartJet T D t p m (fun q r ↦ ⟪f q r,g q r⟫_ℝ) (2*(2:ℝ)^m*A*B) := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have h := hf.bilinear hT hD hp ht L hg
  refine h.mono le_rfl ?_
  have hA := hf.value.nonneg
  have hB := hg.value.nonneg
  have hL : ‖L‖ ≤ 1 := norm_innerSL_le ℝ
  calc
    _ ≤ 2*(1*(2:ℝ)^m*A*B) := by gcongr
    _ = _ := by ring

theorem neg (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    (hf : ChartJet T D t p m f A) : ChartJet T D t p m (fun q r ↦ -f q r) A := by
  let L : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  refine (hf.map hT hD hp ht L).mono le_rfl ?_
  exact mul_le_of_le_one_left hf.value.nonneg (by simpa only [L,norm_neg] using
    (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1))

theorem sub (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    {g : Q → ℝ → E} (hf : ChartJet T D t p m f A) (hg : ChartJet T D t p m g B) :
    ChartJet T D t p m (fun q r ↦ f q r-g q r) (A+B) := by
  simpa only [sub_eq_add_neg] using hf.add hT hD hp ht (hg.neg hT hD hp ht)

theorem prod (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    (hf : ChartJet T D t p m f A) (hg : ChartJet T D t p m g B) :
    ChartJet T D t p m (fun q r ↦ (f q r,g q r)) (max A B) := by
  refine ⟨hf.smooth.prodMk hg.smooth,hf.value.prod hg.value,(hf.rate.prod hg.rate).congr_nhds ?_⟩
  filter_upwards [hD.mem_nhds hp] with q hq
  exact ((hf.time_differentiable hq ht).hasDerivWithinAt.prodMk
    (hg.time_differentiable hq ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem real_inv (hT : 0 < T) (hD : IsOpen D) (hp : p ∈ D) (ht : t ∈ Icc 0 T)
    {g : Q → ℝ → ℝ} (hg : ChartJet T D t p 1 g A) (h : 1/2 ≤ g p t)
    (hn : ∀ q ∈ D, ∀ r ∈ Icc 0 T, g q r ≠ 0) :
    ChartJet T D t p 1 (fun q r ↦ (g q r)⁻¹) (2+4*A+4*(2+4*A)^2*A) := by
  have hI := hg.value.inv_one h
  have hA := hg.value.nonneg
  have h' := (((hI.smul hI).smul hg.rate).const_smul (-1)).mono le_rfl
    (show _ ≤ 2+4*A+4*(2+4*A)^2*A by
      simp only [pow_one,abs_neg,abs_one,one_mul]
      nlinarith only [hA])
  refine ⟨hg.smooth.inv (fun p hp ↦ hn p.1 hp.1 p.2 hp.2),
    hI.mono le_rfl (le_add_of_nonneg_right (by positivity)),h'.congr_nhds ?_⟩
  filter_upwards [hD.mem_nhds hp] with q hq
  have hh := ((hg.time_differentiable hq ht).hasDerivWithinAt.inv (hn q hq t ht)).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun r ↦ (g q r)⁻¹) (Icc 0 T) t = _ at hh
  rw [hh]
  simp only [smul_eq_mul,div_eq_mul_inv,pow_two]
  ring

end GPFilament.LiftRate.ChartJet

end
