/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Two time derivatives of smooth models with bounded spatial jets -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel

variable {H E F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def timeRate (T : ℝ) (g : H → ℝ → E) (x : H) (t : ℝ) : E :=
  derivWithin (g x) (Icc 0 T) t

theorem timeSlice {T : ℝ} {D : Set H} {g : H → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T)) {x : H} (hx : x ∈ D) :
    ContDiffOn ℝ ∞ (g x) (Icc 0 T) :=
  hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨hx,ht⟩)

theorem timeRate_smooth {T : ℝ} {D : Set H} (hT : 0 < T) (hD : UniqueDiffOn ℝ D)
    {g : H → ℝ → E} (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (timeRate T g)) (D ×ˢ Icc 0 T) := by
  let S := D ×ˢ Icc 0 T
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hD.prod hI
  have hJ := (hg.fderivWithin hS (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0,1) : H × ℝ)))
  refine hJ.congr ?_
  rintro ⟨x,t⟩ hp
  have hl : HasDerivWithinAt (fun u : ℝ ↦ (x,u)) (0,1) (Icc 0 T) t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  have hD₁ := ((hg (x,t) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact (hD₁.comp_hasDerivWithinAt_of_eq t hl (fun _ hu ↦ ⟨hp.1,hu⟩) rfl).derivWithin (hI t hp.2)

/-- The spatial jets of a field and its first two time derivatives on the slab. -/
structure TimeJets (T : ℝ) (D : Set H) (n : ℕ) (g : H → ℝ → E) (A₀ A₁ A₂ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T)
  value : ∀ t ∈ Icc 0 T, JetBound n D (g · t) A₀
  rate : ∀ t ∈ Icc 0 T, JetBound n D (timeRate T g · t) A₁
  accel : ∀ t ∈ Icc 0 T, JetBound n D (timeRate T (timeRate T g) · t) A₂

theorem TimeJets.mono {T : ℝ} {D : Set H} {n : ℕ} {g : H → ℝ → E}
    {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ} (h : TimeJets T D n g A₀ A₁ A₂)
    (h₀ : A₀ ≤ B₀) (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) :
    TimeJets T D n g B₀ B₁ B₂ :=
  ⟨h.smooth,fun t ht ↦ (h.value t ht).mono h₀,fun t ht ↦ (h.rate t ht).mono h₁,
    fun t ht ↦ (h.accel t ht).mono h₂⟩

theorem TimeJets.of_le_order {T : ℝ} {D : Set H} {n m : ℕ} {g : H → ℝ → E}
    {A₀ A₁ A₂ : ℝ} (h : TimeJets T D n g A₀ A₁ A₂) (hm : m ≤ n) :
    TimeJets T D m g A₀ A₁ A₂ :=
  ⟨h.smooth,fun t ht ↦ (h.value t ht).of_le_order hm,fun t ht ↦ (h.rate t ht).of_le_order hm,
    fun t ht ↦ (h.accel t ht).of_le_order hm⟩

theorem rate_map {T t : ℝ} {D : Set H} {g : H → ℝ → E}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T))
    {x : H} (hx : x ∈ D) (A : E →L[ℝ] F) :
    timeRate T (fun x t ↦ A (g x t)) x t = A (timeRate T g x t) :=
  (A.hasFDerivAt.comp_hasDerivWithinAt t
    (((timeSlice hg hx) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hT t ht)

theorem TimeJets.map {T : ℝ} {D : Set H} {n : ℕ} {g : H → ℝ → E} {A₀ A₁ A₂ : ℝ}
    (h : TimeJets T D n g A₀ A₁ A₂) (hT : 0 < T) (hD : UniqueDiffOn ℝ D) (L : E →L[ℝ] F) :
    TimeJets T D n (fun x t ↦ L (g x t)) (‖L‖*A₀) (‖L‖*A₁) (‖L‖*A₂) := by
  refine ⟨L.contDiff.comp_contDiffOn h.smooth,fun t ht ↦ (h.value t ht).clm L hD, ?_, ?_⟩
  · intro t ht
    exact ((h.rate t ht).clm L hD).congr (fun _ hx ↦ rate_map hT ht h.smooth hx L)
  · intro t ht
    refine ((h.accel t ht).clm L hD).congr ?_
    intro x hx
    have he : EqOn (timeRate T (fun x t ↦ L (g x t)) x)
        (fun u ↦ L (timeRate T g x u)) (Icc 0 T) :=
      fun u hu ↦ rate_map hT hu h.smooth hx L
    exact (derivWithin_congr he (he ht)).trans
      (rate_map hT ht (timeRate_smooth hT hD h.smooth) hx L)

private theorem rate_pair {T t : ℝ} {D : Set H} {g : H → ℝ → E} {f : H → ℝ → F}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T))
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T))
    {x : H} (hx : x ∈ D) :
    timeRate T (fun x t ↦ (g x t, f x t)) x t = (timeRate T g x t, timeRate T f x t) :=
  ((((timeSlice hg hx) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.prodMk
    (((timeSlice hf hx) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hT t ht)

theorem TimeJets.pair {T : ℝ} {D : Set H} {n : ℕ} {g : H → ℝ → E} {f : H → ℝ → F}
    {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hg : TimeJets T D n g A₀ A₁ A₂) (hf : TimeJets T D n f B₀ B₁ B₂)
    (hT : 0 < T) (hD : UniqueDiffOn ℝ D) :
    TimeJets T D n (fun x t ↦ (g x t,f x t)) (max A₀ B₀) (max A₁ B₁) (max A₂ B₂) := by
  refine ⟨hg.smooth.prodMk hf.smooth,fun t ht ↦ (hg.value t ht).pair (hf.value t ht) hD, ?_, ?_⟩
  · intro t ht
    exact ((hg.rate t ht).pair (hf.rate t ht) hD).congr (fun _ hx ↦ rate_pair hT ht hg.smooth hf.smooth hx)
  · intro t ht
    refine ((hg.accel t ht).pair (hf.accel t ht) hD).congr ?_
    intro x hx
    have he : EqOn (timeRate T (fun x t ↦ (g x t,f x t)) x)
        (fun u ↦ (timeRate T g x u,timeRate T f x u)) (Icc 0 T) :=
      fun u hu ↦ rate_pair hT hu hg.smooth hf.smooth hx
    exact (derivWithin_congr he (he ht)).trans
      (rate_pair hT ht (timeRate_smooth hT hD hg.smooth) (timeRate_smooth hT hD hf.smooth) hx)

private theorem rate_comp_eq {T t : ℝ} {D : Set H} {g : H → ℝ → E}
    {O : Set E} {F₀ : E → F} (hT : 0 < T) (ht : t ∈ Icc 0 T) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F₀ O) (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T))
    {x : H} (hx : x ∈ D) (hm : g x t ∈ O) :
    timeRate T (fun x t ↦ F₀ (g x t)) x t = fderiv ℝ F₀ (g x t) (timeRate T g x t) :=
  (((hF (g x t) hm).contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivWithinAt t (((timeSlice hg hx) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    |>.derivWithin (uniqueDiffOn_Icc hT t ht)

private theorem accel_comp_eq {T t : ℝ} {D : Set H} {g : H → ℝ → E}
    {O : Set E} {F₀ : E → F} (hT : 0 < T) (ht : t ∈ Icc 0 T) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F₀ O) (hD : UniqueDiffOn ℝ D)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T)) {x : H} (hx : x ∈ D)
    (hm : ∀ u ∈ Icc 0 T, g x u ∈ O) :
    timeRate T (timeRate T (fun x t ↦ F₀ (g x t))) x t =
      fderiv ℝ F₀ (g x t) (timeRate T (timeRate T g) x t) +
        fderiv ℝ (fderiv ℝ F₀) (g x t) (timeRate T g x t) (timeRate T g x t) := by
  let J (u : ℝ) := fderiv ℝ F₀ (g x u)
  have h' := (hF (g x t) (hm t ht)).contDiffAt (hO.mem_nhds (hm t ht))
  have hJ := ((h'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivWithinAt t (((timeSlice hg hx) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hR := ((timeSlice (timeRate_smooth hT hD hg) hx t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have he : EqOn (timeRate T (fun x t ↦ F₀ (g x t)) x) (fun u ↦ J u (timeRate T g x u)) (Icc 0 T) :=
    fun u hu ↦ rate_comp_eq hT hu hO hF hg hx (hm u hu)
  change derivWithin (timeRate T (fun x t ↦ F₀ (g x t)) x) (Icc 0 T) t = _
  rw [derivWithin_congr he (he ht)]
  simpa only [add_comm, J, timeRate, Function.comp_apply] using
    (hJ.clm_apply hR).derivWithin (uniqueDiffOn_Icc hT t ht)

set_option synthInstance.maxSize 512 in
theorem compose_time_model {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {F₀ : E → F} (hF : ContDiffOn ℝ ∞ F₀ O) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∀ {T : ℝ} {D : Set H} {g : H → ℝ → E}, 0 < T → UniqueDiffOn ℝ D →
      MapsTo (uncurry g) (D ×ˢ Icc 0 T) K → TimeJets T D n g A A A →
      TimeJets T D n (fun x t ↦ F₀ (g x t)) B B B := by
  have hF₁ := hF.fderiv_of_isOpen (m := ∞) hO (by simp)
  have hF₂ := hF₁.fderiv_of_isOpen (m := ∞) hO (by simp)
  obtain ⟨B₀,hB₀,hC₀⟩ := compose_compact_model (H := H) hO hK hKO hF n hA
  obtain ⟨B₁,hB₁,hC₁⟩ := compose_compact_model (H := H) hO hK hKO hF₁ n hA
  obtain ⟨B₂,hB₂,hC₂⟩ := compose_compact_model (H := H) hO hK hKO hF₂ n hA
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] F)) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] F)) := inferInstance
  let ev₁ : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  let ev₂ : E →L[ℝ] (E →L[ℝ] (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] F) :=
    ContinuousLinearMap.apply ℝ (E →L[ℝ] F)
  have hv₁ := ev₁.opNorm_le_bound₂ zero_le_one
    (fun x (B : E →L[ℝ] F) ↦ by
      simpa only [ev₁, ContinuousLinearMap.apply_apply, one_mul, mul_comm, mul_one] using B.le_opNorm x)
  have hv₂ := ev₂.opNorm_le_bound₂ zero_le_one
    (fun x (B : E →L[ℝ] (E →L[ℝ] F)) ↦ by
      change ‖B x‖ ≤ 1 * ‖x‖ * ‖B‖
      simpa only [one_mul,mul_comm,mul_one] using B.le_opNorm x)
  let C₁ := (2:ℝ)^n * A * B₁
  let C₂ := (2:ℝ)^n * A * ((2:ℝ)^n * A * B₂)
  have hC₁₀ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂₀ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let B := B₀ + C₁ + C₂
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro T D g hT hD hm hg
  have hs : ContDiffOn ℝ ∞ (uncurry fun x t ↦ F₀ (g x t)) (D ×ˢ Icc 0 T) :=
    hF.comp hg.smooth (fun _ hp ↦ hKO (hm hp))
  have h_slice (t : ℝ) (ht : t ∈ Icc 0 T) : MapsTo (g · t) D K := fun x hx ↦ hm (x := (x,t)) ⟨hx,ht⟩
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) := hC₀ hD (h_slice t ht) (hg.value t ht)
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) := hC₁ hD (h_slice t ht) (hg.value t ht)
  have hRR (t : ℝ) (ht : t ∈ Icc 0 T) := hC₂ hD (h_slice t ht) (hg.value t ht)
  refine ⟨hs, fun t ht ↦ (hV t ht).mono (by dsimp [B]; linarith), ?_, ?_⟩
  · intro t ht
    have H := ((hg.rate t ht).bilinear ev₁ (hR t ht) hD).mono (D := C₁) (by
      dsimp [C₁]
      rw [← one_mul ((2:ℝ)^n)]
      gcongr
      simp)
    refine (H.mono (show C₁ ≤ B by dsimp [B]; linarith)).congr ?_
    intro x hx
    exact rate_comp_eq hT ht hO hF hg.smooth hx (hKO (h_slice t ht hx))
  · intro t ht
    have H₁ := ((hg.accel t ht).bilinear ev₁ (hR t ht) hD).mono (D := C₁) (by
      dsimp [C₁]
      rw [← one_mul ((2:ℝ)^n)]
      gcongr
      simp)
    have H₂ := ((hg.rate t ht).bilinear ev₂ (hRR t ht) hD).mono (D := (2:ℝ)^n*A*B₂) (by
      rw [← one_mul ((2:ℝ)^n)]
      gcongr
      simp)
    have H₃ := ((hg.rate t ht).bilinear ev₁ H₂ hD).mono (D := C₂) (by
      dsimp [C₂]
      calc
        _ ≤ 1 * (2:ℝ)^n * A * ((2:ℝ)^n*A*B₂) := by gcongr
        _ = _ := by rw [one_mul])
    refine ((H₁.add H₃ hD).mono (show C₁ + C₂ ≤ B by dsimp [B]; linarith)).congr ?_
    intro x hx
    exact accel_comp_eq hT ht hO hF hD hg.smooth hx (fun u hu ↦ hKO (h_slice u hu hx))

end GPFilament.TerminalTube
