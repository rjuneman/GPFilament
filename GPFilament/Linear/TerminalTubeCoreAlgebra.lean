/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeCoreTime
import GPFilament.Conclusion.TerminalFieldJets

/-! # Products and exponentials of quantities bounded in slow spatial jets -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem TimeJets.congr {T A₀ A₁ A₂ : ℝ} {D : Set H} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : H → ℝ → E}
    (h : TimeJets T D n f A₀ A₁ A₂) (he : EqOn (uncurry g) (uncurry f) (D ×ˢ Icc 0 T)) :
    TimeJets T D n g A₀ A₁ A₂ := by
  have h₁ (x : H) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T g x t = timeRate T f x t :=
    derivWithin_congr (fun u hu ↦ he (x := (x,u)) ⟨hx,hu⟩) (he (x := (x,t)) ⟨hx,ht⟩)
  refine ⟨h.smooth.congr he, fun t ht ↦ (h.value t ht).congr (fun x hx ↦ he (x := (x,t)) ⟨hx,ht⟩),
    fun t ht ↦ (h.rate t ht).congr (fun x hx ↦ h₁ x hx t ht),?_⟩
  intro t ht
  exact (h.accel t ht).congr (fun x hx ↦ derivWithin_congr (h₁ x hx) (h₁ x hx t ht))

theorem TimeJets.const_time {T C : ℝ} {D : Set H} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : H → E} (hf : JetBound n D f C) :
    TimeJets T D n (fun x _ ↦ f x) C 0 0 := by
  have hz : timeRate T (fun x (_ : ℝ) ↦ f x) = fun _ _ ↦ (0:E) := by
    funext x t
    exact congrFun (derivWithin_const (Icc 0 T) (f x)) t
  have hh : timeRate T (fun (_ : H) (_ : ℝ) ↦ (0:E)) = fun _ _ ↦ (0:E) := by
    funext x t
    exact congrFun (derivWithin_const (Icc 0 T) (0:E)) t
  refine ⟨hf.smooth.comp (s := D ×ˢ Icc 0 T) contDiff_fst.contDiffOn
    (fun _ hp ↦ hp.1), fun _ _ ↦ hf, ?_, ?_⟩
  · intro t _
    rw [hz]
    simpa only [norm_zero] using (JetBound.const (N := n) (S := D) (0:E))
  · intro t _
    rw [hz,hh]
    simpa only [norm_zero] using (JetBound.const (N := n) (S := D) (0:E))

private theorem rate_add {T t : ℝ} {D : Set H} {f g : H → ℝ → ℂ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) {x : H} (hx : x ∈ D)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T)) :
    timeRate T (fun x t ↦ f x t + g x t) x t = timeRate T f x t + timeRate T g x t := by
  have hA := hf.comp (f := fun t : ℝ ↦ (x,t)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hu ↦ ⟨hx,hu⟩)
  have hB := hg.comp (f := fun t : ℝ ↦ (x,t)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hu ↦ ⟨hx,hu⟩)
  exact ((((hA t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).add
    ((hB t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem TimeJets.add {T A₀ A₁ A₂ B₀ B₁ B₂ : ℝ} {D : Set H} {n : ℕ} {f g : H → ℝ → ℂ}
    (hf : TimeJets T D n f A₀ A₁ A₂) (hg : TimeJets T D n g B₀ B₁ B₂)
    (hT : 0 < T) (hD : UniqueDiffOn ℝ D) :
    TimeJets T D n (fun x t ↦ f x t + g x t) (A₀+B₀) (A₁+B₁) (A₂+B₂) := by
  let F (x : H) (t : ℝ) := f x t + g x t
  have he (x : H) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T F x t = timeRate T f x t + timeRate T g x t :=
    rate_add hT ht hx hf.smooth hg.smooth
  refine ⟨hf.smooth.add hg.smooth,fun t ht ↦ (hf.value t ht).add (hg.value t ht) hD,
    fun t ht ↦ ((hf.rate t ht).add (hg.rate t ht) hD).congr (fun x hx ↦ he x hx t ht),?_⟩
  intro t ht
  refine ((hf.accel t ht).add (hg.accel t ht) hD).congr fun x hx ↦ ?_
  exact (derivWithin_congr (he x hx) (he x hx t ht)).trans
    (rate_add hT ht hx (timeRate_smooth hT hD hf.smooth) (timeRate_smooth hT hD hg.smooth))

private theorem rate_mul {T t : ℝ} {D : Set H} {f g : H → ℝ → ℂ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) {x : H} (hx : x ∈ D)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (D ×ˢ Icc 0 T)) :
    timeRate T (fun x t ↦ f x t * g x t) x t =
      timeRate T f x t * g x t + f x t * timeRate T g x t := by
  have hA := hf.comp (f := fun t : ℝ ↦ (x,t)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hu ↦ ⟨hx,hu⟩)
  have hB := hg.comp (f := fun t : ℝ ↦ (x,t)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hu ↦ ⟨hx,hu⟩)
  exact ((((hA t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).mul
    ((hB t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

private theorem jet_mul {A B : ℝ} {D : Set H} {n : ℕ} {f g : H → ℂ}
    (hD : UniqueDiffOn ℝ D) (hf : JetBound n D f A) (hg : JetBound n D g B) :
    JetBound n D (fun x ↦ f x * g x) ((2:ℝ)^n*A*B) := by
  exact (hf.bilinear (ContinuousLinearMap.mul ℝ ℂ) hg hD).mono (by
    have h := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    calc
      _ ≤ 1 * (2:ℝ)^n * A * B := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg
      _ = _ := by rw [one_mul])

theorem TimeJets.mul {T A₀ A₁ A₂ B₀ B₁ B₂ : ℝ} {D : Set H} {n : ℕ} {f g : H → ℝ → ℂ}
    (hf : TimeJets T D n f A₀ A₁ A₂) (hg : TimeJets T D n g B₀ B₁ B₂)
    (hT : 0 < T) (hD : UniqueDiffOn ℝ D) :
    TimeJets T D n (fun x t ↦ f x t * g x t)
      ((2:ℝ)^n*A₀*B₀) ((2:ℝ)^n*(A₁*B₀+A₀*B₁)) ((2:ℝ)^n*(A₂*B₀+2*A₁*B₁+A₀*B₂)) := by
  let F (x : H) (t : ℝ) := f x t * g x t
  have he (x : H) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T F x t = timeRate T f x t * g x t + f x t * timeRate T g x t :=
    rate_mul hT ht hx hf.smooth hg.smooth
  refine ⟨hf.smooth.mul hg.smooth,fun t ht ↦ jet_mul hD (hf.value t ht) (hg.value t ht), ?_,?_⟩
  · intro t ht
    exact (((jet_mul hD (hf.rate t ht) (hg.value t ht)).add
      (jet_mul hD (hf.value t ht) (hg.rate t ht)) hD).mono (by ring_nf; exact le_rfl)).congr
        (fun x hx ↦ he x hx t ht)
  · intro t ht
    have h₀ := jet_mul hD (hf.accel t ht) (hg.value t ht)
    have h₁ := jet_mul hD (hf.rate t ht) (hg.rate t ht)
    have h₂ := jet_mul hD (hf.value t ht) (hg.accel t ht)
    refine (((h₀.add h₁ hD).add (h₁.add h₂ hD) hD).mono (by ring_nf; exact le_rfl)).congr ?_
    intro x hx
    have hF := timeRate_smooth hT hD hf.smooth
    have hG := timeRate_smooth hT hD hg.smooth
    have hp : ContDiffOn ℝ ∞ (uncurry (fun x t ↦ timeRate T f x t * g x t)) (D ×ˢ Icc 0 T) :=
      hF.mul hg.smooth
    have hq : ContDiffOn ℝ ∞ (uncurry (fun x t ↦ f x t * timeRate T g x t)) (D ×ˢ Icc 0 T) :=
      hf.smooth.mul hG
    exact (derivWithin_congr (he x hx) (he x hx t ht)).trans
      ((rate_add hT ht hx hp hq).trans
        (congrArg₂ (· + ·) (rate_mul hT ht hx hF hg.smooth) (rate_mul hT ht hx hf.smooth hG)))

private theorem rate_exp {T t : ℝ} {D : Set H} {f : H → ℝ → ℂ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) {x : H} (hx : x ∈ D)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) :
    timeRate T (fun x t ↦ Complex.exp (f x t)) x t =
      Complex.exp (f x t) * timeRate T f x t := by
  have hA := hf.comp (f := fun t : ℝ ↦ (x,t)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hu ↦ ⟨hx,hu⟩)
  have hd := ((hA t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have he := (Complex.hasStrictFDerivAt_exp_real (f x t)).hasFDerivAt.comp_hasDerivWithinAt t hd
  exact he.derivWithin (uniqueDiffOn_Icc hT t ht)

theorem exp_small_timeJets (n : ℕ) :
    ∃ B ≥ 1, ∀ {T A₀ A₁ A₂ : ℝ} {D : Set H} {f : H → ℝ → ℂ},
      0 < T → UniqueDiffOn ℝ D → A₀ ≤ 1 → A₁ ≤ 1 → A₂ ≤ 1 →
      TimeJets T D n f A₀ A₁ A₂ →
      TimeJets T D n (fun x t ↦ Complex.exp (f x t) - 1) (B*A₀) (B*A₁) (B*(A₁+A₂)) := by
  obtain ⟨B,hB,hDiff⟩ := TerminalField.exp_sub_one_jet (E := H) n (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨C,hC,hExp⟩ := compose_time_model (H := H) isOpen_univ
    (isCompact_closedBall (0 : ℂ) 1) (subset_univ _) Complex.contDiff_exp.contDiffOn n
    (show (0:ℝ) ≤ 1 by norm_num)
  let K := max 1 (max B ((2:ℝ)^n*C))
  refine ⟨K,le_max_left _ _,?_⟩
  intro T A₀ A₁ A₂ D f hT hD hA₀ hA₁ hA₂ h
  have hm : MapsTo (uncurry f) (D ×ˢ Icc 0 T) (closedBall 0 1) :=
    fun p hp ↦ (JetBound.mapsTo_ball ((h.value p.2 hp.2).mono hA₀)) hp.1
  let F (x : H) (t : ℝ) := Complex.exp (f x t)
  have hF : TimeJets T D n F C C C := hExp hT hD hm (h.mono hA₀ hA₁ hA₂)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hKB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : (2:ℝ)^n*C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hRate (x : H) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T (fun x t ↦ F x t - 1) x t = timeRate T F x t := by
    change derivWithin (fun t ↦ F x t - 1) (Icc 0 T) t = _
    rw [derivWithin_sub_const]
    rfl
  have hProd (x : H) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T F x t = F x t * timeRate T f x t := rate_exp hT ht hx h.smooth
  refine ⟨hF.smooth.sub contDiffOn_const, ?_, ?_, ?_⟩
  · intro t ht
    have hh := hDiff hD hA₀ le_rfl (h.value t ht) (fun x hx ↦
      (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp (hm (x := (x,t)) ⟨hx,ht⟩)))
    exact hh.mono (by
      rw [one_pow,mul_one]
      exact mul_le_mul_of_nonneg_right hKB (h.value t ht).nonneg)
  · intro t ht
    have H := jet_mul hD (hF.value t ht) (h.rate t ht)
    exact (H.mono (mul_le_mul_of_nonneg_right hKC (h.rate t ht).nonneg)).congr
      (fun x hx ↦ (hRate x hx t ht).trans (hProd x hx t ht))
  · intro t ht
    have H := (jet_mul hD (hF.rate t ht) (h.rate t ht)).add
      (jet_mul hD (hF.value t ht) (h.accel t ht)) hD
    refine (H.mono (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hKC (h.rate t ht).nonneg)
        (mul_le_mul_of_nonneg_right hKC (h.accel t ht).nonneg))).congr ?_
    intro x hx
    have e₁ : EqOn (timeRate T (fun x t ↦ F x t - 1) x) (timeRate T F x) (Icc 0 T) :=
      hRate x hx
    have e₂ : EqOn (timeRate T F x) (fun u ↦ F x u * timeRate T f x u) (Icc 0 T) :=
      hProd x hx
    exact (derivWithin_congr e₁ (e₁ ht)).trans ((derivWithin_congr e₂ (e₂ ht)).trans
      (rate_mul hT ht hx hF.smooth (timeRate_smooth hT hD h.smooth)))

end GPFilament.TerminalTube
