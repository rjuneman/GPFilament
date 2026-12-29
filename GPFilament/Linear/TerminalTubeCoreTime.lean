/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeTimeModels
public import GPFilament.Linear.TerminalTubeSpatialOps
import GPFilament.Approximation.ChartForcingGradient
import GPFilament.Approximation.ModulationTime

/-! # Time derivatives of spatial jets on the terminal core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => (ℝ × ℝ) × ℝ²
local notation "H" => ℝ × ℝ²

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem timeOp_jet {T A : ℝ} {D : Set ℝ²} {n : ℕ} {f : (ℝ × ℝ) → ℝ² → E}
    (hT : 0 < T) (hD : IsOpen D)
    (hf : JetBound (n+1) (uSet (Icc 0 T) ×ˢ D) (uncurry f) A) :
    JetBound n (uSet (Icc 0 T) ×ˢ D) (uncurry (timeOp T f)) A := by
  have hU := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod (uniqueDiffOn_Icc hT)
  have hV := hU.prod hD.uniqueDiffOn
  let ev : (Q →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((0,1),0)
  have he : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one fun B ↦ by
    change ‖B ((0,1),0)‖ ≤ 1 * ‖B‖
    simpa only [one_mul, mul_one, Prod.norm_def, norm_zero,norm_one,max_eq_right zero_le_one,
      max_eq_left zero_le_one] using B.le_opNorm (((0,1),0) : Q)
  refine (((ChartForcing.derivative_jet hV hf).clm ev hV).mono (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he hf.nonneg)).congr ?_
  rintro ⟨⟨s,t⟩,y⟩ hp
  have hs : HasDerivWithinAt (fun t : ℝ ↦ ((s,t),y)) ((0,1),0) (Icc 0 T) t :=
    (((hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)).prodMk
      (hasDerivWithinAt_const _ _ _))
  have hd := ((hf.smooth _ hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact (hd.comp_hasDerivWithinAt_of_eq t hs (fun _ hu ↦ ⟨⟨mem_univ _,hu⟩,hp.2⟩) rfl).derivWithin
    (uniqueDiffOn_Icc hT t hp.1.2)

theorem spatial_slice_jet {T A t : ℝ} {D V : Set ℝ²} {n : ℕ} {f : (ℝ × ℝ) → ℝ² → E}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (hD : IsOpen D) (hV : IsOpen V)
    {a : ℝ} (ha : |a| ≤ 1) (hm : ∀ y ∈ V, a • y ∈ D)
    (hf : JetBound n (uSet (Icc 0 T) ×ˢ D) (uncurry f) A) :
    JetBound n (univ ×ˢ V) (fun p : H ↦ f (p.1,t) (a • p.2)) A := by
  let L : H →L[ℝ] Q := ((inl ℝ ℝ ℝ).comp (fst ℝ ℝ ℝ²)).prod (a • snd ℝ ℝ ℝ²)
  let F : H →ᴬ[ℝ] Q := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ H ((0,t),0)
  have hF (z : H) : F z = ((z.1,t),a • z.2) := by
    change ((z.1,0),(a • z.2)) + ((0,t),0) = _
    rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, add_zero]
  have hL : ‖F.contLinear‖ ≤ 1 := by
    change ‖L+0‖ ≤ 1
    rw [add_zero]
    refine opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
    change ‖((z.1,0), a • z.2)‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def,norm_zero,max_eq_left (abs_nonneg z.1),norm_smul,Real.norm_eq_abs]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ha)
  exact (hf.affine F ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)).prod hD.uniqueDiffOn)
    (uniqueDiffOn_univ.prod hV.uniqueDiffOn) (fun z hz ↦ by rw [hF]; exact ⟨⟨hz.1,ht⟩,hm _ hz.2⟩)
    hL).congr (fun z _ ↦ by simp only [Function.comp_apply,hF,uncurry])

theorem rescaled_spatial_timeJets {T T' c a A₀ A₁ A₂ : ℝ} {D V : Set ℝ²} {n : ℕ}
    {f : (ℝ × ℝ) → ℝ² → E} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c)
    (hcT : c*T' = T) (hD : IsOpen D) (hV : IsOpen V) (ha : |a| ≤ 1)
    (hm : ∀ y ∈ V, a • y ∈ D)
    (hf : JetBound n (uSet (Icc 0 T') ×ˢ D) (uncurry f) A₀)
    (h₁ : JetBound n (uSet (Icc 0 T') ×ˢ D) (uncurry (timeOp T' f)) A₁)
    (h₂ : JetBound n (uSet (Icc 0 T') ×ˢ D) (uncurry (timeOp T' (timeOp T' f))) A₂) :
    TimeJets T (univ ×ˢ V) n (fun p : H ↦ fun t ↦ f (p.1,t/c) (a • p.2))
      A₀ (c⁻¹*A₁) (c⁻¹^2*A₂) := by

  let W (p : H × ℝ) : Q := ((p.1.1,p.2/c),a • p.1.2)
  have hW : ContDiff ℝ ∞ W := by unfold W; fun_prop
  have hτ {t : ℝ} (ht : t ∈ Icc 0 T) := ModulationTime.div_mem hc hcT ht
  have hmap : MapsTo W ((univ ×ˢ V) ×ˢ Icc 0 T) (uSet (Icc 0 T') ×ˢ D) :=
    fun p hp ↦ ⟨⟨hp.1.1,hτ hp.2⟩,hm _ hp.1.2⟩
  let F (f : (ℝ × ℝ) → ℝ² → E) (p : H) (t : ℝ) := f (p.1,t/c) (a • p.2)
  have hrate {g : (ℝ × ℝ) → ℝ² → E}
      (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T') ×ˢ D))
      (p : H) (hp : p ∈ univ ×ˢ V) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T (F g) p t = c⁻¹ • F (timeOp T' g) p t := by
    have hLine := hg.comp (f := fun u : ℝ ↦ ((p.1,u),a • p.2))
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
      (fun _ hu ↦ ⟨⟨hp.1,hu⟩,hm _ hp.2⟩)
    have h := ModulationTime.rate_div (f := fun u ↦ g (p.1,u) (a • p.2)) hc hT hcT (hτ ht)
      ((hLine _ (hτ ht)).differentiableWithinAt (by simp))
    rw [mul_div_cancel₀ _ hc.ne'] at h
    exact h
  have hRate₂ (p : H) (hp : p ∈ univ ×ˢ V) (t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T (timeRate T (F f)) p t = c⁻¹^2 • F (timeOp T' (timeOp T' f)) p t := by
    have he : EqOn (timeRate T (F f) p) (fun u ↦ c⁻¹ • F (timeOp T' f) p u) (Icc 0 T) :=
      fun u hu ↦ hrate hf.smooth p hp u hu
    change derivWithin (timeRate T (F f) p) (Icc 0 T) t = _
    rw [derivWithin_congr he (he ht)]
    have h := iteratedDerivWithin_fun_const_smul_field (n := 1) (s := Icc 0 T)
      (x := t) c⁻¹ (F (timeOp T' f) p)
    simp only [iteratedDerivWithin_one] at h
    rw [h, ← timeRate, hrate h₁.smooth p hp t ht, smul_smul, pow_two]
  let R (b : ℝ) : E →L[ℝ] E := b • ContinuousLinearMap.id ℝ E
  have hR (b : ℝ) (hb : 0 ≤ b) : ‖R b‖ ≤ b := by
    unfold R
    rw [norm_smul,Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_right hb norm_id_le
  have hSp := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hV.uniqueDiffOn
  refine ⟨hf.smooth.comp hW.contDiffOn hmap,
    fun t ht ↦ spatial_slice_jet hT' (hτ ht) hD hV ha hm hf, ?_, ?_⟩
  · intro t ht
    have hSlice := (spatial_slice_jet hT' (hτ ht) hD hV ha hm h₁).clm (R c⁻¹) hSp
    exact (hSlice.mono (mul_le_mul_of_nonneg_right (hR _ (inv_nonneg.mpr hc.le)) h₁.nonneg)).congr
      (fun p hp ↦ hrate hf.smooth p hp t ht)
  · intro t ht
    have hSlice := (spatial_slice_jet hT' (hτ ht) hD hV ha hm h₂).clm (R (c⁻¹^2)) hSp
    exact (hSlice.mono (mul_le_mul_of_nonneg_right (hR _ (by positivity)) h₂.nonneg)).congr
      (fun p hp ↦ hRate₂ p hp t ht)

theorem TimeJets.tubeBound {T A₀ A₁ A₂ : ℝ} {D : Set ℝ²} {n : ℕ}
    {f : (ℝ × ℝ) → ℝ² → E}
    (hT : 0 < T) (hD : IsOpen D)
    (h : TimeJets T (univ ×ˢ D) n (fun p : H ↦ fun t ↦ f (p.1,t) p.2) A₀ A₁ A₂)
    {i k q : ℕ} (hik : i+k ≤ n) (hq : q ≤ 2) {y : ℝ²} (hy : y ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤ if q = 0 then A₀ else if q = 1 then A₁ else A₂ := by
  let W (p : Q) : H × ℝ := ((p.1.1,p.2),p.1.2)
  have hW : ContDiff ℝ ∞ W := by unfold W; fun_prop
  have hF : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D) :=
    h.smooth.comp hW.contDiffOn (fun p hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩)
  have hC {g : (ℝ × ℝ) → ℝ² → E}
      {A : ℝ} (hJ : JetBound n (univ ×ˢ D) (fun p : H ↦ g (p.1,t) p.2) A) :
      ‖tubeJet T (fun s y t ↦ g (s,t) y) i k 0 s y t‖ ≤ A := by
    have hMixed := mixed_iterated_bound (f := fun p : H ↦ g (p.1,t) p.2) uniqueDiffOn_univ hD
      (mem_univ s) hy hJ.smooth k i
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hMixed
    simpa only [tubeJet, iteratedDerivWithin_zero] using
      hMixed.trans (hJ.bound _ (by omega) _ ⟨mem_univ _,hy⟩)
  interval_cases q
  · simpa only [ite_true] using hC (h.value t ht)
  · rw [show tubeJet T (fun s y t ↦ f (s,t) y) i k 1 s y t =
        tubeJet T (fun s y t ↦ timeOp T f (s,t) y) i k 0 s y t from
      tubeJet_timeOp hT ht hD hF hy i k 0]
    simpa only [one_ne_zero,ite_false,ite_true] using hC (h.rate t ht)
  · rw [show tubeJet T (fun s y t ↦ f (s,t) y) i k 2 s y t =
        tubeJet T (fun s y t ↦ timeOp T f (s,t) y) i k 1 s y t from
      tubeJet_timeOp hT ht hD hF hy i k 1]
    rw [show tubeJet T (fun s y t ↦ timeOp T f (s,t) y) i k 1 s y t =
        tubeJet T (fun s y t ↦ timeOp T (timeOp T f) (s,t) y) i k 0 s y t from
      tubeJet_timeOp hT ht hD (timeOp_smooth hT hD hF) hy i k 0]
    simpa only [Nat.reduceEqDiff,ite_false] using hC (h.accel t ht)

end GPFilament.TerminalTube
