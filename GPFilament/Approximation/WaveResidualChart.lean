/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualPullback
public import GPFilament.Approximation.UpdateOperator

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology Laplacian

namespace GPFilament.WaveResidual

open PhaseKernel TubeOperator ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem physical_frame {L T c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    {k : ℕ} {M : ℕ → ℝ} {K : Set P} {lam : ℝ × P → ℝ}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (h : IsTubeFamily L k M m (Icc 0 T ×ˢ K) lam γ e₁ e₂) {q : P} (hq : q ∈ K) :
    let γ' (s t : ℝ) := γ s (t/c,q)
    let a (s t : ℝ) := e₁ s (t/c,q)
    let b (s t : ℝ) := e₂ s (t/c,q)
    IsConstantSpeedFamily L (c*T) γ' ∧ IsOrientedNormalFrame L (c*T) γ' a b := by
  dsimp only
  have ht (t : ℝ) (ht : t ∈ Icc 0 (c*T)) : (t/c,q) ∈ Icc 0 T ×ˢ K :=
    ⟨⟨div_nonneg ht.1 hc.le,(div_le_iff₀ hc).mpr (by simpa [mul_comm] using ht.2)⟩,hq⟩
  have hSmooth (f : ℝ → ℝ × P → ℝ³) (hf : IsBoundedFamily k M (Icc 0 T ×ˢ K) f) :
      ContDiffOn ℝ ∞ (uncurry fun s t ↦ f s (t/c,q)) (univ ×ˢ Icc 0 (c*T)) :=
    hf.smooth.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1,(z.2/c,q))) by fun_prop).contDiffOn
      (fun z hz ↦ ⟨mem_univ _,ht _ hz.2⟩)
  have hinj (t : ℝ) (ht' : t ∈ Icc 0 (c*T)) : InjOn (γ · (t/c,q)) (Ico 0 L) := by
    intro x hx y hy he
    wlog hxy : x ≤ y generalizing x y
    · exact (this hy hx he.symm (le_of_not_ge hxy)).symm
    let v := (t/c,q)
    have hper := (h.periodic v (ht t ht')).1
    have H (a : ℝ) (ha : |a| ≤ L/2) (he : γ (x+a) v = γ x v) : a = 0 := by
      have hh := h.chord v (ht t ht') x a ha
      rw [he,sub_self,norm_zero] at hh
      exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hm) (abs_nonneg _))
    by_cases hsmall : y-x ≤ L/2
    · have hcy : γ (x+(y-x)) v = γ x v := by rw [show x+(y-x)=y by ring]; exact he.symm
      linarith only [H (y-x) (by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)]) hcy]
    · have hcy : γ (x+(y-x-L)) v = γ x v := by
        rw [show x+(y-x-L)=y-L by ring]
        exact (hper.sub_eq y).trans he.symm
      have ha : |y-x-L| ≤ L/2 := by rw [abs_of_nonpos (by linarith [hx.1,hy.2])]; linarith
      have hh := H _ ha hcy
      exfalso
      linarith [hx.1,hy.2]
  refine ⟨⟨⟨hSmooth γ h.curve,fun t ht' ↦ (h.periodic _ (ht t ht')).1,hinj,?_⟩,?_⟩,
    ⟨⟨hSmooth e₁ h.fst,hSmooth e₂ h.snd⟩,fun t ht' ↦ (h.periodic _ (ht t ht')).2,
    fun t ht' s ↦ (h.framed _ (ht t ht')).orthonormal s,?_⟩⟩
  · intro t ht' s
    have hF := h.framed (t/c,q) (ht t ht')
    exact fun H ↦ hF.pos.ne' ((hF.speed s).symm.trans (by simp [H]))
  · intro t ht' s
    have hF := h.framed (t/c,q) (ht t ht')
    exact (hF.speed s).trans (hF.speed 0).symm
  · intro t ht' s
    have hF := h.framed (t/c,q) (ht t ht')
    change _ = ‖deriv (γ · (t/c,q)) s‖⁻¹ • _
    rw [hF.speed]
    exact hF.cross_eq s

theorem physical_residual {L T c m ε : ℝ} (hL : 0 < L) (hm : 0 < m) (hc : 0 < c)
    (hT : 0 < T) (hε : 0 < ε) {k : ℕ} {M : ℕ → ℝ} {K : Set P} (hK : UniqueDiffOn ℝ K)
    {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hf : IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    {q : P} (hq : q ∈ K) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (s : ℝ) (y : ℝ²)
    (hy : ‖ε • y‖ ≤ m^2/(4*(m^2+|M 2|))) {U : ℝ³ → ℝ → ℂ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 (c*T))) :
    let X (s : ℝ) (v : ℝ × P) (y : ℝ²) := tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)
    let g (v : ℝ × (ℝ × P)) (y : ℝ²) := U (X v.1 v.2 y) (c*v.2.1)
    gpResidual ε (c*T) U (X s (τ,q) y) (c*τ) =
      tubeResidual ε (c*T) (fun s t ↦ γ s (t/c,q)) (fun s t ↦ e₁ s (t/c,q))
        (fun s t ↦ e₂ s (t/c,q)) (fun s y t ↦ g (s,(t/c,q)) y) s y (c*τ) := by
  dsimp only
  let v : ℝ × P := (τ,q)
  let t := c*τ
  have ht : t ∈ Icc 0 (c*T) := ⟨mul_nonneg hc.le hτ.1,mul_le_mul_of_nonneg_left hτ.2 hc.le⟩
  have hdiv (t : ℝ) : c*(t/c) = t := by field_simp [hc.ne']
  have hdiv' : t/c = τ := by dsimp [t]; field_simp [hc.ne']
  obtain ⟨hΓ,hframe⟩ := physical_frame hm hc hf hq
  have hfac := factor_lower (a := c) hL hm ((uniqueDiffOn_Icc hT).prod hK) hf
    (show v ∈ Icc 0 T ×ˢ K from ⟨hτ,hq⟩) s _ hy
  have hF := hf.framed v ⟨hτ,hq⟩
  have hspeed : speed (fun s t ↦ γ s (t/c,q)) t = lam v := by
    change ‖deriv (γ · (t/c,q)) 0‖ = lam v
    rw [hdiv']
    exact hF.speed 0
  have hpos : 0 < tubeFactor (speed (fun s t ↦ γ s (t/c,q)) t)
      (γ · (t/c,q)) (e₁ · (t/c,q)) (e₂ · (t/c,q)) s (ε • y) := by
    rw [hspeed,hdiv']
    have H := metric_sample (a := c) (K := Icc 0 T ×ˢ K) (ε := ε) hF s y
    change 0 < tubeFactor (lam v) (γ · v) (e₁ · v) (e₂ · v) s (ε • y)
    apply (mul_pos_iff_of_pos_left hF.pos).mp
    change 0 < metricAt (lam v) ε (γ · v) (e₁ · v) (e₂ · v) s y
    rw [H]
    exact mul_pos hF.pos ((by norm_num : (0:ℝ) < 1/2).trans_le hfac)
  have hs : ContDiff ℝ ∞ (U · t) := by
    rw [← contDiffOn_univ]
    exact hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ⟨mem_univ _,ht⟩)
  have hEq : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 (c*T)] ((s,y),t),
      U (tubePoint (γ · (p.2/c,q)) (e₁ · (p.2/c,q)) (e₂ · (p.2/c,q)) p.1.1 (ε • p.1.2)) p.2 =
      U (tubePoint (γ · (p.2/c,q)) (e₁ · (p.2/c,q)) (e₂ · (p.2/c,q)) p.1.1 (ε • p.1.2)) (c*(p.2/c)) :=
    Eventually.of_forall fun p ↦ by rw [hdiv]
  have H := gpResidual_tube (g := fun s y t ↦
    U (tubePoint (γ · (t/c,q)) (e₁ · (t/c,q)) (e₂ · (t/c,q)) s (ε • y)) (c*(t/c))) hL (mul_pos hc hT) hε hΓ hframe ht hpos
    (hs.contDiffAt.of_le (by simp)) (hU.differentiableOn (by simp) _ ⟨mem_univ _,ht⟩) hEq
  simpa only [hdiv'] using H

end GPFilament.WaveResidual
