/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftBackgroundDirections
import GPFilament.Linear.LiftBackgroundStrain
import GPFilament.Approximation.ChartMotionRates

/-! # Second material derivatives of the curve and frame sections -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem curve_time_jets {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
    (s : ℝ) (k : ℕ) (hk : k ≤ 4) :
    let S := Icc 0 B.T
    let F (r : ℝ) := iteratedDeriv k (f · r) s
    let F' := derivWithin F S
    let F'' := derivWithin F' S t
    HasDerivWithinAt F (F' t) S t ∧ HasDerivWithinAt F' F'' S t ∧
      ‖F t‖ ≤ K ∧ ‖F' t‖ ≤ K ∧ ‖F''‖ ≤ K := by
  intro S F F' F''
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hU := uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1
  have hJ (n : ℕ) : ContDiffOn ℝ ∞
      (uncurry fun a b ↦ iteratedDeriv n (f · b) a) (univ ×ˢ S) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using H.frameSmooth f hf
    | succ n ih =>
      simpa only [iteratedDeriv_succ,Function.uncurry_def] using
        PhaseKernel.spatial_deriv_smooth (f := fun a b ↦ iteratedDeriv n (f · b) a) hU ih
  have hF : ContDiffOn ℝ ∞ F S := (hJ k).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun r hr ↦ ⟨mem_univ _,hr⟩)
  have hF' : ContDiffOn ℝ ∞ F' S := hF.derivWithin hU (by simp)
  refine ⟨(hF.differentiableOn (by simp) t ht).hasDerivWithinAt,
    (hF'.differentiableOn (by simp) t ht).hasDerivWithinAt,?_,?_,?_⟩
  · simpa only [F,iteratedDerivWithin_zero] using H.curveJets f hf k hk 0 (by decide) s
  · simpa only [F',F,iteratedDerivWithin_one] using H.curveJets f hf k hk 1 (by decide) s
  · simpa only [F'',F',F,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      H.curveJets f hf k hk 2 (by decide) s

set_option maxHeartbeats 500000 in
theorem speed_time_jets {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    let S := Icc 0 B.T
    let g := speed B.γ
    let g' := derivWithin g S
    let g'' := derivWithin g' S t
    HasDerivWithinAt g (g' t) S t ∧ HasDerivWithinAt g' g'' S t ∧
      |g' t| ≤ K ∧ |g''| ≤ 3*K^3 := by
  intro S g g' g''
  have Ht := H t ht
  let v (r : ℝ) := iteratedDeriv 1 (B.γ · r) 0
  let v' := derivWithin v S
  let v'' := derivWithin v' S t
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hg := gram_speed_pos Ht
  have hgi : (g t)⁻¹ ≤ K := by
    have h := inv_anti₀ (inv_pos.mpr hK) Ht.speed_mem.1
    rwa [inv_inv] at h
  have hvg (r : ℝ) : ‖v r‖ = g r := by simp only [v,g,speed,iteratedDeriv_one]
  have hv (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt v (v' r) S r :=
    (curve_time_jets (H r hr) (f := B.γ) (by simp) 0 1 (by decide)).1
  obtain ⟨_,hv',hvB,hv'B,hv''B⟩ := curve_time_jets Ht (f := B.γ) (by simp) 0 1 (by decide)
  change HasDerivWithinAt v' v'' S t at hv'
  change ‖v t‖ ≤ K at hvB
  change ‖v' t‖ ≤ K at hv'B
  change ‖v''‖ ≤ K at hv''B
  have hh (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt g (⟪v r,v' r⟫_ℝ / g r) S r := by
    have hg₀ := gram_speed_pos (H r hr)
    have h := (hv r hr).norm_sq.sqrt (pow_ne_zero 2 (hvg r ▸ hg₀.ne'))
    rw [show (fun r ↦ Real.sqrt (‖v r‖^2)) = g from
      funext (fun r ↦ (Real.sqrt_sq (norm_nonneg _)).trans (hvg r)),
      Real.sqrt_sq (norm_nonneg _),hvg] at h
    exact h.congr_deriv (by field_simp [hg₀.ne'])
  have hg' (r : ℝ) (hr : r ∈ S) : g' r = ⟪v r,v' r⟫_ℝ / g r := (hh r hr).derivWithin (hU r hr)
  have hd := (hh t ht).congr_deriv (hg' t ht).symm
  have hg'B : |g' t| ≤ K := by
    obtain ⟨u,hu,huB⟩ := gram_speed_section Ht .time 0
    change HasDerivWithinAt g u S t at hu
    rwa [show g' t = u from hu.derivWithin (hU t ht)]
  let J := ⟪v t,v' t⟫_ℝ
  let J' := ⟪v t,v''⟫_ℝ + ⟪v' t,v' t⟫_ℝ
  have hdJ : HasDerivWithinAt (fun r ↦ ⟪v r,v' r⟫_ℝ) J' S t := (hv t ht).inner ℝ hv'
  have hd₂ := ((hdJ.div hd hg.ne').congr (fun r hr ↦ hg' r hr) (hg' t ht)).congr_deriv
    (show (J' * g t - J*g' t)/(g t)^2 = (J'-(g' t)^2)*(g t)⁻¹ by
      have he : J = g' t * g t := ((eq_div_iff hg.ne').mp (hg' t ht)).symm
      rw [he]
      field_simp [hg.ne'])
  refine ⟨hd,hd₂.differentiableWithinAt.hasDerivWithinAt,hg'B,?_⟩
  have hJ' : |J'| ≤ 2*K^2 := by
    have h₀ := (abs_real_inner_le_norm (v t) v'').trans (mul_le_mul hvB hv''B (norm_nonneg _) hK.le)
    have h₁ := (abs_real_inner_le_norm (v' t) (v' t)).trans (mul_le_mul hv'B hv'B (norm_nonneg _) hK.le)
    exact ((abs_add_le ..).trans (add_le_add h₀ h₁)).trans_eq (by ring)
  change |derivWithin g' S t| ≤ _
  rw [hd₂.derivWithin (hU t ht),abs_mul,abs_of_nonneg (inv_nonneg.mpr hg.le)]
  have h₂ : |(g' t)^2| ≤ K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hg'B 2
  exact (mul_le_mul ((abs_sub ..).trans (add_le_add hJ' h₂)) hgi
    (inv_nonneg.mpr hg.le) (by positivity)).trans_eq (by ring)

theorem curve_mixed_section {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
    (s : ℝ) (k : ℕ) (hk : k ≤ 3) :
    let S := Icc 0 B.T
    let F (u : ℝ) := derivWithin (fun r ↦ iteratedDeriv k (f · r) u) S t
    let F' := derivWithin (fun r ↦ iteratedDeriv (k+1) (f · r) s) S t
    HasDerivAt F F' s ∧ ‖F s‖ ≤ K ∧ ‖F'‖ ≤ K := by
  intro S F F'
  have hT := H.toIsMovingTube.positive.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  let g (u r : ℝ) := iteratedDeriv k (f · r) u
  have hg (n : ℕ) : ContDiffOn ℝ ∞
      (uncurry fun a b ↦ iteratedDeriv n (f · b) a) (univ ×ˢ S) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using H.frameSmooth f hf
    | succ n ih =>
      simpa only [iteratedDeriv_succ,Function.uncurry_def] using
        PhaseKernel.spatial_deriv_smooth (f := fun a b ↦ iteratedDeriv n (f · b) a)
          (uniqueDiffOn_Icc hT) ih
  have hF : DifferentiableAt ℝ F s := by
    have hD := ChartMotion.parameterRate_smooth (uniqueDiffOn_Icc hT) (hg k) 1
    have hE (u : ℝ) : ChartMotion.parameterRate S 1 (uncurry g) (u,t) = F u := by
      rw [ChartMotion.parameterRate_slice (uniqueDiffOn_Icc hT) (hg k) 1 ⟨mem_univ _,ht⟩,
        fderivWithin_derivWithin]
      rfl
    rw [show F = (fun u ↦ ChartMotion.parameterRate S 1 (uncurry g) (u,t)) from funext (fun u ↦ (hE u).symm)]
    exact ((contDiffOn_univ.mp (hD.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun u hu ↦ ⟨hu,ht⟩))).differentiable (by simp)) s
  have he := LiftBackground.time_space_comm hT (g := g) (s := s) (hg k) ht
  change deriv F s = derivWithin (fun r ↦ deriv (iteratedDeriv k (f · r)) s) S t at he
  rw [← show (fun r ↦ iteratedDeriv (k+1) (f · r) s) =
      (fun r ↦ deriv (iteratedDeriv k (f · r)) s) by simp only [iteratedDeriv_succ]] at he
  refine ⟨hF.hasDerivAt.congr_deriv he,?_,?_⟩
  · simpa only [F,iteratedDerivWithin_one] using H.curveJets f hf k (by omega) 1 (by decide) s
  · simpa only [F',iteratedDerivWithin_one] using H.curveJets f hf (k+1) (by omega) 1 (by decide) s

end GPFilament.LiftRate

end
