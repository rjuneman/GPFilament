/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ProfileCore
public import GPFilament.Conclusion.ExactBounds

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament

open TrueProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- F7: the profile of the solution in an oriented normal frame of its own zero curve. -/
theorem true_frame_limit {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {N : ℕ} (hN : 2 ≤ N)
    {M B C ε₀ : ℝ} {P : ℕ} {D : ℝ → TerminalStage} (hε₀ : 0 < ε₀) (h : IsConstruction L T γ₀ w N M B P ε₀ D) {η : ℝ → ℝ³ → ℝ → ℂ} {γ : ℝ → ℝ → ℝ → ℝ³}
    (hη : ∀ ε ∈ Ioo 0 ε₀, ContDiffOn ℝ ∞ (Function.uncurry (η ε)) (univ ×ˢ Icc 0 T) ∧ ∀ j ≤ 2, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η ε · t) x‖ ≤ ε ^ 3)
    (hγ : ∀ ε ∈ Ioo 0 ε₀, IsEmbeddedFamily L T (γ ε) ∧ (∀ t ∈ Icc 0 T, ∀ s, (D ε).U (γ ε s t) t + η ε (γ ε s t) t = 0) ∧
      ∀ k ≤ 1, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (fun s ↦ γ ε s t - (D ε).Γ s t) s‖ ≤ C * ε ^ 2) :
    ∃ ε₁ ∈ Ioc 0 ε₀, ∃ e₁ e₂ : ℝ → ℝ → ℝ → ℝ³,
      let F : FilamentFamily := ⟨fun ε ↦ (D ε).U + η ε, γ, e₁, e₂, fun ε ↦ (D ε).β⟩
      (∀ ε ∈ Ioo 0 ε₁, IsOrientedNormalFrame L T (γ ε) (e₁ ε) (e₂ ε) ∧ ∀ t ∈ Icc 0 T, ∀ s, HasDegreeOneZero (F.normalSlice ε s t)) ∧
        ∀ R > 0, ∀ ϑ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ ≤ R → ‖F.coreError w ε s t y‖ + ‖fderiv ℝ (F.coreError w ε s t) y‖ < ϑ := by
  let J := max C 0
  have hJ : 0 ≤ J := le_max_right _ _
  let G (ε : ℝ) := B*|Real.log ε|^P
  let e₁ (ε : ℝ) := first (γ ε) (D ε).e₁
  let e₂ (ε : ℝ) := second (γ ε) (D ε).e₁
  let F : FilamentFamily := ⟨fun ε ↦ (D ε).U + η ε, γ, e₁, e₂, fun ε ↦ (D ε).β⟩
  have hspeed : ∀ᶠ ε in 𝓝[>] (0:ℝ), B/|Real.log ε| ≤ 1/2 := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(1+2*|B|)))]
      with ε hε
    have H : 1+2*|B| ≤ |Real.log ε| := by
      simpa only [neg_neg] using (neg_le_neg hε).trans (neg_le_abs (Real.log ε))
    have hpos : 0 < |Real.log ε| := (by positivity : 0 < 1+2*|B|).trans_le H
    exact (div_le_iff₀ hpos).mpr (by linarith only [H,le_abs_self B])
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), 4*(J*ε^2) < 1 :=
    (show ContinuousAt (fun ε : ℝ ↦ 4*(J*ε^2)) 0 by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simp))
  have hframes : ∀ᶠ ε in 𝓝[>] (0:ℝ), IsOrientedNormalFrame L T (γ ε) (e₁ ε) (e₂ ε) ∧
      ∀ t ∈ Icc 0 T, ∀ s, ‖e₁ ε s t-(D ε).e₁ s t‖ ≤ 12*(J*ε^2) ∧
        ‖e₂ ε s t-(D ε).e₂ s t‖ ≤ 12*(J*ε^2) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀,hspeed,hsmall] with ε hε hv hs
    have hStage := h.stage ε hε
    obtain ⟨hEmbed,_,hClose⟩ := hγ ε hε
    refine compare_frame hγ₀.time_pos hEmbed hStage.embedded hStage.frame hs (fun t ht s ↦ ?_)
      (fun t ht s ↦ ?_)
    · have H := norm_sub_norm_le (deriv (γ₀ · t) s) (deriv ((D ε).Γ · t) s)
      rw [hγ₀.unit_speed t ht s,norm_sub_rev] at H
      linarith only [H,(hStage.curve_le t ht s).2.trans hv]
    · have H := hClose 1 le_rfl t ht s
      rw [iteratedDeriv_one] at H
      change ‖deriv ((γ ε · t) - ((D ε).Γ · t)) s‖ ≤ _ at H
      rw [deriv_sub ((Zeros.slice_smooth hEmbed.smooth ht).differentiable (by simp) s)
        ((Zeros.slice_smooth hStage.embedded.smooth ht).differentiable (by simp) s)] at H
      exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hGsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), G ε * ε ≤ a := by
    filter_upwards [ExactBounds.small_log (B/a) P,eventually_mem_nhdsWithin (s := Ioi (0:ℝ))]
      with ε hε hp
    have hp' : 0 < ε := hp
    have H := mul_le_mul_of_nonneg_right hε hp'.le
    rw [inv_mul_cancel₀ hp'.ne'] at H
    have H' := mul_le_mul_of_nonneg_left H ha.le
    have heq : a*(B/a*|Real.log ε|^P*ε) = G ε * ε := by dsimp [G]; field_simp [ha.ne']
    rw [heq,mul_one] at H'
    exact H'
  have hLimit : ∀ R > 0, ∀ ϑ > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ ≤ R → firstOrder (F.coreError w ε s t) y < ϑ := by
    intro R hR ϑ hϑ
    let K := (27+72*R)*J
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hq : 0 < ϑ/(3*(1+K)) := by positivity
    have hηsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), 3*ε^3 < ϑ/3 :=
      (show ContinuousAt (fun ε : ℝ ↦ 3*ε^3) 0 by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using div_pos hϑ (by norm_num : (0:ℝ) < 3)))
    filter_upwards [Ioo_mem_nhdsGT hε₀,Ioo_mem_nhdsGT zero_lt_one,hframes,hGsmall _ hq,hηsmall,
      h.core R hR (ϑ/3) (by positivity)] with ε hε hε' hFrame hGε hηε hCore t ht s y hy
    have hStage := h.stage ε hε
    have hField := Zeros.spatial_slice hStage.bounded.1 ht
    have hPert := Zeros.spatial_slice (hη ε hε).1 ht
    have hG : 0 ≤ G ε := by
      have H := hStage.field_le 0 (Nat.zero_le _) t ht (0:ℝ³)
      rw [pow_zero,div_one] at H
      exact (norm_nonneg _).trans H
    have hc : ‖γ ε s t-(D ε).Γ s t‖ ≤ J*ε^2 := by
      have H := (hγ ε hε).2.2 0 (Nat.zero_le _) t ht s
      rw [iteratedDeriv_zero] at H
      exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    obtain ⟨ha,hb⟩ := hFrame.2 t ht s
    have hbasis := (hFrame.1.orthonormal t ht s).1
    have H := core_compare hw hε.1 hε'.2.le hG hJ hR.le hField hPert
      (fun x ↦ by rw [← derivative_norm_one]; simpa only [pow_one] using hStage.field_le 1 (by omega) t ht x)
      (fun x ↦ by rw [← derivative_norm_two]; exact hStage.field_le 2 hN t ht x)
      (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using ((hη ε hε).2 0 (by omega) t ht x))
      (fun x ↦ by rw [← derivative_norm_one]; exact (hη ε hε).2 1 (by omega) t ht x)
      (β := (D ε).β s t) hc ha hb (hbasis 0) (hbasis 1) y hy
    have hrot : TrueProfile.rotation (-((D ε).β s t)) = Complex.exp (-(Complex.I * ((D ε).β s t : ℂ))) := by
      simp [TrueProfile.rotation]
    simp only [hrot] at H
    change firstOrder (F.coreError w ε s t) y ≤ K*(G ε*ε) + 3*ε^3 +
      firstOrder (fun z ↦ (D ε).profile ε s t z - vortex w z) y at H
    have H' : K*(G ε*ε) ≤ ϑ/3 := by
      have H' := mul_le_mul_of_nonneg_left hGε hK
      have He : K*(ϑ/(3*(1+K))) ≤ ϑ/3 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < 3*(1+K) by positivity)).mpr
        have hthird : ϑ/3* (3*(1+K)) = ϑ*(1+K) := by ring
        rw [hthird]
        nlinarith only [hϑ]
      exact H'.trans He
    have hChart : ContDiff ℝ ∞ (fun z : ℝ² ↦
        tubePoint ((D ε).Γ · t) ((D ε).e₁ · t) ((D ε).e₂ · t) s (ε • z)) := by
      unfold tubePoint
      fun_prop
    have hProf : DifferentiableAt ℝ ((D ε).profile ε s t) y :=
      (((hField.comp hChart).differentiable (by simp) y).const_mul _)
    have hVortex := hw.contDiff_vortex.differentiable (by simp) y
    have hOld : firstOrder (fun z ↦ (D ε).profile ε s t z - vortex w z) y < ϑ/3 := by
      unfold firstOrder
      rw [show fderiv ℝ (fun z ↦ (D ε).profile ε s t z - vortex w z) y = _ from
        (hProf.hasFDerivAt.sub hVortex.hasFDerivAt).fderiv]
      exact hCore t ht s y hy
    exact H.trans_lt (by linarith only [H',hηε,hOld])
  obtain ⟨r,hr,hDegree⟩ := degree_radius hw
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hframes.and (hLimit 1 zero_lt_one r hr))
  let ε₁ := min u ε₀
  refine ⟨ε₁,⟨lt_min hu hε₀,min_le_right _ _⟩,e₁,e₂,?_,hLimit⟩
  intro ε hε
  have hε₀' : ε ∈ Ioo 0 ε₀ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hFrame,hCore⟩ := hu' (show ε ∈ Ioo 0 u from ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩)
  refine ⟨hFrame.1,fun t ht s ↦ ?_⟩
  have hU := Zeros.spatial_slice (h.stage ε hε₀').bounded.1 ht
  have he := Zeros.spatial_slice (hη ε hε₀').1 ht
  have hX : ContDiff ℝ ∞ (fun y : ℝ² ↦ γ ε s t + normalLinear (e₁ ε s t) (e₂ ε s t) y) :=
    contDiff_const.add (normalLinear _ _).contDiff
  have hf : ContDiff ℝ ∞ (F.normalSlice ε s t) := by
    have H := (hU.add he).comp hX
    convert H using 1
    funext y
    simp [F,FilamentFamily.normalSlice,normalLinear_apply,add_assoc]
  have h0 : F.normalSlice ε s t 0 = 0 := by
    simpa [F,FilamentFamily.normalSlice] using (hγ ε hε₀').2.1 t ht s
  exact hDegree hε.1 hf h0 (hCore t ht s 0 (by simp))

end GPFilament
