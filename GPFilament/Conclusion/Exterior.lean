/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ExteriorGeometry
public import GPFilament.Conclusion.ExteriorPhase

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament

open Exterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem eventually_inverse_log_lt (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), B/|Real.log ε| < a := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(1+|B|/a)))]
    with ε hε
  have H : 1+|B|/a ≤ |Real.log ε| := by
    simpa only [neg_neg] using (neg_le_neg hε).trans (neg_le_abs (Real.log ε))
  have hpos : 0 < |Real.log ε| := (by positivity : 0 < 1+|B|/a).trans_le H
  apply (div_lt_iff₀ hpos).mpr
  have He : a*(1+|B|/a) = a+|B| := by field_simp [ha.ne']
  have H' := mul_le_mul_of_nonneg_left H ha.le
  rw [He] at H'
  linarith only [H',ha,le_abs_self B]

/-- F8: away from the filament the modulus of the solution tends to one and its phase gradient to the Biot–Savart field of the limit curve. -/
theorem current_limit {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} {N P : ℕ} {M B ε₀ : ℝ} {D : ℝ → TerminalStage} (hε₀ : 0 < ε₀)
    (h : IsConstruction L T γ₀ w N M B P ε₀ D) {η : ℝ → ℝ³ → ℝ → ℂ} (hη : ∀ ε ∈ Ioo 0 ε₀, ContDiffOn ℝ ∞ (Function.uncurry (η ε)) (univ ×ˢ Icc 0 T) ∧
      ∀ j ≤ 1, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η ε · t) x‖ ≤ ε ^ 3)
    {K : Set (ℝ³ × ℝ)} (hK : IsCompact K) (hK₀ : ∀ p ∈ K, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ₀ · p.2)) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K, (D ε).U p.1 p.2 + η ε p.1 p.2 ≠ 0 ∧ |‖(D ε).U p.1 p.2 + η ε p.1 p.2‖ - 1| +
      ‖phaseGradient (fun x ↦ (D ε).U x p.2 + η ε x p.2) p.1 - biotSavart L γ₀ p.1 p.2‖ < ϑ := by
  by_cases hKn : K.Nonempty
  swap
  · exact Eventually.of_forall fun _ p hp ↦ (hKn ⟨p,hp⟩).elim
  obtain ⟨r,hr,R,_,hsep⟩ := compact_separation hγ₀.length_pos hγ₀.embedded hK hKn hK₀
  obtain ⟨ϱ,hϱ⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  let q := min (1/8:ℝ) (ϑ/32)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hq₁ : q ≤ 1/8 := min_le_left _ _
  have hq₂ : q ≤ ϑ/32 := min_le_right _ _
  obtain ⟨A,hA,hField⟩ := loop_estimates (R := R+1) hγ₀.length_pos hr
  obtain ⟨d,hd,hField'⟩ := hField q hq
  let δ := min d (min r 1)
  have hδ : 0 < δ := lt_min hd (lt_min hr zero_lt_one)
  have heSmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε^3*(1+A) < q :=
    (show ContinuousAt (fun ε : ℝ ↦ ε^3*(1+A)) 0 by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hq))
  filter_upwards [Ioo_mem_nhdsGT hε₀,eventually_inverse_log_lt B hδ,h.exterior r hr ϱ q hq,heSmall]
    with ε hε hlog hExt heSmall p hp
  obtain ⟨ht,_⟩ := hK₀ p hp
  let c := ((D ε).Γ · p.2)
  let c₀ := (γ₀ · p.2)
  let f := ((D ε).U · p.2)
  let e := (η ε · p.2)
  let u := fun x ↦ f x + e x
  let x := p.1
  let v := loopBiotSavart L c x
  have hStage := h.stage ε hε
  have hc := Zeros.slice_smooth hStage.embedded.smooth ht
  have hc₀ := Zeros.slice_smooth hγ₀.embedded.smooth ht
  have hClose (s : ℝ) : ‖c s-c₀ s‖ < δ ∧ ‖deriv c s-deriv c₀ s‖ < δ :=
    ⟨(hStage.curve_le p.2 ht s).1.trans_lt hlog,(hStage.curve_le p.2 ht s).2.trans_lt hlog⟩
  have hdr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hSpeed (s : ℝ) : ‖deriv c₀ s‖ = 1 := hγ₀.unit_speed p.2 ht s
  have hdist (s : ℝ) : r ≤ ‖x-c s‖ ∧ ‖x-c s‖ ≤ R+1 := by
    have H := abs_norm_sub_norm_le (x-c s) (x-c₀ s)
    rw [show (x-c s)-(x-c₀ s) = c₀ s-c s by abel] at H
    rw [norm_sub_rev (c₀ s) (c s)] at H
    have H' := abs_le.mp (H.trans (hClose s).1.le)
    exact ⟨by linarith only [H'.1,(hsep p hp s).1,hdr],
      by linarith only [H'.2,(hsep p hp s).2,hd₁]⟩
  have hInf : r ≤ infDist x (range c) := by
    refine (le_infDist (range_nonempty c)).mpr ?_
    rintro _ ⟨s,rfl⟩
    rw [dist_eq_norm]
    exact (hdist s).1
  have hData := hField' hc hc₀ (x := x)
    (fun s _ ↦ ⟨by
      have H := norm_sub_norm_le (deriv c s) (deriv c₀ s)
      rw [hSpeed s] at H
      linarith only [H,(hClose s).2,hd₁],hdist s⟩)
    (fun s _ ↦ ⟨by rw [hSpeed]; norm_num,by linarith only [(hsep p hp s).1,hr],
      by linarith only [(hsep p hp s).2]⟩)
    (fun s _ ↦ ⟨(hClose s).2.trans_le (min_le_left _ _),(hClose s).1.trans_le (min_le_left _ _)⟩)
  have hV : ‖v‖ ≤ A := hData.1
  have hV' : ‖v-biotSavart L γ₀ x p.2‖ ≤ q := by
    rw [biotSavart_eq_loop]
    exact hData.2
  have hex : |‖f x‖-1| + ‖fderiv ℝ f x-phaseModel (f x) v‖ < q :=
    hExt p.2 ht x hInf (hϱ x (mem_image_of_mem _ hp))
  have hf := (Zeros.spatial_slice hStage.bounded.1 ht).differentiable (by simp) x
  have he := (Zeros.spatial_slice (hη ε hε).1 ht).differentiable (by simp) x
  have he₀ : ‖e x‖ ≤ ε^3 := by
    simpa only [norm_iteratedFDeriv_zero] using ((hη ε hε).2 0 (Nat.zero_le _) p.2 ht x)
  have he₁ : ‖fderiv ℝ e x‖ ≤ ε^3 := by
    have H := (hη ε hε).2 1 le_rfl p.2 ht x
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at H
  have heQ : ε^3 < q := by
    have H := mul_nonneg (pow_nonneg hε.1.le 3) hA
    nlinarith only [H,heSmall]
  have hMod : |‖u x‖-1| < 2*q := by
    have H : |‖u x‖ - ‖f x‖| ≤ ‖e x‖ := by
      simpa only [u,add_sub_cancel_left] using abs_norm_sub_norm_le (f x+e x) (f x)
    have H' := abs_add_le (‖u x‖ - ‖f x‖) (‖f x‖-1)
    rw [show (‖u x‖ - ‖f x‖)+(‖f x‖-1) = ‖u x‖-1 by ring] at H'
    linarith only [H,H',he₀,heQ,hex,norm_nonneg (fderiv ℝ f x-phaseModel (f x) v)]
  have hu : 1/2 ≤ ‖u x‖ := by
    linarith only [(abs_lt.mp hMod).1,hq₁]
  have hRes : ‖fderiv ℝ u x-phaseModel (u x) v‖ < 2*q := by
    have HD : fderiv ℝ u x = fderiv ℝ f x + fderiv ℝ e x := (hf.hasFDerivAt.add he.hasFDerivAt).fderiv
    have HE : phaseModel (u x) v = phaseModel (f x) v + phaseModel (e x) v :=
      phaseModel_add _ _ _
    rw [HD,HE,show fderiv ℝ f x + fderiv ℝ e x - (phaseModel (f x) v + phaseModel (e x) v) =
      (fderiv ℝ f x-phaseModel (f x) v)+(fderiv ℝ e x-phaseModel (e x) v) by abel]
    refine (norm_add_le _ _).trans_lt ?_
    have H := norm_sub_le (fderiv ℝ e x) (phaseModel (e x) v)
    have HP := (phaseModel_le (e x) v).trans (mul_le_mul he₀ hV (norm_nonneg _) (pow_nonneg hε.1.le _))
    nlinarith only [H,HP,he₁,heSmall,hex,abs_nonneg (‖f x‖-1)]
  have hPhase := (phase_error hu).trans_lt (mul_lt_mul_of_pos_left hRes (by norm_num : (0:ℝ) < 6))
  have hFinal := dist_triangle (phaseGradient u x) v (biotSavart L γ₀ x p.2)
  simp only [dist_eq_norm] at hFinal
  change u x ≠ 0 ∧ |‖u x‖-1| + ‖phaseGradient u x-biotSavart L γ₀ x p.2‖ < ϑ
  refine ⟨fun hz ↦ ?_,by linarith only [hMod,hPhase,hV',hFinal,hq₂,hϑ]⟩
  rw [hz,norm_zero] at hu
  norm_num at hu

end GPFilament
