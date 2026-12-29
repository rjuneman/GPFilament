/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateMixedJets
public import GPFilament.Linear.LiftStaticAngularBounds
import GPFilament.Approximation.CalculusJets

/-! # Time bounds for chart directional derivatives from evaluated spatial jets -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_angular_square_eq {f : Q → E} {s : ℝ} {y : ℝ²} (hf : ContDiffAt ℝ ∞ f (s,y)) :
    let v := normalRotation y
    along angularDirection (along angularDirection f) (s,y) =
      fderiv ℝ (fun z ↦ f (s,z)) y (normalRotation v) +
        (fderiv ℝ (fderiv ℝ (fun z ↦ f (s,z))) y v) v := by
  intro v
  let V (z : ℝ²) := f (s,z)
  have he : (fun z ↦ along angularDirection f (s,z)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ V z (normalRotation z) := by
    have hmap : Tendsto (fun z : ℝ² ↦ (s,z)) (𝓝 y) (𝓝 (s,y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hmap.eventually ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num))]
      with z hz
    exact along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (s,z)) _ (hz.differentiableAt (by norm_num))
  have hs : ContDiffAt ℝ ∞ V y := hf.comp y (contDiff_prodMk_right s).contDiffAt
  have hF := ((hs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have h := (hF.clm_apply normalRotation.hasFDerivAt).fderiv
  have h₀ : along angularDirection (along angularDirection f) (s,y) =
      fderiv ℝ (fun z ↦ along angularDirection f (s,z)) y (normalRotation y) :=
    along_vertical_eq (g := fun s y ↦ along angularDirection f (s,y)) (p := (s,y)) _
      ((along_smooth angularDirection_smooth.contDiffAt hf).differentiableAt (by simp))
  rw [h₀,he.fderiv_eq,h]
  rfl

theorem along_axial_angular_eq {f : Q → E} {s : ℝ} {y : ℝ²} (hf : ContDiffAt ℝ ∞ f (s,y)) :
    along axialDirection (along angularDirection f) (s,y) =
      deriv (fun u ↦ fderiv ℝ (fun z ↦ f (u,z)) y (normalRotation y)) s := by
  have h := along_axialDirection_eq ((along_smooth angularDirection_smooth.contDiffAt hf).differentiableAt (by simp))
  rw [h]
  refine EventuallyEq.deriv_eq ?_
  have he : Tendsto (fun u : ℝ ↦ (u,y)) (𝓝 s) (𝓝 (s,y)) := (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [he.eventually ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num))] with u hu
  exact along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (u,y)) _ (hu.differentiableAt (by norm_num))

theorem along_normal_square_eq {f : Q → E} {s : ℝ} {y : ℝ²} (hf : ContDiffAt ℝ ∞ f (s,y)) (v : ℝ²) :
    along (vertical v) (along (vertical v) f) (s,y) =
      (fderiv ℝ (fderiv ℝ (fun z ↦ f (s,z))) y v) v := by
  let V (z : ℝ²) := f (s,z)
  have he : (fun z ↦ along (vertical v) f (s,z)) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ V z v := by
    have hmap : Tendsto (fun z : ℝ² ↦ (s,z)) (𝓝 y) (𝓝 (s,y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hmap.eventually ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num))]
      with z hz
    exact along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (s,z)) _ (hz.differentiableAt (by norm_num))
  have h₀ : along (vertical v) (along (vertical v) f) (s,y) =
      fderiv ℝ (fun z ↦ along (vertical v) f (s,z)) y v :=
    along_vertical_eq (g := fun s y ↦ along (vertical v) f (s,y)) (p := (s,y)) _
      ((along_smooth contDiffAt_const hf).differentiableAt (by simp))
  have hs : ContDiffAt ℝ ∞ V y := hf.comp y (contDiff_prodMk_right s).contDiffAt
  have hF := ((hs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have h := ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp y hF).fderiv
  change fderiv ℝ (fun z ↦ fderiv ℝ V z v) y = _ at h
  rw [h₀,he.fderiv_eq,h]
  rfl

theorem normal_mixed_eval_eq {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (i k : ℕ) (u : Fin i → ℝ²) :
    tubeJet T F i k 0 s y t u = iteratedDeriv k (fun v ↦ iteratedFDeriv ℝ i (fun z ↦ F v z t) y u) s := by
  let L : (ℝ² [×i]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ u
  let g (v : ℝ) := iteratedFDeriv ℝ i (fun z ↦ F v z t) y
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp <|
    (gram_multilinear_smooth hT hD hy hF i).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun r _ ↦ ⟨mem_univ r,ht⟩)
  change L (iteratedDeriv k g s) = iteratedDeriv k (L ∘ g) s
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hg.contDiffAt (by simp)]
  rfl

theorem normal_directions_time_bounds {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) {A B C : ℝ}
    (h₁ : ∀ q ≤ 1, ‖tubeJet T F 1 0 q s y t‖ ≤ A)
    (h₂ : ∀ q ≤ 1, ‖tubeJet T F 2 0 q s y t‖ ≤ B)
    (h₃ : ∀ q ≤ 1, ‖tubeJet T F 1 1 q s y t‖ ≤ C) :
    let f (r : ℝ) (p : Q) := F p.1 p.2 r
    (∀ v : ℝ², TimeBound (Icc 0 T) t (fun r ↦ along (vertical v) (f r) (s,y)) (A*‖v‖) ∧
      TimeBound (Icc 0 T) t (fun r ↦ along (vertical v) (along (vertical v) (f r)) (s,y)) (B*‖v‖^2)) ∧
      TimeBound (Icc 0 T) t (fun r ↦ along angularDirection (f r) (s,y)) (A*‖y‖) ∧
      TimeBound (Icc 0 T) t (fun r ↦ along angularDirection (along angularDirection (f r)) (s,y))
        (A*‖y‖+B*‖y‖^2) ∧
      TimeBound (Icc 0 T) t (fun r ↦ along axialDirection (along angularDirection (f r)) (s,y)) (C*‖y‖) := by
  intro f
  let S := Icc 0 T
  have hf (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (f r) (s,y) := by
    have hx : (s,y) ∈ (univ : Set ℝ) ×ˢ D := ⟨mem_univ _,hy⟩
    exact ((hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨hp,hr⟩)) (s,y) hx).contDiffAt ((isOpen_univ.prod hD).mem_nhds hx)
  have hN (v : ℝ²) : TimeBound S t (fun r ↦ fderiv ℝ (fun z ↦ F s z r) y v) (A*‖v‖) := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_one_apply,
      Fin.prod_univ_one] using mixed_jet_time_bound_product hT hD hy hF ht s (fun _ : Fin 1 ↦ v) 0
        (h₁ 0 (by decide)) (h₁ 1 (by decide))
  have hNN (v : ℝ²) : TimeBound S t (fun r ↦ (fderiv ℝ (fderiv ℝ (fun z ↦ F s z r)) y v) v) (B*‖v‖^2) := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_two_apply,
      Fin.prod_univ_two,← pow_two] using mixed_jet_time_bound_product hT hD hy hF ht s (fun _ : Fin 2 ↦ v) 0
        (h₂ 0 (by decide)) (h₂ 1 (by decide))
  let v := normalRotation y
  have hv : ‖v‖ = ‖y‖ := normalRotation_norm y
  refine ⟨fun u ↦ ⟨(hN u).congr ht (fun r hr ↦ ?_), (hNN u).congr ht (fun r hr ↦ along_normal_square_eq (hf r hr) u)⟩,
    ?_,?_,?_⟩
  · exact along_vertical_eq (g := fun s y ↦ F s y r) (p := (s,y)) u ((hf r hr).differentiableAt (by simp))
  · have heq (r : ℝ) (hr : r ∈ S) : along angularDirection (f r) (s,y) = fderiv ℝ (fun z ↦ F s z r) y v :=
      along_vertical_eq (g := fun s y ↦ F s y r) (p := (s,y)) v ((hf r hr).differentiableAt (by simp))
    have h := (hN v).congr ht heq
    simpa only [hv] using h
  · have h := ((hN (normalRotation v)).add (hNN v)).congr ht (fun r hr ↦ along_angular_square_eq (hf r hr))
    simpa only [normalRotation_norm,hv] using h
  · have heq (r : ℝ) (hr : r ∈ S) : along axialDirection (along angularDirection (f r)) (s,y) =
        tubeJet T F 1 1 0 s y r (fun _ ↦ v) := by
      rw [along_axial_angular_eq (hf r hr),normal_mixed_eval_eq hT hD hy hF hr]
      simp only [iteratedDeriv_one,iteratedFDeriv_one_apply,v,f]
    have h := (mixed_jet_time_bound_product hT hD hy hF ht s (fun _ : Fin 1 ↦ v) 1
      (h₃ 0 (by decide)) (h₃ 1 (by decide))).congr ht heq
    simpa only [Fin.prod_univ_one,hv] using h

end

end GPFilament.LiftRate

end
