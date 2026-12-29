/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldClosed
import all GPFilament.Curve.FinitePart
import all GPFilament.Curve.FinitePartIntegrals

/-! # The reduced vector field of the constant-speed curve equation -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

open FieldChart FieldPoint FieldRecovery FieldMaps FieldVelocity FieldResult FieldClosed
open _root_.GPFilament.Field

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem loopField_eval {L : ℝ} [Fact (0 < L)] {c : ℝ → ℝ³}
    (hc : IsSmoothPeriodic L c)
    (hn : ∀ s h, h ∈ Icc (-(L/2)) (L/2) → dividedDiff c s h ≠ 0) :
    ∀ s : ℝ, toCircle L (loopField L c) (s : AddCircle L) = loopField L c s := by
  let u := toCircle L (fieldJet c)
  have hu : u ∈ fieldDomain L := (domain_iff _).mpr fun x ↦ by
    obtain ⟨x,r⟩ := x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [averageJets_curve hc]
    exact hn s r.val r.property
  have he (s : ℝ) : fieldMap L u (s : AddCircle L) = loopField L c s := by
    have hsc : ContinuousOn (fun r ↦ offsetSource (curveData c s r)) (HalfPeriod L) := by
      apply offsetSource_smooth.continuousOn.comp _ (fun r hr ↦ hn s r hr)
      unfold curveData
      exact (((diff_smooth hc.smooth).prodMk ((diffDeriv_smooth hc.smooth).prodMk
        (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hc.smooth))) 2))).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    unfold fieldMap loopField
    refine fieldIntegral_eq _ _ (fun r hr ↦ deriv_curveNumerator hc.smooth s r (hn s r hr)) hsc ?_
    intro h
    rw [superposition_apply Field.offsetSource_smooth.continuousOn ((domain_iff _).mp hu), averageJets_curve hc]
    rfl
  intro s
  rw [toCircle_of_eval he,he]

private theorem chart_unique {L : ℝ} [Fact (0 < L)] {r ρ R K η : ℝ} (S : Solver L r ρ (R+1) K)
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hηr : η ≤ r) (hη₄ : η ≤ 1/4) (hN : normalBound R * η ≤ 1/4)
    {𝔞 δ C : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞) (hB : b.IsBounded L R δ C)
    {f : ℝ → ℝ²} {β lam : ℝ} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
    (hlo : ∀ s i, i.val < 5 → |bgChartData b f β s i| ≤ η)
    (hu : read L (input L b f β δ C) ∈ chartDomain L ρ (R+1))
    (hchart : b.IsChart L η f β g lam) :
    g = (fun s : ℝ ↦ S.graph (read L (input L b f β δ C)) s) ∧ lam = S.speed (read L (input L b f β δ C)) := by
  let v := toCircle L g
  let u := read L (input L b f β δ C)
  have hv (s : ℝ) : v (s : AddCircle L) = g s :=
    toCircle_apply hchart.smooth.smooth.continuous hchart.smooth.periodic s
  have hvnorm : ‖v‖ ≤ r := by
    apply (ContinuousMap.norm_le _ (hη.trans hηr)).mpr
    intro x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [hv,Real.norm_eq_abs]
    exact (hchart.small.1 s).trans hηr
  have hD (s : ℝ) := chart_branch (Fact.out : 0 < L) hR hη hη₄ hN hb hB hchart hlo s
  have hread (s : ℝ) : u (s : AddCircle L) = bgChartData b f β s := read_input L hb hf hp β δ C s
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ ↦ v t) (chartSpeedRhs (u s) (v s) lam) s := by
    rw [hread,hv,funext hv]
    exact hD s
  have hm : circleMean L (fun s ↦ v s) = circleMean L (fun s ↦ u s 4) := by
    rw [funext hv,hchart.mean]
    simp_rw [hread]
    exact (ChartPrimitive.mean_const β).symm
  obtain ⟨hve,hq⟩ := S.unique_graph u hu v lam hvnorm (hchart.small.2.trans hηr) hd hm
  exact ⟨funext fun s ↦ (hv s).symm.trans (congrArg (fun w : Path L ℝ ↦ w (s : AddCircle L)) hve),hq⟩

/-- The reduced vector field is a smooth map of jets which commutes with circle translations. -/
theorem field_tame {L R : ℝ} [Fact (0 < L)] (hR : 0 < R) :
    ∃ ρ₁ > 0, ∃ ρ > 0, ∃ U 𝔾, IsFieldMap L R ρ ρ₁ U 𝔾 := by
  obtain ⟨r,hr,ρ₀,hρ₀,K,⟨S⟩⟩ := exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨θ,hθ,hclose⟩ := uniform_velocity_close hR
  obtain ⟨N,hNopen,hNsm,hNtr,hNspec⟩ := finite_part_variation (L := L)
  let η := min r (min θ (1 / (4 * (1 + normalBound R))))
  have hBpos : 0 < normalBound R := by unfold normalBound; positivity
  have hm : 0 < 4 * (1 + normalBound R) := by positivity
  have hη : 0 < η := lt_min hr (lt_min hθ (one_div_pos.mpr hm))
  have hηr : η ≤ r := min_le_left _ _
  have hηθ : η ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hηN : η ≤ 1 / (4*(1+normalBound R)) := (min_le_right _ _).trans (min_le_right _ _)
  have hNη : normalBound R * η ≤ 1/4 := by
    have hh := (le_div_iff₀ hm).mp hηN
    nlinarith
  have hη₄ : η ≤ 1/4 := by
    have hh := (le_div_iff₀ hm).mp hηN
    nlinarith [mul_nonneg hBpos.le hη.le]
  let ε := min (ρ₀/2) (η / (2 * (1+|K|)))
  have heps : 0 < ε := lt_min (half_pos hρ₀) (div_pos hη (by positivity))
  have heps₀ : ε < ρ₀ := (min_le_left _ _).trans_lt (half_lt_self hρ₀)
  have hεη : ε ≤ η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(1+|K|))).mp (min_le_right (ρ₀/2) (η / (2*(1+|K|))))
    change ε * (2*(1+|K|)) ≤ η at hh
    nlinarith [mul_nonneg heps.le (abs_nonneg K)]
  have hKε : K * ε < η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(1+|K|))).mp (min_le_right (ρ₀/2) (η / (2*(1+|K|))))
    change ε * (2*(1+|K|)) ≤ η at hh
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) heps.le]
  let U := ready S
  let G := finalMap (L := L) ∘ coordinateMap S N
  have hG := finalMap_built.comp (coordinateMap_built S hNsm hNtr) (mapsTo_univ _ _)
  have prep {𝔞 δ C : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞) (hB : b.IsBounded L R δ C)
      {f : ℝ → ℝ²} {β : ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
      (hs : ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ε) (hβ : |β| < ε) :
      let u := input L b f β δ C
      let g : ℝ → ℝ := fun s ↦ S.graph (read L u) s
      let lam := S.speed (read L u)
      (u ∈ U ∧ u ∈ inside S ε) ∧ b.IsChart L η f β g lam ∧
        (∀ p : (ℝ → ℝ) × ℝ, b.IsChart L η f β p.1 p.2 → p = (g,lam)) ∧
        G u = toCircle L fun s ↦ ((reducedField L δ C lam b f g).1 s,(reducedField L δ C lam b f g).2) := by
    intro u g lam
    have h₀ (s : ℝ) : ‖f s‖ < ε := by simpa only [iteratedDeriv_zero] using hs s 0 (by decide)
    have h₁ (s : ℝ) : ‖deriv f s‖ < ε := by simpa only [iteratedDeriv_one] using hs s 1 (by decide)
    have hu := input_in_chart L hb hB hf hp heps₀ h₀ h₁ hβ
    obtain ⟨hchart,hgη,hlη,hg,hdom⟩ := recovered_chart L S hb hf hp h₀ h₁ hβ hKε hu
    have hdom' := evalPointDomain S hb hf hp β δ C hdom
    have hJs := jets_eval S hb hf hp β δ C hg hdom
    have hJ := (toCircle_of_eval hJs).symm
    have hnear := hclose hb hB hf hg hdom
      (fun s ↦ (h₀ s).trans_le (hεη.trans hηθ)) (fun s ↦ (h₁ s).trans_le (hεη.trans hηθ))
      (fun s ↦ (hgη s).trans_le hηθ) (hlη.trans_le hηθ)
    have hΓ := graph_smooth hb hf hchart.smooth.smooth
    have hΓp := graph_periodic hb hp hchart.smooth.periodic
    have hn := graph_chord hR hB hb.loop.framed.smooth hΓ hnear
    obtain ⟨hJu,hNeq,_⟩ := hNspec ⟨hΓ,hΓp⟩ hn
    have hready : u ∈ U := by
      refine ⟨⟨hu, (show 1/2 < lam from (S.localBounds _ hu).2).trans' (by norm_num),hdom'⟩, ?_⟩
      rw [hJ]
      exact hJu
    refine ⟨⟨hready,input_inside S hb hB hf hp h₀ h₁ hβ hchart.smooth hJs hnear⟩,hchart,?_,?_⟩
    · intro p hchart'
      have hlo (s : ℝ) (i : Fin 8) (hi : i.val < 5) : |bgChartData b f β s i| ≤ η :=
        ((chart_low_strict (h₀ s) (h₁ s) hβ i hi).le.trans hεη)
      exact Prod.ext_iff.mpr (chart_unique S hR.le hη.le hηr hη₄ hNη hb hB hf hp hlo hu hchart')
    · have hNe : N (jets S u) = toCircle L (loopField L (b.graph f g)) := by
        rw [hJ]
        unfold loopField
        exact hNeq
      exact finalMap_eq S hb hf hp β δ C hready hJs
        (fun s ↦ (congrArg (fun q : Path L ℝ³ ↦ q (s : AddCircle L)) hNe).trans
          (loopField_eval ⟨hΓ,hΓp⟩ hn s))
  refine ⟨η,hη,ε,heps,U,G,⟨⟨heps,hη⟩,ready_open S hNopen,hG.1,?_,?_,?_,?_⟩⟩
  · exact fun a u hu ↦ ⟨ready_translate S hNtr a hu,hG.2 a u hu⟩
  · intro 𝔞 δ C b hb hB f β hf hp hs hβ
    obtain ⟨hu,hch,hun,_⟩ := prep hb hB hf hp hs hβ
    exact ⟨hu.1,⟨_,hch,hun⟩⟩
  · refine ⟨inside S ε,inside_ready hR S heps₀,inside_closed S heps₀,fun a u hu ↦ inside_translate S heps₀ a hu,?_⟩
    intro 𝔞 δ C b hb hB f β hf hp hs hβ
    exact (prep hb hB hf hp hs hβ).1.2
  · intro 𝔞 δ C b hb hB f β g lam hs hβ hc
    obtain ⟨_,_,hun,heq⟩ := prep hb hB hc.graph_smooth.1 hc.graph_smooth.2 hs hβ
    obtain ⟨hg,hl⟩ := Prod.ext_iff.mp (hun (g,lam) hc)
    dsimp only at hg hl
    rw [hg,hl]
    exact heq

end GPFilament

end
