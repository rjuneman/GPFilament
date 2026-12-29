/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateSpatialJets
public import GPFilament.Linear.LiftRateRealLogBounds
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # The amplitude and phase directions in the differentiated frame source -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem centered_directions_time_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R →
      let p : Q := (s,y)
      let F (r : ℝ) := (centeredField B p · r)
      TimeBound (Icc 0 B.T) t (fun r ↦ F r p) C ∧
        TimeBound (Icc 0 B.T) t (fun r ↦ along (tangentDirection B r) (F r) p) (C*B.ε) ∧
        ∀ i : Fin 2, TimeBound (Icc 0 B.T) t (fun r ↦ along (vertical (e i)) (F r) p) (C/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_field_spatial_jets hw K P d hd
  obtain ⟨G,hG,hGB⟩ := scaled_tangent_time_jets K
  let C := A+4*A*G
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he₁ hc hlog hs hm hpow s y hy p F
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let z : Q := (s,0)
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let T (q : Q) (r : ℝ) := scaledDirection δ y (tangentDirection B r) q
  let f (q : Q) (r : ℝ) := F r (dilatedChart δ y q)
  have Ht := H t ht
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hT := Ht.toIsMovingTube.positive.2.1
  have hε := Ht.scales.2.2.2.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hA' : A ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₀ : 4*A*G ≤ C := le_add_of_nonneg_left hA
  have hS (i : Fin 2) : ChartJet B.T D t z 2 f A ∧
      ChartJet B.T D t z 2 (fun q r ↦ along (vertical (e i)) (F r) (dilatedChart δ y q)) (A/δ) := by
    obtain ⟨h₀,h₁⟩ := hAB H ht hBd he₁ hc hlog hs hm hpow s y (e i) hy (by simp)
    exact centered_field_chart_jets Ht hd₁ s hy (e i) h₀ h₁
  have hf := (hS 0).1
  have hG' := (hGB H ht hd' he₁ s y hy (e 0) (by simp)).1
  have hF (r : ℝ) (_hr : r ∈ S) : f z r = F r p := by change F r (dilatedChart δ y z) = _; rw [hz₀]
  refine ⟨((hf.timeBound hz ht).congr ht (fun r hr ↦ (hF r hr).symm)).mono hA',?_,?_⟩
  · have hJ := hf.along hT hD hz ht hG'
    have hEq (r : ℝ) (hr : r ∈ S) : along (tangentDirection B r) (F r) p = along (T · r) (f · r) z := by
      have h := (hAB H hr hBd he₁ hc hlog hs hm hpow s y (e 0) hy (by simp)).1
      have hs := FieldJet.normal_smooth_from_scaled h
      change along (tangentDirection B r) (F r) p =
        along (scaledDirection δ y (tangentDirection B r)) (F r ∘ dilatedChart δ y) z
      rw [along_scaledDirection hδ.ne']
      · rw [hz₀]
      · rw [hz₀]; exact hs.differentiableAt (by simp)
    have h := (hJ.timeBound hz ht).congr ht hEq
    refine h.mono ?_
    calc
      _ = 4*A*G*B.ε := by ring
      _ ≤ C*B.ε := mul_le_mul_of_nonneg_right hC₀ hε.le
  · intro i
    have heq (r : ℝ) (_hr : r ∈ S) : along (vertical (e i)) (F r) p =
        along (vertical (e i)) (F r) (dilatedChart δ y z) := by rw [hz₀]
    exact (((hS i).2.timeBound hz ht).congr ht heq).mono (div_le_div_of_nonneg_right hA' hδ.le)

theorem exterior_tangent_log_real_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d ≤ 1 → B.ε ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → ∀ s (y : ℝ²),
      B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
      let p : Q := (s,y)
      let V (r : ℝ) := (B.V · r) ∘ uncurry (B.point r)
      TimeBound (Icc 0 B.T) t (fun r ↦ (along (tangentDirection B r) (V r) p/V r p).re) (C*B.ε/‖y‖) := by
  obtain ⟨A,hA,hAB⟩ := exterior_normal_log_time_bound hw K P
  let k := max 0 K
  let M := k*(4*(P.factorial:ℝ)*Real.exp 1)+6
  let F := k+2*k^2
  let G := 2*k+4*k^2*(k+8*k^5+16*k^3)
  let C := 2*G*(5*M+2*F*A)
  refine ⟨C,by dsimp only [C,G,F,M,k]; positivity,?_⟩
  intro B μ H t ht hd he₁ hm s y hr hy p V
  let S := Icc 0 B.T
  let L (r : ℝ) := (deriv (fun u ↦ μ u y r) s).re
  let g (r : ℝ) := inverseMetric B r p
  let α (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) s
  let N (r : ℝ) := (StaticLift.fieldNormalLog B r s y (normalRotation y)).re
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hεr := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).1
  have hg : TimeBound S t g (G*B.ε) := by unfold G; rw [hk]; exact inverseMetric_time_bound H ht hd s hy
  have hα : TimeBound S t α F := by unfold F; rw [hk]; exact frameConnection_time_bound Ht s
  have hN : TimeBound S t N (A/‖y‖) := by
    convert hAB H ht hd he₁ hm s y hr hy (normalRotation y) using 1
    rw [normalRotation_norm]
    field_simp [hr₀.ne']
  have hL : TimeBound S t L (5*M/‖y‖) := by
    have h := (exterior_modulus_axial_time_bound Ht hd he₁ s hr hy 1 (by decide)).re
    simp only [iteratedDeriv_one] at h
    refine h.mono ?_
    unfold M at *
    rw [hk]
    have hεR : B.ε ≤ 4/‖y‖ := (le_div_iff₀ hr₀).mpr hεr
    calc
      _ ≤ (K*(4*(P.factorial:ℝ)*Real.exp 1)+6)*(‖y‖⁻¹+4/‖y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hεR)
          (by have := zero_le_one.trans (gram_background_K Ht); positivity)
      _ = _ := by ring
  have hEq (r : ℝ) (hr₁ : r ∈ S) : (along (tangentDirection B r) (V r) p/V r p).re = g r*(L r-α r*N r) :=
    exterior_tangent_log_real_eq (H r hr₁) hw hd hm s hr hy
  convert (hg.mul (hL.sub (hα.mul hN))).congr ht hEq using 1
  unfold C
  ring

end GPFilament.LiftRate

end
