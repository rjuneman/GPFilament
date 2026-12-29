/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAreaSecond
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube

/-! # Time derivatives of the inverse metric, frame connection, and material velocity -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The factor relating tangential derivatives to derivatives along the coordinate circle. -/
theorem inverseMetric_eq_epsilon_div_area (B : FilamentData) (t s : ℝ) (y : ℝ²) :
    inverseMetric B t (s,y) = B.ε/B.area t s y := by
  unfold inverseMetric Regional.lam tubeMetric FilamentData.area
  rw [div_mul_eq_mul_div,inv_div]

theorem inverseMetric_time_le {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    let g (r : ℝ) := inverseMetric B r (s,y)
    ∃ z, HasDerivWithinAt g z (Icc 0 B.T) t ∧ |z| ≤ (4*K^2*(K+8*K^5+16*K^3))*B.ε := by
  intro g
  let A (r : ℝ) := B.area r s y
  let a := derivWithin A (Icc 0 B.T) t
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have ha := area_time_jets H ht hd s hy
  have ha' : HasDerivWithinAt A a (Icc 0 B.T) t := ha.1
  have hA := (lift_area_bounds Ht.toIsMovingTube ht s hy).1
  have hlow : (2*K)⁻¹ ≤ A t := by
    refine (le_of_eq ?_).trans ((div_le_div_of_nonneg_right Ht.speed_mem.1 (by norm_num)).trans hA)
    field_simp [hK.ne']
  have hApos := (inv_pos.mpr (by positivity : 0 < 2*K)).trans_le hlow
  have hI : (A t)⁻¹ ≤ 2*K := by
    have h := inv_anti₀ (inv_pos.mpr (by positivity : 0 < 2*K)) hlow
    rwa [inv_inv] at h
  let z := B.ε*(-a/(A t)^2)
  have heq : g = fun r ↦ B.ε/(A r) := funext fun r ↦ inverseMetric_eq_epsilon_div_area B r s y
  rw [heq]
  refine ⟨z, (ha'.inv hApos.ne').const_mul B.ε,?_⟩
  unfold z
  rw [abs_mul,abs_of_nonneg he.le,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (A t)),div_eq_mul_inv,← inv_pow]
  have hb : |a| ≤ K+8*K^5+16*K^3 := ha.2.2.1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hb (pow_le_pow_left₀ (inv_nonneg.mpr hApos.le) hI 2)
    (sq_nonneg _) (show 0 ≤ K+8*K^5+16*K^3 by positivity)) he.le).trans_eq (by ring)

theorem frameConnection_time_le {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) :
    let f (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) s
    ∃ z, HasDerivWithinAt f z (Icc 0 B.T) t ∧ |z| ≤ 2*K^2 := by
  intro f
  obtain ⟨hs,_,hs₀,hs₁,_⟩ := curve_time_jets H (f := B.e₁) (by simp) s 1 (by decide)
  obtain ⟨he,_,he₀,he₁,_⟩ := curve_time_jets H (f := B.e₂) (by simp) s 0 (by decide)
  have h := hs.inner ℝ he
  have heq : (fun r ↦ ⟪iteratedDeriv 1 (B.e₁ · r) s,iteratedDeriv 0 (B.e₂ · r) s⟫_ℝ) = f := by
    funext r
    simp only [frameConnection,f,iteratedDeriv_one,iteratedDeriv_zero]
  rw [heq] at h
  refine ⟨_,h,?_⟩
  exact ((abs_add_le ..).trans (add_le_add
    ((abs_real_inner_le_norm ..).trans (mul_le_mul hs₀ he₁ (norm_nonneg _) (zero_le_one.trans (gram_background_K H))))
    ((abs_real_inner_le_norm ..).trans (mul_le_mul hs₁ he₀ (norm_nonneg _) (zero_le_one.trans (gram_background_K H)))))).trans_eq (by ring)

theorem materialVelocity_time_le {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let f (r : ℝ) := B.Y (B.point r s y) r
    ∃ z, HasDerivWithinAt f z (Icc 0 B.T) t ∧ ‖z‖ ≤ 9*K/B.ε := by
  intro f
  let S := Icc 0 B.T
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hK := gram_background_K Ht
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1
  let v (g : ℝ → ℝ → ℝ³) (r : ℝ) := derivWithin (g s) S r
  let z (g : ℝ → ℝ → ℝ³) := derivWithin (v g) S t
  have h0 (g : ℝ → ℝ → ℝ³) (hg : g ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt (g s) (v g r) S r := by
    simpa only [iteratedDeriv_zero] using (curve_time_jets (H r hr) hg s 0 (by decide)).1
  have h1 (g : ℝ → ℝ → ℝ³) (hg : g ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      HasDerivWithinAt (v g) (z g) S t ∧ ‖z g‖ ≤ K := by
    have h := curve_time_jets Ht hg s 0 (by decide)
    exact ⟨by simpa only [v,z,iteratedDeriv_zero] using h.2.1,
      by simpa only [v,z,iteratedDeriv_zero] using h.2.2.2.2⟩
  have heq (r : ℝ) (hr : r ∈ S) : f r = B.ε⁻¹ • v B.γ r + y 0 • v B.e₁ r+y 1 • v B.e₂ r := by
    have hh := ((((h0 B.γ (by simp) r hr).const_smul B.ε⁻¹).add
      ((h0 B.e₁ (by simp) r hr).const_smul (y 0))).add ((h0 B.e₂ (by simp) r hr).const_smul (y 1)))
    have heq' : HasDerivWithinAt (fun r ↦ B.point r s y)
        (B.ε⁻¹ • v B.γ r + y 0 • v B.e₁ r+y 1 • v B.e₂ r) S r := by
      change HasDerivWithinAt (fun r ↦ B.ε⁻¹ • B.γ s r + y 0 • B.e₁ s r+y 1 • B.e₂ s r)
        (B.ε⁻¹ • v B.γ r + y 0 • v B.e₁ r+y 1 • v B.e₂ r) S r
      exact hh
    exact (((H r hr).material r hr s y hy).1.derivWithin (hU r hr)).symm.trans (heq'.derivWithin (hU r hr))
  have hJ := (((h1 B.γ (by simp)).1.const_smul B.ε⁻¹).add
    ((h1 B.e₁ (by simp)).1.const_smul (y 0))).add ((h1 B.e₂ (by simp)).1.const_smul (y 1))
  refine ⟨_,hJ.congr heq (heq t ht),?_⟩
  have hY (i : Fin 2) : |y i| ≤ 4/B.ε :=
    (EuclideanSpace.abs_apply_le_norm y i).trans ((le_div_iff₀ he).mpr (by
      have h := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).1
      linarith only [h]))
  refine ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr he.le)]
  have hA := mul_le_mul_of_nonneg_left (h1 B.γ (by simp)).2 (inv_nonneg.mpr he.le)
  have hB (i : Fin 2) (g : ℝ → ℝ → ℝ³) (hg : g ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
    mul_le_mul (hY i) (h1 g hg).2 (norm_nonneg _) (by positivity)
  exact (add_le_add (add_le_add hA (hB 0 B.e₁ (by simp))) (hB 1 B.e₂ (by simp))).trans_eq (by ring)

theorem tangent_time_le {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) :
    ∃ z, HasDerivWithinAt (fun r ↦ B.tangent r s) z (Icc 0 B.T) t ∧ ‖z‖ ≤ K^2+K^4 := by
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  let g := speed B.γ
  let c (r : ℝ) := iteratedDeriv 1 (B.γ · r) s
  have hg := speed_time_jets H ht
  have hcg := curve_time_jets Ht (f := B.γ) (by simp) s 1 (by decide)
  have hgp := gram_speed_pos Ht
  have hInv : (g t)⁻¹ ≤ K := by
    have h := inv_anti₀ (inv_pos.mpr hK) Ht.speed_mem.1
    rwa [inv_inv] at h
  have he (r : ℝ) (hr : r ∈ Icc 0 B.T) : B.tangent r s = (g r)⁻¹ • c r := by
    have hε := (H r hr).scales.2.2.2.1
    have hg₀ := gram_speed_pos (H r hr)
    unfold FilamentData.tangent framedTangent
    change (g r/B.ε)⁻¹ • deriv (B.curve r) s = _
    have hD : deriv (B.curve r) s = B.ε⁻¹ • c r := by
      have h := (H r hr).frameSmooth B.γ (by simp)
      have hc : ContDiff ℝ ∞ (B.γ · r) := contDiffOn_univ.mp
        (h.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu ↦ ⟨hu,hr⟩))
      change deriv (B.ε⁻¹ • (B.γ · r)) s = B.ε⁻¹ • c r
      simp only [c,iteratedDeriv_one]
      exact ((hc.differentiable (by simp) s).hasDerivAt.const_smul B.ε⁻¹).deriv
    rw [hD,smul_smul,inv_div,div_eq_mul_inv]
    congr 1
    exact (by field_simp [hε.ne',hg₀.ne'])
  have hX := (hg.1.inv hgp.ne').smul hcg.1
  refine ⟨_,hX.congr he (he t ht),?_⟩
  have hA : ‖(g t)⁻¹ • derivWithin c (Icc 0 B.T) t‖ ≤ K^2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hgp.le)]
    exact (mul_le_mul hInv hcg.2.2.2.1 (norm_nonneg _) hK.le).trans_eq (by ring)
  have hB (a : ℝ) (ha : |a| ≤ K) : |-a/(g t)^2| ≤ K^3 := by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg (g t)),div_eq_mul_inv,← inv_pow]
    exact (mul_le_mul ha (pow_le_pow_left₀ (inv_nonneg.mpr hgp.le) hInv 2)
      (sq_nonneg _) hK.le).trans_eq (by ring)
  have hC : ‖(-derivWithin g (Icc 0 B.T) t/(g t)^2) • c t‖ ≤ K^4 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hB _ hg.2.2.1) hcg.2.2.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_add_le ..).trans (add_le_add hA hC)

end GPFilament.LiftRate

end
