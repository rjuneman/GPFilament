/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterialSpatial
import GPFilament.Linear.TerminalTubeTimeOps

/-! # The second spatial derivative of the material logarithmic derivative -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem materialLog_hessian {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (P : ℕ) :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      IsVortexProfile w → B.d = d → B.ε ≤ 1 → 0 < B.T →
      (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T → IsGaugeBackground K B t →
        ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ < 5*B.d/B.ε →
          ‖iteratedFDeriv ℝ 2 (materialLog B · t) (B.point t s y)‖ ≤ C*B.ε := by
  obtain ⟨J,hJ,hTransfer⟩ := physical_transfer_at hK hd (E := ℂ)
  let M := modulusConstant K P d
  have hM : 0 < M := modulus_constant_pos (zero_le_one.trans hK) hd P
  refine ⟨4*J*M,by positivity,?_⟩
  intro w B μ hw hBd he₁ hT h t ht hg s y hr hy
  have hb := h t ht
  have he := hb.positive.2.2.1
  let e := B.ε
  let I := Icc 0 B.T
  let D := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/e}
  let U := (fun z : ℝ² ↦ e⁻¹ • z) ⁻¹' {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 5*B.d/e}
  let F (u : ℝ) (z : ℝ²) := derivWithin (μ u (e⁻¹ • z)) I t
  let G (x : ℝ³) := materialLog B (e⁻¹ • x) t
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU : IsOpen U := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).preimage (continuous_id.const_smul e⁻¹)
  have hR : 5*B.d/e < 8*B.d/e := div_lt_div_of_pos_right (by linarith) he
  have hSub : U ⊆ ball 0 (8*d) := by
    intro z hz
    have H := (show ‖e⁻¹ • z‖ < 5*B.d/e from hz.2)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul,
      div_lt_div_iff_of_pos_right he] at H
    exact mem_ball_zero_iff.mpr (by linarith only [H,hBd,hd])
  have hr' : B.r₁/2 < ‖y‖ := by linarith only [hr,hb.scales.2.1]
  have hsy : e • y ∈ U := by
    change B.r₁/2 < ‖e⁻¹ • (e • y)‖ ∧ ‖e⁻¹ • (e • y)‖ < _
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    exact ⟨hr',hy⟩
  have hFy := tube_space_smooth (f := fun s z τ ↦ derivWithin (μ s z) I τ) ht
    (tube_time_jet_smooth hT hD hb.tubeSmooth.2.2)
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ U) := hFy.comp
    (contDiff_fst.prodMk (contDiff_snd.const_smul e⁻¹)).contDiffOn
    (fun p hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans hR⟩)
  have hP (z : ℝ²) (u : ℝ) :
      e⁻¹ • GaugeField.point B t u z = B.point t u (e⁻¹ • z) := by
    have H := GaugeField.point_scale B he t u (e⁻¹ • z)
    change GaugeField.point B t u (e • (e⁻¹ • z)) = e • B.point t u (e⁻¹ • z) at H
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul] at H
    rw [H,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hEq : EqOn (G ∘ uncurry (GaugeField.point B t)) (uncurry F) (univ ×ˢ U) := by
    intro p hp
    change materialLog B (e⁻¹ • GaugeField.point B t p.1 p.2) t = _
    rw [hP]
    exact materialLog_at (s := p.1) hw hb hg hp.2.1 hp.2.2
  have hG (p : Q) (hp : p ∈ univ ×ˢ U) :
      ContDiffAt ℝ ∞ G (GaugeField.point B t p.1 p.2) := by
    have H := spatial_slice_at ht (materialLog_smooth_at hg hT hb.fieldSmooth ht
      (nonzero_at_point hw hb p.1 hp.2.1 (hp.2.2.trans hR)))
    rw [← hP p.2 p.1] at H
    exact H.comp _ (contDiff_id.const_smul e⁻¹).contDiffAt
  have hMixed (i k : ℕ) (hik : i+k ≤ 2) :
      ‖iteratedDeriv k (fun u ↦ iteratedFDeriv ℝ i (F u) (e • y)) s‖ ≤ M/e := by
    have H := tubeJet_dilate (s := s) hT ht hD hb.tubeSmooth.2.2
      (a := e⁻¹) (y := e • y) (by
        rw [smul_smul,show e⁻¹*e = 1 from inv_mul_cancel₀ he.ne',one_smul]
        exact ⟨hr',hy.trans hR⟩ : e⁻¹ • (e • y) ∈ D) i k 1
    have hTime := TerminalTube.time_spatial_jet (f := fun p z ↦ μ p.1 (e⁻¹ • z) p.2)
      (s := s) hT ht hU
      (tube_reorder (f := fun s z t ↦ μ s (e⁻¹ • z) t) (hb.tubeSmooth.2.2.comp
        (show ContDiff ℝ ∞ (fun p : Q × ℝ ↦ ((p.1.1,e⁻¹ • p.1.2),p.2)) by fun_prop).contDiffOn
        (fun _ hp ↦ ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.trans hR⟩,hp.2⟩))) hsy i k
    change tubeJet B.T (fun u z v ↦ μ u (e⁻¹ • z) v) i k 1 s (e • y) t = _ at H
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul] at H
    change _ = iteratedDeriv k (fun u ↦ iteratedFDeriv ℝ i (F u) (e • y)) s at hTime
    have H'' := modulus_simple hb he₁ (i := i) (k := k) (q := 1) (by omega) (by decide) s y hr (hy.trans hR)
    simp only [Nat.le_refl,ite_true,hBd] at H''
    have H₀ : ‖tubeJet B.T μ i k 1 s y t‖ ≤ M*e :=
      H''.trans (div_le_self (by positivity) (one_le_pow₀ (hb.scales.2.1.trans hr)))
    have hEval : ‖iteratedDeriv k (fun u ↦ iteratedFDeriv ℝ i (F u) (e • y)) s‖ ≤
        e⁻¹ ^ i * (M*e) := by
      rw [← hTime, ← iteratedDerivWithin_one]
      change ‖tubeJet B.T (fun u z v ↦ μ u (e⁻¹ • z) v) i k 1 s (e • y) t‖ ≤ _
      rw [H, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr he.le) i)]
      exact mul_le_mul_of_nonneg_left H₀ (by positivity)
    have heInv : 1 ≤ e⁻¹ := (one_le_inv₀ he).mpr he₁
    exact hEval.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ heInv (by omega : i ≤ 2))
      (by positivity)).trans_eq (by field_simp))
  have hN := hTransfer hBd h hT ht (isOpen_univ.prod hU) (prod_mono_right hSub)
    (show 0 < 4*M/e by positivity) hF hEq hG (s,e • y) ⟨mem_univ _,hsy⟩
    (fun n hn ↦ (spatial_pair_at (div_nonneg hM.le he.le) hU hF s hsy hMixed n hn).trans_eq
      (by ring)) 2 (by decide)
  rw [GaugeField.point_scale B he] at hN
  have hG' := hG (s,e • y) ⟨mem_univ _,hsy⟩
  rw [GaugeField.point_scale B he] at hG'
  have H := spatial_dilate_at he.le hG' 2
  have hEq' : (fun x ↦ G (B.ε • x)) = (materialLog B · t) := by
    funext x
    dsimp only [G,e]
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  rw [hEq'] at H
  rw [H]
  exact ((mul_le_mul_of_nonneg_left hN (sq_nonneg e))).trans_eq (by field_simp; ring)

end GPFilament.LiftBackground
