/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundPhysical
public import GPFilament.Linear.LiftBackgroundTubeJets
public import GPFilament.Linear.LiftBackgroundProfile
public import GPFilament.Linear.LiftBackgroundEnvelopes
public import GPFilament.Linear.LiftBackgroundLogModulus

/-! # Physical-coordinate logarithmic amplitude jets in the cutoff annulus -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def physicalLogModulus (B : FilamentData) (p : ℝ³ × ℝ) : ℝ :=
  logModulus B (B.ε⁻¹ • p.1) p.2

set_option maxHeartbeats 600000 in
private theorem physical_mu_jet {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (P : ℕ) :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → 0 < B.T → 0 < B.ε → B.ε ≤ 1 → B.ε*K ≤ 4*d →
      (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) →
      let D := {z : ℝ² | 4*d < ‖z‖ ∧ ‖z‖ < 8*d}
      JetBound 2 ((univ ×ˢ D) ×ˢ Icc 0 B.T) (fun p ↦ (μ p.1.1 (B.ε⁻¹ • p.1.2) p.2).re) C := by
  let M := modulusConstant K P d
  let C := M * max 1 (4*d)⁻¹ ^ 2
  have hM : 0 ≤ M := (modulus_constant_pos hK hd P).le
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨‖Complex.reCLM‖*(16*C),by positivity,?_⟩
  intro w B μ hBd hT he he₁ he₄ h D
  let V : Set (Q × ℝ) := (univ ×ˢ D) ×ˢ Icc 0 B.T
  let U := {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_univ.prod hD.uniqueDiffOn).prod (uniqueDiffOn_Icc hT)
  have ht₀ : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,hT.le⟩
  have hNr (z : ℝ²) : ‖B.ε⁻¹ • z‖ = ‖z‖/B.ε := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),div_eq_inv_mul]
  have hy (z : ℝ²) (hz : z ∈ D) :
      B.r₁ ≤ ‖B.ε⁻¹ • z‖ ∧ ‖B.ε⁻¹ • z‖ < 8 * B.d / B.ε := by
    rw [hNr,hBd]
    refine ⟨(le_div_iff₀ he).mpr ?_,div_lt_div_of_pos_right hz.2 he⟩
    exact ((mul_le_mul_of_nonneg_right (h 0 ht₀).scales.2.2.1 he.le).trans (by
      rw [mul_comm]; exact he₄)).trans hz.1.le
  have hMap (z : ℝ²) (hz : z ∈ D) : B.ε⁻¹ • z ∈ U :=
    ⟨(by linarith only [(h 0 ht₀).scales.2.1,(hy z hz).1]),(hy z hz).2⟩
  have hBase := (h 0 ht₀).tubeSmooth.2.2
  have hFull : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ μ p.1.1 (B.ε⁻¹ • p.1.2) p.2) V :=
    hBase.comp
      (show ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ ((p.1.1,B.ε⁻¹ • p.1.2),p.2)) V by fun_prop)
      (fun p hp ↦ ⟨⟨hp.1.1,hMap p.1.2 hp.1.2⟩,hp.2⟩)
  have hBound (i k q : ℕ) (hi : i ≤ 2) (hik : i+k ≤ 3) (hq : q ≤ 2)
      (s : ℝ) (z : ℝ²) (t : ℝ) (hz : z ∈ D) (ht : t ∈ Icc 0 B.T) :
      ‖tubeJet B.T (fun s z t ↦ μ s (B.ε⁻¹ • z) t) i k q s z t‖ ≤ C := by
    let r := ‖B.ε⁻¹ • z‖
    have hr := zero_lt_one.trans_le ((h t ht).scales.2.1.trans (hy z hz).1)
    rw [tubeJet_dilate hT ht hU hBase (hMap z hz),norm_smul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr he.le) i)]
    have H := modulus_simple (h t ht) he₁ hik hq s (B.ε⁻¹ • z) (hy z hz).1 (hy z hz).2
    have hE : (if q ≤ 1 then B.ε else B.ε ^ (1/8 : ℝ)) ≤ 1 := by
      split_ifs
      · exact he₁
      · exact Real.rpow_le_one he.le he₁ (by norm_num)
    have hP : ‖z‖⁻¹ ≤ max 1 (4*d)⁻¹ := (inv_anti₀ (by positivity) hz.1.le).trans (le_max_right _ _)
    have hEq : B.ε⁻¹ ^ i * (M/r^i) = M*‖z‖⁻¹^i := by
      have hEz : B.ε*r = ‖z‖ := by
        dsimp only [r]
        rw [hNr,mul_comm,div_mul_cancel₀ _ he.ne']
      rw [div_eq_mul_inv,← mul_assoc,mul_comm (B.ε⁻¹^i) M,mul_assoc,← inv_pow,← mul_pow,← mul_inv,hEz]
    rw [hBd] at H
    exact (mul_le_mul_of_nonneg_left (H.trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM hE) (by positivity)))
      (by positivity)).trans (by
        rw [hEq]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hP _).trans
            (pow_le_pow_right₀ (le_max_left _ _) hi)) hM)
  exact (tube_pair_bound hT hC hD hFull hBound).clm Complex.reCLM hV

theorem physical_log_modulus_jets {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (P : ℕ)
    {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → 0 < B.T → 0 < B.ε → B.ε ≤ 1 → B.ε*K ≤ 4*d →
      (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T → ∀ {x : ℝ³}, 4*d < B.ε*B.dist t x →
      B.ε*B.dist t x < 8*d → ∀ i ≤ 2,
        ‖iteratedFDerivWithin ℝ i (physicalLogModulus B) (Slab B.T) (B.ε • x,t)‖ ≤ C := by
  obtain ⟨J,hJ,hTransfer⟩ := physical_transfer hK hd (E := ℝ)
  obtain ⟨A,hA,hMu⟩ := physical_mu_jet (zero_le_one.trans hK) hd P
  obtain ⟨R,hR,hProfile⟩ := profile_radial_jet hw hd
  refine ⟨J*(A+R),by positivity,?_⟩
  intro B μ hBd hT he he₁ he₄ h t ht x hx₁ hx₂ i hi
  let D := {z : ℝ² | 4*d < ‖z‖ ∧ ‖z‖ < 8*d}
  let U : Set (Q × ℝ) := (univ ×ˢ D) ×ˢ Icc 0 B.T
  let F (p : Q × ℝ) := (μ p.1.1 (B.ε⁻¹ • p.1.2) p.2).re + Real.log (w (B.ε⁻¹ * ‖p.1.2‖))
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD' : D ⊆ ball 0 (8*d) := fun _ hz ↦ mem_ball_zero_iff.mpr hz.2
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_univ.prod hD.uniqueDiffOn).prod (uniqueDiffOn_Icc hT)
  have he' : B.ε ≤ 4*d := (le_mul_of_one_le_right he.le hK).trans he₄
  let L : Q × ℝ →L[ℝ] ℝ² :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ²).comp (ContinuousLinearMap.fst ℝ Q ℝ)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p ↦ by
    rw [one_mul]
    exact (norm_snd_le p.1).trans (norm_fst_le p)
  have hR' := (hProfile he he₁ he').affine L.toContinuousAffineMap hD.uniqueDiffOn hU
    (fun p hp ↦ hp.1.2) hL
  have hF : JetBound 2 U F (A+R) := (hMu hBd hT he he₁ he₄ h).add hR' hU
  have hPoint (p : Q × ℝ) :
      B.ε⁻¹ • (physicalChart B p).1 = B.point p.2 p.1.1 (B.ε⁻¹ • p.1.2) := by
    have H := GaugeField.point_scale B he p.2 p.1.1 (B.ε⁻¹ • p.1.2)
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul] at H
    change B.ε⁻¹ • GaugeField.point B p.2 p.1.1 p.1.2 = _
    rw [H,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hy (p : Q × ℝ) (hp : p ∈ U) :
      B.r₁ / 2 < ‖B.ε⁻¹ • p.1.2‖ ∧ ‖B.ε⁻¹ • p.1.2‖ < 8*B.d/B.ε := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul,hBd]
    exact ⟨(lt_div_iff₀ he).mpr (by
      have hh := mul_le_mul_of_nonneg_right (h p.2 hp.2).scales.2.2.1 he.le
      have hh' : B.r₁ / 2 * B.ε ≤ B.r₁ * B.ε :=
        mul_le_mul_of_nonneg_right (by linarith only [(h p.2 hp.2).scales.2.1]) he.le
      linarith only [hh,hh',he₄,hp.1.2.1]),div_lt_div_of_pos_right hp.1.2.2 he⟩
  have hEq : EqOn (physicalLogModulus B ∘ physicalChart B) F U := by
    intro p hp
    change logModulus B (B.ε⁻¹ • (physicalChart B p).1) p.2 = _
    rw [hPoint,logModulus_at hw (h p.2 hp.2) (hy p hp).1 (hy p hp).2,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
    exact add_comm _ _
  have hG (p : Q × ℝ) (hp : p ∈ U) :
      ContDiffWithinAt ℝ ∞ (physicalLogModulus B) (Slab B.T) (physicalChart B p) := by
    let A (q : ℝ³ × ℝ) := (B.ε⁻¹ • q.1,q.2)
    have heq : A (physicalChart B p) =
      (B.point p.2 p.1.1 (B.ε⁻¹ • p.1.2),p.2) := Prod.ext (hPoint p) rfl
    have hb := h p.2 hp.2
    have H := logModulus_smooth_at hp.2 hb.fieldSmooth
      (nonzero_at_point hw hb p.1.1 (hy p hp).1 (hy p hp).2)
    rw [← heq] at H
    exact H.comp (physicalChart B p) (by fun_prop) (fun _ hq ↦ ⟨mem_univ _,hq.2⟩)
  have hdist : GaugeField.dist B t (B.ε • x) < 8 * B.d := by
    rwa [GaugeField.dist_scale B he,hBd]
  obtain ⟨p,hp,hz,hPoint'⟩ := GaugeField.point_exists (h t ht).toIsMovingTube ht hdist
  have hp' : p.2 ∈ D := by
    have H := GaugeField.point_in_tube (h t ht).toIsMovingTube ht p.1 hz
    rw [hPoint',GaugeField.dist_scale B he] at H
    exact ⟨hx₁.trans_eq H,H.symm.trans_lt hx₂⟩
  have H := hTransfer hBd h hT hD hD' hF hEq hG (p,t) ⟨⟨mem_univ _,hp'⟩,ht⟩ i hi
  rwa [show physicalChart B (p,t) = (B.ε • x,t) from Prod.ext hPoint' rfl] at H

end GPFilament.LiftBackground
