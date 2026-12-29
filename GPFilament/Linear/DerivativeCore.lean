/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeAlgebra
public import GPFilament.Linear.DerivativeJets
public import GPFilament.Linear.DerivativeTube

/-! # The untransformed coefficient derivative on the core -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Derivative

open Regional Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

abbrev rawRate (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) := rateDensity B.c B.T B.V B.Y B.θ t h

abbrev rateStrain (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) :=
  strainEnergy (fderiv ℝ (B.Y · t) x) (fderiv ℝ h x)

def rawMajorant (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  (1-aSpace B t x)*(2*|rateStrain B t h x| + 16*B.ε^(7/8:ℝ)*(‖fderiv ℝ h x‖^2+‖h x‖^2))

theorem rawMajorant_continuous (H : IsStaticBackground w K B t) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    Continuous (rawMajorant B t h) := by
  have hy := (Moving.smooth_velocity H.data (time_mem H)).continuous_fderiv (by simp)
  have hd := hh.continuous_fderiv (by simp)
  have hS : Continuous (rateStrain B t h) := by
    unfold rateStrain strainEnergy
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).continuous.comp (hy.clm_apply continuous_const))).mul
        ((hd.clm_apply continuous_const).inner (hd.clm_apply continuous_const))
  unfold rawMajorant
  exact (continuous_const.sub (aSpace_smooth H).continuous).mul
    ((continuous_const.mul hS.abs).add (continuous_const.mul ((hd.norm.pow 2).add (hh.continuous.norm.pow 2))))

theorem rawMajorant_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (x : ℝ³) :
    0 ≤ rawMajorant B t h x := by
  unfold rawMajorant
  exact mul_nonneg (sub_nonneg.mpr (cut_mem B _).2) (by positivity [(scales H).2.1])

theorem core_modulus_upper (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hδ : B.ε^(7/8:ℝ) ≤ 1) {x : ℝ³} (hx : B.dist t x ≤ 2*B.r₁) : ‖V B t x‖ ≤ 2 := by
  have hrr : B.dist t x < radius B := by rw [(scales H).2.2.2.2.1]; linarith [hx,(scales H).2.2.1,(scales H).2.2.2.2.2]
  obtain ⟨s,_,y,hy,rfl⟩ := exists_coords H hrr
  have hy₂ : ‖y‖ ≤ 2*B.r₁ := (dist_point H s hy).symm.le.trans hx
  rw [norm_V_point H s hy]
  have h₁ := (H.core s y (mem_closedBall_zero_iff.mpr hy₂)).1.trans hδ
  have hW : ‖GLSolvability.vortex w y‖ ≤ 1 := by
    rw [show ‖GLSolvability.vortex w y‖ = w ‖y‖ from hw.norm_vortex y]
    by_cases h : y = 0
    · simp [h,hw.apply_zero]
    · exact (hw.lt_one (norm_pos_iff.mpr h)).le
  calc
    _ = ‖(B.v s y t-GLSolvability.vortex w y)+GLSolvability.vortex w y‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add h₁ hW).trans (by norm_num))

set_option maxHeartbeats 1000000 in
theorem raw_core_point (H : IsRateBackground w K B t) (hw : IsVortexProfile w)
    (hδ : B.ε^(7/8:ℝ) ≤ 1) (h : ℝ³ → ℂ) (x : ℝ³) :
    |(1-aSpace B t x)*rawRate B t h x| ≤ rawMajorant B t h x := by
  have Hs := H.toIsStaticBackground
  let δ := B.ε^(7/8:ℝ)
  let A := fderiv ℝ h x
  let z := h x
  have hδ₀ : 0 ≤ δ := Real.rpow_nonneg (scales Hs).2.1.le _
  have hcut : 0 ≤ 1-aSpace B t x := sub_nonneg.mpr (cut_mem B _).2
  unfold rawMajorant
  rw [abs_mul,abs_of_nonneg hcut]
  by_cases hx : B.dist t x ≤ 2*B.r₁
  · apply mul_le_mul_of_nonneg_left _ hcut
    obtain ⟨hdiv,htheta,hDef,hgr,hY⟩ := H.coreRate x hx
    have hV := core_modulus_upper Hs hw hδ hx
    have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
    let divTerm := ∑ i, fderiv ℝ (fieldDivergence (B.Y · t)) x (e i)* ⟪z,A (e i)⟫_ℝ
    let massTerm := (B.c*derivWithin (B.θ x) (Icc 0 B.T) t+
      2* ⟪V B t x,backgroundDefect B.T B.V B.Y B.θ x t⟫_ℝ)*‖z‖^2
    let gaugeTerm := ∑ i, fderiv ℝ (B.θ · t) x (e i)* ⟪Complex.I*z,A (e i)⟫_ℝ
    let velTerm := B.c* ⟪Complex.I*z,A (derivWithin (B.Y x) (Icc 0 B.T) t)⟫_ℝ
    let defectTerm := ⟪V B t x,z⟫_ℝ * ⟪backgroundDefect B.T B.V B.Y B.θ x t,z⟫_ℝ
    have hd : |divTerm| ≤ δ*‖A‖*‖z‖ := (abs_linear_sum _ A z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)) (norm_nonneg _))
    have hg : |gaugeTerm| ≤ δ*‖A‖*‖z‖ := by
      refine (abs_linear_sum _ A (Complex.I*z)).trans ?_
      rw [norm_mul,Complex.norm_I,one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgr (norm_nonneg _)) (norm_nonneg _)
    have hb : |velTerm| ≤ δ*‖A‖*‖z‖ := by
      unfold velTerm
      rw [abs_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))) hc).trans ?_
      rw [norm_mul,Complex.norm_I,one_mul]
      have h := mul_le_mul_of_nonneg_right hY (show 0 ≤ ‖A‖*‖z‖ by positivity)
      nlinarith only [h]
    have hvd : |⟪V B t x,backgroundDefect B.T B.V B.Y B.θ x t⟫_ℝ| ≤ 2*δ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hV hDef (norm_nonneg _) (by norm_num))
    have hm : |massTerm| ≤ 5*δ*‖z‖^2 := by
      unfold massTerm
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [htheta,hvd]
    have he : |defectTerm| ≤ 2*δ*‖z‖^2 := by
      unfold defectTerm
      rw [abs_mul]
      exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hDef (norm_nonneg _)))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    change |-2*rateStrain B t h x-divTerm+massTerm+(2*gaugeTerm-velTerm)+4*defectTerm| ≤ _
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) (abs_sub _ _))) le_rfl)).trans ?_
    simp only [abs_mul,show |(-2:ℝ)| = 2 by norm_num,show |(2:ℝ)| = 2 by norm_num,
      show |(4:ℝ)| = 4 by norm_num]
    have hd' := mul_nonneg hδ₀ (sq_nonneg (‖A‖-‖z‖))
    nlinarith only [hd,hg,hb,hm,he,hd',mul_nonneg hδ₀ (sq_nonneg ‖A‖),mul_nonneg hδ₀ (sq_nonneg ‖z‖)]
  · rw [show aSpace B t x = 1 from cut_one Hs (le_of_not_ge hx),sub_self,zero_mul,zero_mul]

set_option maxHeartbeats 1000000 in
theorem raw_core_bound (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsRateBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      B.ε^(3/4:ℝ)*headDiscMass B t w h ≤ energy B t w h →
      |∫ x, (1-aSpace B t x)*rawRate B t h x| ≤ C*energy B t w h := by
  obtain ⟨G,hG,hCore⟩ := core_jet_control hw K
  obtain ⟨D,hD,hTube⟩ := tube_control hw K
  let C := G+1+D*(2*|K| +1450)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B t H he hpow hsmall h hh hi hMass
  let Hs := H.toIsStaticBackground
  let δ := B.ε^(7/8:ℝ)
  let E := energy B t w h
  let M := headDiscMass B t w h
  let U := tubeSet B t
  let f := rawMajorant B t h
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales Hs).2.1.le _
  have hδ₁ : δ ≤ 1 := hpow.trans (he.trans (by norm_num))
  have hCG : G ≤ C := le_add_of_nonneg_right (by positivity : 0 ≤ D*(2*|K| +1450)) |>.trans'
    (le_add_of_nonneg_right zero_le_one)
  have hsmall' : G*δ ≤ 1 := (mul_le_mul_of_nonneg_right hCG hδ).trans hsmall
  have hU : MeasurableSet U := tubeSet_measurable
  have hRR : B.R ≤ radius B := by rw [(scales Hs).2.2.2.2.1]; linarith [(scales Hs).2.2.2.1]
  have hLoc : (∫ x in U, f x) ≤ D*((2*|K| +50+700*δ)*E+(700*δ)*M) := by
    have hExact : ∀ s y, ‖y‖ < B.R → f (B.point t s y) ≤ (2*|K| +50)*tangentialDensity B t h s y +
        (700*δ)*coreErrorDensity B (B.reduced t w h s) y := by
      intro s y hy
      let x := B.point t s y
      let z := B.reduced t w h s
      let A := fderiv ℝ h x
      let b := B.cut ‖y‖
      let S := ‖A (B.tangent t s)‖^2
      let N := ‖A (B.e₁ s t)‖^2+‖A (B.e₂ s t)‖^2
      let J := planarGradSq z y
      have hy' := hy.trans_le hRR
      have hdist : B.dist t x = ‖y‖ := dist_point Hs s hy'
      have hb₀ : 0 ≤ b := (cut_mem B _).1
      have hb₁ : 0 ≤ 1-b := sub_nonneg.mpr (cut_mem B _).2
      have hT : (1-b)*S ≤ tangentialDensity B t h s y := le_add_of_nonneg_right (mul_nonneg hb₀ (by positivity))
      change (1-aSpace B t x)*(2*|rateStrain B t h x| + 16*δ*(‖A‖^2+‖h x‖^2)) ≤ _
      rw [aSpace,hdist]
      by_cases hyr : ‖y‖ ≤ 2*B.r₁
      · have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hN : 0 ≤ N := by dsimp [N]; positivity
        obtain ⟨hM,hN'⟩ := hCore Hs he hsmall' hh.1 s hyr
        have hm : ‖h x‖^2 ≤ 4*‖z y‖^2 := (pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq (by ring)
        have hs := strainEnergy_bound (fderiv ℝ (B.Y · t) x) A (B.tangent t s)
          (H.coreStrain s y (mem_closedBall_zero_iff.mpr hyr))
        rw [frame_norm_sq Hs s A] at hs
        have hf : ‖A‖^2 ≤ 3*(S+N) := norm_sq_le_frame Hs s A
        have hBound : 2*|rateStrain B t h x|+16*δ*(‖A‖^2+‖h x‖^2) ≤
            (2*|K| +50)*S+650*δ*J+664*δ*‖z y‖^2 := by
          change N ≤ 13*J+12*‖z y‖^2 at hN'
          change |rateStrain B t h x| ≤ K*S+δ*(S+N) at hs
          nlinarith only [hs,mul_le_mul_of_nonneg_left hf hδ,mul_le_mul_of_nonneg_left hm hδ,
            mul_le_mul_of_nonneg_left hN' hδ,mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg ‖A (B.tangent t s)‖),
              mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg ‖A (B.tangent t s)‖)]
        unfold coreErrorDensity
        rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hyr)]
        have hb : 1-b ≤ 1 := by linarith
        have h₁ := mul_le_mul_of_nonneg_left hBound hb₁
        have h₂ := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*|K| +50 by positivity)
        have h₃ := mul_le_of_le_one_left (show 0 ≤ δ*‖z y‖^2 by positivity) hb
        change _ ≤ (2*|K| +50)*tangentialDensity B t h s y+700*δ*((1-b)*J+‖z y‖^2)
        nlinarith only [h₁,h₂,h₃,mul_nonneg hδ (mul_nonneg hb₁ hJ),mul_nonneg hδ (sq_nonneg ‖z y‖)]
      · rw [cut_one Hs (le_of_not_ge hyr),sub_self,zero_mul]
        exact add_nonneg (mul_nonneg (by positivity) (le_trans (mul_nonneg hb₁ (sq_nonneg _)) hT))
          (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hb₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)))
    have h := hTube Hs he hh hi (rawMajorant_continuous Hs hh.1) (rawMajorant_nonneg Hs h)
      (p := 2*|K| +50) (q := 700*δ) (r := 0) (m := 0) (by positivity) (by positivity) le_rfl le_rfl
      (fun s y hy ↦ by simpa only [zero_mul,add_zero] using hExact s y hy)
    simpa only [add_zero] using h
  have hOff : ∀ x ∉ U, f x = 0 := by
    intro x hx
    have hx' : B.R ≤ B.dist t x := le_of_not_gt hx
    have hx₂ : 2*B.r₁ ≤ B.dist t x := (by linarith [(scales Hs).2.2.1,(scales Hs).2.2.2.2.2] : 2*B.r₁ ≤ B.R).trans hx'
    unfold f rawMajorant aSpace
    rw [cut_one Hs hx₂,sub_self,zero_mul]
  have hEq : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hOff x hx]
  have hf : Integrable f := by
    rw [← hEq]
    exact (integrable_indicator_iff hU).2 (integrableOn_tube_of_continuous Hs.tube hRR (rawMajorant_continuous Hs hh.1))
  have h1 := (abs_integral_le_integral_abs (f := fun x ↦ (1-aSpace B t x)*rawRate B t h x)).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hf (.of_forall (raw_core_point H hw hδ₁ h)))
  change _ ≤ C*E
  refine h1.trans ?_
  rw [← hEq,integral_indicator hU]
  have hδM := (mul_le_mul_of_nonneg_right hpow (headDiscMass_nonneg Hs h)).trans hMass
  have hE := energy_nonneg Hs h
  refine hLoc.trans ?_
  dsimp only [C]
  nlinarith only [mul_le_mul_of_nonneg_left hδM (show 0 ≤ 700*D by positivity),
    mul_le_mul_of_nonneg_right hδ₁ (show 0 ≤ D*E by positivity),mul_nonneg hG.le hE,hE]

end GPFilament.Derivative

end
