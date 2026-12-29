/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeAlgebra
public import GPFilament.Linear.DerivativeTube
public import GPFilament.Linear.RegionalFlux
import GPFilament.Linear.RegionalExteriorForm

/-! # The cutoff terms in the coefficient derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Derivative

open Regional Moving PhaseForm DiscPhase Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def flux (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ((∑ i, ∑ j, (fderiv ℝ (B.Y · t) x (e i) j + fderiv ℝ (B.Y · t) x (e j) i) *
      fderiv ℝ (aSpace B t) x (e i) * modulusSlope (V B t) x (e j)) -
    ∑ i, fderiv ℝ (aSpace B t) x (e i) * fderiv ℝ
      (fun z ↦ densityMotion B.T B.V B.Y B.θ z t - fieldDivergence (B.Y · t) z) x (e i) / 2) * ‖h x‖^2
  + ‖V B t x‖^2 * ((ψ B t h x).re * (ψ B t h x).im) *
    ∑ i, fderiv ℝ (aSpace B t) x (e i) * driftRate B.c B.T B.V B.Y B.θ x t (e i)

theorem flux_zero (h : ℝ³ → ℂ) {x : ℝ³} {y : ℝ} (he : aSpace B t =ᶠ[𝓝 x] fun _ ↦ y) :
    flux B t h x = 0 := by
  simp [flux,he.fderiv_eq]

theorem tangent_normal_strain (D : ℝ³ →L[ℝ] ℝ³) (u v T : ℝ³) {K δ : ℝ}
    (h : ∀ a, |⟪D a,a⟫_ℝ| ≤ K*⟪a,T⟫_ℝ^2+δ*‖a‖^2) (hu : ⟪u,T⟫_ℝ = 0) :
    |⟪D u,v⟫_ℝ+⟪D v,u⟫_ℝ| ≤ K*⟪v,T⟫_ℝ^2+δ*(‖u‖^2+‖v‖^2) := by
  have hpol : ⟪D (u+v),u+v⟫_ℝ - ⟪D (u-v),u-v⟫_ℝ =
      2*(⟪D u,v⟫_ℝ+⟪D v,u⟫_ℝ) := by
    simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
    ring
  have hs : ‖u+v‖^2+‖u-v‖^2 = 2*(‖u‖^2+‖v‖^2) := by
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
    ring
  have hh := (abs_sub ⟪D (u+v),u+v⟫_ℝ ⟪D (u-v),u-v⟫_ℝ).trans (add_le_add (h (u+v)) (h (u-v)))
  rw [hpol,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),inner_add_left,inner_sub_left,hu,zero_add,zero_sub,neg_sq] at hh
  nlinarith only [hh,congrArg (δ * ·) hs]

theorem sum_symmetric_strain (D : ℝ³ →L[ℝ] ℝ³) (P Q : ℝ³ →L[ℝ] ℝ) :
    ∑ i, ∑ j, (D (e i) j+D (e j) i)*P (e i)*Q (e j) =
      ⟪D (dual P),dual Q⟫_ℝ+⟪D (dual Q),dual P⟫_ℝ := by
  rw [← strain_contract,← strain_contract]
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i

private theorem densityMotion_smooth_at {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ³} (hx : V x t ≠ 0) :
    ContDiffAt ℝ ∞ (densityMotion T V Y θ · t) x := by
  have hV := smooth_at_time H.field.1 ht
  have hY := smooth_velocity H ht
  have hθ : ContDiff ℝ ∞ (fun x ↦ (θ x t : ℂ)) := smooth_at_time (f := fun x t ↦ (θ x t : ℂ)) H.phase.1 ht
  have hdt : ContDiff ℝ ∞ (dt T V · t) := by
    rw [← funext (time_eq hT H.field.1 ht)]
    exact smooth_at_time (dir_bounded hT H.field (0,1)).1 ht
  have hDef : ContDiff ℝ ∞ (backgroundDefect T V Y θ · t) :=
    (hdt.add ((hV.fderiv_right (m := ∞) (by simp)).clm_apply hY)).sub ((contDiff_const.mul hθ).mul hV)
  have he : (densityMotion T V Y θ · t) = fun x ↦
      2 * (backgroundDefect T V Y θ x t / V x t).re + fieldDivergence (Y · t) x := by
    funext y
    rw [real_div]
    unfold densityMotion
    ring
  rw [he]
  exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp x
    (smooth_divAt hDef.contDiffAt hV.contDiffAt hx))).add (smooth_div hY).contDiffAt

set_option maxHeartbeats 1500000 in
theorem flux_point (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsRateBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) →
      ∀ h x, |flux B t h x| ≤ C*B.ε^(3/4:ℝ)*(headSet B t).indicator (fun z ↦ ‖h z‖^2) x := by
  obtain ⟨A,hA,hCut⟩ := cut_radial_jet_bound
  obtain ⟨a,ha,hA'⟩ := lower_V_off_core hw
  let C := |K| + 9 + 2*A^2+12*A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B t H he hpow h x
  let Hs := H.toIsStaticBackground
  let E := B.ε^(3/4:ℝ)
  let δ := B.ε^(7/8:ℝ)
  have hK := (scales Hs).1
  have hE : 0 ≤ E := Real.rpow_nonneg (scales Hs).2.1.le _
  have hE₁ : E ≤ 1 := he.trans (by norm_num)
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales Hs).2.1.le _
  have hδ₁ : δ ≤ 1 := hpow.trans hE₁
  by_cases hmin : B.r₁ ≤ B.dist t x
  · by_cases hmax : B.dist t x ≤ 2*B.r₁
    · have hRR : B.dist t x < radius B := by
        rw [(scales Hs).2.2.2.2.1]
        linarith [hmax,(scales Hs).2.2.1,(scales Hs).2.2.2.2.2]
      obtain ⟨s,_,y,hy,rfl⟩ := exists_coords Hs hRR
      let x := B.point t s y
      let T := B.tangent t s
      let P := fderiv ℝ (aSpace B t) x
      let Q := slopeCLM (V B t) x (V B t x)
      have hQeq (v : ℝ³) : Q v = modulusSlope (V B t) x v := slopeCLM_apply (V B t) x v (V B t x)
      let D := fderiv ℝ (B.Y · t) x
      let ρ := ‖V B t x‖
      let u := ψ B t h x
      let W := (headSet B t).indicator (fun z ↦ ‖h z‖^2) x
      have hd : B.dist t x = ‖y‖ := dist_point Hs s hy
      have hR₁ : B.r₁ ≤ ‖y‖ := hd ▸ hmin
      have hR₂ : ‖y‖ ≤ 2*B.r₁ := hd ▸ hmax
      have hR₀ : 0 < ‖y‖ := (scales Hs).2.2.1.trans_le hR₁
      have hhead : x ∈ headSet B t := by change B.dist t x < 4*B.r₁; linarith [hmax,(scales Hs).2.2.1]
      have hW : W = ‖h x‖^2 := indicator_of_mem hhead _
      have hV : V B t x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le (hA' Hs he x hmin)).ne'
      obtain ⟨hpT,hp₀,hp₁⟩ := cutSpace_directions Hs s hy hR₀
      have hcoords (i : Fin 2) : |y i / ‖y‖| ≤ 1 := by
        rw [abs_div,abs_of_nonneg (norm_nonneg y),div_le_one hR₀]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hqT : |Q T| ≤ E := by
        rw [hQeq]
        exact H.annulusSlope s y (mem_closedBall_zero_iff.mpr hR₂) hR₁
      have hqN (i : Fin 2) : |Q (normalDirection B t s i)| ≤ 2 := by
        let b := EuclideanSpace.single i (1:ℝ)
        have hb : ‖(b:ℝ²)‖ = 1 := by
          simpa only [b,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
        have hs := Hs.slope s y (mem_ball_zero_iff.mpr hy) hR₁ b
        have heq : b 0 • B.e₁ s t+b 1 • B.e₂ s t = normalDirection B t s i := by
          fin_cases i <;> simp [b,normalDirection,EuclideanSpace.single]
        rw [hb,mul_one,heq] at hs
        have hlog : |logDeriv w ‖y‖| ≤ 1 := by
          rw [logDeriv_apply,abs_of_pos (hw.toGL.logDeriv_pos hR₀)]
          exact (hw.toGL.logDeriv_lt_inv hR₀).le.trans (by
            simpa only [one_div] using inv_le_one_of_one_le₀ (Hs.scales.2.2.2.2.2.1.trans hR₁))
        have hr : |⟪y,b⟫_ℝ / ‖y‖| ≤ 1 := by
          rw [abs_div,abs_of_nonneg (norm_nonneg y),div_le_one hR₀]
          simpa only [hb,mul_one] using abs_real_inner_le_norm y b
        change |modulusSlope (V B t) x (normalDirection B t s i)-logDeriv w ‖y‖*(⟪y,b⟫_ℝ / ‖y‖)| ≤ δ at hs
        rw [← hQeq] at hs
        let k := logDeriv w ‖y‖*(⟪y,b⟫_ℝ / ‖y‖)
        have htri := abs_add_le (Q (normalDirection B t s i)-k) k
        rw [sub_add_cancel] at htri
        have hk : |k| ≤ 1 := by
          dsimp only [k]
          rw [abs_mul]
          exact (mul_le_mul hlog hr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact htri.trans ((add_le_add hs hk).trans (by linarith))
      change P (B.e₁ s t) = deriv B.cut ‖y‖*(y 0/‖y‖) at hp₀
      change P (B.e₂ s t) = deriv B.cut ‖y‖*(y 1/‖y‖) at hp₁
      have hRadial (j : Fin 2) : |deriv B.cut ‖y‖| *|y j/‖y‖| ≤ A :=
        (mul_le_mul (hCut Hs (norm_nonneg y)) (hcoords j) (abs_nonneg _) hA).trans_eq (mul_one A)
      have hpN (j : Fin 2) : |P (normalDirection B t s j)| ≤ A := by
        fin_cases j
        · change |P (B.e₁ s t)| ≤ A
          rw [hp₀,abs_mul]
          exact hRadial 0
        · change |P (B.e₂ s t)| ≤ A
          rw [hp₁,abs_mul]
          exact hRadial 1
      have hnP : ‖dual P‖^2 ≤ 2*A^2 := by
        rw [dual_norm_sq,show (∑ i, (P (e i))^2) = ∑ i, P (e i)*P (e i) from
          Finset.sum_congr rfl fun _ _ ↦ pow_two _]
        rw [frame_pair Hs s P P]
        change P T*P T+(P (normalDirection B t s 0)*P (normalDirection B t s 0)+
          P (normalDirection B t s 1)*P (normalDirection B t s 1)) ≤ _
        have h0 := pow_le_pow_left₀ (abs_nonneg _) (hpN 0) 2
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpN 1) 2
        rw [sq_abs] at h0 h1
        rw [show P T = 0 from hpT]
        nlinarith only [h0,h1]
      have hnQ : ‖dual Q‖^2 ≤ 9 := by
        rw [dual_norm_sq,show (∑ i, (Q (e i))^2) = ∑ i, Q (e i)*Q (e i) from
          Finset.sum_congr rfl fun _ _ ↦ pow_two _]
        rw [frame_pair Hs s Q Q]
        have hT := pow_le_pow_left₀ (abs_nonneg _) (hqT.trans hE₁) 2
        have h0 := pow_le_pow_left₀ (abs_nonneg _) (hqN 0) 2
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hqN 1) 2
        rw [sq_abs] at hT h0 h1
        change Q T*Q T+(Q (normalDirection B t s 0)*Q (normalDirection B t s 0)+
          Q (normalDirection B t s 1)*Q (normalDirection B t s 1)) ≤ _
        nlinarith only [hT,h0,h1]
      have hpNorm : ‖P‖ ≤ 2*A := by
        rw [← dual_norm]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          (hnP.trans (by nlinarith only [sq_nonneg A]))
      let J := ∑ i, ∑ j, (D (e i) j+D (e j) i)*P (e i)*Q (e j)
      have hJ : |J| ≤ (K+2*A^2+9)*E := by
        unfold J
        rw [sum_symmetric_strain]
        refine (tangent_normal_strain D (dual P) (dual Q) T (H.coreStrain s y (mem_closedBall_zero_iff.mpr hR₂))
          ((dual_inner P T).trans hpT)).trans ?_
        rw [dual_inner]
        have hT := pow_le_pow_left₀ (abs_nonneg _) hqT 2
        rw [sq_abs] at hT
        nlinarith only [mul_le_mul_of_nonneg_left hT hK.le,mul_le_of_le_one_left (mul_nonneg hK.le hE) hE₁,
          mul_le_mul_of_nonneg_left (add_le_add hnP hnQ) hδ,
          mul_le_mul_of_nonneg_right hpow (show 0 ≤ 2*A^2+9 by positivity)]
      obtain ⟨hDr,_,_,hDen⟩ := H.annulus x hmin (by linarith [hmax,(scales Hs).2.2.1])
      have hDiv := (H.coreRate x hmax).1
      let G (i : Fin 3) := fderiv ℝ (fun z ↦ densityMotion B.T B.V B.Y B.θ z t - fieldDivergence (B.Y · t) z) x (e i) / 2
      have hG (i : Fin 3) : |G i| ≤ E := by
        have hSmooth := (densityMotion_smooth_at Hs.scales.2.2.1 Hs.data (time_mem Hs) hV).differentiableAt (by simp)
        have hdiv := ((smooth_div (smooth_velocity Hs.data (time_mem Hs))).differentiable (by simp) x)
        unfold G
        rw [fderiv_fun_sub hSmooth hdiv,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h₁ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x) (e i)).trans
          (mul_le_mul_of_nonneg_right hDen (norm_nonneg _))
        have h₂ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fieldDivergence (B.Y · t)) x) (e i)).trans
          (mul_le_mul_of_nonneg_right hDiv (norm_nonneg _))
        simp only [norm_e,mul_one,Real.norm_eq_abs] at h₁ h₂
        exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 2))).2
          ((abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by change E+δ ≤ E*2; linarith only [hpow])))
      have hP (i : Fin 3) : |P (e i)| ≤ 2*A := by
        have hb := P.le_opNorm (e i)
        simpa only [Real.norm_eq_abs,norm_e,mul_one] using hb.trans (mul_le_mul_of_nonneg_right hpNorm (norm_nonneg _))
      have hsBound {g : Fin 3 → ℝ} (hg : ∀ i, |g i| ≤ E) :
          |∑ i, P (e i)*g i| ≤ 6*A*E := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hh (i : Fin 3) : |P (e i)*g i| ≤ (2*A)*E := by
          rw [abs_mul]
          exact mul_le_mul (hP i) (hg i) (abs_nonneg _) (by positivity)
        exact (Finset.sum_le_sum (fun i _ ↦ hh i)).trans_eq (by simp [mul_assoc]; ring)
      have hSlope := hsBound hG
      have hDrift := hsBound (g := fun i ↦ driftRate B.c B.T B.V B.Y B.θ x t (e i))
        (fun i ↦ by simpa only [norm_e,mul_one] using hDr (e i))
      have hm : ρ^2*|u.re*u.im| ≤ ‖h x‖^2 := by
        have h₁ := Complex.abs_re_le_norm u
        have h₂ := Complex.abs_im_le_norm u
        have hm := norm_ψ_mul B t h x hV
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)) (sq_nonneg _)).trans_eq
          (by rw [show ρ^2*(‖u‖*‖u‖) = (ρ*‖u‖)^2 by ring,show ρ*‖u‖ = ‖h x‖ from hm])
      unfold flux
      have hQsum : (∑ i, ∑ j, (D (e i) j+D (e j) i)*P (e i)*modulusSlope (V B t) x (e j)) = J := by
        unfold J
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hQeq]
      have hRewrite : (∑ i, P (e i) * fderiv ℝ
          (fun z ↦ densityMotion B.T B.V B.Y B.θ z t - fieldDivergence (B.Y · t) z) x (e i) / 2) =
          ∑ i, P (e i)*G i := by
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [G]; ring
      change |((∑ i, ∑ j, (D (e i) j+D (e j) i)*P (e i)*modulusSlope (V B t) x (e j)) -
          (∑ i, P (e i) * fderiv ℝ
          (fun z ↦ densityMotion B.T B.V B.Y B.θ z t - fieldDivergence (B.Y · t) z) x (e i) / 2))*‖h x‖^2 +
          ρ^2*(u.re*u.im)*(∑ i, P (e i)*driftRate B.c B.T B.V B.Y B.θ x t (e i))| ≤ C*E*W
      rw [hQsum,hRewrite]
      change |(J-∑ i, P (e i)*G i)*‖h x‖^2+ρ^2*(u.re*u.im)*
        (∑ i, P (e i)*driftRate B.c B.T B.V B.Y B.θ x t (e i))| ≤ C*E*W
      rw [hW]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (sq_nonneg ρ),abs_of_nonneg (sq_nonneg ‖h x‖)]
      have ha := mul_le_mul_of_nonneg_right ((abs_sub J _).trans (add_le_add hJ hSlope)) (sq_nonneg ‖h x‖)
      have hb := mul_le_mul hm hDrift (abs_nonneg _) (sq_nonneg _)
      rw [abs_mul] at hb
      dsimp only [C]
      rw [abs_of_pos hK]
      nlinarith only [ha,hb]
    · rw [flux_zero h (aSpace_off Hs (lt_of_not_ge hmax)),abs_zero]
      exact mul_nonneg (mul_nonneg (by dsimp only [C]; positivity) hE)
        (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  · have hE' : aSpace B t =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt (continuous_axisDist (B.curve t)) continuous_const).mem_nhds (lt_of_not_ge hmin)] with z hz
      exact cut_zero Hs infDist_nonneg hz.le
    rw [flux_zero h hE',abs_zero]
    exact mul_nonneg (mul_nonneg (by dsimp only [C]; positivity) hE)
      (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)

end GPFilament.Derivative

end
