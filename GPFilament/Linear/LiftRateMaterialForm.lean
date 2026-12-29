/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateBudget
public import GPFilament.Linear.LiftRateMaterial
public import GPFilament.Linear.LiftStaticJacobi
import GPFilament.Linear.StaticLift
import GPFilament.Linear.LiftEnergy
import GPFilament.Linear.Regional
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.ProjectionsAuxiliary
import all GPFilament.Linear.LiftIdentities

/-! # The mixed form tested against the material lift -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Separate the scalar length rate and put the longitudinal pairing back into the full form. -/
theorem material_form_of_remainder_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∀ F ≥ 0, ∃ C ≥ 0, ∃ ε₀ > 0,
      ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ →
        ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
          B.auxEnergy t w (materialRemainder B a t) ≤ F*energy B a →
          |∫ x, ⟪LiftStatic.jacobiSource B a x t,timeLift B a x t⟫_ℝ| ≤ C*energy B a ∧
            ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
              |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (timeLift B a · t) u| ≤
                C*(B.auxEnergy t w u + energy B a) := by
  obtain ⟨ds,hds,hStatic⟩ := lift_static hw K P
  obtain ⟨L,hLong⟩ := lift_energy hw K P
  let χ (r : ℝ) := max 0 (1-r)
  have hχ : Continuous χ := continuous_const.max (continuous_const.sub continuous_id)
  obtain ⟨κ,hκ,D,df,hdf,hForm⟩ := regional_form hw hχ (fun _ ↦ le_max_left _ _)
    (by norm_num [χ]) (ϱ := 1) (fun r hr ↦ max_eq_left (sub_nonpos.mpr hr)) K
  obtain ⟨m,hm,hM⟩ := Regional.lower_V_off_core hw
  obtain ⟨e,he,hsmall⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 (min ds df),lt_min zero_lt_one (lt_min hds hdf),?_⟩
  intro d hd F hF
  obtain ⟨A,εs,hεs,hA⟩ := hStatic d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨εL,hεL,hL⟩ := hLong d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨εf,hεf,hD⟩ := hForm d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let ε₀ := min εs (min εL (min εf (min e (min (1/4) (Real.exp (-1))))))
  let M := max 0 A+2*(max 0 L+1)
  let C₀ := (K^2/2)*(2*max 0 A+max 0 L)+M*(F+1)
  let C₁ := (K^2/2)*M+max 0 D*√F
  let C := C₀+C₁
  refine ⟨C,by unfold C C₀ C₁ M; positivity,ε₀,
    lt_min hεs (lt_min hεL (lt_min hεf (lt_min he (lt_min (by norm_num) (Real.exp_pos _))))),?_⟩
  intro B μ t H hBd he' a ha hp hR
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have he₀ := H.scales.2.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hes := he'.trans (min_le_left _ _)
  have he'₁ := he'.trans (min_le_right _ _)
  have heL := he'₁.trans (min_le_left _ _)
  have he'₂ := he'₁.trans (min_le_right _ _)
  have hef := he'₂.trans (min_le_left _ _)
  have he'₃ := he'₂.trans (min_le_right _ _)
  have hep := he'₃.trans (min_le_left _ _)
  have he'₄ := he'₃.trans (min_le_right _ _)
  have heq := he'₄.trans (min_le_left _ _)
  have hε₁ : B.ε ≤ 1 := heq.trans (by norm_num)
  have hm' : B.ε^(3/4:ℝ) ≤ 1/2 := by
    calc
      _ ≤ B.ε^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge he₀ hε₁ (by norm_num)
      _ = √B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ 1/2 := (Real.sqrt_le_sqrt heq).trans_eq (by norm_num)
  have hlog : 1 ≤ |Real.log B.ε| := by
    have h := Real.log_le_log he₀ (he'₄.trans (min_le_right _ _))
    rw [Real.log_exp] at h
    exact (by linarith : 1 ≤ -Real.log B.ε).trans (neg_le_abs _)
  have hεlog : B.ε*|Real.log B.ε| ≤ 1 := by
    have h := hsmall he₀ hep
    rw [one_mul,Real.rpow_one,Real.rpow_zero,mul_one] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) he₀.le).trans h
  have hh := Moving.slab_smooth_slice hT (lift_slab H ha hp) ht
  have hζ := materialRemainder_sobolev H ha hp
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hAs := Projections.coeffSq_nonneg he₀.le H.scales.1.le a
  have hDs := Projections.coeffSq_nonneg he₀.le H.scales.1.le (fun s ↦ B.ε • deriv a s)
  have hLong' := (hL H hBd heL ha hp).2.2
  have hL' := hLong'.trans (show _ ≤ max 0 L * |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s)+
    B.ε^2*B.coeffSq a) from mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 0 L) (abs_nonneg _)) (by positivity))
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
  let ζ := materialRemainder B a t
  let E := energy B a
  have hE := energy_nonneg Hs a
  have hC₀ : 0 ≤ C₀ := by unfold C₀ M; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁ M; positivity
  have hFull {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
      |b (B.lift t a) u| ≤ M*(B.auxEnergy t w u+E) := by
    have hS := (hA H hBd hes ha hp).2 hu
    have hS' := hS.trans (show _ ≤ max 0 A*B.ε*(√(B.coeffSq a)+
      |Real.log B.ε| * √(B.coeffSq fun s ↦ B.ε • deriv a s))*√(B.transverseEnergy t w u+B.farForm t u) from
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 0 A) he₀.le) (by positivity)) (by positivity))
    exact static_form_young Hs hm (hM Hs hm') (le_max_left 0 A) (le_max_left 0 L) hlog hεlog hh hu hL' hS'
  constructor
  · have hJ := LiftStatic.lift_form_eq_jacobi H ha hp (Moving.slab_smooth_slice hT (timeLift_slab H ha hp) ht)
    have hz (x : ℝ³) : ⟪(Complex.I*(B.c:ℂ))*timeLift B a x t,timeLift B a x t⟫_ℝ = 0 := by
      rw [Moving.real_inner_complex]
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,zero_add]
      ring
    change b (B.lift t a) (timeLift B a · t) =
      ∫ x, ⟪LiftStatic.jacobiSource B a x t+Complex.I*(B.c:ℂ)*timeLift B a x t,timeLift B a x t⟫_ℝ at hJ
    simp_rw [inner_add_left,hz,add_zero] at hJ
    rw [← hJ,timeLift_split B a t]
    have haω := Regional.sobolevSmooth_smul (lengthRate B t) hh
    have hadd := form_add_right (c := B.c) (Moving.bounded_slice H.data.field ht)
      (Moving.bounded_velocity H.data ht) (Moving.bounded_phase H.data ht)
      (Moving.firstOrder haω) (Moving.firstOrder hζ) (Moving.firstOrder hh)
    change b (B.lift t a) (fun x ↦ ((lengthRate B t) • B.lift t a) x+ζ x) =
      b (B.lift t a) (lengthRate B t • B.lift t a)+b (B.lift t a) ζ at hadd
    change |b (B.lift t a) (fun x ↦ ((lengthRate B t) • B.lift t a) x+ζ x)| ≤ _
    rw [hadd]
    have hsmul : b (B.lift t a) (lengthRate B t • B.lift t a) = lengthRate B t * b (B.lift t a) (B.lift t a) := by
      simpa only [one_smul,one_mul] using Regional.movingForm_smul B t hh hh 1 (lengthRate B t)
    rw [hsmul]
    have hStatic : |b (B.lift t a) (B.lift t a)-B.longForm t (B.lift t a)| ≤
        (max 0 A)*(B.c*√(B.coeffSq a)^2+B.ε*√(B.coeffSq a)*√(B.coeffSq (fun s ↦ B.ε • deriv a s))) :=
      (hA H hBd hes ha hp).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hB := static_form_diagonal Hs (le_max_left 0 A) (le_max_left 0 L) hlog a hL' hStatic
    have hZ := (hFull hζ).trans (mul_le_mul_of_nonneg_left (add_le_add hR le_rfl) (by unfold M; positivity))
    have hω : |lengthRate B t * b (B.lift t a) (B.lift t a)| ≤
        (K^2/2)*((2*max 0 A+max 0 L)*E) := by
      rw [abs_mul]
      exact mul_le_mul (lengthRate_le H) hB (abs_nonneg _) (by positivity)
    calc
      _ ≤ C₀*E := ((abs_add_le ..).trans (add_le_add hω hZ)).trans_eq (by unfold C₀ E; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hE
  · intro u hu
    have hform := ((hD Hs hBd hef).1 hζ hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 D) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
    have hb := material_form_young Hs hh hζ hu (timeLift_split B a t) (lengthRate_le H)
      (le_max_left 0 D) hE hF (hFull hu) hR hform
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀)
      (add_nonneg (Regional.auxEnergy_nonneg Hs u) hE))

end GPFilament.LiftRate

end
