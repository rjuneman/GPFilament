/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakCoefficient
import GPFilament.Linear.LiftRateRemainderGeometry
import GPFilament.Linear.LiftRateAxialCoefficients
import GPFilament.Linear.LiftRateAxialBound
import GPFilament.Linear.LiftStaticFlux
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.RegionalGeometry

/-! # Spatial bounds for the divergence and phase in the axial flux rate -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem horizontal_scalar_eq {B : FilamentData} {t : ℝ} {f : Q → ℝ} {p : Q}
    (hf : DifferentiableAt ℝ f p) :
    along (horizontal (B.e₁ · t) (B.e₂ · t)) f p = deriv (fun s ↦ f (s,p.2)) p.1-
      frameConnection (B.e₁ · t) (B.e₂ · t) p.1 * (fderiv ℝ (fun y ↦ f (p.1,y)) p.2) (normalRotation p.2) := by
  have ha := hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hn := along_vertical_eq (g := fun s y ↦ f (s,y)) (p := p) (normalRotation p.2) hf
  have he : horizontal (B.e₁ · t) (B.e₂ · t) p = (1,0)-
      frameConnection (B.e₁ · t) (B.e₂ · t) p.1 • vertical (normalRotation p.2) p := by
    simp [horizontal,vertical,normalRotation_eq,Exterior.quarterTurn,Prod.smul_def,Prod.sub_def]
  unfold along
  rw [he,map_sub,map_smul,smul_eq_mul]
  change HasDerivAt (fun s ↦ f (s,p.2)) (fderiv ℝ f p (1,0)) p.1 at ha
  rw [← ha.deriv]
  change _ - _ * along (vertical (normalRotation p.2)) f p = _
  have hn' : along (vertical (normalRotation p.2)) f p = (fderiv ℝ (fun y ↦ f (p.1,y)) p.2) (normalRotation p.2) := hn
  rw [hn']

/-- The factor left by the material gauge at a fixed chart point. -/
def weakMultiplier (B : FilamentData) (t : ℝ) (p q : Q) : ℂ :=
  ((fieldDivergence (B.Y · t) (B.point t q.1 q.2)/2:ℝ):ℂ)+
    Complex.I*((chartPhaseRate B q.1 q.2 t-chartPhaseRate B p.1 p.2 t:ℝ):ℂ)

set_option maxHeartbeats 850000 in
theorem weak_multiplier_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → let p : Q := (s,y)
        ‖weakMultiplier B t p p‖ ≤ C ∧ DifferentiableAt ℝ (weakMultiplier B t p) p ∧
          ‖along (horizontal (B.e₁ · t) (B.e₂ · t)) (weakMultiplier B t p) p‖ ≤ C := by
  obtain ⟨A,hA,hAB⟩ := axial_phase_time_bound hw K P d hd
  let k := max 0 K
  let M := (1+2*k)^3+8*k
  let D := 64*k^10+64*k^8+4*k^6+4*k^4
  let L := 8*k^6+8*k^4+2*k*(k+16*k^3+8*k^5)*(2*k^6+4*k^4+k^5)
  let C := 3*k/2+4*(L+k*D)+A+k*M
  have hD : 0 ≤ D := by dsimp only [D,k]; positivity
  have hL : 0 ≤ L := by dsimp only [L,k]; positivity
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  refine ⟨C,by dsimp only [C,k]; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy p
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let b (q : Q) := fieldDivergence (B.Y · t) (B.point t q.1 q.2)/2
  let Φ (q : Q) := chartPhaseRate B q.1 q.2 t
  let α := frameConnection (B.e₁ · t) (B.e₂ · t) s
  have Ht := H t ht
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hyR := (mem_ball_zero_iff.mp hy).le
  have hερ := (gram_scaled_radius Ht hd₁ hyR).1
  have hρ := mem_ball_zero_iff.mpr (gram_scaled_radius Ht hd₁ hyR).2
  have hΦ : DifferentiableAt ℝ Φ p := (((chartPhaseRate_smooth_slice Ht) p ⟨mem_univ _,hρ⟩).contDiffAt
    ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hρ⟩)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b p := by
    have hs : ContDiff ℝ ∞ (fieldDivergence (B.Y · t)) := by
      unfold fieldDivergence
      apply ContDiff.sum
      intro j _
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (((Moving.smooth_velocity Ht.data ht).fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const)
    exact ((hs.comp (Regional.point_smooth Ht.toIsRateBackground.toIsStaticBackground)).div_const _).differentiable (by simp) p
  have hα : |α| ≤ k := by unfold α; rw [hk]; exact Ht.connection s
  have hb₀ : |b p| ≤ 3*k/2 := by
    unfold b
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hk]
    exact div_le_div_of_nonneg_right (lift_divergence_le Ht _) (by norm_num)
  have hb₁ : |deriv (fun u ↦ b (u,y)) s| ≤ L*B.ε*‖y‖ := by
    obtain ⟨z,hz,hzB⟩ := materialLength_axial_grad H ht hd₁ s hy
    have hb' := hz.add_const (lengthRate B t)
    have heq : HasDerivAt (fun u ↦ b (u,y)) z s := hb'.congr_of_eventuallyEq (Eventually.of_forall (fun u ↦ by unfold b; ring))
    rw [heq.deriv]
    unfold L
    rwa [hk]
  have hb₂ : ‖fderiv ℝ (fun z ↦ b (s,z)) y‖ ≤ D*B.ε := by
    obtain ⟨h,hB⟩ := materialLength_normal_grad H ht hd₁ s hy
    have heq : (fun z ↦ b (s,z)) = fun z ↦ (fieldDivergence (B.Y · t) (B.point t s z)/2-lengthRate B t)+lengthRate B t :=
      funext fun _ ↦ by unfold b; ring
    rw [heq,(h.hasFDerivAt.add_const (lengthRate B t)).fderiv]
    unfold D
    rwa [hk]
  have hΦ₁ : |deriv (fun u ↦ Φ (u,y)) s| ≤ A := (hAB H ht hBd he hc hl hs hm hpow s y hyR).1
  have hΦ₂ : (1+‖y‖)*‖fderiv ℝ (fun z ↦ Φ (s,z)) y‖ ≤ M := by
    have h := normal_time_phase_weighted Ht hd' hs s hyR (i := 1) (j := 0) (by decide) (by decide)
    rw [← phase_rate_tubeJet Ht hρ] at h
    simpa only [M,k,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one,pow_one] using h
  have hxb : |along X b p| ≤ 4*(L+k*D) := by
    rw [horizontal_scalar_eq hb]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,← Real.norm_eq_abs]
    have h := ((fderiv ℝ (fun z ↦ b (s,z)) y).le_opNorm (normalRotation y)).trans
      (mul_le_mul_of_nonneg_right hb₂ (norm_nonneg (normalRotation y)))
    rw [normalRotation_norm] at h
    refine (add_le_add hb₁ (mul_le_mul hα h (norm_nonneg _) (by unfold k; positivity))).trans ?_
    calc
      _ = (L+k*D)*(B.ε*‖y‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hερ (by unfold k; positivity)).trans_eq (by ring)
  have hxΦ : |along X Φ p| ≤ A+k*M := by
    rw [horizontal_scalar_eq hΦ]
    refine (abs_sub ..).trans (add_le_add hΦ₁ ?_)
    rw [abs_mul,← Real.norm_eq_abs]
    have h := (fderiv ℝ (fun z ↦ Φ (s,z)) y).le_opNorm (normalRotation y)
    rw [normalRotation_norm] at h
    have hh : ‖fderiv ℝ (fun z ↦ Φ (s,z)) y‖*‖y‖ ≤ (1+‖y‖)*‖fderiv ℝ (fun z ↦ Φ (s,z)) y‖ := by
      rw [mul_comm (1+‖y‖)]
      exact mul_le_mul_of_nonneg_left (by linarith : ‖y‖ ≤ 1+‖y‖) (norm_nonneg _)
    exact mul_le_mul hα (by simpa only [Real.norm_eq_abs] using h.trans (hh.trans hΦ₂)) (abs_nonneg _) (by unfold k; positivity)
  have hDiff : DifferentiableAt ℝ (weakMultiplier B t p) p :=
    (Complex.ofRealCLM.differentiableAt.comp p hb).add
      ((Complex.ofRealCLM.differentiableAt.comp p (hΦ.sub_const (Φ p))).const_mul Complex.I)
  refine ⟨?_,hDiff,?_⟩
  · unfold weakMultiplier
    simp only [sub_self,Complex.ofReal_zero,mul_zero,add_zero,Complex.norm_real,Real.norm_eq_abs]
    exact hb₀.trans (le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity)) |>.trans (le_add_of_nonneg_right (by unfold k; positivity)))
  · have hEq : along X (weakMultiplier B t p) p = (along X b p:ℝ) + Complex.I*(along X Φ p:ℝ) := by
      unfold weakMultiplier along
      change fderiv ℝ (fun q ↦ (b q:ℂ)+Complex.I*((Φ q-Φ p:ℝ):ℂ)) p (X p) = _
      have hb₁ := (Complex.ofRealCLM.hasFDerivAt.comp p hb.hasFDerivAt)
      have hΦ₁ := (Complex.ofRealCLM.hasFDerivAt.comp p (hΦ.hasFDerivAt.sub_const (Φ p))).const_mul Complex.I
      have h := (hb₁.add hΦ₁).fderiv
      change fderiv ℝ (fun q ↦ (b q:ℂ)+Complex.I*((Φ q-Φ p:ℝ):ℂ)) p = _ at h
      rw [h]
      rfl
    change ‖along X (weakMultiplier B t p) p‖ ≤ _
    rw [hEq]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add hxb hxΦ).trans (by unfold C; have h : 0 ≤ k := le_max_left _ _; linarith)

end GPFilament.LiftRate

end
