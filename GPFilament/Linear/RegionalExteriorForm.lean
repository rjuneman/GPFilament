/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalShell
public import GPFilament.Linear.RegionalCutoff

/-! # The phase form on the exterior of the tube -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior Moving PhaseForm DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i

def phaseBase (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ‖V B t x‖^2 * ((∑ i, ‖fderiv ℝ (ψ B t h) x (e i)‖^2) +
    2*‖V B t x‖^2*(ψ B t h x).im^2)

def exteriorError (B : FilamentData) (t : ℝ) (K : ℝ) (g : ℝ³ → ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  (1/6:ℝ)*outDensity B t h x + 4*(g x*‖ψ B t h x‖^2) + (12*K^2+K)*B.c^2*‖h x‖^2

theorem norm_ψ_mul (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) (hx : V B t x ≠ 0) :
    ‖V B t x‖*‖ψ B t h x‖ = ‖h x‖ := by
  change ‖V B t x‖ * ‖h x / (Complex.I * V B t x)‖ = ‖h x‖
  rw [norm_div,norm_mul,Complex.norm_I,one_mul,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

theorem phaseBase_bounds (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) :
    (1/3:ℝ)*outDensity B t h x ≤ phaseBase B t h x ∧ phaseBase B t h x ≤ 3*outDensity B t h x := by
  let A := fderiv ℝ (ψ B t h) x
  have hframe := norm_le_frame (EuclideanSpace.basisFun (Fin 3) ℝ) A
  simp only [EuclideanSpace.basisFun_apply,Fin.sum_univ_three] at hframe
  have hn : ‖A‖^2 ≤ 3*(∑ i, ‖A (e i)‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hframe 2).trans ?_
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (‖A (e 0)‖ - ‖A (e 1)‖),sq_nonneg (‖A (e 1)‖ - ‖A (e 2)‖),
      sq_nonneg (‖A (e 0)‖ - ‖A (e 2)‖)]
  have he (i : Fin 3) : ‖A (e i)‖^2 ≤ ‖A‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [norm_e, mul_one] using A.le_opNorm (e i)
  have hn' : (∑ i, ‖A (e i)‖^2) ≤ 3*‖A‖^2 := by
    simp only [Fin.sum_univ_three]
    linarith [he 0,he 1,he 2]
  unfold phaseBase outDensity
  constructor
  · rw [mul_left_comm (1/3:ℝ) (‖V B t x‖^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change (1/3:ℝ)*(‖A‖^2+‖V B t x‖^2*(ψ B t h x).im^2) ≤ _
    linarith only [hn,show 0 ≤ ‖V B t x‖^2 * (ψ B t h x).im^2 by positivity]
  · rw [mul_left_comm (3:ℝ) (‖V B t x‖^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change _ ≤ 3*(‖A‖^2+‖V B t x‖^2*(ψ B t h x).im^2)
    linarith only [hn',show 0 ≤ ‖V B t x‖^2 * (ψ B t h x).im^2 by positivity]

theorem exterior_pointwise (H : IsStaticBackground w K B t)
    (hε : 6*B.ε^(3/4:ℝ) ≤ 1/12) {g : ℝ³ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hge : ∀ x, B.R ≤ B.dist t x → |B.eDefect t x| ≤ g x + K*B.c^2)
    (h : ℝ³ → ℂ) {x : ℝ³} (hx : B.R ≤ B.dist t x) :
    |phaseDensity B.c B.T B.V B.Y B.θ t (ψ B t h) x - phaseBase B t h x| ≤ exteriorError B t K g h x := by
  let ρ := ‖V B t x‖
  let z := ψ B t h x
  let A := fderiv ℝ (ψ B t h) x
  let P := ∑ i, phaseDrift B.c (V B t) (B.Y · t) x (e i) * (A (e i)).re
  have hK := (scales H).1
  have hρ : 1/2 ≤ ρ := (H.outside x hx).1.1
  have hu : ρ ≤ 2 := (H.outside x hx).1.2
  have hρ₀ : 0 ≤ ρ := norm_nonneg _
  have hρn : V B t x ≠ 0 := norm_ne_zero_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hρ).ne'
  have he (i : Fin 3) : |(A (e i)).re| ≤ ‖A‖ :=
    (Complex.abs_re_le_norm _).trans (by simpa only [norm_e, mul_one] using A.le_opNorm (e i))
  have hd (i : Fin 3) : |phaseDrift B.c (V B t) (B.Y · t) x (e i)| ≤ B.ε^(3/4:ℝ) := by
    simpa only [norm_e, mul_one] using (H.outside x hx).2 (e i)
  have hP : |P| ≤ 3*B.ε^(3/4:ℝ)*‖A‖ := by
    calc
      _ ≤ ∑ i, |phaseDrift B.c (V B t) (B.Y · t) x (e i) * (A (e i)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, B.ε^(3/4:ℝ)*‖A‖ := Finset.sum_le_sum (fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hd i) (he i) (abs_nonneg _) (by positivity [(scales H).2.1.le]))
      _ = _ := by simp [Finset.sum_const,mul_assoc]
  have hC : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hs : |B.sDefect t x| ≤ K*B.c :=
    (H.defects x ((by linarith [(scales H).2.2.1,(scales H).2.2.2.2.2] : B.r₁ ≤ B.R).trans hx)).1
  have hmass := norm_ψ_mul B t h x hρn
  change ρ*‖z‖ = ‖h x‖ at hmass
  have ha (u v : ℝ) : 2*u*v ≤ u^2+v^2 := by nlinarith only [sq_nonneg (u-v)]
  have hε₀ : 0 ≤ B.ε^(3/4:ℝ) := Real.rpow_nonneg (scales H).2.1.le _
  have hρ' : ρ ≤ 2*ρ^2 := by
    have H := mul_le_mul_of_nonneg_left hρ (show 0 ≤ 2*ρ by positivity)
    nlinarith only [H]
  have hI : ρ * |z.im| ≤ 2*(ρ^2 * |z.im|) :=
    (mul_le_mul_of_nonneg_right hρ' (abs_nonneg z.im)).trans_eq (by ring)
  have hcur : ρ^2 * |2*P*z.im| ≤ (1/12:ℝ)*outDensity B t h x := by
    have H₂ := ha (ρ*‖A‖) (ρ^2 * |z.im|)
    rw [mul_pow,mul_pow,sq_abs] at H₂
    change ρ^2 * |2*P*z.im| ≤ (1/12:ℝ)*(ρ^2*(‖A‖^2+ρ^2*z.im^2))
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ ρ^2*(2*(3*B.ε^(3/4:ℝ)*‖A‖) * |z.im|) := by gcongr
      _ = 6*B.ε^(3/4:ℝ)*(ρ*‖A‖)*(ρ * |z.im|) := by ring
      _ ≤ 6*B.ε^(3/4:ℝ)*(ρ*‖A‖)*(2*(ρ^2 * |z.im|)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 6*B.ε^(3/4:ℝ)*(2*(ρ*‖A‖)*(ρ^2 * |z.im|)) := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (show 2*(ρ*‖A‖)*(ρ^2 * |z.im|) ≤
          ρ^2*(‖A‖^2+ρ^2*z.im^2) from by nlinarith only [H₂]) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_right hε (by positivity)
  have hm : ρ^2 * |B.sDefect t x * (z.re*z.im)| ≤
      (1/12:ℝ)*outDensity B t h x + 12*K^2*B.c^2*‖h x‖^2 := by
    have hr : ρ * |z.re| ≤ ‖h x‖ := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hρ₀).trans_eq hmass
    rw [abs_mul,abs_mul]
    calc
      _ ≤ ρ^2 * (K*B.c*(|z.re| * |z.im|)) := by gcongr
      _ = (K*B.c)*(ρ * |z.re|)*(ρ * |z.im|) := by ring
      _ ≤ (K*B.c)*‖h x‖*(2*(ρ^2 * |z.im|)) := by gcongr
      _ ≤ _ := by
        change _ ≤ (1/12:ℝ)*(ρ^2*(‖A‖^2+ρ^2*z.im^2)) + 12*K^2*B.c^2*‖h x‖^2
        have hY := sq_nonneg (ρ^2 * |z.im| - 12*K*B.c*‖h x‖)
        rw [sub_sq,show (ρ^2 * |z.im|)^2 = ρ^4*z.im^2 by rw [mul_pow,sq_abs]; ring] at hY
        nlinarith only [hY,show 0 ≤ ρ^2*‖A‖^2 by positivity]
  have hm2 : ρ^2*‖z‖^2 = ‖h x‖^2 := by rw [← mul_pow,hmass]
  have hpot : ρ^2 * |B.eDefect t x*‖z‖^2| ≤ 4*g x*‖z‖^2 + K*B.c^2*‖h x‖^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z‖),mul_left_comm,hm2]
    refine (mul_le_mul_of_nonneg_right (hge x hx) (sq_nonneg _)).trans ?_
    have hmass' : ‖h x‖^2 ≤ 4*‖z‖^2 := by
      rw [← hm2]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hρ₀ hu 2).trans_eq (by norm_num)) (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left hmass' (hg x)]
  have heq : phaseDensity B.c B.T B.V B.Y B.θ t (ψ B t h) x - phaseBase B t h x =
      -(ρ^2*(2*P*z.im)) - ρ^2*(B.sDefect t x*(z.re*z.im)) + ρ^2*(B.eDefect t x*‖z‖^2) := by
    unfold phaseDensity phaseBase FilamentData.sDefect FilamentData.eDefect P z ρ A
    ring
  rw [heq]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  simp only [abs_neg]
  rw [abs_mul (ρ^2),abs_mul (ρ^2),abs_mul (ρ^2),abs_of_nonneg (sq_nonneg ρ)]
  exact (add_le_add (add_le_add hcur hm) hpot).trans_eq (by unfold exteriorError; dsimp only [z]; ring)

set_option maxHeartbeats 1300000 in
theorem exterior_gain (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε ^ (3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      ∀ {g : ℝ³ → ℝ}, (∀ x, 0 ≤ g x) → Measurable g → Integrable (fun x ↦ g x ^ (3/2:ℝ)) →
      (∫ x, g x ^ (3/2:ℝ)) ≤ B.ε ^ (1/8:ℝ) →
      IntegrableOn (fun x ↦ g x*‖ψ B t h x‖^2) {x | B.R ≤ B.dist t x} ∧
      (∫ x in {x | B.R ≤ B.dist t x}, g x*‖ψ B t h x‖^2) ≤
        C * B.ε^(1/12:ℝ) * (B.transverseEnergy t w h+B.farForm t h) := by
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨Cg,hCg,hGrad⟩ := gradient_far hw K
  obtain ⟨Cs,hSob⟩ := sobolev_exterior K
  let C := 2*(max Cs 0)^(1/3:ℝ)*Cg
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H hε h hh hEi g hg hgM hgI hge
  let S := {x | B.R ≤ B.dist t x}
  let μ : Measure ℝ³ := volume.restrict S
  let E := B.transverseEnergy t w h+B.farForm t h
  let r := B.R/2
  have hR₀ := (scales H).2.2.2.1
  have hr : 0 < r := half_pos hR₀
  have hrρ : 2*r < radius B := by rw [(scales H).2.2.2.2.1]; dsimp [r]; linarith [(scales H).2.2.2.1]
  have hr₁ : B.r₁ ≤ r/2 := by dsimp [r]; linarith [(scales H).2.2.1,(scales H).2.2.2.2.2]
  have hE : 0 ≤ E := add_nonneg (transverseEnergy_nonneg H h) (farForm_nonneg H h)
  have hV := hA H hε
  have hpq : (3/2:ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  let : ENNReal.HolderConjugate (ENNReal.ofReal (3/2)) (ENNReal.ofReal 3) := hpq.ennrealOfReal
  have hGp : MemLp g (ENNReal.ofReal (3/2)) μ := by
    apply (integrable_norm_rpow_iff (hgM.aestronglyMeasurable) (by norm_num) ENNReal.ofReal_ne_top).1
    have hf : (fun x ↦ ‖g x‖ ^ (ENNReal.ofReal (3/2)).toReal) = fun x ↦ g x ^ (3/2:ℝ) := by
      funext x
      rw [Real.norm_of_nonneg (hg x),ENNReal.toReal_ofReal (by norm_num)]
    rw [hf]
    exact hgI.integrableOn
  have hGL : (∫ x, g x^(3/2:ℝ) ∂μ)^(1/(3/2):ℝ) ≤ B.ε^(1/12:ℝ) := by
    refine (Real.rpow_le_rpow (integral_nonneg (fun x ↦ Real.rpow_nonneg (hg x) _))
      ((setIntegral_le_integral hgI (.of_forall fun _ ↦ Real.rpow_nonneg (hg _) _)).trans hge)
      (by norm_num : (0:ℝ) ≤ 1/(3/2))).trans_eq ?_
    rw [← Real.rpow_mul (scales H).2.1.le]
    norm_num
  have hcomponent (F : ℂ →L[ℝ] ℝ) (hF : ‖F‖ ≤ 1) :
      Integrable (fun x ↦ g x*(F (ψ B t h x))^2) μ ∧
        (∫ x, g x*(F (ψ B t h x))^2 ∂μ) ≤ B.ε^(1/12:ℝ) * ((max Cs 0)^(1/3:ℝ)*Cg*E) := by
    let u (x : ℝ³) := F (ψ B t h x)
    let T := {x | r < B.dist t x}
    have hsub : T ⊆ {x | B.r₁ ≤ B.dist t x} := fun x hx ↦ by
      exact hr₁.trans ((show r/2 ≤ r by linarith).trans (le_of_lt hx))
    obtain ⟨hu,huI,hudI,hud⟩ := component_L2 H ha hV hh F hF
    obtain ⟨h6,h6b⟩ := hSob H.tube hr hrρ
      ((hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).mono (fun x hx ↦ hr₁.trans (le_of_lt hx)))
      (huI.mono_set hsub) (hudI.mono_set hsub)
    have hS : S = {x | 2*r ≤ axisDist (B.curve t) x} := by
      have he : 2*r = B.R := by dsimp [r]; ring
      rw [he]
      rfl
    have h6I : IntegrableOn (fun x ↦ u x^6) S := by rw [hS]; exact h6
    have h6B : (∫ x in S, u x^6) ≤ Cs*(∫ x in T, ‖fderiv ℝ u x‖^2)^3 := by
      rw [hS]
      exact h6b
    have hT : MeasurableSet T := (isOpen_lt continuous_const (continuous_axisDist (B.curve t))).measurableSet
    obtain ⟨_,hgrad⟩ := quotientL2 H ha hV hh
    have hdu : (∫ x in T, ‖fderiv ℝ u x‖^2) ≤ Cg*E :=
      ((setIntegral_mono_on (hudI.mono_set hsub) (hgrad.mono_set hsub) hT (fun x hx ↦ hud x (hsub hx))).trans
        (setIntegral_mono_set (hgrad.mono_set (show {x | B.R/4 < B.dist t x} ⊆ _ from fun x hx ↦ by
          have hx' : B.R/4 < B.dist t x := hx
          exact hr₁.trans ((show r/2 ≤ B.R/4 by dsimp [r]; linarith).trans hx'.le))) (.of_forall fun _ ↦ sq_nonneg _) (show T ⊆ {x | B.R/4 < B.dist t x} from
            fun x hx ↦ (by dsimp [r]; linarith : B.R/4 ≤ r).trans_lt hx).eventuallySubset)).trans
        (hGrad H hε hh hEi)
    have h6' : (∫ x, u x^6 ∂μ) ≤ (max Cs 0)*(Cg*E)^3 := by
      have hdu₀ : 0 ≤ ∫ x in T, ‖fderiv ℝ u x‖^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
      exact h6B.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hdu₀ hdu 3)
        (pow_nonneg hdu₀ _) (le_max_right _ _))
    have hu₂ : IntegrableOn (fun x ↦ u x^2) S := huI.mono_set (fun x hx ↦ by
      have hx' : B.R ≤ B.dist t x := hx
      exact hr₁.trans ((by dsimp only [r]; linarith : r/2 ≤ B.R).trans hx'))
    have hp (x : ℝ³) : (u x^2)^(3:ℝ) = u x^6 := by
      change (u x^2)^((3:ℕ):ℝ) = u x^6
      rw [Real.rpow_natCast]
      ring
    have huLp : MemLp (fun x ↦ u x^2) (ENNReal.ofReal 3) μ := by
      apply (integrable_norm_rpow_iff hu₂.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).1
      have hf : (fun x ↦ ‖u x^2‖ ^ (ENNReal.ofReal 3).toReal) = fun x ↦ u x^6 := by
        funext x
        rw [Real.norm_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal (by norm_num),hp]
      rw [hf]
      exact h6I
    have hLp := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
      (.of_forall hg) (.of_forall fun _ ↦ sq_nonneg _) hGp huLp
    have hpow : (∫ x, u x^6 ∂μ)^(1/3:ℝ) ≤ (max Cs 0)^(1/3:ℝ)*(Cg*E) := by
      refine (Real.rpow_le_rpow (integral_nonneg (fun _ ↦ by positivity)) h6' (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
      rw [Real.mul_rpow (le_max_right _ _) (pow_nonneg (mul_nonneg hCg hE) _),
        ← Real.rpow_natCast_mul (mul_nonneg hCg hE) 3 (1/3)]
      norm_num
    simp only [hp] at hLp
    refine ⟨hGp.integrable_mul huLp,hLp.trans ?_⟩
    exact (mul_le_mul hGL hpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
      (Real.rpow_nonneg (scales H).2.1.le _)).trans_eq (by ring)
  obtain ⟨hR,hrb⟩ := hcomponent Complex.reCLM reCLM_norm_le
  obtain ⟨hI,hib⟩ := hcomponent Complex.imCLM imCLM_norm_le
  have he (x : ℝ³) : g x*‖ψ B t h x‖^2 =
      g x*(ψ B t h x).re^2 + g x*(ψ B t h x).im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  change Integrable (fun x ↦ g x*‖ψ B t h x‖^2) μ ∧
    (∫ x, g x*‖ψ B t h x‖^2 ∂μ) ≤ _
  simp_rw [he]
  simp only [Complex.reCLM_apply] at hR hrb
  simp only [Complex.imCLM_apply] at hI hib
  refine ⟨hR.add hI,?_⟩
  rw [integral_add hR hI]
  exact (add_le_add hrb hib).trans_eq (by dsimp only [C,E]; ring)

/-- The contribution to the moving form beyond the tube where the cutoff is one. -/
def exteriorPart (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) : ℝ :=
  ∫ x in {x | B.R ≤ B.dist t x}, phaseDensity B.c B.T B.V B.Y B.θ t (ψ B t h) x

theorem exteriorPart_bounds (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      6*B.ε^(3/4:ℝ) ≤ 1/12 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      let P := outEnergy B t h
      let F := C * B.ε^(1/12:ℝ) * (B.transverseEnergy t w h+B.farForm t h) +
        C*B.c^2*(∫ x, ‖h x‖^2)
      (1/6:ℝ)*P-F ≤ exteriorPart B t h ∧ |exteriorPart B t h| ≤ 4*P+F := by
  obtain ⟨Cg,hCg,hGain⟩ := exterior_gain hw K
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  let C := 4*Cg+12*K^2+|K|
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H hε h hh hiDisc
  have he : B.ε^(3/4:ℝ) ≤ 1/2 := by linarith
  have hV := hA H he
  let S := {x | B.R ≤ B.dist t x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  have hsub : S ⊆ {x | B.r₁ ≤ B.dist t x} := fun x hx ↦
    (by linarith [(scales H).2.2.2.2.2,(scales H).2.2.1] : B.r₁ ≤ B.R).trans hx
  obtain ⟨g,hg,hgM,hge,hgI,hgE⟩ := H.outsideDefect
  obtain ⟨hGainI,hGainB⟩ := hGain H he hh hiDisc hg hgM hgI hgE
  have hMassI : Integrable (fun x ↦ ‖h x‖^2) := by simpa only [norm_iteratedFDeriv_zero] using hh.2 0
  have hOutI := (outside_energy H ha hV hh).1
  let P := phaseDensity B.c B.T B.V B.Y B.θ t (ψ B t h)
  let A := phaseBase B t h
  have hpI : IntegrableOn P S := by
    have hc := (movingForm_phase (c := B.c) H.scales.2.2.1 H.data (time_mem H) (aSpace_bounded H) ha
      (fun x hx ↦ hV x (aSpace_tsupport H hx)) hh).1
    refine hc.integrableOn.congr_fun (fun x hx ↦ ?_) hS
    have hxa : 2*B.r₁ < B.dist t x :=
      lt_of_lt_of_le (by linarith [(scales H).2.2.2.2.2,(scales H).2.2.1] : 2*B.r₁ < B.R) hx
    change aSpace B t x * P x = P x
    rw [(aSpace_off H hxa).eq_of_nhds,one_mul]
  have haI : IntegrableOn A S := by
    have hψ := ψ_smooth_off_core H hh.1 ha hV
    have hf : ContinuousOn (fderiv ℝ (ψ B t h)) S := fun x hx ↦
      ((quotient_contDiffAt H hh.1 ha hV (hsub hx)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hρ := (slice_smooth H).continuous.continuousOn (s := S)
    have hI := Complex.imCLM.continuous.comp_continuousOn (hψ.continuousOn.mono hsub)
    have hA : ContinuousOn A S := (hρ.norm.pow 2).mul
      ((continuousOn_finsetSum _ (fun j _ ↦ (hf.clm_apply continuousOn_const).norm.pow 2)).add
        ((continuousOn_const.mul (hρ.norm.pow 2)).mul (hI.pow 2)))
    apply (hOutI.const_mul 3).mono' (hA.aestronglyMeasurable hS)
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg ((mul_nonneg (by norm_num) (outDensity_nonneg B t h x)).trans (phaseBase_bounds B t h x).1)]
    exact (phaseBase_bounds B t h x).2
  have hMassB := setIntegral_le_integral (s := S) hMassI (.of_forall fun _ ↦ sq_nonneg _)
  have hK := (scales H).1
  have hcm : 0 ≤ (12*K^2+K)*B.c^2 := by positivity
  have hErrI : IntegrableOn (exteriorError B t K g h) S :=
    ((hOutI.const_mul (1/6)).add (hGainI.const_mul 4)).add ((hMassI.integrableOn).const_mul ((12*K^2+K)*B.c^2))
  have hl : (∫ x in S, (1/3:ℝ)*outDensity B t h x) ≤ ∫ x in S, A x :=
    setIntegral_mono_on (hOutI.const_mul (1/3)) haI hS (fun x _ ↦ (phaseBase_bounds B t h x).1)
  have hu : (∫ x in S, A x) ≤ ∫ x in S, 3*outDensity B t h x :=
    setIntegral_mono_on haI (hOutI.const_mul 3) hS (fun x _ ↦ (phaseBase_bounds B t h x).2)
  rw [integral_const_mul] at hl hu
  let O := outEnergy B t h
  let E := B.transverseEnergy t w h+B.farForm t h
  let M := ∫ x, ‖h x‖^2
  have hE : 0 ≤ E := add_nonneg (transverseEnergy_nonneg H h) (farForm_nonneg H h)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hC₁ : 4*Cg ≤ C := by
    dsimp [C]
    linarith [sq_nonneg K,abs_nonneg K]
  have hC₂ : 12*K^2+K ≤ C := by dsimp [C]; linarith [le_abs_self K]
  have hErrB : (∫ x in S, exteriorError B t K g h x) ≤
      (1/6:ℝ)*O + C*B.ε^(1/12:ℝ)*E + C*B.c^2*M := by
    change (∫ x in S, ((1/6:ℝ)*outDensity B t h x + 4*(g x*‖ψ B t h x‖^2)) +
      ((12*K^2+K)*B.c^2)*‖h x‖^2) ≤ _
    have h1 : IntegrableOn (fun x ↦ (1/6:ℝ)*outDensity B t h x) S := hOutI.const_mul _
    have h2 : IntegrableOn (fun x ↦ 4*(g x*‖ψ B t h x‖^2)) S := hGainI.const_mul _
    have h3 : IntegrableOn (fun x ↦ ((12*K^2+K)*B.c^2)*‖h x‖^2) S := hMassI.integrableOn.const_mul _
    have he : (∫ x in S, ((1/6:ℝ)*outDensity B t h x + 4*(g x*‖ψ B t h x‖^2)) +
        ((12*K^2+K)*B.c^2)*‖h x‖^2) =
        (∫ x in S, (1/6:ℝ)*outDensity B t h x + 4*(g x*‖ψ B t h x‖^2)) +
          ∫ x in S, ((12*K^2+K)*B.c^2)*‖h x‖^2 := integral_add (h1.add h2) h3
    have he' : (∫ x in S, (1/6:ℝ)*outDensity B t h x + 4*(g x*‖ψ B t h x‖^2)) =
        (∫ x in S, (1/6:ℝ)*outDensity B t h x) + ∫ x in S, 4*(g x*‖ψ B t h x‖^2) :=
      integral_add h1 h2
    rw [he,he',integral_const_mul,integral_const_mul,integral_const_mul]
    change (1/6:ℝ)*O+4*(∫ x in S, g x*‖ψ B t h x‖^2) +
      (12*K^2+K)*B.c^2*(∫ x in S, ‖h x‖^2) ≤ _
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact (mul_le_mul_of_nonneg_left hGainB (by norm_num : (0:ℝ) ≤ 4)).trans (by
        calc
          _ = (4*Cg)*B.ε^(1/12:ℝ)*E := by dsimp only [E]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg (scales H).2.1.le _)) hE)
    · exact (mul_le_mul_of_nonneg_left hMassB hcm).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)) hM)
  have hb : |exteriorPart B t h - ∫ x in S, A x| ≤
      (1/6:ℝ)*O + C*B.ε^(1/12:ℝ)*E + C*B.c^2*M := by
    change |(∫ x in S, P x) - ∫ x in S, A x| ≤ _
    rw [← integral_sub hpI haI]
    exact (abs_integral_le_integral_abs.trans (setIntegral_mono_on (hpI.sub haI).abs hErrI hS
      (fun x hx ↦ exterior_pointwise H hε hg hge h hx))).trans hErrB
  have hO := outEnergy_nonneg B t h
  change (1/6:ℝ)*O-(C*B.ε^(1/12:ℝ)*E+C*B.c^2*M) ≤ exteriorPart B t h ∧
    |exteriorPart B t h| ≤ 4*O+(C*B.ε^(1/12:ℝ)*E+C*B.c^2*M)
  have ha₀ : 0 ≤ ∫ x in S, A x := (mul_nonneg (by norm_num) hO).trans hl
  change (1/3:ℝ)*O ≤ ∫ x in S, A x at hl
  change (∫ x in S, A x) ≤ 3*O at hu
  have hlo := (abs_le.mp hb).1
  have hhi := (abs_le.mp hb).2
  refine ⟨by linarith [hl],abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

end GPFilament.Regional

end
