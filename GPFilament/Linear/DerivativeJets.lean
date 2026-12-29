/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalCoreComparison
public import GPFilament.Linear.RegionalPhaseComparison

/-! # Comparison of the raw and quotient derivatives with the disc derivatives -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Derivative

open Regional PhaseForm DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem core_jet_control (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ s {y : ℝ²}, ‖y‖ ≤ 2*B.r₁ →
        let x := B.point t s y
        let z := B.reduced t w h s
        ‖h x‖ ≤ 2*‖z y‖ ∧
          ‖fderiv ℝ h x (B.e₁ s t)‖^2+‖fderiv ℝ h x (B.e₂ s t)‖^2 ≤
            13*planarGradSq z y+12*‖z y‖^2 := by
  obtain ⟨M,hM,hJ⟩ := coreMultiplier_jet_bound hw K
  let C := 4*M+2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B t H hε hsmall h hh s y hy
  let x := B.point t s y
  let u (q : ℝ²) := rotateBack B t s q*h (B.point t s q)
  let m := coreMultiplier B t w s
  let z := B.reduced t w h s
  let δ := B.ε^(7/8:ℝ)
  let D := C*δ
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hδ₁ : δ ≤ 1 := by
    have hb := mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; linarith) hδ
    simpa only [one_mul] using hb.trans hsmall
  have hD₁ : D ≤ 1 := hsmall
  have hD₀ : 0 ≤ D := by dsimp [D,C]; positivity
  have hsmall' : M*δ ≤ 1/2 := by
    have hb := mul_le_mul_of_nonneg_right (show 2*M ≤ C by dsimp [C]; linarith) hδ
    linarith only [hb,hsmall]
  have hy' : ‖y‖ < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.1,(scales H).2.2.2.2.2]
  have hu : DifferentiableAt ℝ u y := (rotateBack_jet H s hy').differentiableAt.mul
    ((hh.differentiable (by simp) x).comp y ((H.tube.framed.hasFDerivAt_tubePoint s y).comp
      y (hasFDerivAt_prodMk_right s y)).differentiableAt)
  have hm := coreMultiplier_differentiable H hw hε s hy'
  obtain ⟨hUm,hDm⟩ := hJ H hε hδ₁ s hy
  have hz : z = fun q ↦ m q*u q := funext (reduced_eq_mul w h s)
  have hμ : ‖u y‖ ≤ 2*‖z y‖ := by
    have H₀ := (recover_multiplier_jet (v := 0) hu hm hsmall' hUm
      (by rw [map_zero,norm_zero]; positivity)).1
    rw [hz]
    exact H₀
  have hn : ‖u y‖ = ‖h x‖ := by unfold u; rw [norm_mul,norm_rotateBack,one_mul]
  have hMass := hμ
  rw [hn] at hMass
  refine ⟨hMass,?_⟩
  let A (j : Fin 2) := fderiv ℝ h x (normalDirection B t s j)
  let J (j : Fin 2) := fderiv ℝ z y (EuclideanSpace.single j 1)
  have hJet (j : Fin 2) :
      ‖rotateBack B t s y*A j-J j‖ ≤ D*(‖J j‖+‖z y‖) := by
    let e := EuclideanSpace.single j (1:ℝ)
    have hNorm : ‖(e:ℝ²)‖ = 1 := by
      simpa only [e,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j
    have hMe : ‖fderiv ℝ m y e‖ ≤ M*δ :=
      ((fderiv ℝ m y).le_opNorm e).trans (by rw [hNorm,mul_one]; exact hDm)
    have hJ' := (recover_multiplier_jet hu hm hsmall' hUm hMe).2
    rw [← hz] at hJ'
    have hz' : coreMultiplier B t w s y * u y = z y := congrFun hz y |>.symm
    rw [hz'] at hJ'
    have hU' := rotateBack_direction_error H s hh hy' hy j
    change ‖fderiv ℝ u y e-rotateBack B t s y*A j‖ ≤ δ*‖h x‖ at hU'
    change ‖J j-fderiv ℝ u y e‖ ≤ _ at hJ'
    have hsum := norm_sub_le_norm_sub_add_norm_sub (rotateBack B t s y*A j) (fderiv ℝ u y e) (J j)
    rw [norm_sub_rev (rotateBack B t s y*A j) (fderiv ℝ u y e),
      norm_sub_rev (fderiv ℝ u y e) (J j)] at hsum
    refine hsum.trans ((add_le_add (hU'.trans (mul_le_mul_of_nonneg_left hMass hδ)) hJ').trans ?_)
    dsimp only [D,C,J,e] at *
    nlinarith only [mul_nonneg hδ (norm_nonneg (fderiv ℝ z y (EuclideanSpace.single j 1)))]
  have h (j : Fin 2) : ‖A j‖^2 ≤ 7*‖J j‖^2+6*‖z y‖^2 := by
    have ht := perturbed_norm_sq hD₀ hD₁ (by positivity : 0 ≤ ‖J j‖+‖z y‖)
      (le_add_of_nonneg_right (norm_nonneg _)) (hJet j)
    rw [norm_mul,norm_rotateBack,one_mul] at ht
    have h' := (le_abs_self _).trans (ht.trans (by
      nlinarith only [mul_nonneg hD₀ (sq_nonneg (‖J j‖-‖z y‖))] :
      _ ≤ 6*D*(‖J j‖^2+‖z y‖^2)))
    nlinarith only [h',mul_le_mul_of_nonneg_right hD₁ (show 0 ≤ ‖J j‖^2+‖z y‖^2 by positivity)]
  change ‖A 0‖^2+‖A 1‖^2 ≤ _
  have hJ' : planarGradSq z y = ‖J 0‖^2+‖J 1‖^2 := by simp [planarGradSq,Fin.sum_univ_two,J]
  rw [hJ']
  nlinarith only [h 0,h 1,sq_nonneg ‖J 0‖,sq_nonneg ‖J 1‖]

theorem head_mass_point (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hr : 2*B.r₁ ≤ ‖y‖) :
    ‖h (B.point t s y)‖ ≤ 2*‖B.reduced t w h s y‖ := by
  have h₁ : B.r₁ ≤ ‖y‖ := by linarith [hr,(scales H).2.2.1]
  obtain ⟨hlo,hhi⟩ := modulus_bounds H hw hε s hy h₁
  have hv := (half_pos (hw.pos ((scales H).2.2.1.trans_le h₁))).trans_le hlo
  have hW : ‖GLSolvability.vortex w y‖ = w ‖y‖ := hw.norm_vortex y
  rw [reduced_eq_mul,coreMultiplier,cut_one H hr]
  simp only [Complex.ofReal_one,one_mul]
  rw [show 1+(GLSolvability.vortex w y/B.v s y t-1) = GLSolvability.vortex w y/B.v s y t by ring]
  rw [norm_mul,norm_mul,norm_rotateBack,one_mul,norm_div,hW]
  have hw₀ := hw.pos ((scales H).2.2.1.trans_le h₁)
  have hb : (1/2:ℝ) ≤ w ‖y‖/‖B.v s y t‖ := (le_div_iff₀ hv).2 (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (h (B.point t s y)))]

theorem phase_jet_control (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ s {y : ℝ²}, B.r₁ < ‖y‖ → ‖y‖ < radius B →
        let z := B.reduced t w h s
        let q := planarQuotient w z
        let E := planarGradSq q y + (q y).im^2
        let M := (Metric.closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
        planGrad B t h (s,y) + (ψ B t h (B.point t s y)).im^2 ≤
          C*E+C*B.ε^(7/8:ℝ)*M := by
  obtain ⟨D,hD,hJ⟩ := transition_jets hw K
  obtain ⟨a,ha,haW,_⟩ := profile_lower hw
  let C := 100*(1+D)*(1+a⁻¹^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCD : 4*D ≤ C := by
    dsimp [C]
    nlinarith only [hD,sq_nonneg a⁻¹,mul_nonneg hD (sq_nonneg a⁻¹)]
  refine ⟨C,hC,?_⟩
  intro B t H hε hsmall h hh s y hr hy
  dsimp only
  let x := B.point t s y
  let z := B.reduced t w h s
  let q := planarQuotient w z
  let u := ψ B t h x
  let A (j : Fin 2) := fderiv ℝ (ψ B t h) x (normalDirection B t s j)
  let F (j : Fin 2) := fderiv ℝ q y (EuclideanSpace.single j 1)
  let E := planarGradSq q y+(q y).im^2
  let M := (closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
  let δ := B.ε^(7/8:ℝ)
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hC₁ : 7 ≤ C := by dsimp [C]; nlinarith [sq_nonneg a⁻¹,mul_nonneg hD (sq_nonneg a⁻¹)]
  have hδ₁ : δ ≤ 1 := by
    have hb := mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ) ≤ 7).trans hC₁) hδ
    simpa only [one_mul] using hb.trans hsmall
  have hD₁ : 4*D*δ ≤ 1 := (mul_le_mul_of_nonneg_right hCD hδ).trans hsmall
  have hD₂ : D*δ ≤ 1/2 := by linarith only [hD₁]
  have hE : 0 ≤ E := by unfold E planarGradSq; positivity
  have hsplit : planGrad B t h (s,y) = ‖A 0‖^2+‖A 1‖^2 := by
    simp [planGrad,A,normalDirection,x]
  have hE' : E = ‖F 0‖^2+‖F 1‖^2+(q y).im^2 := by simp [E,F,planarGradSq,Fin.sum_univ_two]
  change planGrad B t h (s,y)+u.im^2 ≤ C*E+C*δ*M
  by_cases hrr : 2*B.r₁ < ‖y‖
  · have hq : q y = u := planarQuotient_eq H hw hε s hy hrr.le
    have hF : F = A := funext (normal_grad_eq H hw hε hh s hy hrr)
    have hM : M = 0 := indicator_of_notMem (fun hy ↦ hrr.not_ge (mem_closedBall_zero_iff.mp hy)) _
    rw [hM,mul_zero,add_zero,hsplit,← hF,← hq,← hE']
    exact le_mul_of_one_le_left hE (by linarith only [hC₁])
  have hy₂ := le_of_not_gt hrr
  have hM : M = ‖z y‖^2 := indicator_of_mem (mem_closedBall_zero_iff.mpr hy₂) _
  have hr₀ := (scales H).2.2.1.trans hr
  obtain ⟨_,_,hm,hm'⟩ := hJ H hε hδ₁ s hr.le hy₂
  let m := phaseMultiplier B t w s
  let U := ψ B t h ∘ B.point t s
  have huS : DifferentiableAt ℝ (ψ B t h) x := by
    have hmin := (modulus_bounds H hw hε s hy hr.le).1
    rw [← norm_V_point H s hy] at hmin
    exact (smoothAt_quotient (slice_smooth H) hh (norm_ne_zero_iff.mp ((half_pos (hw.pos hr₀)).trans_le hmin).ne')).differentiableAt (by simp)
  have huD : DifferentiableAt ℝ U y := huS.comp y
    (((H.tube.framed.hasFDerivAt_tubePoint s y).comp y (hasFDerivAt_prodMk_right s y)).differentiableAt)
  have hmD := phaseMultiplier_differentiable H hw s hy hr₀
  have hq : q =ᶠ[𝓝 y] fun x ↦ m x*U x := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy] with y hy hy'
    exact planarQuotient_eq_mul H hw hε h s hy' hy.le
  have hq₀ : q y = m y*U y := hq.eq_of_nhds
  have hU₀ : ‖u‖ ≤ 2*‖q y‖ := by
    rw [hq₀]
    exact (recover_multiplier_jet (v := 0) huD hmD hD₂ hm (by rw [map_zero,norm_zero]; positivity)).1
  have hqU : ‖u-q y‖ ≤ 2*D*δ*‖q y‖ := by
    have hu₂ : ‖U y‖ ≤ 2*‖q y‖ := hU₀
    conv_lhs => rw [hq₀,show u = U y from rfl,norm_sub_rev,show m y*U y-U y = (m y-1)*U y by ring,norm_mul]
    exact (mul_le_mul hm hu₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hqd (j : Fin 2) : ‖A j-F j‖ ≤ 4*D*δ*(‖F j‖+‖q y‖) := by
    let e := EuclideanSpace.single j (1:ℝ)
    have he : ‖(e:ℝ²)‖ = 1 := by
      simpa only [e,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j
    have hMe : ‖fderiv ℝ m y e‖ ≤ D*δ :=
      ((fderiv ℝ m y).le_opNorm e).trans (by rw [he,mul_one]; exact hm')
    have H' := (recover_multiplier_jet huD hmD hD₂ hm hMe).2
    rw [← hq.fderiv_eq,← hq₀] at H'
    change ‖F j - fderiv ℝ U y e‖ ≤ _ at H'
    rw [normal_direction_derivative (f := ψ B t h) H s y huS j] at H'
    change ‖F j-A j‖ ≤ 4*(D*δ)*(‖F j‖+‖q y‖) at H'
    simpa only [norm_sub_rev (F j) (A j),mul_assoc] using H'
  have hgrad (j : Fin 2) : ‖A j‖^2 ≤ 7*‖F j‖^2+24*D*δ*‖q y‖^2 := by
    have hp := perturbed_norm_sq (show 0 ≤ 4*D*δ by positivity) hD₁
      (by positivity : 0 ≤ ‖F j‖+‖q y‖) (le_add_of_nonneg_right (norm_nonneg _)) (hqd j)
    have he := (le_abs_self _).trans hp
    nlinarith only [he,mul_nonneg (show 0 ≤ 4*D*δ by positivity) (sq_nonneg (‖F j‖-‖q y‖)),
      mul_le_mul_of_nonneg_right hD₁ (sq_nonneg ‖F j‖)]
  have him : u.im^2 ≤ 2*(q y).im^2+8*D*δ*‖q y‖^2 := by
    have hb : |u.im-(q y).im| ≤ 2*D*δ*‖q y‖ := (Complex.abs_im_le_norm (u-q y)).trans hqU
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    have hcoeff := mul_le_mul_of_nonneg_left hD₂ (show 0 ≤ D*δ*‖q y‖^2 by positivity)
    nlinarith only [hsq,hcoeff,sq_nonneg (u.im-2*(q y).im),show 0 ≤ D*δ*‖q y‖^2 by positivity]
  have hqnorm : ‖q y‖ ≤ a⁻¹*‖z y‖ := by
    have haw := haW _ (H.scales.2.2.2.2.2.1.trans hr.le)
    have hW : ‖GLSolvability.vortex w y‖ = w ‖y‖ := hw.norm_vortex y
    unfold q planarQuotient
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,hW,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_le_inv₀ (ha.trans_le haw) ha |>.2 haw) (norm_nonneg _)
  have hmass := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqnorm 2)
    (show 0 ≤ 56*D*δ by positivity)
  have hC₂ : 56*D*a⁻¹^2 ≤ C := by
    dsimp only [C]
    nlinarith only [hD,sq_nonneg a⁻¹,mul_nonneg hD (sq_nonneg a⁻¹)]
  have hc := mul_le_mul_of_nonneg_right hC₂ (show 0 ≤ δ*‖z y‖^2 by positivity)
  have he := mul_le_mul_of_nonneg_right hC₁ hE
  rw [hE'] at he
  rw [hM,hsplit,hE']
  rw [mul_pow] at hmass
  nlinarith only [hgrad 0,hgrad 1,him,hmass,hc,he,sq_nonneg (q y).im]

end GPFilament.Derivative

end
