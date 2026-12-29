/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateLength
public import GPFilament.Linear.LiftRateCurveJets
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramJets

/-! # The spatial derivatives of the nonuniform length rate -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def lengthNumerator (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ :=
  ⟪iteratedDeriv 2 (B.γ · t) s,B.e₁ s t⟫_ℝ * y 0 +
    ⟪iteratedDeriv 2 (B.γ · t) s,B.e₂ s t⟫_ℝ * y 1

private def lengthNumeratorRate (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ :=
  let S := Icc 0 B.T
  let v (r : ℝ) := iteratedDeriv 2 (B.γ · r) s
  let c (f : ℝ → ℝ → ℝ³) := ⟪v t,derivWithin (f s) S t⟫_ℝ +
    ⟪derivWithin v S t,f s t⟫_ℝ
  c B.e₁*y 0+c B.e₂*y 1

private theorem lengthNumerator_hasDeriv {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (y : ℝ²) :
    HasDerivWithinAt (fun r ↦ lengthNumerator B r s y) (lengthNumeratorRate B t s y) (Icc 0 B.T) t := by
  have hv := (curve_time_jets H (f := B.γ) (by simp) s 2 (by decide)).1
  have hf {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      HasDerivWithinAt (f s) (derivWithin (f s) (Icc 0 B.T) t) (Icc 0 B.T) t := by
    simpa only [iteratedDeriv_zero] using (curve_time_jets H hf s 0 (by decide)).1
  have h₁ : HasDerivWithinAt (fun r ↦ ⟪iteratedDeriv 2 (B.γ · r) s,B.e₁ s r⟫_ℝ)
      (⟪iteratedDeriv 2 (B.γ · t) s,derivWithin (B.e₁ s) (Icc 0 B.T) t⟫_ℝ +
        ⟪derivWithin (fun r ↦ iteratedDeriv 2 (B.γ · r) s) (Icc 0 B.T) t,B.e₁ s t⟫_ℝ)
      (Icc 0 B.T) t := hv.inner ℝ (hf (by simp))
  have h₂ : HasDerivWithinAt (fun r ↦ ⟪iteratedDeriv 2 (B.γ · r) s,B.e₂ s r⟫_ℝ)
      (⟪iteratedDeriv 2 (B.γ · t) s,derivWithin (B.e₂ s) (Icc 0 B.T) t⟫_ℝ +
        ⟪derivWithin (fun r ↦ iteratedDeriv 2 (B.γ · r) s) (Icc 0 B.T) t,B.e₂ s t⟫_ℝ)
      (Icc 0 B.T) t := hv.inner ℝ (hf (by simp))
  exact (h₁.mul_const (y 0)).add (h₂.mul_const (y 1))

private theorem lengthRemainder_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let g := speed B.γ t
    let g' := derivWithin (speed B.γ) (Icc 0 B.T) t
    let A := B.area t s y
    fieldDivergence (B.Y · t) (B.point t s y)/2-lengthRate B t =
      A⁻¹*(B.ε*g'*g⁻¹^2*lengthNumerator B t s y-B.ε*g⁻¹*lengthNumeratorRate B t s y/2) := by
  intro g g' A
  let S := Icc 0 B.T
  have Ht := H t ht
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1 t ht
  have hg : 0 < g := gram_speed_pos Ht
  have ha : 0 < A := by
    have h := (Exterior.tubeFactor_bounds (LiftGeometry.large_tube Ht.toIsMovingTube ht) s
      ((mem_ball_zero_iff.mp hy).le.trans (by linarith [LiftGeometry.radius_pos Ht.toIsMovingTube] :
        B.R ≤ 2*B.R))).1
    unfold A FilamentData.area
    exact mul_pos hg ((by norm_num : (0:ℝ) < 1/2).trans_le h)
  have hA (r : ℝ) (hr : r ∈ S) : B.area r s y =
      speed B.γ r - B.ε*(speed B.γ r)⁻¹*lengthNumerator B r s y := by
    simpa only [lengthNumerator,div_eq_mul_inv] using gram_area_eq (H r hr).toIsMovingTube hr s y
  have hD := ((speed_time_jets H ht).1.sub ((((speed_time_jets H ht).1.inv hg.ne').const_mul B.ε).mul
    (lengthNumerator_hasDeriv Ht s y))).congr (fun r hr ↦ hA r hr) (hA t ht)
  have he := (area_material_derivative H ht s hy).derivWithin hU
  have hD' := hD.derivWithin hU
  rw [he] at hD'
  have hdiv : fieldDivergence (B.Y · t) (B.point t s y) =
      A⁻¹*(g'-(B.ε*g⁻¹*lengthNumeratorRate B t s y +
        B.ε*(-g'/g^2)*lengthNumerator B t s y)) := by
    rw [mul_comm (A⁻¹),← div_eq_mul_inv]
    apply (eq_div_iff ha.ne').mpr
    change _ = g'-(B.ε*(-g'/g^2)*lengthNumerator B t s y +
      B.ε*g⁻¹*lengthNumeratorRate B t s y) at hD'
    rw [add_comm]
    exact hD'
  rw [hdiv]
  unfold lengthRate
  change _ - g'/(2*g) = _
  have hAe := hA t ht
  change A = g-B.ε*g⁻¹*lengthNumerator B t s y at hAe
  have hAe' : A*g = g^2-B.ε*lengthNumerator B t s y := by
    rw [hAe]
    field_simp [hg.ne']
  field_simp [ha.ne',hg.ne']
  nlinarith only [congrArg (fun a : ℝ ↦ a*g') hAe']

private def pairFunctional (u v : ℝ) : ℝ² →L[ℝ] ℝ :=
  u • EuclideanSpace.proj 0 + v • EuclideanSpace.proj 1

private theorem pairFunctional_le (u v : ℝ) : ‖pairFunctional u v‖ ≤ |u|+|v| := by
  refine (pairFunctional u v).opNorm_le_bound (by positivity) ?_
  intro y
  change ‖u*y 0+v*y 1‖ ≤ _
  simp only [Real.norm_eq_abs]
  have h₀ : |u*y 0| ≤ |u| * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (EuclideanSpace.abs_apply_le_norm y 0) (abs_nonneg _)
  have h₁ : |v*y 1| ≤ |v| * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (EuclideanSpace.abs_apply_le_norm y 1) (abs_nonneg _)
  exact ((abs_add_le ..).trans (add_le_add h₀ h₁)).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem materialLength_normal_grad {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let b (z : ℝ²) := fieldDivergence (B.Y · t) (B.point t s z)/2-lengthRate B t
    DifferentiableAt ℝ b y ∧ ‖fderiv ℝ b y‖ ≤ (64*K^10+64*K^8+4*K^6+4*K^4)*B.ε := by
  intro b
  let S := Icc 0 B.T
  let g := speed B.γ t
  let g' := derivWithin (speed B.γ) S t
  let x (r : ℝ) := iteratedDeriv 2 (B.γ · r) s
  let x' := derivWithin x S t
  let k (f : ℝ → ℝ → ℝ³) := ⟪x t,f s t⟫_ℝ
  let k' (f : ℝ → ℝ → ℝ³) := ⟪x t,derivWithin (f s) S t⟫_ℝ + ⟪x',f s t⟫_ℝ
  let L := pairFunctional (k B.e₁) (k B.e₂)
  let M := pairFunctional (k' B.e₁) (k' B.e₂)
  let N := (B.ε*g'*g⁻¹^2) • L - (B.ε*g⁻¹/2) • M
  let A (z : ℝ²) := g - B.ε*g⁻¹*L z
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hg : 0 < g := gram_speed_pos Ht
  have he := Ht.scales.2.2.2.1
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hyε := (gram_scaled_radius Ht hd hy₀).1
  have haEq (z : ℝ²) : B.area t s z = A z := by
    rw [gram_area_eq Ht.toIsMovingTube ht s z]
    change _ = g-B.ε*g⁻¹*(k B.e₁*z 0+k B.e₂*z 1)
    unfold g k x
    ring
  have hi : g⁻¹ ≤ K := by
    have h := inv_anti₀ (inv_pos.mpr hK) Ht.speed_mem.1
    rwa [inv_inv] at h
  have hA : K⁻¹/2 ≤ A y := by
    rw [← haEq]
    have h := (Exterior.tubeFactor_bounds (LiftGeometry.large_tube Ht.toIsMovingTube ht) s
      (hy₀.trans (by linarith [LiftGeometry.radius_pos Ht.toIsMovingTube] : B.R ≤ 2*B.R))).1
    unfold FilamentData.area
    exact (by ring : K⁻¹/2 = K⁻¹*(1/2)).le.trans
      (mul_le_mul Ht.speed_mem.1 h (by norm_num) hg.le)
  have ha : 0 < A y := (half_pos (inv_pos.mpr hK)).trans_le hA
  have haInv : (A y)⁻¹ ≤ 2*K := by
    simpa only [inv_div,div_inv_eq_mul] using inv_anti₀ (half_pos (inv_pos.mpr hK)) hA
  have hDF : (fun z ↦ fieldDivergence (B.Y · t) (B.point t s z)/2-lengthRate B t) =ᶠ[𝓝 y]
      fun z ↦ (A z)⁻¹*N z := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [lengthRemainder_eq H ht s hz,haEq]
    dsimp only [N,L,M,lengthNumerator,lengthNumeratorRate]
    change _ = (A z)⁻¹*((B.ε*g'*g⁻¹^2)*(k B.e₁*z 0+k B.e₂*z 1) -
      (B.ε*g⁻¹/2)*(k' B.e₁*z 0+k' B.e₂*z 1))
    unfold k k' x x'
    ring
  have hgd : |g'| ≤ K := (speed_time_jets H ht).2.2.1
  have hFrame {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ‖f s t‖ ≤ K ∧ ‖derivWithin (f s) S t‖ ≤ K := by
    simpa only [iteratedDeriv_zero] using ⟨(curve_time_jets Ht hf s 0 (by decide)).2.2.1,
      (curve_time_jets Ht hf s 0 (by decide)).2.2.2.1⟩
  have hx : ‖x t‖ ≤ K := (curve_time_jets Ht (f := B.γ) (by simp) s 2 (by decide)).2.2.1
  have hx' : ‖x'‖ ≤ K := (curve_time_jets Ht (f := B.γ) (by simp) s 2 (by decide)).2.2.2.1
  have hI {v w : ℝ³} (hv : ‖v‖ ≤ K) (hw : ‖w‖ ≤ K) : |⟪v,w⟫_ℝ| ≤ K^2 :=
    (abs_real_inner_le_norm ..).trans ((mul_le_mul hv hw (norm_nonneg _) hK.le).trans_eq (by ring))
  have hl : ‖L‖ ≤ 2*K^2 := ((pairFunctional_le ..).trans
    (add_le_add (hI hx (hFrame (f := B.e₁) (by simp)).1)
      (hI hx (hFrame (f := B.e₂) (by simp)).1))).trans_eq (by ring)
  have hm₀ {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      |k' f| ≤ 2*K^2 := ((abs_add_le ..).trans
    (add_le_add (hI hx (hFrame hf).2) (hI hx' (hFrame hf).1))).trans_eq (by ring)
  have hm : ‖M‖ ≤ 4*K^2 :=
    ((pairFunctional_le ..).trans (add_le_add (hm₀ (by simp)) (hm₀ (by simp)))).trans_eq (by ring)
  have hci : |B.ε*g⁻¹| ≤ B.ε*K := by
    rw [abs_mul,abs_of_pos he,abs_of_nonneg (inv_nonneg.mpr hg.le)]
    exact mul_le_mul_of_nonneg_left hi he.le
  have hL : ‖(B.ε*g⁻¹) • L‖ ≤ 2*K^3*B.ε := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hci hl (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hn : ‖N‖ ≤ (2*K^5+2*K^3)*B.ε := by
    have h₀ : |B.ε*g'*g⁻¹^2| ≤ B.ε*K*K^2 := by
      rw [abs_mul,abs_mul,abs_of_pos he,abs_of_nonneg (sq_nonneg g⁻¹)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgd he.le)
        (pow_le_pow_left₀ (inv_nonneg.mpr hg.le) hi 2) (sq_nonneg _) (by positivity)
    have h₁ : |B.ε*g⁻¹/2| ≤ B.ε*K/2 := by
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right hci (by norm_num)
    have h₀' : ‖(B.ε*g'*g⁻¹^2) • L‖ ≤ (B.ε*K*K^2)*(2*K^2) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h₀ hl (norm_nonneg _) (by positivity)
    have h₁' : ‖(B.ε*g⁻¹/2) • M‖ ≤ (B.ε*K/2)*(4*K^2) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h₁ hm (norm_nonneg _) (by positivity)
    exact ((norm_sub_le ..).trans (add_le_add h₀' h₁')).trans_eq (by ring)
  let L₁ := (B.ε*g⁻¹) • L
  have hdA : HasFDerivAt A (-L₁) y := by
    have h := (hasFDerivAt_const g y).sub L₁.hasFDerivAt
    rw [zero_sub] at h
    exact h
  have hdF : HasFDerivAt (fun z ↦ (A z)⁻¹*N z) ((A y)⁻¹ • N + (N y) • (-((A y)^2)⁻¹ • -L₁)) y :=
    ((hasDerivAt_inv ha.ne').comp_hasFDerivAt y hdA).mul N.hasFDerivAt
  refine ⟨hdF.differentiableAt.congr_of_eventuallyEq hDF,?_⟩
  change ‖fderiv ℝ (fun z ↦ fieldDivergence (B.Y · t) (B.point t s z)/2-lengthRate B t) y‖ ≤ _
  rw [hDF.fderiv_eq,hdF.fderiv]
  have haI : ‖(A y)⁻¹‖ ≤ 2*K := by simpa only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)] using haInv
  have haI₂ : ‖-((A y)^2)⁻¹‖ ≤ (2*K)^2 := by
    rw [norm_neg,Real.norm_eq_abs,← inv_pow,abs_pow,abs_of_nonneg (inv_nonneg.mpr ha.le)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ha.le) haInv 2
  have hNy : ‖N y‖ ≤ 4*(2*K^5+2*K^3) := by
    refine ((N.le_opNorm y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))).trans ?_
    exact (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hyε (by positivity)).trans_eq (by ring))
  have hfirst : ‖(N y) • (-((A y)^2)⁻¹ • -L₁)‖ ≤
      (4*(2*K^5+2*K^3))*((2*K)^2*(2*K^3*B.ε)) := by
    simp only [norm_smul,norm_neg L₁]
    exact mul_le_mul hNy (mul_le_mul haI₂ hL (norm_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)
  have hsecond : ‖(A y)⁻¹ • N‖ ≤ (2*K)*((2*K^5+2*K^3)*B.ε) := by
    rw [norm_smul]
    exact mul_le_mul haI hn (norm_nonneg _) (by positivity)
  refine ((norm_add_le ..).trans (add_le_add hsecond hfirst)).trans_eq ?_
  ring

private theorem lengthCoefficients_axial {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (y : ℝ²) :
    let F (u : ℝ) := lengthNumerator B t u y
    let G (u : ℝ) := lengthNumeratorRate B t u y
    ∃ z z', HasDerivAt F z s ∧ HasDerivAt G z' s ∧ |z| ≤ 4*K^2*‖y‖ ∧ |z'| ≤ 8*K^2*‖y‖ := by
  intro F G
  let S := Icc 0 B.T
  let v (u : ℝ) := iteratedDeriv 2 (B.γ · t) u
  let V (u : ℝ) := derivWithin (fun r ↦ iteratedDeriv 2 (B.γ · r) u) S t
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hI {x z : ℝ³} (hx : ‖x‖ ≤ K) (hz : ‖z‖ ≤ K) : |⟪x,z⟫_ℝ| ≤ K^2 :=
    (abs_real_inner_le_norm ..).trans ((mul_le_mul hx hz (norm_nonneg _) hK.le).trans_eq (by ring))
  have hcurve {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (k : ℕ) (hk : k ≤ 3) :
      ∃ z, HasDerivAt (iteratedDeriv k (f · t)) z s ∧ ‖z‖ ≤ K ∧ ‖iteratedDeriv k (f · t) s‖ ≤ K := by
    obtain ⟨z,hz,hzB⟩ := gram_curve_section H hf .along s (k := k) hk
    have h : HasDerivWithinAt (iteratedDeriv k (f · t)) z univ s := hz
    exact ⟨z,h.hasDerivAt univ_mem,hzB,(curve_time_jets H hf s k (by omega)).2.2.1⟩
  obtain ⟨v',hv,hv'B,hvB⟩ := hcurve (f := B.γ) (by simp) 2 (by decide)
  obtain ⟨hV,hVB,hV'B⟩ := curve_mixed_section H (f := B.γ) (by simp) s 2 (by decide)
  let V' := derivWithin (fun r ↦ iteratedDeriv 3 (B.γ · r) s) S t
  have hV₁ : HasDerivAt V V' s := hV
  have hOne {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ∃ z z', HasDerivAt (fun u ↦ ⟪v u,f u t⟫_ℝ) z s ∧
        HasDerivAt (fun u ↦ ⟪v u,derivWithin (f u) S t⟫_ℝ+⟪V u,f u t⟫_ℝ) z' s ∧
        |z| ≤ 2*K^2 ∧ |z'| ≤ 4*K^2 := by
    obtain ⟨p,hp,hpB,hnB⟩ := hcurve hf 0 (by decide)
    have hp₀ : HasDerivAt (f · t) p s := by simpa only [iteratedDeriv_zero] using hp
    have hnB' : ‖f s t‖ ≤ K := by simpa only [iteratedDeriv_zero] using hnB
    obtain ⟨hq,hN,hqB⟩ := curve_mixed_section H hf s 0 (by decide)
    let q := derivWithin (fun r ↦ iteratedDeriv 1 (f · r) s) S t
    have hq₀ : HasDerivAt (fun u ↦ derivWithin (f u) S t) q s := by
      simpa only [iteratedDeriv_zero,q] using hq
    have hN₀ : ‖derivWithin (f s) S t‖ ≤ K := by simpa only [iteratedDeriv_zero] using hN
    have hv₀ : HasDerivAt v v' s := hv
    have H₀ := hv₀.inner ℝ hp₀
    have H₁ : HasDerivAt (fun u ↦ ⟪v u,derivWithin (f u) S t⟫_ℝ+⟪V u,f u t⟫_ℝ)
      ((⟪v s,q⟫_ℝ+⟪v',derivWithin (f s) S t⟫_ℝ)+(⟪V s,p⟫_ℝ+⟪V',f s t⟫_ℝ)) s :=
      (hv₀.inner ℝ hq₀).add (hV₁.inner ℝ hp₀)
    refine ⟨_,_,H₀,H₁,?_,?_⟩
    · exact ((abs_add_le ..).trans (add_le_add (hI hvB hpB) (hI hv'B hnB'))).trans_eq (by ring)
    · exact ((abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add (hI hvB hqB) (hI hv'B hN₀)))
        ((abs_add_le ..).trans (add_le_add (hI hVB hpB) (hI hV'B hnB'))))).trans_eq (by ring)
  obtain ⟨z₀,z₀',h₀,h₀',hb₀,hb₀'⟩ := hOne (f := B.e₁) (by simp)
  obtain ⟨z₁,z₁',h₁,h₁',hb₁,hb₁'⟩ := hOne (f := B.e₂) (by simp)
  have hg (i : Fin 2) {v A : ℝ} (hv : |v| ≤ A) : |v*y i| ≤ A*‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul hv (EuclideanSpace.abs_apply_le_norm y i) (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hF : HasDerivAt F (z₀*y 0+z₁*y 1) s := (h₀.mul_const (y 0)).add (h₁.mul_const (y 1))
  have hG : HasDerivAt G (z₀'*y 0+z₁'*y 1) s := (h₀'.mul_const (y 0)).add (h₁'.mul_const (y 1))
  exact ⟨_,_,hF,hG,
    ((abs_add_le ..).trans (add_le_add (hg 0 hb₀) (hg 1 hb₁))).trans_eq (by ring),
    ((abs_add_le ..).trans (add_le_add (hg 0 hb₀') (hg 1 hb₁'))).trans_eq (by ring)⟩

set_option maxHeartbeats 600000 in
theorem materialLength_axial_grad {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let b (u : ℝ) := fieldDivergence (B.Y · t) (B.point t u y)/2-lengthRate B t
    let C := 8*K^6+8*K^4 + 2*K*(K+16*K^3+8*K^5)*(2*K^6+4*K^4+K^5)
    ∃ b', HasDerivAt b b' s ∧ |b'| ≤ C*B.ε*‖y‖ := by
  intro b C
  let g := speed B.γ t
  let g' := derivWithin (speed B.γ) (Icc 0 B.T) t
  let A (u : ℝ) := B.area t u y
  let N (u : ℝ) := B.ε*g'*g⁻¹^2*lengthNumerator B t u y-B.ε*g⁻¹*lengthNumeratorRate B t u y/2
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hg : 0 < g := gram_speed_pos Ht
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have heq (u : ℝ) : b u = (A u)⁻¹*N u := lengthRemainder_eq H ht u hy
  have ha : K⁻¹/2 ≤ A s := by
    have h := (Exterior.tubeFactor_bounds (LiftGeometry.large_tube Ht.toIsMovingTube ht) s
      (hy₀.trans (by linarith [LiftGeometry.radius_pos Ht.toIsMovingTube] : B.R ≤ 2*B.R))).1
    unfold A FilamentData.area
    exact (by ring : K⁻¹/2 = K⁻¹*(1/2)).le.trans
      (mul_le_mul Ht.speed_mem.1 h (by norm_num) hg.le)
  have ha₀ : 0 < A s := (half_pos (inv_pos.mpr hK)).trans_le ha
  have haInv : (A s)⁻¹ ≤ 2*K := by
    simpa only [inv_div,div_inv_eq_mul] using inv_anti₀ (half_pos (inv_pos.mpr hK)) ha
  obtain ⟨a',ha',ha'B⟩ := gram_area_section Ht hd .along s hy₀
  have ha'₀ : HasDerivAt A a' s :=
    (show HasDerivWithinAt A a' univ s from ha').hasDerivAt univ_mem
  obtain ⟨z,z',hF,hG,hFB,hGB⟩ := lengthCoefficients_axial Ht s y
  have hn : HasDerivAt N (B.ε*g'*g⁻¹^2*z-B.ε*g⁻¹*z'/2) s :=
    (hF.const_mul _).sub ((hG.const_mul _).div_const 2)
  have hni : g⁻¹ ≤ K := by
    have h := inv_anti₀ (inv_pos.mpr hK) Ht.speed_mem.1
    rwa [inv_inv] at h
  have hgb : |g'| ≤ K := (speed_time_jets H ht).2.2.1
  have hN₀ : |B.ε*g'*g⁻¹^2*z| ≤ B.ε*K*K^2*(4*K^2*‖y‖) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos he,abs_of_nonneg (sq_nonneg g⁻¹)]
    refine mul_le_mul ?_ hFB (abs_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgb he.le)
      (pow_le_pow_left₀ (inv_nonneg.mpr hg.le) hni 2) (sq_nonneg _) (by positivity)
  have hN₁ : |B.ε*g⁻¹*z'/2| ≤ B.ε*K*(8*K^2*‖y‖)/2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul,abs_mul,
      abs_of_pos he,abs_of_nonneg (inv_nonneg.mpr hg.le)]
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hni he.le)
      hGB (abs_nonneg _) (by positivity)) (by norm_num)
  have hN' : |B.ε*g'*g⁻¹^2*z-B.ε*g⁻¹*z'/2| ≤ (4*K^5+4*K^3)*B.ε*‖y‖ :=
    ((abs_sub ..).trans (add_le_add hN₀ hN₁)).trans_eq (by ring)
  have h₀ : |(A s)⁻¹*(B.ε*g'*g⁻¹^2*z-B.ε*g⁻¹*z'/2)| ≤ 2*K*((4*K^5+4*K^3)*B.ε*‖y‖) := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_mul haInv hN' (abs_nonneg _) (by positivity)
  have hB := materialLength_remainder H ht s hy
  change |b s| ≤ _ at hB
  have h₁ : |a'*(A s)⁻¹*b s| ≤ (K+16*K^3+8*K^5)*(2*K)*((2*K^6+4*K^4+K^5)*B.ε*‖y‖) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_mul (mul_le_mul ha'B haInv (inv_nonneg.mpr ha₀.le) (by positivity)) hB
      (abs_nonneg _) (by positivity)
  have hD₀ := (ha'₀.inv ha₀.ne').mul hn
  have hDer : HasDerivAt b ((A s)⁻¹*(B.ε*g'*g⁻¹^2*z-B.ε*g⁻¹*z'/2)-a'*(A s)⁻¹*b s) s := by
    have hD := hD₀.congr_of_eventuallyEq (Eventually.of_forall heq)
    apply hD.congr_deriv
    rw [heq s]
    change (-a'/(A s)^2)*N s + (A s)⁻¹ * _ = _
    ring
  exact ⟨_,hDer,((abs_sub ..).trans (add_le_add h₀ h₁)).trans_eq (by unfold C; ring)⟩

end GPFilament.LiftRate

end
