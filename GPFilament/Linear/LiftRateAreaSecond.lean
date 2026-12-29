/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateArea
public import GPFilament.Linear.LiftRateCurveJets
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftTube

/-! # The second area derivative and the rate of material divergence -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem area_coefficient_jets {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) (s : ℝ) :
    let S := Icc 0 B.T
    let F (r : ℝ) := ⟪iteratedDeriv 2 (B.γ · r) s,f s r⟫_ℝ
    let F' := derivWithin F S
    let F'' := derivWithin F' S t
    HasDerivWithinAt F (F' t) S t ∧ HasDerivWithinAt F' F'' S t ∧
      |F t| ≤ K^2 ∧ |F' t| ≤ 2*K^2 ∧ |F''| ≤ 4*K^2 := by
  intro S F F' F''
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1
  let v (r : ℝ) := iteratedDeriv 2 (B.γ · r) s
  let v' := derivWithin v S
  let n := f s
  let n' := derivWithin n S
  have hv (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt v (v' r) S r :=
    (curve_time_jets (H r hr) (f := B.γ) (by simp) s 2 (by decide)).1
  have hn (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt n (n' r) S r := by
    simpa only [v',n',n,iteratedDeriv_zero] using
      (curve_time_jets (H r hr) hf s 0 (by decide)).1
  have hd (r : ℝ) (hr : r ∈ S) := (hv r hr).inner ℝ (hn r hr)
  have hEq (r : ℝ) (hr : r ∈ S) : F' r = ⟪v r,n' r⟫_ℝ + ⟪v' r,n r⟫_ℝ :=
    (hd r hr).derivWithin (hU r hr)
  obtain ⟨_,hv₁,hvB,hv'B,hv''B⟩ := curve_time_jets Ht (f := B.γ) (by simp) s 2 (by decide)
  have hv₁' : HasDerivWithinAt v' (derivWithin v' S t) S t := hv₁
  obtain ⟨_,hn₁,hnB,hn'B,hn''B⟩ := (show HasDerivWithinAt n (n' t) S t ∧
    HasDerivWithinAt n' (derivWithin n' S t) S t ∧ ‖n t‖ ≤ K ∧ ‖n' t‖ ≤ K ∧
      ‖derivWithin n' S t‖ ≤ K by
      simpa only [n,n',iteratedDeriv_zero] using curve_time_jets Ht hf s 0 (by decide))
  have hd₂ := (((hv t ht).inner ℝ hn₁).add (hv₁'.inner ℝ (hn t ht))).congr
    (fun r hr ↦ hEq r hr) (hEq t ht)
  have hI {x z : ℝ³} (hx : ‖x‖ ≤ K) (hz : ‖z‖ ≤ K) : |⟪x,z⟫_ℝ| ≤ K^2 :=
    (abs_real_inner_le_norm ..).trans ((mul_le_mul hx hz (norm_nonneg _) hK.le).trans_eq (by ring))
  refine ⟨(hd t ht).congr_deriv (hEq t ht).symm,hd₂.differentiableWithinAt.hasDerivWithinAt,
    hI hvB hnB,?_,?_⟩
  · rw [hEq t ht]
    exact ((abs_add_le ..).trans (add_le_add (hI hvB hn'B) (hI hv'B hnB))).trans_eq (by ring)
  · change |derivWithin F' S t| ≤ _
    rw [hd₂.derivWithin (hU t ht)]
    exact ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (hI hvB hn''B) (hI hv'B hn'B)))
      ((abs_add_le ..).trans (add_le_add (hI hv'B hn'B) (hI hv''B hnB))))).trans_eq (by ring)

private theorem reciprocal_speed_jets {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    let S := Icc 0 B.T
    let I (r : ℝ) := (speed B.γ r)⁻¹
    let I' := derivWithin I S
    let I'' := derivWithin I' S t
    HasDerivWithinAt I (I' t) S t ∧ HasDerivWithinAt I' I'' S t ∧
      |I t| ≤ K ∧ |I' t| ≤ K^3 ∧ |I''| ≤ 5*K^5 := by
  intro S I I' I''
  have Ht := H t ht
  let g := speed B.γ
  let g' := derivWithin g S
  let g'' := derivWithin g' S t
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hg : 0 < g t := gram_speed_pos Ht
  have hi : |I t| ≤ K := by
    have h := inv_anti₀ (inv_pos.mpr hK) Ht.speed_mem.1
    rw [inv_inv] at h
    change |(g t)⁻¹| ≤ K
    simpa only [abs_of_nonneg (inv_nonneg.mpr hg.le)] using h
  have hd (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt I (-g' r * (I r)^2) S r := by
    have h := (speed_time_jets H hr).1.inv (gram_speed_pos (H r hr)).ne'
    exact h.congr_deriv (by simp only [I,g,g',S,div_eq_mul_inv,inv_pow])
  have he (r : ℝ) (hr : r ∈ S) : I' r = -g' r * (I r)^2 := (hd r hr).derivWithin (hU r hr)
  have hi₀ := (hd t ht).congr_deriv (he t ht).symm
  obtain ⟨_,hg₁,hg'B,hg''B⟩ := speed_time_jets H ht
  have hg₁' : HasDerivWithinAt g' g'' S t := hg₁
  have hi₁ := ((hg₁'.neg.mul (hi₀.pow 2)).congr (fun r hr ↦ he r hr) (he t ht)).congr_deriv
    (show _ = (-g'')*(I t)^2 - 2*g' t*I t*I' t by
      simp only [Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
      ring)
  have hg'B' : |g' t| ≤ K := hg'B
  have hg''B' : |g''| ≤ 3*K^3 := hg''B
  have hi₂ : |(I t)^2| ≤ K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hi' : |I' t| ≤ K^3 := by
    rw [he t ht,abs_mul,abs_neg]
    exact (mul_le_mul hg'B' hi₂ (abs_nonneg _) hK.le).trans_eq (by ring)
  refine ⟨hi₀,hi₁.differentiableWithinAt.hasDerivWithinAt,hi,hi',?_⟩
  change |derivWithin I' S t| ≤ _
  rw [hi₁.derivWithin (hU t ht)]
  have H₀ : |(-g'')*(I t)^2| ≤ 3*K^3*K^2 := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul hg''B' hi₂ (abs_nonneg _) (by positivity)
  have H₁ : |2*g' t*I t*I' t| ≤ 2*K*K*K^3 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hg'B' (by norm_num)) hi (abs_nonneg _) (by positivity))
      hi' (abs_nonneg _) (by positivity)
  exact ((abs_sub ..).trans (add_le_add H₀ H₁)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem area_time_jets {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    let S := Icc 0 B.T
    let A (r : ℝ) := B.area r s y
    let A' := derivWithin A S
    let A'' := derivWithin A' S t
    HasDerivWithinAt A (A' t) S t ∧ HasDerivWithinAt A' A'' S t ∧
      |A' t| ≤ K+8*K^5+16*K^3 ∧ |A''| ≤ 40*K^7+32*K^5+35*K^3 := by
  intro S A A' A''
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1
  let g := speed B.γ
  let g' := derivWithin g S
  let I (r : ℝ) := (g r)⁻¹
  let I' := derivWithin I S
  let F (f : ℝ → ℝ → ℝ³) (r : ℝ) := ⟪iteratedDeriv 2 (B.γ · r) s,f s r⟫_ℝ
  let J (r : ℝ) := B.ε*y 0*F B.e₁ r + B.ε*y 1*F B.e₂ r
  let J' := derivWithin J S
  have hc (i : Fin 2) : |B.ε*y i| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg he.le]
    exact (mul_le_mul_of_nonneg_left (EuclideanSpace.abs_apply_le_norm y i) he.le).trans
      (gram_scaled_radius Ht hd hy).1
  have hF (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
    fun r hr ↦ area_coefficient_jets H (t := r) hr hf s
  have hD (r : ℝ) (hr : r ∈ S) :=
    (((hF B.e₁ (by simp) r hr).1.const_mul (B.ε*y 0)).add
      ((hF B.e₂ (by simp) r hr).1.const_mul (B.ε*y 1)))
  have heJ (r : ℝ) (hr : r ∈ S) : J' r =
      B.ε*y 0*derivWithin (F B.e₁) S r + B.ε*y 1*derivWithin (F B.e₂) S r :=
    (hD r hr).derivWithin (hU r hr)
  have hJ (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt J (J' r) S r :=
    (hD r hr).congr_deriv (heJ r hr).symm
  have hJ₂ := ((((hF B.e₁ (by simp) t ht).2.1.const_mul (B.ε*y 0)).add
    ((hF B.e₂ (by simp) t ht).2.1.const_mul (B.ε*y 1)))).congr
      (fun r hr ↦ heJ r hr) (heJ t ht)
  have hJB {x z M : ℝ} (hx : |x| ≤ M) (hz : |z| ≤ M) :
      |B.ε*y 0*x+B.ε*y 1*z| ≤ 8*M := by
    have hi (i : Fin 2) {v : ℝ} (hv : |v| ≤ M) : |B.ε*y i*v| ≤ 4*M := by
      rw [abs_mul]
      exact mul_le_mul (hc i) hv (abs_nonneg _) (by norm_num)
    exact ((abs_add_le ..).trans (add_le_add (hi 0 hx) (hi 1 hz))).trans_eq (by ring)
  have h₀ : |J t| ≤ 8*K^2 := (hJB (hF B.e₁ (by simp) t ht).2.2.1
    (hF B.e₂ (by simp) t ht).2.2.1).trans_eq (by ring)
  have h₁ : |J' t| ≤ 16*K^2 := by
    rw [heJ t ht]
    exact (hJB (hF B.e₁ (by simp) t ht).2.2.2.1 (hF B.e₂ (by simp) t ht).2.2.2.1).trans_eq (by ring)
  have h₂ : |derivWithin J' S t| ≤ 32*K^2 := by
    rw [hJ₂.derivWithin (hU t ht)]
    exact (hJB (hF B.e₁ (by simp) t ht).2.2.2.2 (hF B.e₂ (by simp) t ht).2.2.2.2).trans_eq (by ring)
  have hA (r : ℝ) (hr : r ∈ S) : g r - I r*J r = A r := by
    rw [show A r = B.area r s y by rfl,gram_area_eq (H r hr).toIsMovingTube hr s y]
    unfold g I J F
    ring
  have hd₁ (r : ℝ) (hr : r ∈ S) := ((speed_time_jets H hr).1.sub
    ((reciprocal_speed_jets H hr).1.mul (hJ r hr))).congr (fun r hr ↦ (hA r hr).symm) (hA r hr).symm
  have hE (r : ℝ) (hr : r ∈ S) : A' r = g' r - (I' r*J r + I r*J' r) := by
    have h := (hd₁ r hr).derivWithin (hU r hr)
    change A' r = g' r - (I' r*J r + I r*J' r) at h
    exact h
  obtain ⟨_,hg₂,hg₁B,hg₂B⟩ := speed_time_jets H ht
  obtain ⟨hi₁,hi₂,hi₀B,hi₁B,hi₂B⟩ := reciprocal_speed_jets H ht
  have hd₂ := (hg₂.sub ((hi₂.mul (hJ t ht)).add (hi₁.mul hJ₂))).congr
    (fun r hr ↦ hE r hr) (hE t ht)
  refine ⟨(hd₁ t ht).differentiableWithinAt.hasDerivWithinAt,
    hd₂.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · rw [hE t ht]
    have H₀ : |I' t*J t| ≤ K^3*(8*K^2) := by
      rw [abs_mul]
      exact mul_le_mul hi₁B h₀ (abs_nonneg _) (by positivity)
    have H₁ : |I t*J' t| ≤ K*(16*K^2) := by
      rw [abs_mul]
      exact mul_le_mul hi₀B h₁ (abs_nonneg _) hK.le
    exact ((abs_sub ..).trans (add_le_add hg₁B ((abs_add_le ..).trans (add_le_add H₀ H₁)))).trans_eq (by ring)
  · change |derivWithin A' S t| ≤ _
    rw [hd₂.derivWithin (hU t ht)]
    have H₀ : |derivWithin I' S t * J t| ≤ (5*K^5)*(8*K^2) := by
      rw [abs_mul]
      exact mul_le_mul hi₂B h₀ (abs_nonneg _) (by positivity)
    have H₁ : |I' t * J' t| ≤ K^3*(16*K^2) := by
      rw [abs_mul]
      exact mul_le_mul hi₁B h₁ (abs_nonneg _) (by positivity)
    have H₂ : |I t * derivWithin J' S t| ≤ K*(32*K^2) := by
      rw [abs_mul]
      exact mul_le_mul hi₀B h₂ (abs_nonneg _) hK.le
    have hder := hJ₂.derivWithin (hU t ht)
    change derivWithin J' S t = _ at hder
    rw [← hder]
    exact ((abs_sub ..).trans (add_le_add hg₂B ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add H₀ H₁))
      ((abs_add_le ..).trans (add_le_add H₁ H₂)))))).trans_eq (by ring)

/-- One material derivative of the divergence is uniformly bounded in the lift tube. -/
theorem material_divergence_rate {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let b (r : ℝ) := fieldDivergence (B.Y · r) (B.point r s y) / 2
    ∃ b₁, HasDerivWithinAt b b₁ (Icc 0 B.T) t ∧
      |b₁| ≤ K * (40*K^7+32*K^5+35*K^3) + 9*K^2/2 := by
  intro b
  let S := Icc 0 B.T
  let A (r : ℝ) := B.area r s y
  let A' := derivWithin A S
  let A'' := derivWithin A' S t
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hU := uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hA (r : ℝ) (hr : r ∈ S) : K⁻¹/2 ≤ A r := by
    have h := (Exterior.tubeFactor_bounds (LiftGeometry.large_tube (H r hr).toIsMovingTube hr) s
      (hy₀.trans (by linarith [LiftGeometry.radius_pos Ht.toIsMovingTube] : B.R ≤ 2*B.R))).1
    unfold A FilamentData.area
    exact (by ring : K⁻¹/2 = K⁻¹*(1/2)).le.trans
      (mul_le_mul (H r hr).speed_mem.1 h (by norm_num) (gram_speed_pos (H r hr)).le)
  have ha (r : ℝ) (hr : r ∈ S) : 0 < A r := (half_pos (inv_pos.mpr hK)).trans_le (hA r hr)
  have hi : (A t)⁻¹ ≤ 2*K := by
    simpa only [inv_div,div_inv_eq_mul] using inv_anti₀ (half_pos (inv_pos.mpr hK)) (hA t ht)
  have hE (r : ℝ) (hr : r ∈ S) : A' r = 2*b r*A r := by
    have h := (area_material_derivative H hr s hy).derivWithin (hU r hr)
    change A' r = _ at h
    rw [h]
    unfold b A
    ring
  have hb (r : ℝ) (hr : r ∈ S) : A' r/(2*A r) = b r := by
    rw [hE r hr]
    field_simp [(ha r hr).ne']
  obtain ⟨h₁,h₂,_,hB⟩ := area_time_jets H ht hd s hy₀
  change HasDerivWithinAt A (A' t) S t at h₁
  change HasDerivWithinAt A' A'' S t at h₂
  change |A''| ≤ _ at hB
  have hD := ((h₂.div (h₁.const_mul 2) (mul_ne_zero (by norm_num) (ha t ht).ne')).congr
    (fun r hr ↦ (hb r hr).symm) (hb t ht).symm).congr_deriv
    (show (A''*(2*A t) - A' t*(2*A' t))/(2*A t)^2 = A''*(A t)⁻¹/2 - 2*(b t)^2 by
      rw [hE t ht]
      field_simp [(ha t ht).ne'])
  refine ⟨_,hD,?_⟩
  have hb₀ : |b t| ≤ 3*K/2 := by
    unfold b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact LiftStatic.lift_divergence_le Ht _
  have hz : |A''*(A t)⁻¹/2| ≤ (40*K^7+32*K^5+35*K^3)*(2*K)/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_nonneg (inv_nonneg.mpr (ha t ht).le)]
    exact div_le_div_of_nonneg_right (mul_le_mul hB hi (inv_nonneg.mpr (ha t ht).le) (by positivity)) (by norm_num)
  have hb₂ : |2*(b t)^2| ≤ 2*(3*K/2)^2 := by
    rw [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb₀ 2) (by norm_num)
  exact ((abs_sub ..).trans (add_le_add hz hb₂)).trans_eq (by ring)

end GPFilament.LiftRate

end
