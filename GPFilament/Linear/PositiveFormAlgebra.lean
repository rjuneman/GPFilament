/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Absorption of the errors in the diagonal estimate -/

@[expose] public noncomputable section

namespace GPFilament.PositiveForm

def errorMargin (r M J : ℝ) : ℝ := r / (16*(1+M+J+M^2))

def errorConstant (r M J : ℝ) : ℝ :=
  J+3*M+3*M^2+1+(16*M^2+4*M^3)/r

theorem errorMargin_pos {r M J : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    0 < errorMargin r M J := by unfold errorMargin; positivity

theorem errorConstant_pos {r M J : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    0 < errorConstant r M J := by unfold errorConstant; positivity

theorem young_product {x y δ : ℝ} (hδ : 0 < δ) :
    x*y ≤ δ*y^2+x^2/(4*δ) := by
  have h := sq_nonneg (x-2*δ*y)
  have hpos : 0 < 4*δ := by positivity
  have h' : (x*y-δ*y^2)*(4*δ) ≤ x^2 := by nlinarith only [h]
  exact (sub_le_iff_le_add.mp ((le_div_iff₀ hpos).2 h')).trans_eq (add_comm _ _)


theorem absorb_static_errors {r M J e L c q x a d m s₀ m₀ b : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hM₁ : 1 ≤ M) (hJ : 0 ≤ J)
    (he : 0 ≤ e) (hL : 1 ≤ L) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hec : e^2 ≤ c) (hz : e*L ≤ errorMargin r M J)
    (hqz : q*L ≤ errorMargin r M J)
    (hs : s₀ ≤ J*(L*x+c*a+m))
    (hm₀ : m₀ ≤ 2*m+2*M*(c*a))
    (hd₀ : d ≤ M*(x+c*a))
    (hb : r*x - q*s₀ - M*m₀ - 2*M*e*(√a+L*√d)*√x - M*(c*a+e*√a*√d) ≤ b) :
    r/2*x - errorConstant r M J*(c*a+m) ≤ b := by
  let η := errorMargin r M J
  have hM : 0 ≤ M := zero_le_one.trans hM₁
  have hη : 0 < η := errorMargin_pos hr hM hJ
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hca : 0 ≤ c*a := mul_nonneg hc ha
  have hηden : η*(16*(1+M+J+M^2)) = r := by
    unfold η errorMargin
    exact div_mul_cancel₀ _ (by positivity)
  have hη₁ : η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 16*(1+M+J+M^2) by
      nlinarith only [hM,hJ,sq_nonneg M]) hη.le
    rw [mul_one,hηden] at h
    exact h.trans hr₁
  have hηJ : η*J ≤ r/16 := by
    have h := mul_le_mul_of_nonneg_left (show 16*J ≤ 16*(1+M+J+M^2) by
      nlinarith only [hM,sq_nonneg M]) hη.le
    rw [hηden] at h
    linarith only [h]
  have hηM : η*(M+M^2) ≤ r/16 := by
    have h := mul_le_mul_of_nonneg_left (show 16*(M+M^2) ≤ 16*(1+M+J+M^2) by
      nlinarith only [hJ]) hη.le
    rw [hηden] at h
    linarith only [h]
  have hq₁ : q ≤ 1 := ((le_mul_of_one_le_right hq hL).trans hqz).trans hη₁
  have hs₁ : q*s₀ ≤ r/16*x+J*(c*a+m) := by
    refine (mul_le_mul_of_nonneg_left hs hq).trans ?_
    have h₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hqz hJ) hx
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq₁ hJ) (add_nonneg hca hm)
    have h₂ := mul_le_mul_of_nonneg_right hηJ hx
    nlinarith only [h₀,h₁,h₂]
  have hm₁ := mul_le_mul_of_nonneg_left hm₀ hM
  have hεa := mul_le_mul_of_nonneg_right hec ha
  have hcross : 2*M*e*√a*√x ≤ r/16*x+(16*M^2/r)*(c*a) := by
    have h := young_product (x := 2*M*e*√a) (y := √x) (δ := r/16) (by positivity)
    rw [Real.sq_sqrt hx,show (2*M*e*√a)^2 = 4*M^2*(e^2*a) by
      rw [mul_pow,Real.sq_sqrt ha]; ring] at h
    refine h.trans (add_le_add_right ?_ _)
    calc
      _ = (16*M^2/r)*(e^2*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hεa (by positivity)
  have hcross' : 2*M*e*L*√d*√x ≤ r/16*x+M^2*(c*a) := by
    have h := sq_nonneg (√d - √x)
    rw [sub_sq,Real.sq_sqrt hd,Real.sq_sqrt hx] at h
    have ht := mul_le_mul_of_nonneg_left (show 2*√d*√x ≤ d+x by linarith only [h])
      (show 0 ≤ M*(e*L) by positivity)
    have hz' : e*L ≤ 1 := hz.trans hη₁
    have h₀ := mul_le_mul_of_nonneg_left hd₀ (show 0 ≤ M*(e*L) by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
      (show 0 ≤ M+M^2 by positivity)) hx
    have h₂ := mul_le_mul_of_nonneg_right hηM hx
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz' (sq_nonneg M)) hca
    nlinarith only [ht,h₀,h₁,h₂,h₃]
  have hdiag : M*e*√a*√d ≤ r/16*x+(1+4*M^3/r)*(c*a) := by
    have hMp := zero_lt_one.trans_le hM₁
    let δ := r/(16*M)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have h := young_product (x := M*e*√a) (y := √d) hδ
    rw [Real.sq_sqrt hd,show (M*e*√a)^2 = M^2*(e^2*a) by rw [mul_pow,Real.sq_sqrt ha]; ring] at h
    have h₀ := mul_le_mul_of_nonneg_left hd₀ hδ.le
    have hh : δ*M = r/16 := by dsimp only [δ]; field_simp [hMp.ne']
    have h₁ : δ*d ≤ r/16*x+c*a := by
      refine h₀.trans ?_
      rw [← mul_assoc,hh,mul_add]
      exact add_le_add_right (mul_le_of_le_one_left hca (show r/16 ≤ 1 by linarith only [hr₁])) _
    have h₂ : (M^2*(e^2*a))/(4*δ) ≤ (4*M^3/r)*(c*a) := by
      have heq : M^2*(e^2*a)/(4*δ) = (4*M^3/r)*(e^2*a) := by
        dsimp only [δ]
        field_simp [hr.ne',hMp.ne']
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hεa (by positivity)
    exact h.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hcoeff : 0 ≤ M+3*M^2+1+(16*M^2+4*M^3)/r := by positivity
  have hmass := mul_nonneg hcoeff hm
  have hpad : 0 ≤ 2*M*(c*a) := by positivity
  have hrem := mul_nonneg (show 0 ≤ r/4 by positivity) hx
  unfold errorConstant
  simp only [add_div] at hmass ⊢
  nlinarith only [hb,hs₁,hm₁,hcross,hcross',hdiag,hmass,hpad,hrem]

end GPFilament.PositiveForm

end
