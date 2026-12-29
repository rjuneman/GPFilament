/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnection

/-! # Phase and amplitude estimates for the exterior second time pairings -/

@[expose] public noncomputable section

namespace GPFilament.LiftRate

theorem exterior_product_components {r A B E : ℝ} (hr : 1 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    {z m : ℂ} (hzr : |z.re| ≤ A / r^2) (hzi : |z.im| ≤ A / r)
    (hmr : |m.re| ≤ B) (hmi : |m.im| ≤ B / r + E) :
    |(m*z).re| ≤ 2*A*B/r^2 + A*E/r ∧
      |(m*z).im| ≤ 2*A*B/r + A*E/r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp : A/r^2 ≤ A/r :=
    div_le_div_of_nonneg_left hA hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr hr₀.le])
  have hq : B/r ≤ B := div_le_self hB hr
  have hm₀ : 0 ≤ B/r + E := by positivity
  constructor
  · have e₁ : |m.re * z.re| ≤ B * (A/r^2) := by
      rw [abs_mul]
      exact mul_le_mul hmr hzr (abs_nonneg _) hB
    have e₂ : |m.im * z.im| ≤ (B/r + E) * (A/r) := by
      rw [abs_mul]
      exact mul_le_mul hmi hzi (abs_nonneg _) hm₀
    rw [Complex.mul_re]
    exact ((abs_sub _ _).trans (add_le_add e₁ e₂)).trans_eq (by ring)
  · have e₁ : |m.re * z.im| ≤ B * (A/r) := by
      rw [abs_mul]
      exact mul_le_mul hmr hzi (abs_nonneg _) hB
    have e₂ : |m.im * z.re| ≤ (B + E) * (A/r) := by
      rw [abs_mul]
      exact mul_le_mul (hmi.trans (add_le_add_left hq _)) (hzr.trans hp)
        (abs_nonneg _) (add_nonneg hB hE)
    rw [Complex.mul_im]
    exact ((abs_add_le ..).trans (add_le_add e₁ e₂)).trans_eq (by ring)

/-- Separate the components of the second rate before multiplying by `i`. -/
theorem exterior_second_components {r A M δ η : ℝ} (hr : 1 ≤ r)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {G j J x y : ℂ}
    (hGr : |G.re| ≤ A/r^2) (hGi : |G.im| ≤ A/r)
    (hjr : |j.re| ≤ A/r^2) (hji : |j.im| ≤ A/r)
    (hJr : |J.re| ≤ A*(r⁻¹^2+η)) (hJi : |J.im| ≤ A*(r⁻¹^2+δ))
    (hxr : |x.re| ≤ M) (hxi : |x.im| ≤ M/r)
    (hyr : |y.re| ≤ M) (hyi : |y.im| ≤ M/r+δ) :
    let F := J + 2*x*j + (x^2+y)*G
    let C := (2+6*M+4*M^2)*A
    |F.re| ≤ C*(r⁻¹^2+δ/r+η) ∧ |F.im| ≤ C*(r⁻¹+δ) := by
  intro F C
  have hr₀ := zero_lt_one.trans_le hr
  have hMr : M/r ≤ M := div_le_self hM hr
  have hprod {v z U V : ℝ} (hv : |v| ≤ U) (hz : |z| ≤ V) : |v*z| ≤ U*V := by
    rw [abs_mul]
    exact mul_le_mul hv hz (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hxr₂ : |(x^2+y).re| ≤ 2*M^2+M := by
    simp only [pow_two,Complex.add_re,Complex.mul_re]
    exact ((abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add
      (hprod hxr hxr) (hprod (hxi.trans hMr) (hxi.trans hMr)))) hyr)).trans_eq (by ring)
  have hxi₂ : |(x^2+y).im| ≤ (2*M^2+M)/r+δ := by
    simp only [pow_two,Complex.add_im,Complex.mul_im]
    exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      (hprod hxr hxi) (hprod hxi hxr))) hyi)).trans_eq (by ring)
  obtain ⟨hp,hq⟩ := exterior_product_components hr hA (show 0 ≤ 2*M^2+M by positivity) hδ
    hGr hGi hxr₂ hxi₂
  obtain ⟨hp',hq'⟩ := exterior_product_components hr hA hM (le_refl (0:ℝ))
    hjr hji hxr (by simpa only [add_zero] using hxi)
  simp only [mul_zero,zero_div,add_zero] at hp' hq'
  have hH : (2*x*j : ℂ) = 2*(x*j) := by ring
  have he {v : ℂ} : (2*v : ℂ).re = 2*v.re ∧ (2*v : ℂ).im = 2*v.im := by
    simp [Complex.mul_re,Complex.mul_im]
  have hP : |(2*x*j).re| ≤ 4*A*M/r^2 := by
    rw [hH,he.1,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hp' (by norm_num)).trans_eq (by ring)
  have hQ : |(2*x*j).im| ≤ 4*A*M/r := by
    rw [hH,he.2,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hq' (by norm_num)).trans_eq (by ring)
  have hInv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hInv₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr
  have hInv₂ : r⁻¹^2 ≤ r⁻¹ := by
    nlinarith only [mul_nonneg hInv (sub_nonneg.mpr hInv₁)]
  dsimp only [F]
  simp only [Complex.add_re,Complex.add_im]
  constructor
  · refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hJr hP)) hp)).trans ?_
    simp only [C,div_eq_mul_inv,← inv_pow]
    nlinarith only [mul_nonneg (mul_nonneg hM hA) hη,mul_nonneg (mul_nonneg (sq_nonneg M) hA) hη,
      mul_nonneg (mul_nonneg hM hA) (mul_nonneg hδ hInv),
      mul_nonneg (mul_nonneg (sq_nonneg M) hA) (mul_nonneg hδ hInv),
      mul_nonneg hA (sq_nonneg r⁻¹),mul_nonneg hA hη,mul_nonneg hA (mul_nonneg hδ hInv)]
  · refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hJi hQ)) hq)).trans ?_
    simp only [C,div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left hInv₂ hA,
      mul_le_of_le_one_right (mul_nonneg hA hδ) hInv₁,
      mul_nonneg (mul_nonneg hM hA) hδ,mul_nonneg (mul_nonneg (sq_nonneg M) hA) hδ,
      mul_nonneg hA hInv]

/-- The determinant in the time derivative of the connection costs an integrable cubic tail.
The nondecaying second-time terms are kept separate for radial integration. -/
theorem exterior_connection_components {r A B ep eq : ℝ} (hr : 1 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he₁ : 0 ≤ ep)
    {z v : ℂ} {m : ℝ}
    (hzr : |z.re| ≤ A/r^2) (hzi : |z.im| ≤ A/r)
    (hvr : |v.re| ≤ B/r^2 + eq) (hvi : |v.im| ≤ B/r^2 + ep)
    (hm : |m| ≤ B/r + ep) :
    |connectionBracket z v m| ≤
      (2*A*B + 2*A^2*B)/r^3 + (A+2*A^2)*ep/r^2 + A*eq/r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp : A/r^2 ≤ A/r :=
    div_le_div_of_nonneg_left hA hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr hr₀.le])
  have hq : B/r^2 ≤ B/r :=
    div_le_div_of_nonneg_left hB hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr hr₀.le])
  have hz : z.re^2 + z.im^2 ≤ 2*(A/r)^2 := by
    have e₁ := pow_le_pow_left₀ (abs_nonneg _) (hzr.trans hp) 2
    have e₂ := pow_le_pow_left₀ (abs_nonneg _) hzi 2
    rw [sq_abs] at e₁ e₂
    linarith only [e₁,e₂]
  refine (abs_connectionBracket_le z v m).trans ?_
  have h₁ := mul_le_mul hzi hvr (abs_nonneg _) (by positivity : 0 ≤ A/r)
  have h₂ := mul_le_mul hzr (hvi.trans (add_le_add_left hq _))
    (abs_nonneg _) (by positivity : 0 ≤ A/r^2)
  have h₃ := mul_le_mul hm hz (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity : 0 ≤ B/r+ep)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- The two brackets and the differentiated product have the same radial majorant. -/
theorem exterior_connection_majorants {r A M δ η : ℝ} (hr : 1 ≤ r)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {G j J : ℂ} {m m' : ℝ}
    (hGr : |G.re| ≤ A * r⁻¹^2) (hGi : |G.im| ≤ A*r⁻¹)
    (hjr : |j.re| ≤ A * r⁻¹^2) (hji : |j.im| ≤ A*r⁻¹)
    (hJr : |J.re| ≤ A * (r⁻¹^2+η)) (hJi : |J.im| ≤ A * (r⁻¹^2+2*δ))
    (hm : |m| ≤ M*r⁻¹) (hm' : |m'| ≤ M*r⁻¹+δ) :
    let W := r⁻¹^3+δ*r⁻¹^2+η*r⁻¹
    |connectionBracket G j m| ≤ (6*M+6)*A^2*W ∧
      |connectionBracket G J m' - 2*m*(G.re*j.re+G.im*j.im)| ≤ (6*M+6)*A^2*W := by
  intro W
  let v := r⁻¹
  have hr₀ := zero_lt_one.trans_le hr
  have hv : 0 ≤ v := inv_nonneg.mpr hr₀.le
  have hv₁ : v ≤ 1 := (inv_le_one₀ hr₀).mpr hr
  have hv₂ : v^2 ≤ v := by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hv₁)]
  have hs : A*v^2 ≤ A*v := mul_le_mul_of_nonneg_left hv₂ hA
  have hGr₁ := hGr.trans hs
  have hjr₁ := hjr.trans hs
  have hGr₂ := pow_le_pow_left₀ (abs_nonneg _) hGr₁ 2
  have hGi₂ := pow_le_pow_left₀ (abs_nonneg _) hGi 2
  rw [sq_abs] at hGr₂ hGi₂
  have hG₂ : G.re^2+G.im^2 ≤ 2*(A*v)^2 := by linarith only [hGr₂,hGi₂]
  have hW : v^3 ≤ W := by
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hprod {x y U V : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ V) : |x*y| ≤ U*V := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hprod₁ := hprod hGi hjr
  have hprod₂ := hprod hGr hji
  have hnG : |G.re^2+G.im^2| ≤ 2*(A*v)^2 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hG₂
  have hprod₃ := hprod hm hnG
  have hbr : |connectionBracket G j m| ≤ (2+2*M)*A^2*v^3 := by
    refine (abs_connectionBracket_le G j m).trans ?_
    simp only [abs_mul] at hprod₁ hprod₂ hprod₃
    rw [abs_of_nonneg (show 0 ≤ G.re^2+G.im^2 from add_nonneg (sq_nonneg _) (sq_nonneg _))] at hprod₃
    nlinarith only [hprod₁,hprod₂,hprod₃]
  have hcoef : 0 ≤ (2+2*M)*A^2 := by positivity
  have hdiff : |G.re*j.re+G.im*j.im| ≤ 2*(A*v)^2 :=
    ((abs_add_le ..).trans (add_le_add (hprod hGr₁ hjr₁) (hprod hGi hji))).trans_eq (by ring)
  have hcross : |2*m*(G.re*j.re+G.im*j.im)| ≤ 4*M*A^2*v^3 := by
    rw [abs_mul (2*m),abs_mul (2:ℝ) m,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    have HH := mul_le_mul hm hdiff (abs_nonneg _) (mul_nonneg hM hv)
    exact (mul_le_mul_of_nonneg_left HH (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hJr₁ := hprod hGi hJr
  have hJi₁ := hprod hGr (hJi.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hv₂ (2*δ)) hA))
  have hm'₁ := hprod hm' hnG
  have hbr' : |connectionBracket G J m'| ≤ A^2*((2+2*M)*v^3+4*δ*v^2+η*v) := by
    refine (abs_connectionBracket_le G J m').trans ?_
    simp only [abs_mul] at hJr₁ hJi₁ hm'₁
    rw [abs_of_nonneg (show 0 ≤ G.re^2+G.im^2 from add_nonneg (sq_nonneg _) (sq_nonneg _))] at hm'₁
    nlinarith only [hJr₁,hJi₁,hm'₁]
  constructor
  · refine (hbr.trans (mul_le_mul_of_nonneg_left hW hcoef)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ W by dsimp only [W]; positivity)
    exact mul_le_mul_of_nonneg_right (by linarith only [hM]) (sq_nonneg A)
  · have H := ((abs_sub _ _).trans (add_le_add hbr' hcross))
    refine H.trans ?_
    dsimp only [W]
    have hn₁ : 0 ≤ A^2*v^3 := by positivity
    have hn₂ : 0 ≤ A^2*δ*v^2 := by positivity
    have hn₃ : 0 ≤ A^2*η*v := by positivity
    nlinarith only [hn₁,hn₂,hn₃,mul_nonneg hM hn₂,mul_nonneg hM hn₃]

end GPFilament.LiftRate

end
