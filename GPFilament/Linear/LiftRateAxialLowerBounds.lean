/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateLaplacianBounds
public import GPFilament.Linear.LiftRateExteriorFieldJets
import GPFilament.Linear.LiftRateAxialForcing
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # The lower-order coefficients of the differentiated axial phase equation -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem exterior_dephased_log_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → ∀ s (y : ℝ²),
      ‖y‖ = B.R/2 →
      let f (r : ℝ) (p : Q) := B.v p.1 p.2 r
      let X (r : ℝ) := horizontal (B.e₁ · r) (B.e₂ · r)
      TimeBound (Icc 0 B.T) t (fun r ↦ (along (X r) (f r) (s,y)/f r (s,y)).re) C ∧
        (∀ i : Fin 2, TimeBound (Icc 0 B.T) t
          (fun r ↦ (along (vertical (e i)) (f r) (s,y)/f r (s,y)).re) (C*B.ε)) ∧
        TimeBound (Icc 0 B.T) t (fun r ↦ (tubeLaplacian B r (f r) (s,y)/f r (s,y)).im) (C*B.ε^2) := by
  obtain ⟨A,hA,hAB⟩ := exterior_dephased_mixed_bounds hw K P
  obtain ⟨D,hD,hDB⟩ := tube_laplacian_time_bound K d A hd hA
  let k := max 0 K
  let l := (2*d)⁻¹
  let b := w 1 / 2
  let I := max b⁻¹ (A/b^2)
  let F₀ := k+2*k^2
  let C := 2*I*(A+2*F₀*A+A*l+D)
  have hb : 0 < b := half_pos (hw.pos one_pos)
  have hd₀ := hd.1
  have hI : 0 ≤ I := by unfold I; positivity
  have hF₀ : 0 ≤ F₀ := by unfold F₀ k; positivity
  refine ⟨C,by dsimp only [C,l]; positivity,?_⟩
  intro B μ H t ht hBd he₁ hm s y hy f X
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let D₀ := ball (0:ℝ²) (8*B.d/B.ε)
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he := Ht.scales.2.2.2.1
  have hT := Ht.toIsMovingTube.positive.2.1
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hk : k = K := max_eq_right hK
  have hB := hBd.trans_le hd.2
  obtain ⟨hr,hyR,hi⟩ := macroscopic_circle_bounds Ht hd.1 hBd hy
  have hyD : y ∈ D₀ := mem_ball_zero_iff.mpr (gram_scaled_radius Ht hB (mem_ball_zero_iff.mp hyR).le).2
  have hr₁ := Ht.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hRI : ‖y‖⁻¹ = B.ε*l := hi.trans (div_eq_mul_inv ..)
  have hmb := hAB Ht hB he₁ s y hr hyR
  have hnorm (i j q : ℕ) (hij : i+j ≤ 2) (hq : q ≤ 1) :
      ‖tubeJet B.T B.v i j q s y t‖ ≤ A/‖y‖^i := by
    apply (le_div_iff₀ (pow_pos hr₀ _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le (by linarith : ‖y‖ ≤ 1+‖y‖) i)
      (norm_nonneg _)).trans (hmb i j q hij hq)
  have hF (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (f r) p :=
    ((H r hr).toIsRateBackground.toIsStaticBackground.smooth.2 p ⟨mem_univ _,hyD⟩).contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hyD⟩)
  have hV : TimeBound S t (fun r ↦ f r p) A := by
    refine (mixed_jet_time_bound hT isOpen_ball hyD Ht.tubeSmooth.2.1 ht s (fun _ : Fin 0 ↦ 0)
      (fun j ↦ Fin.elim0 j) 0 (by simpa using hnorm 0 0 0 (by decide) (by decide))
      (by simpa using hnorm 0 0 1 (by decide) (by decide))).congr ht (fun r _ ↦ ?_)
    simp [f,p,tubeJet]
  have hlower : b ≤ ‖f t p‖ := by
    have h := Regional.modulus_bounds Hs hw hm s (mem_ball_zero_iff.mp hyD) hr
    exact (div_le_div_of_nonneg_right
      (hw.toGL.strictMonoOn.monotoneOn (by norm_num) (show ‖y‖ ∈ Ici 0 from norm_nonneg y) hr₁)
      (by norm_num)).trans h.1
  have hInv := hV.complex_inv hb hlower
  obtain ⟨hN,hAng,_,_⟩ := normal_directions_time_bounds hT isOpen_ball hyD Ht.tubeSmooth.2.1 ht s
    (fun q hq ↦ by simpa only [pow_one] using hnorm 1 0 q (by decide) hq)
    (fun q hq ↦ hnorm 2 0 q (by decide) hq)
    (fun q hq ↦ by simpa only [pow_one] using hnorm 1 1 q (by decide) hq)
  have hθ : TimeBound S t (fun r ↦ frameConnection (B.e₁ · r) (B.e₂ · r) s) F₀ := by
    unfold F₀; rw [hk]; exact frameConnection_time_bound Ht s
  have hA₁ : TimeBound S t (fun r ↦ along axialDirection (f r) p) A := by
    refine (mixed_jet_time_bound hT isOpen_ball hyD Ht.tubeSmooth.2.1 ht s (fun _ : Fin 0 ↦ 0)
      (fun j ↦ Fin.elim0 j) 1 (by simpa using hnorm 0 1 0 (by decide) (by decide))
      (by simpa using hnorm 0 1 1 (by decide) (by decide))).congr ht (fun r hr ↦ ?_)
    rw [along_axialDirection_eq ((hF r hr).differentiableAt (by simp)),
      mixed_jet_axial_eq hT isOpen_ball hyD Ht.tubeSmooth.2.1 hr,iteratedDeriv_one]
  have hAng' : TimeBound S t (fun r ↦ along angularDirection (f r) p) A := by
    convert hAng using 1
    field_simp [hr₀.ne']
  have hX : TimeBound S t (fun r ↦ along (X r) (f r) p) (A+2*F₀*A) :=
    (hA₁.sub (hθ.smul hAng')).congr ht (fun _ _ ↦ horizontal_first_eq)
  have hL := hDB H ht hBd s y hy isOpen_ball hyD Ht.tubeSmooth.2.1 hmb
  have hB₀ : 2*(A+2*F₀*A)*I ≤ C := by
    have hL : 0 ≤ A*l+D := by positivity
    unfold C
    nlinarith only [mul_nonneg hI hL]
  have hB₁ : 2*(A*l)*I ≤ C := by
    have hL : 0 ≤ A+2*F₀*A+D := by positivity
    unfold C
    nlinarith only [mul_nonneg hI hL]
  have hB₂ : 2*D*I ≤ C := by
    have hL : 0 ≤ A+2*F₀*A+A*l := by positivity
    unfold C
    nlinarith only [mul_nonneg hI hL]
  refine ⟨?_,fun i ↦ ?_,?_⟩
  · simpa only [div_eq_mul_inv] using (hX.mul hInv).re.mono hB₀
  · have hN' : TimeBound S t (fun r ↦ along (vertical (e i)) (f r) p) (A*l*B.ε) := by
      convert (hN (e i)).1 using 1
      rw [show ‖e i‖ = 1 by simp,mul_one,div_eq_mul_inv,hRI]
      ring
    have hB' : 2*(A*l*B.ε)*I ≤ C*B.ε := by
      linarith only [mul_le_mul_of_nonneg_right hB₁ he.le]
    simpa only [div_eq_mul_inv] using (hN'.mul hInv).re.mono hB'
  · have hB' : 2*(D*B.ε^2)*I ≤ C*B.ε^2 := by
      linarith only [mul_le_mul_of_nonneg_right hB₂ (sq_nonneg B.ε)]
    simpa only [div_eq_mul_inv] using (hL.mul hInv).im.mono hB'

theorem phaseAxialLower_time_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 →
      ∀ s (y : ℝ²), ‖y‖ = B.R/2 →
      let D (r : ℝ) := phaseAxialLower B r (fun z ↦ B.v z.1 z.2 r) (fun z ↦ B.Θ z.1 z.2 r) (s,y)
      TimeBound (Icc 0 B.T) t (fun r ↦ (D r).1) (C*B.ε^2) ∧
        TimeBound (Icc 0 B.T) t (fun r ↦ (D r).2) (C*B.ε^2) := by
  have hd₁ : d ∈ Ioc 0 1 := ⟨hd.1,hd.2.trans (by norm_num)⟩
  obtain ⟨A,hA,hAB⟩ := exterior_dephased_log_bounds hw K P d hd₁
  let k := max 0 K
  let l := (2*d)⁻¹
  let M := (1+2*k)^3+8*k
  let F₀ := k+2*k^2
  let F₁ := 4*k^2
  let G := 2*k+4*k^2*(k+8*k^5+16*k^3)
  let U := 32*k^8
  let I := max 2 (4*(1+8*U))
  let X₁ := 4*G*I*(16*U+16*F₀*U)
  let J := 2*G*X₁+8*G^2*A
  let Z := 2*(M*l^2+4*M*l*A)+8*I*U*M*l
  let W := 4*F₀*M+8*F₀^2*M+2*F₁*M
  let C := A+Z+4*G^2*W+4*J*F₀*M+J
  have hd₀ := hd.1
  have hJ : 0 ≤ J := by dsimp only [J,G,X₁,I,U,F₀,k]; positivity
  have hM : 0 ≤ M := by unfold M k; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z,I,U,l]; positivity
  have hW : 0 ≤ W := by dsimp only [W,F₀,F₁,k]; positivity
  refine ⟨C,by dsimp only [C,G,F₀,k]; positivity,?_⟩
  intro B μ H t ht hBd he₁ hsmall hm s y hy D
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let g (r : ℝ) := inverseMetric B r p
  let X (r : ℝ) := horizontal (B.e₁ · r) (B.e₂ · r)
  let α (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) s
  let α₁ (r : ℝ) := deriv (frameConnection (B.e₁ · r) (B.e₂ · r)) s
  let f (r : ℝ) (z : Q) := B.v z.1 z.2 r
  let φ (r : ℝ) (z : Q) := B.Θ z.1 z.2 r
  let Y (r : ℝ) := (curvatureDirection B r p).2
  let D₀ := ball (0:ℝ²) (8*B.d/B.ε)
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hT := Ht.toIsMovingTube.positive.2.1
  have hBd' := hBd.trans_le hd.2
  have hBd₁ := hBd.trans_le hd₁.2
  obtain ⟨hr,hyR,hi⟩ := macroscopic_circle_bounds Ht hd.1 hBd hy
  have hyR' := (mem_ball_zero_iff.mp hyR).le
  have hyD : y ∈ D₀ := mem_ball_zero_iff.mpr (gram_scaled_radius Ht hBd₁ hyR').2
  have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hRI : ‖y‖⁻¹ = B.ε*l := hi.trans (div_eq_mul_inv ..)
  obtain ⟨hLX,hLN,hLL⟩ := hAB H ht hBd he₁ hm s y hy
  have hFS (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (φ r) p :=
    ((H r hr).toIsRateBackground.toIsStaticBackground.smooth.1 p ⟨mem_univ _,hyD⟩).contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hyD⟩)
  have hnorm (i j q : ℕ) (hi : 1 ≤ i) (hij : i+j ≤ 2) (hq : q ≤ 1) :
      ‖tubeJet B.T B.Θ i j q s y t‖ ≤ M/‖y‖^i := by
    have h' : (1+‖y‖)^i*‖tubeJet B.T B.Θ i j q s y t‖ ≤ M := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
      · exact StaticLift.phase_normal_weighted Ht hBd' hsmall s hyR' hi (by omega)
      · exact normal_time_phase_weighted Ht hBd' hsmall s hyR' hi (by omega)
    apply (le_div_iff₀ (pow_pos hr₀ _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le (by linarith : ‖y‖ ≤ 1+‖y‖) i)
      (norm_nonneg _)).trans h'
  obtain ⟨hN,hAng,hAng₂,hMix⟩ := normal_directions_time_bounds hT isOpen_ball hyD Ht.tubeSmooth.1 ht s
    (fun q hq ↦ by simpa only [pow_one] using hnorm 1 0 q (by decide) (by decide) hq)
    (fun q hq ↦ hnorm 2 0 q (by decide) (by decide) hq)
    (fun q hq ↦ by simpa only [pow_one] using hnorm 1 1 q (by decide) (by decide) hq)
  have hN₀ (i : Fin 2) : TimeBound S t (fun r ↦ along (vertical (e i)) (φ r) p) (M*l*B.ε) := by
    convert (hN (e i)).1 using 1
    rw [show ‖e i‖ = 1 by simp,mul_one,div_eq_mul_inv,hRI]
    ring
  have hN₁ (i : Fin 2) : TimeBound S t (fun r ↦ along (vertical (e i)) (along (vertical (e i)) (φ r)) p)
      (M*l^2*B.ε^2) := by
    convert (hN (e i)).2 using 1
    rw [show ‖e i‖ = 1 by simp,one_pow,mul_one,div_eq_mul_inv,← inv_pow,hRI]
    ring
  have hAng' : TimeBound S t (fun r ↦ along angularDirection (φ r) p) M := by
    convert hAng using 1
    field_simp [hr₀.ne']
  have hAng₂' : TimeBound S t (fun r ↦ along angularDirection (along angularDirection (φ r)) p) (2*M) := by
    convert hAng₂ using 1
    field_simp [hr₀.ne']
    ring
  have hMix' : TimeBound S t (fun r ↦ along axialDirection (along angularDirection (φ r)) p) M := by
    convert hMix using 1
    field_simp [hr₀.ne']
  have hg : TimeBound S t g (G*B.ε) := by unfold G; rw [hk]; exact inverseMetric_time_bound H ht hBd₁ s hyR
  have hg₂ : TimeBound S t (fun r ↦ g r^2) (2*G^2*B.ε^2) := by
    convert hg.mul hg using 1
    · funext r; exact pow_two _
    · ring
  have hgX : TimeBound S t (fun r ↦ along (X r) (inverseMetric B r) p) (X₁*B.ε) := by
    unfold X₁ G I F₀ U; rw [hk]
    exact horizontal_inverseMetric_time_bound H ht hBd₁ s hyR
  have hα : TimeBound S t α F₀ := by unfold F₀; rw [hk]; exact frameConnection_time_bound Ht s
  have hα₁ : TimeBound S t α₁ F₁ := by unfold F₁; rw [hk]; exact connection_axial_time_bound H ht s
  have hα₂ : TimeBound S t (fun r ↦ α r^2) (2*F₀^2) := by
    convert hα.mul hα using 1
    · funext r; exact pow_two _
    · ring
  have hY (i : Fin 2) : TimeBound S t (fun r ↦ Y r i) (2*I*U*B.ε) := by
    unfold I U; rw [hk]; exact curvature_coeff_time_bound H ht hBd₁ s hyR i
  have hb : TimeBound S t (fun r ↦ (D r).1) (J*B.ε^2) := by
    have h := (hg.mul hgX).add ((hg₂.mul hLX).const_smul 2)
    have heq (r : ℝ) (_hr : r ∈ S) : (D r).1 =
      g r*along (X r) (inverseMetric B r) p+(2:ℝ) • (g r^2*(along (X r) (f r) p/f r p).re) := by
      dsimp only [D,phaseAxialLower,p,g,X,f]
      rw [smul_eq_mul]
      ring
    convert h.congr ht heq using 1
    simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    unfold J; ring
  have hNormal (i : Fin 2) : TimeBound S t (fun r ↦ along (vertical (e i)) (along (vertical (e i)) (φ r)) p
      +2*(along (vertical (e i)) (φ r) p*(along (vertical (e i)) (f r) p / f r p).re))
      ((M*l^2+4*M*l*A)*B.ε^2) := by
    have h := (hN₁ i).add (((hN₀ i).mul (hLN i)).const_smul 2)
    convert h using 1
    simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hC₁ : TimeBound S t (fun r ↦ along (curvatureDirection B r) (φ r) p) (8*I*U*M*l*B.ε^2) := by
    have h := (((hY 0).smul (hN₀ 0)).add ((hY 1).smul (hN₀ 1))).congr ht
      (fun r hr ↦ along_curvature_coords_eq ((hFS r hr).differentiableAt (by simp)))
    convert h using 1
    ring
  have hE := (((hLL.add ((hNormal 0).add (hNormal 1))).add hC₁).add
    (hg₂.mul (((((hα.const_smul 2).neg).mul hMix').add (hα₂.mul hAng₂')).sub (hα₁.mul hAng')))).sub
    ((hb.mul hα).mul hAng')
  constructor
  · refine hb.mono (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact le_add_of_nonneg_left (by dsimp only [G,F₀,k]; positivity)
  · have heq (r : ℝ) (_hr : r ∈ S) : (D r).2 =
        (tubeLaplacian B r (f r) p/f r p).im+
          ((along (vertical (e 0)) (along (vertical (e 0)) (φ r)) p+
            2*(along (vertical (e 0)) (φ r) p*(along (vertical (e 0)) (f r) p/f r p).re))+
          (along (vertical (e 1)) (along (vertical (e 1)) (φ r)) p+
            2*(along (vertical (e 1)) (φ r) p*(along (vertical (e 1)) (f r) p/f r p).re)))+
          along (curvatureDirection B r) (φ r) p+
          g r^2*(-((2:ℝ) • α r)*along axialDirection (along angularDirection (φ r)) p+
            α r^2*along angularDirection (along angularDirection (φ r)) p-α₁ r*along angularDirection (φ r) p)-
          ((D r).1*α r)*along angularDirection (φ r) p := by
      dsimp only [D,phaseAxialLower,p,g,f,φ,α,α₁,X]
      simp only [Fin.sum_univ_two,smul_eq_mul]
      ring
    refine (hE.congr ht heq).mono ?_
    simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    unfold C Z W
    nlinarith only [mul_nonneg hJ (sq_nonneg B.ε)]

end GPFilament.LiftRate

end
