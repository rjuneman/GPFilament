/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateGeometryBounds
public import GPFilament.Linear.LiftRateDirectionJets
public import GPFilament.Linear.LiftRateAxialLaplacian
import GPFilament.Linear.LiftRateAxialForcing
import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.LiftTube

/-! # The time bound for the dephased tube Laplacian on a macroscopic circle -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative along a field depends only on the value of the field at the point. -/
private theorem along_eq_of_direction {X Y : Q → Q} {f : Q → E} {p : Q}
    (h : X p = Y p) : along X f p = along Y f p := congrArg (fderiv ℝ f p) h

theorem along_curvature_coords_eq {B : FilamentData} {t s : ℝ} {y : ℝ²} {f : Q → E}
    (hf : DifferentiableAt ℝ f (s,y)) :
    let z := (curvatureDirection B t (s,y)).2
    along (curvatureDirection B t) f (s,y) = z 0 • along (vertical (e 0)) f (s,y)+
      z 1 • along (vertical (e 1)) f (s,y) := by
  intro z
  have hz : z = z 0 • e 0+z 1 • e 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hN (v : ℝ²) : along (vertical v) f (s,y) = fderiv ℝ (fun u ↦ f (s,u)) y v :=
    along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (s,y)) v hf
  have h : along (curvatureDirection B t) f (s,y) = along (vertical z) f (s,y) :=
    along_eq_of_direction rfl
  rw [h,hN,hN,hN]
  conv_lhs => rw [hz]
  rw [map_add,map_smul,map_smul]

theorem horizontal_first_eq {B : FilamentData} {r s : ℝ} {y : ℝ²} {f : Q → E} :
    along (horizontal (B.e₁ · r) (B.e₂ · r)) f (s,y) = along axialDirection f (s,y)-
      frameConnection (B.e₁ · r) (B.e₂ · r) s • along angularDirection f (s,y) := by
  rw [horizontal_eq_axial_angular,along_sub_dir,along_smul_dir]

theorem tube_laplacian_time_bound (K d C : ℝ) (hd : d ∈ Ioc 0 1) (hC : 0 ≤ C) :
    ∃ A ≥ 0, ∀ {w P B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → ∀ s (y : ℝ²), ‖y‖ = B.R/2 →
      ∀ {D : Set ℝ²}, IsOpen D → y ∈ D → ∀ {f : ℝ → ℝ² → ℝ → ℂ},
      ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2) ((univ ×ˢ D) ×ˢ Icc 0 B.T) →
      (∀ i k q, i+k ≤ 2 → q ≤ 1 → (1+‖y‖)^i*‖tubeJet B.T f i k q s y t‖ ≤ C) →
      let F (r : ℝ) (p : Q) := f p.1 p.2 r
      TimeBound (Icc 0 B.T) t (fun r ↦ tubeLaplacian B r (F r) (s,y)) (A*B.ε^2) := by
  let k := max 0 K
  let l := (2*d)⁻¹
  let M := 32*k^8
  let F₀ := k+2*k^2
  let F₁ := 4*k^2
  let G := 2*k+4*k^2*(k+8*k^5+16*k^3)
  let I := max 2 (4*(1+8*M))
  let H₀ := 4*G*I*(16*M+16*F₀*M)
  let N := 2*C*l^2+8*I*M*C*l
  let X₀ := C+2*F₀*C
  let X₂ := C+4*F₀*C+8*F₀^2*C+2*F₁*C
  let A := N+4*G^2*X₂+4*G*H₀*X₀
  have hd₀ := hd.1
  refine ⟨A,by dsimp only [A,N,X₀,X₂,G,H₀,I,F₀,F₁,M,l,k]; positivity,?_⟩
  intro w P B μ H t ht hBd s y hy D hD hyD f hf hb F
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let α (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) s
  let α₁ (r : ℝ) := deriv (frameConnection (B.e₁ · r) (B.e₂ · r)) s
  let X (r : ℝ) := horizontal (B.e₁ · r) (B.e₂ · r)
  let g (r : ℝ) := inverseMetric B r p
  let Z (r : ℝ) := (curvatureDirection B r p).2
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hk : k = K := max_eq_right hK
  have hT := Ht.toIsMovingTube.positive.2.1
  have hB := hBd.trans_le hd.2
  obtain ⟨hr,hyR,hi⟩ := macroscopic_circle_bounds Ht hd.1 hBd hy
  have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hRI : ‖y‖⁻¹ = B.ε*l := hi.trans (div_eq_mul_inv ..)
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hp : ‖p.2‖ ≤ Regional.radius B := (mem_ball_zero_iff.mp hyR).le.trans hR.le
  have hα : TimeBound S t α F₀ := by unfold F₀; rw [hk]; exact frameConnection_time_bound Ht s
  have hα₁ : TimeBound S t α₁ F₁ := by unfold F₁; rw [hk]; exact connection_axial_time_bound H ht s
  have hg : TimeBound S t g (G*B.ε) := by unfold G; rw [hk]; exact inverseMetric_time_bound H ht hB s hyR
  have hgX : TimeBound S t (fun r ↦ along (X r) (inverseMetric B r) p) (H₀*B.ε) := by
    unfold H₀ G I F₀ M; rw [hk]
    exact horizontal_inverseMetric_time_bound H ht hB s hyR
  have hZ (i : Fin 2) : TimeBound S t (fun r ↦ Z r i) (2*I*M*B.ε) := by
    unfold I M; rw [hk]; exact curvature_coeff_time_bound H ht hB s hyR i
  have hFS (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (F r) p := by
    have hp : p ∈ (univ : Set ℝ) ×ˢ D := ⟨mem_univ _,hyD⟩
    exact ((hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨hp,hr⟩)) p hp).contDiffAt ((isOpen_univ.prod hD).mem_nhds hp)
  have hnorm (i k q : ℕ) (hik : i+k ≤ 2) (hq : q ≤ 1) : ‖tubeJet B.T f i k q s y t‖ ≤ C/‖y‖^i := by
    apply (le_div_iff₀ (pow_pos hr₀ _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le (by linarith : ‖y‖ ≤ 1+‖y‖) i)
      (norm_nonneg _)).trans (hb i k q hik hq)
  obtain ⟨hN,hAng,hAng₂,hMix⟩ := normal_directions_time_bounds hT hD hyD hf ht s
    (fun q hq ↦ by simpa only [pow_one] using hnorm 1 0 q (by decide) hq)
    (fun q hq ↦ hnorm 2 0 q (by decide) hq)
    (fun q hq ↦ by simpa only [pow_one] using hnorm 1 1 q (by decide) hq)
  have hN₀ (i : Fin 2) : TimeBound S t (fun r ↦ along (vertical (e i)) (F r) p) (C*l*B.ε) := by
    convert (hN (e i)).1 using 1
    rw [show ‖e i‖ = 1 by simp,mul_one,div_eq_mul_inv,hRI]
    ring
  have hN₁ (i : Fin 2) : TimeBound S t (fun r ↦ along (vertical (e i)) (along (vertical (e i)) (F r)) p)
      (C*l^2*B.ε^2) := by
    convert (hN (e i)).2 using 1
    rw [show ‖e i‖ = 1 by simp,one_pow,mul_one,div_eq_mul_inv,← inv_pow,hRI]
    ring
  have hAng' : TimeBound S t (fun r ↦ along angularDirection (F r) p) C := by
    convert hAng using 1
    field_simp [hr₀.ne']
  have hAng₂' : TimeBound S t (fun r ↦ along angularDirection (along angularDirection (F r)) p) (2*C) := by
    convert hAng₂ using 1
    field_simp [hr₀.ne']
    ring
  have hMix' : TimeBound S t (fun r ↦ along axialDirection (along angularDirection (F r)) p) C := by
    convert hMix using 1
    field_simp [hr₀.ne']
  have hAx (j : ℕ) (hj : j ≤ 2) : TimeBound S t (fun r ↦ iteratedDeriv j (fun u ↦ f u y r) s) C := by
    refine (mixed_jet_time_bound hT hD hyD hf ht s (fun _ : Fin 0 ↦ 0) (fun u ↦ Fin.elim0 u) j
      (by simpa only [pow_zero,one_mul] using hb 0 j 0 (by omega) (by decide))
      (by simpa only [pow_zero,one_mul] using hb 0 j 1 (by omega) (by decide))).congr ht (fun r hr ↦ ?_)
    exact (mixed_jet_axial_eq hT hD hyD hf hr s j _).symm
  have hA₁ : TimeBound S t (fun r ↦ along axialDirection (F r) p) C :=
    (hAx 1 (by decide)).congr ht fun r hr ↦ by
      simpa only [iteratedDeriv_one] using along_axialDirection_eq ((hFS r hr).differentiableAt (by simp))
  have hA₂ : TimeBound S t (fun r ↦ along axialDirection (along axialDirection (F r)) p) C :=
    (hAx 2 (by decide)).congr ht fun r hr ↦ along_axialDirection_two_eq ((hFS r hr).of_le (by simp))
  have hX₁ : TimeBound S t (fun r ↦ along (X r) (F r) p) X₀ :=
    (hA₁.sub (hα.smul hAng')).congr ht fun _ _ ↦ horizontal_first_eq
  have hX₂ : TimeBound S t (fun r ↦ along (X r) (along (X r) (F r)) p) X₂ := by
    have ha₂ : TimeBound S t (fun r ↦ α r^2) (2*F₀^2) := by
      convert hα.mul hα using 1
      · funext r; exact pow_two _
      · ring
    have h := (((hA₂.sub (((hα.const_smul 2)).smul hMix')).add (ha₂.smul hAng₂')).sub
      (hα₁.smul hAng')).congr ht (fun r hr ↦ horizontal_square_expand (H r hr).toIsRateBackground.toIsStaticBackground (hFS r hr))
    convert h using 1
    simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    unfold X₂; ring
  have hT₂ : TimeBound S t (fun r ↦ along (tangentDirection B r) (along (tangentDirection B r) (F r)) p)
      ((4*G^2*X₂+4*G*H₀*X₀)*B.ε^2) := by
    have hg₂ : TimeBound S t (fun r ↦ g r^2) (2*(G*B.ε)^2) := by
      convert hg.mul hg using 1
      · funext r; exact pow_two _
      · ring
    have h := ((hg₂.smul hX₂).add ((hg.mul hgX).smul hX₁)).congr ht
      (fun r hr ↦ tangent_square_expand (H r hr).toIsRateBackground.toIsStaticBackground hp (hFS r hr))
    convert h using 1
    ring
  have hG₁ : TimeBound S t (fun r ↦ along (curvatureDirection B r) (F r) p) (8*I*M*C*l*B.ε^2) := by
    have h := (((hZ 0).smul (hN₀ 0)).add ((hZ 1).smul (hN₀ 1))).congr ht
      (fun r hr ↦ along_curvature_coords_eq ((hFS r hr).differentiableAt (by simp)))
    convert h using 1
    ring
  have h := (((hN₁ 0).add (hN₁ 1)).add hG₁).add hT₂
  have hEq (r : ℝ) (_hr : r ∈ S) : tubeLaplacian B r (F r) p =
    (along (vertical (e 0)) (along (vertical (e 0)) (F r)) p+
      along (vertical (e 1)) (along (vertical (e 1)) (F r)) p+along (curvatureDirection B r) (F r) p)+
      along (tangentDirection B r) (along (tangentDirection B r) (F r)) p := by
    simp only [tubeLaplacian,Fin.sum_univ_two]
  convert h.congr ht hEq using 1
  unfold A N
  ring

end GPFilament.LiftRate

end
