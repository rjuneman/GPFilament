/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRealLogBounds
import GPFilament.Linear.LiftRateCurveJets
import GPFilament.Linear.LiftRateMetricJets
import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.LiftTube

/-! # Time bounds for the spatial coefficients of the horizontal and curvature directions -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem curve_time_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ → ℝ → ℝ³} (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
    (s : ℝ) {k : ℕ} (hk : k ≤ 4) :
    TimeBound (Icc 0 B.T) t (fun r ↦ iteratedDeriv k (f · r) s) K := by
  have h := curve_time_jets H hf s k hk
  exact ⟨h.2.2.1,_,h.1,h.2.2.2.1⟩

theorem connection_axial_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) :
    TimeBound (Icc 0 B.T) t (fun r ↦ deriv (frameConnection (B.e₁ · r) (B.e₂ · r)) s) (4*K^2) := by
  have Ht := H t ht
  have hE (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (j : ℕ) (hj : j ≤ 4) := curve_time_bound Ht hf s hj
  have h₀ := (hE B.e₁ (by simp) 2 (by decide)).inner (hE B.e₂ (by simp) 0 (by decide))
  have h₁ := (hE B.e₁ (by simp) 1 (by decide)).inner (hE B.e₂ (by simp) 1 (by decide))
  have hEq (r : ℝ) (hr : r ∈ Icc 0 B.T) : deriv (frameConnection (B.e₁ · r) (B.e₂ · r)) s =
      ⟪iteratedDeriv 2 (B.e₁ · r) s,iteratedDeriv 0 (B.e₂ · r) s⟫_ℝ+
        ⟪iteratedDeriv 1 (B.e₁ · r) s,iteratedDeriv 1 (B.e₂ · r) s⟫_ℝ := by
    have h₀ := (((H r hr).tube.framed.smooth_fst.deriv' (n := ∞)).differentiable (by simp) s).hasDerivAt
    have h₁ := ((H r hr).tube.framed.smooth_snd.differentiable (by simp) s).hasDerivAt
    have hh := (h₀.inner ℝ h₁).deriv
    change deriv (frameConnection (B.e₁ · r) (B.e₂ · r)) s = _ at hh
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,add_comm] using hh
  convert (h₀.add h₁).congr ht hEq using 1
  ring

theorem tubeCurvature_coords {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) (i : Fin 2) :
    tubeCurvature B t s i = (B.ε/(speed B.γ t)^2)*⟪iteratedDeriv 2 (B.γ · t) s,StaticLift.liftFrame B i s t⟫_ℝ := by
  let γ := (B.γ · t)
  let g := speed B.γ t
  have he := H.scales.2.2.2.1
  have hg := gram_speed_pos H
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hγ : ContDiff ℝ ∞ γ := contDiffOn_univ.mp <|
    (H.frameSmooth B.γ (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ ⟨hz,ht⟩)
  have h₁ : deriv (B.ε⁻¹ • γ) = B.ε⁻¹ • deriv γ :=
    funext fun z ↦ deriv_const_smul B.ε⁻¹ (hγ.differentiable (by simp) z)
  have h₂ : deriv (deriv (B.curve t)) s = B.ε⁻¹ • iteratedDeriv 2 γ s := by
    change deriv (deriv (B.ε⁻¹ • γ)) s = _
    rw [h₁,deriv_const_smul _ ((hγ.deriv' (n := ∞)).differentiable (by simp) s)]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  have hEq (f : ℝ³) : ⟪deriv (deriv (B.curve t)) s,f⟫_ℝ/(g/B.ε)^2 =
      (B.ε/g^2)*⟪iteratedDeriv 2 γ s,f⟫_ℝ := by
    rw [h₂,real_inner_smul_left]
    field_simp [he.ne',show g ≠ 0 from hg.ne']
  fin_cases i
  · exact hEq (B.e₁ s t)
  · exact hEq (B.e₂ s t)

theorem tubeCurvature_axial_coords {w K P B μ t} (H : IsLiftBackground w K P B μ t) (s : ℝ) (i : Fin 2) :
    deriv (tubeCurvature B t) s i = (B.ε/(speed B.γ t)^2)*
      (⟪iteratedDeriv 3 (B.γ · t) s,StaticLift.liftFrame B i s t⟫_ℝ+
        ⟪iteratedDeriv 2 (B.γ · t) s,deriv (StaticLift.liftFrame B i · t) s⟫_ℝ) := by
  let γ := (B.γ · t)
  let n := (StaticLift.liftFrame B i · t)
  let G := B.ε/(speed B.γ t)^2
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hE (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ContDiff ℝ ∞ (f · t) := contDiffOn_univ.mp <|
    (H.frameSmooth f hf).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ ⟨hz,ht⟩)
  have hg := ((hE B.γ (by simp)).deriv' (n := ∞)).deriv' (n := ∞)
  have hn := hE (StaticLift.liftFrame B i) (StaticLift.liftFrame_mem B i)
  have hG := ((((hg.differentiable (by simp) s).hasDerivAt).inner ℝ
    ((hn.differentiable (by simp) s).hasDerivAt)).const_mul G)
  have hD (j : Fin 2) : ContDiff ℝ ∞ (fun v ↦ tubeCurvature B t v j) := by
    simp_rw [tubeCurvature_coords H]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact contDiff_const.mul (hg.inner ℝ (hE (StaticLift.liftFrame B j) (StaticLift.liftFrame_mem B j)))
  have hκ : DifferentiableAt ℝ (tubeCurvature B t) s := by
    have h := (differentiableAt_pi.mpr fun j ↦ (hD j).differentiable (by simp) s)
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp s h
  have hh := ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s hκ.hasDerivAt).deriv
  change deriv (fun v ↦ tubeCurvature B t v i) s = deriv (tubeCurvature B t) s i at hh
  rw [← hh]
  simp_rw [tubeCurvature_coords H]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,add_comm]
  exact hG.deriv

theorem tubeCurvature_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) :
    let M := 32*K^8
    TimeBound (Icc 0 B.T) t (fun r ↦ tubeCurvature B r s) (M*B.ε) ∧
      TimeBound (Icc 0 B.T) t (fun r ↦ deriv (tubeCurvature B r) s) ((2*M)*B.ε) := by
  intro M
  let S := Icc 0 B.T
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hK := gram_background_K Ht
  have hK₀ := zero_lt_one.trans_le hK
  let g := speed B.γ
  have hg : TimeBound S t g K :=
    ⟨by rw [Real.norm_eq_abs,abs_of_pos (gram_speed_pos Ht)]; exact Ht.speed_mem.2,
      _,(speed_time_jets H ht).1,by simpa only [Real.norm_eq_abs] using (speed_time_jets H ht).2.2.1⟩
  have hh : TimeBound S t (fun r ↦ (g r)⁻¹) (K^3) := by
    have hl : 0 < K⁻¹ := inv_pos.mpr hK₀
    have h := hg.real_inv hl (by rw [abs_of_pos (gram_speed_pos Ht)]; exact Ht.speed_mem.1)
    refine h.mono ?_
    rw [inv_inv,div_eq_mul_inv,← inv_pow,inv_inv]
    exact max_le ((by simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ (3:ℕ) by decide)))
      (by ring_nf; exact le_rfl)
  have hC : TimeBound S t (fun r ↦ B.ε/(g r)^2) (2*K^6*B.ε) := by
    have h := (hh.mul hh).const_smul B.ε
    rw [abs_of_pos he] at h
    convert h using 1
    · funext r; rw [smul_eq_mul,div_eq_mul_inv,← inv_pow,pow_two]
    · ring
  have hE (i : Fin 2) (j : ℕ) (hj : j ≤ 1) := curve_time_bound Ht
    (StaticLift.liftFrame_mem B i) s (k := j) (by omega)
  have hΓ (j : ℕ) (hj : j ≤ 3) : TimeBound S t (fun r ↦ iteratedDeriv j (B.γ · r) s) K :=
    curve_time_bound Ht (by simp) s (by omega)
  have hv (i : Fin 2) : TimeBound S t (fun r ↦ tubeCurvature B r s i) (8*K^8*B.ε) := by
    have h := hC.mul ((hΓ 2 (by decide)).inner (hE i 0 (by decide)))
    simp only [iteratedDeriv_zero] at h
    convert h.congr ht (fun r hr ↦ tubeCurvature_coords (H r hr) s i) using 1
    ring
  have hd (i : Fin 2) : TimeBound S t (fun r ↦ deriv (tubeCurvature B r) s i) (16*K^8*B.ε) := by
    have h := hC.mul (((hΓ 3 (by decide)).inner (hE i 0 (by decide))).add
      ((hΓ 2 (by decide)).inner (hE i 1 (by decide))))
    simp only [iteratedDeriv_zero,iteratedDeriv_one] at h
    convert h.congr ht (fun r hr ↦ tubeCurvature_axial_coords (H r hr) s i) using 1
    ring
  have hVec {f : ℝ → ℝ²} {A : ℝ} (hA : 0 ≤ A) (hv : ∀ i : Fin 2, TimeBound S t (fun r ↦ f r i) A) :
      TimeBound S t f (4*A) := by
    have hEq (r : ℝ) (_hr : r ∈ S) : f r = f r 0 • e 0 + f r 1 • e 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    have h₀ := (hv 0).smul (TimeBound.of_const (e 0) (by simp : ‖e 0‖ ≤ 1))
    have h₁ := (hv 1).smul (TimeBound.of_const (e 1) (by simp : ‖e 1‖ ≤ 1))
    have h := (h₀.add h₁).congr ht hEq
    convert h using 1
    ring
  constructor
  · convert hVec (by positivity) hv using 1
    unfold M; ring
  · convert hVec (by positivity) hd using 1
    unfold M; ring

theorem horizontal_inverseMetric_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let M := 32*K^8
    let F := K+2*K^2
    let G := 2*K+4*K^2*(K+8*K^5+16*K^3)
    let I := max 2 (4*(1+8*M))
    TimeBound (Icc 0 B.T) t
      (fun r ↦ along (horizontal (B.e₁ · r) (B.e₂ · r)) (inverseMetric B r) (s,y))
        (4*G*I*(16*M+16*F*M)*B.ε) := by
  intro M F G I
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let h (r : ℝ) := tubeMetric B r p
  let g (r : ℝ) := inverseMetric B r p
  let X (r : ℝ) := horizontal (B.e₁ · r) (B.e₂ · r)
  let κ (r : ℝ) := tubeCurvature B r s
  let κ₁ (r : ℝ) := deriv (tubeCurvature B r) s
  let α (r : ℝ) := frameConnection (B.e₁ · r) (B.e₂ · r) s
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have hM : 0 ≤ M := by unfold M; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hp (r : ℝ) (hr : r ∈ S) : ‖p.2‖ ≤ Regional.radius B := by
    have hR : B.R < Regional.radius B := by
      rw [Regional.radius,LiftGeometry.radius_eq]
      linarith only [LiftGeometry.radius_pos (H r hr).toIsMovingTube]
    exact (mem_ball_zero_iff.mp hy).le.trans hR.le
  have hεr := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).1
  have hκ := tubeCurvature_time_bound H ht s
  have hα : TimeBound S t α F := frameConnection_time_bound Ht s
  have hg : TimeBound S t g (G*B.ε) := inverseMetric_time_bound H ht hd s hy
  have hZ (f : ℝ → ℝ²) {C : ℝ} (hC : 0 ≤ C) (hf : TimeBound S t f (C*B.ε)) (v : ℝ²) (hv : ‖v‖ ≤ ‖y‖) :
      TimeBound S t (fun r ↦ ⟪f r,v⟫_ℝ) (8*C) := by
    refine (hf.inner (TimeBound.of_const v hv)).mono ?_
    calc
      _ = (2*C)*(B.ε*‖y‖) := by ring
      _ ≤ (2*C)*4 := mul_le_mul_of_nonneg_left hεr (by positivity)
      _ = _ := by ring
  have hH : TimeBound S t h (1+8*M) :=
    ((TimeBound.of_const (1:ℝ) (by simp : ‖(1:ℝ)‖ ≤ 1)).sub (hZ κ hM hκ.1 y le_rfl)).congr ht
      (fun _ _ ↦ rfl)
  have hh : TimeBound S t (fun r ↦ (h r)⁻¹) I := by
    have hl := (Exterior.tubeFactor_bounds Ht.tube s (hp t ht)).1
    have hl' : 0 < h t := (by norm_num : (0:ℝ) < 1/2).trans_le hl
    have h' := hH.real_inv (show (0:ℝ) < 1/2 by norm_num) (by rwa [abs_of_pos hl'])
    convert h' using 1
    unfold I
    congr 1 <;> ring
  have hH₁ : TimeBound S t (fun r ↦ along (X r) (tubeMetric B r) p) (16*M+16*F*M) := by
    have hZ₀ := hZ κ₁ (by positivity : 0 ≤ 2*M) hκ.2 y le_rfl
    have hZ₁ := hZ κ hM hκ.1 (normalRotation y) (normalRotation_norm y).le
    have heq (r : ℝ) (hr : r ∈ S) := horizontal_metric_eq (H r hr).toIsRateBackground.toIsStaticBackground p
    convert (hZ₀.neg.add (hα.mul hZ₁)).congr ht heq using 1
    ring
  have hEq (r : ℝ) (hr : r ∈ S) : along (X r) (inverseMetric B r) p =
      -(g r*(h r)⁻¹)*along (X r) (tubeMetric B r) p := by
    rw [horizontal_inverseMetric_eq (H r hr).toIsRateBackground.toIsStaticBackground (hp r hr)]
    rfl
  convert (((hg.mul hh).neg).mul hH₁).congr ht hEq using 1
  ring

theorem curvature_coeff_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (i : Fin 2) :
    let M := 32*K^8
    let I := max 2 (4*(1+8*M))
    TimeBound (Icc 0 B.T) t (fun r ↦ ((curvatureDirection B r (s,y)).2 : ℝ²) i)
      (2*I*M*B.ε) := by
  intro M I
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let h (r : ℝ) := tubeMetric B r p
  let κ (r : ℝ) := tubeCurvature B r s
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hεr := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).1
  have hκ := (tubeCurvature_time_bound H ht s).1
  have hJ := hκ.inner (TimeBound.of_const y le_rfl)
  have hJ' : TimeBound S t (fun r ↦ ⟪κ r,y⟫_ℝ) (8*M) := by
    refine hJ.mono ?_
    have hM : 0 ≤ M := by unfold M; positivity
    calc
      _ = (2*M)*(B.ε*‖y‖) := by ring
      _ ≤ (2*M)*4 := mul_le_mul_of_nonneg_left hεr (by positivity)
      _ = _ := by ring
  have hH : TimeBound S t h (1+8*M) :=
    ((TimeBound.of_const (1:ℝ) (by simp : ‖(1:ℝ)‖ ≤ 1)).sub hJ').congr ht (fun _ _ ↦ rfl)
  have hh : TimeBound S t (fun r ↦ (h r)⁻¹) I := by
    have hl := (Exterior.tubeFactor_bounds Ht.tube s ((mem_ball_zero_iff.mp hy).le.trans hR.le)).1
    have hl' : 0 < h t := (by norm_num : (0:ℝ) < 1/2).trans_le hl
    have h' := hH.real_inv (show (0:ℝ) < 1/2 by norm_num) (by rwa [abs_of_pos hl'])
    convert h' using 1
    unfold I
    congr 1 <;> ring
  have hκi : TimeBound S t (fun r ↦ κ r i) (M*B.ε) := by
    obtain ⟨z,hz,hzB⟩ := hκ.rate
    let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    exact ⟨(PiLp.norm_apply_le (κ t) i).trans hκ.value,z i,L.hasFDerivAt.comp_hasDerivWithinAt t hz,
      (PiLp.norm_apply_le z i).trans hzB⟩
  have heq (r : ℝ) (_hr : r ∈ S) : (curvatureDirection B r p).2 i = -(h r)⁻¹ * κ r i := rfl
  convert (hh.neg.mul hκi).congr ht heq using 1
  ring

end GPFilament.LiftRate

end
