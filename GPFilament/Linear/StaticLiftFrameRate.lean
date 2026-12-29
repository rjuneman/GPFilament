/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticMaterial
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftEnergyCutoff
public import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftTube

/-! # The Eulerian time derivative of the normal lift direction -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def liftFrame (B : FilamentData) (i : Fin 2) : ℝ → ℝ → ℝ³ :=
  if i = 0 then B.e₁ else B.e₂

theorem liftFrame_mem (B : FilamentData) (i : Fin 2) :
    liftFrame B i ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)) := by
  fin_cases i <;> simp [liftFrame]

theorem normalVector_basis (B : FilamentData) (t s : ℝ) (i : Fin 2) :
    B.normalVector t (en i) s = liftFrame B i s t := by
  fin_cases i <;> simp [FilamentData.normalVector,liftFrame,EuclideanSpace.single]

theorem frame_rate_le {w K P B μ t} (H : IsLiftBackground w K P B μ t) (i : Fin 2) (s : ℝ) :
    ‖derivWithin (liftFrame B i s) (Icc 0 B.T) t‖ ≤ K := by
  simpa only [iteratedDerivWithin_one,iteratedDeriv_zero] using
    H.curveJets _ (liftFrame_mem B i) 0 (by decide) 1 (by decide) s

theorem frame_spatial_rate_le {w K P B μ t} (H : IsLiftBackground w K P B μ t) (i : Fin 2) (s : ℝ) :
    ‖deriv (liftFrame B i · t) s‖ ≤ K := by
  simpa only [iteratedDerivWithin_zero,iteratedDeriv_one] using
    H.curveJets _ (liftFrame_mem B i) 1 (by decide) 0 (by decide) s

theorem frame_norm {w K P B μ t} (H : IsLiftBackground w K P B μ t) (i : Fin 2) (s : ℝ) :
    ‖liftFrame B i s t‖ = 1 := by
  rw [← normalVector_basis]
  exact (H.tube.framed.normal_norm s (en i)).trans (by simp)

theorem frame_rate_identity {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (i : Fin 2) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let a : ℝ → ℝ² := fun _ ↦ en i
    let x := B.point t s y
    let ξ (x : ℝ³) (τ : ℝ) := B.normalField τ a x
    derivWithin (ξ x) (Icc 0 B.T) t =
      matchingCutoff (B.R / 4) y • derivWithin (liftFrame B i s) (Icc 0 B.T) t -
        fderiv ℝ (ξ · t) x (B.Y x t) := by
  intro a x ξ
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have ha : Periodic a B.L := fun _ ↦ rfl
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    contDiff_const.contDiffOn
  have hξ : ContDiffOn ℝ ∞ (uncurry ξ) (univ ×ˢ Icc 0 B.T) :=
    (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ ha)).1
  have hd := material_chain hT ht hξ (H.material t ht s y hy).1
  have he (τ : ℝ) (hτ : τ ∈ Icc 0 B.T) :
      ξ (B.point τ s y) τ = matchingCutoff (B.R / 4) y • liftFrame B i s τ := by
    have hh := ((lift_tube H.toIsMovingTube hτ ha).1 s y hy).1
    change ξ (B.point τ s y) τ = matchingCutoff (B.R / 4) y • B.normalVector τ (en i) s at hh
    rwa [normalVector_basis] at hh
  have hS : ContDiffOn ℝ ∞ (liftFrame B i s) (Icc 0 B.T) :=
    (H.frameSmooth _ (liftFrame_mem B i)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun τ hτ ↦ ⟨mem_univ s,hτ⟩)
  have hF := hS.differentiableOn (by simp) t ht
  have he' := (hF.hasDerivWithinAt.const_smul (matchingCutoff (B.R / 4) y)).derivWithin (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun τ ↦ ξ (B.point τ s y) τ) (Icc 0 B.T) t = _ at hd
  change derivWithin (fun τ ↦ matchingCutoff (B.R / 4) y • liftFrame B i s τ) (Icc 0 B.T) t = _ at he'
  rw [derivWithin_congr he (he t ht),he'] at hd
  exact eq_sub_of_add_eq hd.symm

theorem frame_spatial_identity {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (i : Fin 2) {y : ℝ²} (hy : y ∈ ball 0 B.R) (v : ℝ³) :
    let a : ℝ → ℝ² := fun _ ↦ en i
    let x := B.point t s y
    let χ := matchingCutoff (B.R / 4)
    let C := (liftFrame B i · t)
    let p : Q := (s,y)
    let u := pullbackDirection B t p v
    fderiv ℝ (B.normalField t a) x v =
      (u.1 * χ y) • deriv C s + fderiv ℝ χ y u.2 • C s := by
  intro a x χ C p u
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have ha : Periodic a B.L := fun _ ↦ rfl
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    contDiff_const.contDiffOn
  have hξ : ContDiff ℝ ∞ (B.normalField t a) :=
    contDiffOn_univ.mp <| (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ ha)).1.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ ⟨hz,ht⟩)
  have he : B.normalField t a ∘ uncurry (B.point t) =ᶠ[𝓝 p] fun q ↦ χ q.2 • C q.1 := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with q hq
    have hh := ((lift_tube H.toIsMovingTube ht ha).1 q.1 q.2 hq).1
    change B.normalField t a (B.point t q.1 q.2) = _
    rw [hh]
    exact congrArg (fun z : ℝ³ ↦ χ q.2 • z) (normalVector_basis B t q.1 i)
  have h₀ : DifferentiableAt ℝ C s := by
    have hh : ContDiff ℝ ∞ C := contDiffOn_univ.mp <|
      (H.frameSmooth _ (liftFrame_mem B i)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ ⟨hz,ht⟩)
    exact hh.differentiable (by simp) s
  have hχ : DifferentiableAt ℝ χ y := (Matching.cutoff_smooth _).differentiable (by simp) _
  have h₁ := (h₀.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt)
  have h₂ := (hχ.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt)
  have hP := (h₂.smul h₁).fderiv
  have hpb := fderiv_pullbackDirection Hs (p := p) ((mem_ball_zero_iff.mp hy).le.trans hR.le)
    (hξ.differentiable (by simp) x) v
  rw [← hpb,he.fderiv_eq]
  change fderiv ℝ (fun q ↦ χ q.2 • C q.1) p = _ at hP
  rw [hP]
  change χ y • fderiv ℝ C s u.1 + (fderiv ℝ χ y u.2) • C s = _
  rw [show u.1 = u.1 • (1 : ℝ) by simp,map_smul,smul_smul,mul_comm (χ y)]
  simp only [smul_eq_mul, mul_one, deriv]

set_option maxHeartbeats 650000 in
theorem frame_rate_bound (K : ℝ) (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {w P B μ t}, IsLiftBackground w K P B μ t → B.d = d →
      ∀ s i (y : ℝ²), y ∈ ball 0 B.R →
        ‖derivWithin (fun τ ↦ B.normalField τ (fun _ ↦ en i) (B.point t s y)) (Icc 0 B.T) t‖ ≤ C := by
  obtain ⟨A,hA,hAB⟩ := lift_matching_cutoff_jet
  let k := max 0 K
  let C := k + 18 * k ^ 3 + A * (18 * k) / d
  refine ⟨C,by dsimp only [C,k]; positivity,?_⟩
  intro w P B μ t H hBd s i y hy
  let p : Q := (s,y)
  let x := B.point t s y
  let v := B.Y x t
  let χ := matchingCutoff (B.R / 4)
  let a : ℝ → ℝ² := fun _ ↦ en i
  let e (s : ℝ) := liftFrame B i s t
  let u := pullbackDirection B t p v
  let g := inverseMetric B t p
  let dτ := ⟪v,B.tangent t s⟫_ℝ
  let n₁ := ⟪v,B.e₁ s t⟫_ℝ
  let n₂ := ⟪v,B.e₂ s t⟫_ℝ
  have hr : ‖y‖ < B.R := mem_ball_zero_iff.mp hy
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hp : ‖p.2‖ ≤ Regional.radius B := hr.le.trans hR.le
  have hK : 0 < K := zero_lt_one.trans_le (gram_background_K H)
  have hk : k = K := max_eq_right hK.le
  have hε := H.scales.2.2.2.1
  have hd' := hBd.trans_le hd₁
  have hgv := inverseMetric_bound H (p := p) hp
  have hvel : ‖v‖ ≤ 9 * K / B.ε := material_velocity_bound H hd' s hy
  have hτ : |dτ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [show ‖B.tangent t s‖ = 1 from H.tube.framed.norm_tangent _,mul_one])
  have hg : |dτ * g| ≤ 18 * K ^ 2 := by
    rw [abs_mul,abs_of_pos hgv.1]
    exact (mul_le_mul (hτ.trans hvel) hgv.2.1 hgv.1.le (by positivity)).trans_eq (by field_simp [hε.ne']; ring)
  have χB : |χ y| ≤ 1 := gram_cutoff_abs_le B y
  have hR₀ : 0 < B.R := LiftGeometry.radius_pos H.toIsMovingTube
  have hχ := (hAB hR₀ y).gradient
  have he₁ : ‖B.e₁ s t‖ = 1 := by simpa [liftFrame] using frame_norm H 0 s
  have he₂ : ‖B.e₂ s t‖ = 1 := by simpa [liftFrame] using frame_norm H 1 s
  let N : ℝ² := !₂[n₁,n₂]
  have hN : ‖N‖ ≤ 2 * ‖v‖ := by
    have h₀ : |n₁| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [he₁,mul_one])
    have h₁ : |n₂| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [he₂,mul_one])
    have heq : N = EuclideanSpace.single 0 n₁ + EuclideanSpace.single 1 n₂ := by
      ext i
      fin_cases i <;> simp [N,EuclideanSpace.single]
    rw [heq]
    exact ((norm_add_le ..).trans (by simpa only [PiLp.norm_single,Real.norm_eq_abs] using add_le_add h₀ h₁)).trans_eq
      (by ring)
  have hu₁ : u.1 = dτ * g := by change dτ * (g * 1) + 0 = _; ring
  have hangular : fderiv ℝ χ y (normalRotation y) = 0 := by
    -- The radial cutoff has zero derivative along a circle.
    let f (z : ℝ) := Real.smoothTransition ((225 - 256 * (z / (B.R / 4) ^ 2)) / 29)
    have hχeq : χ = fun p ↦ f (‖p‖ ^ 2) := by
      funext y
      unfold χ matchingCutoff f
      rw [div_pow]
    have hf : ContDiff ℝ ∞ f :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _))).div_const _)
    have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp y
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
    change fderiv ℝ (fun p ↦ f (‖p‖ ^ 2)) y = _ at hd
    rw [hχeq,hd]
    have horth : ⟪y,normalRotation y⟫_ℝ = 0 := by
      rw [normalRotation_eq,Exterior.quarterTurn]
      simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    change (fderiv ℝ f (‖y‖ ^ 2)) ((2 • innerSL ℝ y) (normalRotation y)) = 0
    rw [two_nsmul]
    change (fderiv ℝ f (‖y‖ ^ 2)) (⟪y,normalRotation y⟫_ℝ + ⟪y,normalRotation y⟫_ℝ) = 0
    rw [horth,add_zero,map_zero]
  have hu₂ : fderiv ℝ χ y u.2 = fderiv ℝ χ y N := by
    let α := frameConnection (B.e₁ · t) (B.e₂ · t) s
    change fderiv ℝ χ y ((dτ • (g • (-α • Exterior.quarterTurn y))) + N) = _
    rw [map_add,map_smul,map_smul,map_smul,← normalRotation_eq,hangular,smul_zero,smul_zero,smul_zero,zero_add]
  have hχR : B.R / 4 = d / B.ε := by rw [FilamentData.R,hBd]; ring
  have hχu : ‖fderiv ℝ χ y u.2‖ ≤ A * (18 * K) / d := by
    rw [hu₂]
    refine ((fderiv ℝ χ y).le_opNorm N).trans ?_
    have hχ' : ‖fderiv ℝ χ y‖ ≤ A / (d / B.ε) := by
      rw [← hχR]
      exact hχ.trans (div_le_div_of_nonneg_left hA (by positivity) (by linarith))
    have hN' := hN.trans (mul_le_mul_of_nonneg_left hvel (by norm_num : (0 : ℝ) ≤ 2))
    exact (mul_le_mul hχ' hN' (norm_nonneg _) (by positivity)).trans_eq (by
      field_simp [hd.ne',hε.ne']
      ring)
  have hF := frame_rate_identity H s i hy
  change _ = χ y • derivWithin (liftFrame B i s) (Icc 0 B.T) t - fderiv ℝ (B.normalField t a) x v at hF
  rw [hF,frame_spatial_identity H s i hy v]
  change ‖χ y • _ - ((u.1 * χ y) • deriv e s + fderiv ℝ χ y u.2 • e s)‖ ≤ _
  refine ((norm_sub_le ..).trans (add_le_add le_rfl (norm_add_le ..))).trans ?_
  have he' : ‖e s‖ = 1 := frame_norm H i s
  simp only [norm_smul,Real.norm_eq_abs,hu₁,he',mul_one]
  rw [abs_mul (dτ*g)]
  have h₀ := (mul_le_mul χB (frame_rate_le H i s) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₁ := mul_le_mul (mul_le_mul hg χB (abs_nonneg _) (by positivity))
    (frame_spatial_rate_le H i s) (norm_nonneg _) (by positivity)
  have h₂ : |fderiv ℝ χ y u.2| ≤ A * (18 * K) / d := by simpa only [Real.norm_eq_abs] using hχu
  exact (add_le_add h₀ (add_le_add h₁ h₂)).trans_eq (by dsimp only [C]; rw [hk]; ring)

end GPFilament.StaticLift

end
