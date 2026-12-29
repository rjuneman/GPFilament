/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.EmbeddedFamilies
public import GPFilament.Analysis.CrossProduct
import all GPFilament.Geometry.FrameConstruction
import all GPFilament.Analysis.Slab
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Variation of the integrated normal connection -/

@[expose] public section

open Set Function MeasureTheory Filter Metric
open scoped InnerProductSpace Topology

noncomputable section

namespace GPFilament.Prelim

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "slab" T => (SProd.sprod (Icc (0 : ℝ) T) (univ : Set ℝ))

/-- The integrated normal connection `∫ ∂_s e₁ · e₂ ds` of a periodic normal frame. -/
def normalConnection (L : ℝ) (e₁ e₂ : ℝ → ℝ³) : ℝ := ∫ s in (0 : ℝ)..L, ⟪deriv e₁ s, e₂ s⟫_ℝ

/-- The curvature binormal `T × K` of a regular curve in an arbitrary parameter. -/
def curvatureBinormal (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ := (‖deriv γ s‖ ^ 3)⁻¹ • binormal γ s

private theorem connection_periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hf : Periodic f L) : Periodic (deriv f) L :=
  fun s => (deriv_comp_add_const f L s).symm.trans (congrArg (fun g => deriv g s) (funext hf))

private theorem connection_periodic_time {F : ℝ → ℝ → ℝ³} {L T t : ℝ} (ht : t ∈ Icc 0 T)
    (h : ∀ t ∈ Icc 0 T, Periodic (F t) L) :
    Periodic (fun s => derivWithin (fun τ => F τ s) (Icc 0 T) t) L :=
  fun s => derivWithin_congr (fun τ hτ => h τ hτ s) (h t ht s)

private theorem smooth_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ₛ f) : ContDiff ℝ ∞ₛ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private theorem integral_periodic_deriv {f : ℝ → ℝ} {L : ℝ}
    (hf : ContDiff ℝ ∞ₛ f) (hp : Periodic f L) :
    (∫ s in (0 : ℝ)..L, deriv f s) = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by simp) x)
    ((smooth_deriv hf).continuous.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (by simpa using hp 0)

private theorem curvatureBinormal_smooth {γ : ℝ → ℝ³} (hg : ContDiff ℝ ∞ₛ γ)
    (hn : ∀ s, deriv γ s ≠ 0) : ContDiff ℝ ∞ₛ (curvatureBinormal γ) := by
  have hd : ContDiff ℝ ∞ₛ (deriv γ) := smooth_deriv hg
  have hdd : ContDiff ℝ ∞ₛ (deriv (deriv γ)) := smooth_deriv hd
  have hv := (hd.norm ℝ hn).pow 3
  exact (hv.inv (fun s => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn s)))).smul
    (crossCLM.contDiff.comp hd |>.clm_apply hdd)

private theorem curvatureBinormal_periodic {γ : ℝ → ℝ³} {L : ℝ} (hp : Periodic γ L) :
    Periodic (curvatureBinormal γ) L := by
  intro s
  have hd := connection_periodic_deriv hp
  have hdd := connection_periodic_deriv hd
  rw [curvatureBinormal, curvatureBinormal, binormal, binormal, hd s, hdd s]

private theorem integral_time_deriv {F D : ℝ → ℝ → ℝ} {L T t : ℝ} (hL : 0 < L)
    (ht : t ∈ Icc 0 T) (hF : ContinuousOn (uncurry F) (slab T))
    (hD : ContinuousOn (uncurry D) (slab T))
    (hd : ∀ τ ∈ Icc 0 T, ∀ s, HasDerivWithinAt (fun x => F x s) (D τ s) (Icc 0 T) τ) :
    HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..L, F x s) (∫ s in (0 : ℝ)..L, D t s)
      (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let e := ε / L
  have he : 0 < e := div_pos hε hL
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hD.mono (prod_mono_right (subset_univ (Icc 0 L))))
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  apply Metric.nhdsWithin_basis_ball.eventually_iff.mpr
  refine ⟨δ, hδ, fun x hx => ?_⟩
  let U := ball t δ ∩ Icc 0 T
  have htU : t ∈ U := ⟨mem_ball_self hδ, ht⟩
  have hxU : x ∈ U := hx
  have herr (s : ℝ) (hs : s ∈ Icc 0 L) :
      ‖F x s - F t s - (x - t) * D t s‖ ≤ e * ‖x - t‖ := by
    let g (y : ℝ) := F y s - (y - t) * D t s
    have hg (y : ℝ) (hy : y ∈ U) :
        HasDerivWithinAt g (D y s - D t s) U y :=
      ((hd y hy.2 s).sub (((hasDerivAt_id y).sub_const t).mul_const (D t s)).hasDerivWithinAt
        |>.congr_deriv (by simp)).mono inter_subset_right
    have hb (y : ℝ) (hy : y ∈ U) : ‖D y s - D t s‖ ≤ e := by
      rw [← dist_eq_norm]
      exact (hclose (x := (y, s)) ⟨hy.2, hs⟩ (y := (t, s)) ⟨ht, hs⟩
        (by simpa [Prod.dist_eq, dist_nonneg] using mem_ball.mp hy.1)).le
    have hc : Convex ℝ U := (convex_ball t δ).inter (convex_Icc 0 T)
    simpa [g, sub_right_comm] using hc.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb htU hxU
  have hslice {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (uncurry G) (slab T))
      {y : ℝ} (hy : y ∈ Icc 0 T) : Continuous (G y) := by
    rw [← continuousOn_univ]
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s _ => ⟨hy, mem_univ s⟩)
  have h₁ := (hslice hF hxU.2).intervalIntegrable (μ := volume) 0 L
  have h₂ := (hslice hF ht).intervalIntegrable (μ := volume) 0 L
  have h₃ := ((hslice hD ht).const_mul (x - t)).intervalIntegrable (μ := volume) 0 L
  have h₄ := ((h₁.sub h₂).sub h₃).norm
  change ‖(∫ s in (0 : ℝ)..L, F x s) - (∫ s in (0 : ℝ)..L, F t s) -
    (x - t) * (∫ s in (0 : ℝ)..L, D t s)‖ ≤ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h₁ h₂,
    ← intervalIntegral.integral_sub (h₁.sub h₂) h₃]
  calc
    _ ≤ ∫ s in (0 : ℝ)..L, ‖F x s - F t s - (x - t) * D t s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hL.le
    _ ≤ ∫ _ in (0 : ℝ)..L, e * ‖x - t‖ :=
      intervalIntegral.integral_mono_on hL.le h₄ intervalIntegrable_const herr
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; dsimp [e]; field_simp

private theorem frame_inner {x y A D : ℝ³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) (hA : ⟪A, x⟫_ℝ = 0) (hD : ⟪D, y⟫_ℝ = 0) :
    ⟪A, D⟫_ℝ = ⟪A, cross x y⟫_ℝ * ⟪D, cross x y⟫_ℝ := by
  let z := cross x y
  let v : Fin 3 → ℝ³ := ![x, y, z]
  have hz : ‖z‖ = 1 := cross_norm_one hx hy hxy
  have hxz : ⟪x, z⟫_ℝ = 0 := inner_cross_left x y
  have hyz : ⟪y, z⟫_ℝ = 0 := inner_cross_right x y
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, hx, hy, hz, hxy, hxz, hyz, (real_inner_comm x y).trans hxy,
        (real_inner_comm x z).trans hxz, (real_inner_comm y z).trans hyz]
  let B := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  have hB : ⇑B = v := coe_basisOfOrthonormalOfCardEqFinrank _ _
  let b := B.toOrthonormalBasis (hB.symm ▸ hv)
  have hb : (b : Fin 3 → ℝ³) = v := (B.coe_toOrthonormalBasis _).trans hB
  have hd := b.sum_repr' D
  rw [Fin.sum_univ_three, congrFun hb 0, congrFun hb 1, congrFun hb 2] at hd
  calc
    ⟪A, D⟫_ℝ = ⟪A, ⟪x, D⟫_ℝ • x + ⟪y, D⟫_ℝ • y + ⟪z, D⟫_ℝ • z⟫_ℝ :=
      congrArg (fun w : ℝ³ => ⟪A, w⟫_ℝ) hd.symm
    _ = _ := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hA, real_inner_comm D y, hD, mul_zero, zero_mul,
        zero_add, zero_add, mul_comm, real_inner_comm D z]

private theorem inner_derivWithin_const {f g : ℝ → ℝ³} {T t c : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) {u v : ℝ³}
    (hf : HasDerivWithinAt f u (Icc 0 T) t) (hg : HasDerivWithinAt g v (Icc 0 T) t)
    (h : ∀ τ ∈ Icc 0 T, ⟪f τ, g τ⟫_ℝ = c) :
    ⟪f t, v⟫_ℝ + ⟪u, g t⟫_ℝ = 0 := by
  have hh := (hf.inner ℝ hg).congr_of_mem (fun τ hτ => (h τ hτ).symm) ht
  have hu := uniqueDiffOn_Icc hT t ht
  exact (hh.derivWithin hu).symm.trans ((hasDerivWithinAt_const t (Icc 0 T) c).derivWithin hu)

private theorem connection_time_hasDeriv {F : ℝ → ℝ → ℝ³} {T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (hF : ContDiffOn ℝ ∞ₛ (uncurry F) (slab T)) (s : ℝ) :
    HasDerivWithinAt (fun τ => F τ s) (derivWithin (fun τ => F τ s) (Icc 0 T) t) (Icc 0 T) t := by
  have h := slice_fst_deriv (s := s) ht (hF.differentiableOn (by simp))
  rw [h.derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact h

private theorem inner_spatial_const {f g : ℝ → ℝ³} {s c : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s)
    (h : ∀ x, ⟪f x, g x⟫_ℝ = c) : ⟪f s, deriv g s⟫_ℝ + ⟪deriv f s, g s⟫_ℝ = 0 :=
  ((hf.hasDerivAt.inner ℝ hg.hasDerivAt).congr_of_eventuallyEq
    (.of_forall fun x => (h x).symm)).unique (hasDerivAt_const s c)

private theorem frame_variation {L T t : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (he : IsNormalFrame L T γ e₁ e₂) (hγ : IsEmbeddedFamily L T γ)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (s : ℝ) :
    ⟪deriv (e₁ t) s, derivWithin (fun τ => e₂ τ s) (Icc 0 T) t⟫_ℝ -
      ⟪derivWithin (fun τ => e₁ τ s) (Icc 0 T) t, deriv (e₂ t) s⟫_ℝ =
      ⟪curvatureBinormal (γ t) s,
        deriv (fun u => derivWithin (fun τ => γ τ u) (Icc 0 T) t) s⟫_ℝ := by
  let v (τ u : ℝ) := deriv (γ τ) u
  let w := deriv (v t) s
  let p := derivWithin (fun τ => v τ s) (Icc 0 T) t
  let x := e₁ t s
  let y := e₂ t s
  let z := cross x y
  let n := ‖v t s‖
  let A := deriv (e₁ t) s
  let B := deriv (e₂ t) s
  let C := derivWithin (fun τ => e₁ τ s) (Icc 0 T) t
  let D := derivWithin (fun τ => e₂ τ s) (Icc 0 T) t
  have hn : n ≠ 0 := norm_ne_zero_iff.mpr (hγ.deriv_ne_zero t ht s)
  have hz : v t s = n • z := by
    change v t s = n • cross (e₁ t s) (e₂ t s)
    rw [he.cross_eq t ht s, unitTangent, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hn, one_smul]
  have hvs := contDiffOn_deriv_snd hT hγ.contDiffOn
  have hrs (τ : ℝ) (hτ : τ ∈ Icc 0 T) (u : ℝ) :
      v τ u = ‖v τ u‖ • cross (e₁ τ u) (e₂ τ u) := by
    have hh := norm_ne_zero_iff.mpr (hγ.deriv_ne_zero τ hτ u)
    change deriv (γ τ) u = ‖deriv (γ τ) u‖ • _
    rw [he.cross_eq τ hτ u, unitTangent, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hh, one_smul]
  have ho₁ (τ : ℝ) (hτ : τ ∈ Icc 0 T) (u : ℝ) : ⟪e₁ τ u, v τ u⟫_ℝ = 0 := by
    rw [hrs τ hτ u, real_inner_smul_right, inner_cross_left, mul_zero]
  have ho₂ (τ : ℝ) (hτ : τ ∈ Icc 0 T) (u : ℝ) : ⟪e₂ τ u, v τ u⟫_ℝ = 0 := by
    rw [hrs τ hτ u, real_inner_smul_right, inner_cross_right, mul_zero]
  have hs₁ := (contDiff_slice ht he.contDiffOn_fst).differentiable (by simp) s
  have hs₂ := (contDiff_slice ht he.contDiffOn_snd).differentiable (by simp) s
  have hsv := (contDiff_slice ht hvs).differentiable (by simp) s
  have ht₁ := connection_time_hasDeriv hT ht he.contDiffOn_fst s
  have ht₂ := connection_time_hasDeriv hT ht he.contDiffOn_snd s
  have htv := connection_time_hasDeriv hT ht hvs s
  have hA : ⟪A, x⟫_ℝ = 0 := by
    have h := inner_spatial_const (c := 1) hs₁ hs₁ (fun u => by simp [he.norm_fst t ht u])
    rw [← real_inner_comm (e₁ t s)] at h
    linarith
  have hB : ⟪B, y⟫_ℝ = 0 := by
    have h := inner_spatial_const (c := 1) hs₂ hs₂ (fun u => by simp [he.norm_snd t ht u])
    rw [← real_inner_comm (e₂ t s)] at h
    linarith
  have hC : ⟪C, x⟫_ℝ = 0 := by
    have h := inner_derivWithin_const (c := 1) hT ht ht₁ ht₁
      (fun τ hτ => by simp [he.norm_fst τ hτ s])
    rw [← real_inner_comm (e₁ t s)] at h
    linarith
  have hD : ⟪D, y⟫_ℝ = 0 := by
    have h := inner_derivWithin_const (c := 1) hT ht ht₂ ht₂
      (fun τ hτ => by simp [he.norm_snd τ hτ s])
    rw [← real_inner_comm (e₂ t s)] at h
    linarith
  have hw₁ : ⟪x, w⟫_ℝ = -(n * ⟪A, z⟫_ℝ) := by
    have h : ⟪x, w⟫_ℝ + ⟪A, v t s⟫_ℝ = 0 := inner_spatial_const hs₁ hsv (ho₁ t ht)
    rw [hz, real_inner_smul_right] at h
    linarith
  have hw₂ : ⟪y, w⟫_ℝ = -(n * ⟪B, z⟫_ℝ) := by
    have h : ⟪y, w⟫_ℝ + ⟪B, v t s⟫_ℝ = 0 := inner_spatial_const hs₂ hsv (ho₂ t ht)
    rw [hz, real_inner_smul_right] at h
    linarith
  have hp₁ : ⟪x, p⟫_ℝ = -(n * ⟪C, z⟫_ℝ) := by
    have h : ⟪x, p⟫_ℝ + ⟪C, v t s⟫_ℝ = 0 :=
      inner_derivWithin_const hT ht ht₁ htv (fun τ hτ => ho₁ τ hτ s)
    rw [hz, real_inner_smul_right] at h
    linarith
  have hp₂ : ⟪y, p⟫_ℝ = -(n * ⟪D, z⟫_ℝ) := by
    have h : ⟪y, p⟫_ℝ + ⟪D, v t s⟫_ℝ = 0 :=
      inner_derivWithin_const hT ht ht₂ htv (fun τ hτ => ho₂ τ hτ s)
    rw [hz, real_inner_smul_right] at h
    linarith
  have hy₀ := he.norm_snd t ht s
  have hx₀ := he.norm_fst t ht s
  have hxy := he.inner_eq_zero t ht s
  rw [← derivWithin_deriv_comm hT ht hγ.contDiffOn]
  change ⟪A, D⟫_ℝ - ⟪C, B⟫_ℝ = ⟪(n^3)⁻¹ • cross (v t s) w, p⟫_ℝ
  rw [frame_inner hx₀ hy₀ hxy hA hD, frame_inner hx₀ hy₀ hxy hC hB, hz]
  have hcross : cross (n • z) w = n • cross z w := by
    rw [← crossCLM_apply, map_smul]
    rfl
  rw [hcross, show cross z w = ⟪x, w⟫_ℝ • y - ⟪y, w⟫_ℝ • x from cross_triple x y w,
    real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hw₁, hw₂, hp₁, hp₂]
  field_simp
  ring

/-- The first variation of the periodic normal connection is the pairing of the velocity
with minus the spatial derivative of the curvature binormal. -/
theorem IsNormalFrame.hasDerivWithinAt_normalConnection {L T : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (he : IsNormalFrame L T γ e₁ e₂) (hγ : IsEmbeddedFamily L T γ) (hL : 0 < L) (hT : 0 < T) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => normalConnection L (e₁ τ) (e₂ τ))
      (-∫ s in (0 : ℝ)..L, ⟪deriv (curvatureBinormal (γ t)) s,
        derivWithin (fun τ => γ τ s) (Icc 0 T) t⟫_ℝ) (Icc 0 T) t := by
  intro t ht
  let d (F : ℝ → ℝ → ℝ³) (τ s : ℝ) := derivWithin (fun x => F x s) (Icc 0 T) τ
  let q (F : ℝ → ℝ → ℝ³) (τ s : ℝ) := deriv (F τ) s
  let f (τ s : ℝ) := ⟪q e₁ τ s, e₂ τ s⟫_ℝ
  let g (τ s : ℝ) := ⟪q e₁ τ s, d e₂ τ s⟫_ℝ + ⟪d (q e₁) τ s, e₂ τ s⟫_ℝ
  have hs := contDiffOn_deriv_snd hT he.contDiffOn_fst
  have hd₁ := contDiffOn_derivWithin_fst hT he.contDiffOn_fst
  have hd₂ := contDiffOn_derivWithin_fst hT he.contDiffOn_snd
  have hdt := contDiffOn_derivWithin_fst hT hs
  have hf : ContinuousOn (uncurry f) (slab T) := (hs.inner ℝ he.contDiffOn_snd).continuousOn
  have hg : ContinuousOn (uncurry g) (slab T) :=
    ((hs.inner ℝ hd₂).add (hdt.inner ℝ he.contDiffOn_snd)).continuousOn
  have H := integral_time_deriv hL ht hf hg (fun τ hτ s =>
    (connection_time_hasDeriv hT hτ hs s).inner ℝ
      (connection_time_hasDeriv hT hτ he.contDiffOn_snd s))
  let b := curvatureBinormal (γ t)
  let R (s : ℝ) := ⟪d e₁ t s, e₂ t s⟫_ℝ + ⟪b s, d γ t s⟫_ℝ
  have hb := curvatureBinormal_smooth (contDiff_slice ht hγ.contDiffOn) (hγ.deriv_ne_zero t ht)
  have hc := contDiff_slice ht hd₁
  have hv := contDiff_slice ht (contDiffOn_derivWithin_fst hT hγ.contDiffOn)
  have he₂ := contDiff_slice ht he.contDiffOn_snd
  have hR : ContDiff ℝ ∞ₛ R := (hc.inner ℝ he₂).add (hb.inner ℝ hv)
  have hp : Periodic R L := fun s => by
    change ⟪d e₁ t (s + L), e₂ t (s + L)⟫_ℝ + ⟪b (s + L), d γ t (s + L)⟫_ℝ = _
    have h₁ : d e₁ t (s + L) = d e₁ t s := connection_periodic_time ht he.periodic_fst s
    have h₂ : d γ t (s + L) = d γ t s := connection_periodic_time ht hγ.periodic s
    have h₃ : b (s + L) = b s := curvatureBinormal_periodic (hγ.periodic t ht) s
    rw [h₁, h₂, h₃, he.periodic_snd t ht s]
  let J (s : ℝ) := ⟪deriv b s, d γ t s⟫_ℝ
  have hJ : Continuous J := (smooth_deriv hb).continuous.inner hv.continuous
  have hEq (s : ℝ) : g t s = deriv R s - J s := by
    have hdiff (F : ℝ → ℝ³) (H : ContDiff ℝ ∞ₛ F) := H.differentiable (by simp) s |>.hasDerivAt
    have hr := ((hdiff _ hc).inner ℝ (hdiff _ he₂)).add ((hdiff _ hb).inner ℝ (hdiff _ hv))
    change g t s = deriv R s - J s
    rw [show deriv R s = _ from hr.deriv]
    have hm := derivWithin_deriv_comm (F := e₁) (s := s) hT ht he.contDiffOn_fst
    have hvar := frame_variation he hγ hT ht s
    change d (q e₁) t s = deriv (d e₁ t) s at hm
    change ⟪q e₁ t s, d e₂ t s⟫_ℝ - ⟪d e₁ t s, q e₂ t s⟫_ℝ =
      ⟪b s, deriv (d γ t) s⟫_ℝ at hvar
    change ⟪q e₁ t s, d e₂ t s⟫_ℝ + ⟪d (q e₁) t s, e₂ t s⟫_ℝ =
      (⟪d e₁ t s, q e₂ t s⟫_ℝ + ⟪deriv (d e₁ t) s, e₂ t s⟫_ℝ +
        (⟪b s, deriv (d γ t) s⟫_ℝ + J s)) - J s
    rw [hm]
    linarith only [hvar]
  have hI : (∫ s in (0 : ℝ)..L, g t s) = -∫ s in (0 : ℝ)..L, J s := by
    calc
      _ = ∫ s in (0 : ℝ)..L, deriv R s - J s := intervalIntegral.integral_congr (fun s _ => hEq s)
      _ = _ := by
        rw [intervalIntegral.integral_sub ((smooth_deriv hR).continuous.intervalIntegrable _ _)
          (hJ.intervalIntegrable _ _), integral_periodic_deriv hR hp, zero_sub]
  rw [← hI]
  exact H

end GPFilament.Prelim
