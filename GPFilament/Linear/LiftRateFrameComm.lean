/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateJacobiDecomposition
public import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.LiftTube
public import GPFilament.Linear.StaticLiftFrameRate
import GPFilament.Linear.LiftRateCurveJets
import GPFilament.Linear.LiftRateMetricJets

/-! # The Eulerian part of the frame commutator in material coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1:ℝ) : ℝ²)

/-- The directional field at fixed coordinates, with the cutoff kept outside the frame. -/
def movingNormal (B : FilamentData) (a : ℝ → ℝ²) (u r : ℝ) : ℝ³ :=
  B.normalVector r (a u) u

theorem normalField_slice_deriv_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (v : ℝ³) :
    let x := B.point t s y
    let χ := matchingCutoff (B.R/4)
    let p : Q := (s,y)
    let u := pullbackDirection B t p v
    fderiv ℝ (B.normalField t a) x v = (u.1*χ y) • deriv (movingNormal B a · t) s +
      fderiv ℝ χ y u.2 • movingNormal B a s t := by
  intro x χ p u
  have ht := H.scales.2.2.2.2.2.2.2.2
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [LiftGeometry.radius_pos H.toIsMovingTube]
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hξ : ContDiff ℝ ∞ (B.normalField t a) := contDiffOn_univ.mp <|
    (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ hp)).1.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ ⟨hz,ht⟩)
  have he : B.normalField t a ∘ uncurry (B.point t) =ᶠ[𝓝 p] fun q ↦ χ q.2 • movingNormal B a q.1 t := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with q hq
    exact ((lift_tube H.toIsMovingTube ht hp).1 q.1 q.2 hq).1
  have hE (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ContDiff ℝ ∞ (f · t) := contDiffOn_univ.mp <|
    (H.frameSmooth f hf).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz ↦ ⟨hz,ht⟩)
  have hA (i : Fin 2) : ContDiff ℝ ∞ (fun v ↦ a v i) := by
    change ContDiff ℝ ∞ ((EuclideanSpace.proj i) ∘ a)
    exact (EuclideanSpace.proj i).contDiff.comp ha
  have hf : ContDiff ℝ ∞ (movingNormal B a · t) :=
    ((hA 0).smul (hE B.e₁ (by simp))).add ((hA 1).smul (hE B.e₂ (by simp)))
  have h₀ := hf.differentiable (by simp) s
  have hχ : DifferentiableAt ℝ χ y := (Matching.cutoff_smooth _).differentiable (by simp) _
  have h₁ := h₀.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt
  have h₂ := hχ.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt
  have hP := (h₂.smul h₁).fderiv
  have hpb := fderiv_pullbackDirection Hs (p := p) ((mem_ball_zero_iff.mp hy).le.trans hR.le)
    (hξ.differentiable (by simp) x) v
  rw [← hpb,he.fderiv_eq]
  change fderiv ℝ (fun q ↦ χ q.2 • movingNormal B a q.1 t) p = _ at hP
  rw [hP]
  change χ y • fderiv ℝ (movingNormal B a · t) s u.1 + (fderiv ℝ χ y u.2) • movingNormal B a s t = _
  rw [show u.1 = u.1 • (1:ℝ) by simp,map_smul,smul_smul,mul_comm (χ y)]
  simp only [smul_eq_mul,mul_one,deriv]

theorem normalField_eulerian_rate_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let ξ (x : ℝ³) (r : ℝ) := B.normalField r a x
    let x := B.point t s y
    let χ := matchingCutoff (B.R/4)
    let u := pullbackDirection B t (s,y) (B.Y x t)
    derivWithin (ξ x) (Icc 0 B.T) t =
      χ y • derivWithin (movingNormal B a s) (Icc 0 B.T) t -
        ((u.1*χ y) • deriv (movingNormal B a · t) s + fderiv ℝ χ y u.2 • movingNormal B a s t) := by
  intro ξ x χ u
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hξ := (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ hp)).1
  have hd := material_chain (F := ξ) hT ht hξ (H.material t ht s y hy).1
  have he (r : ℝ) (hr : r ∈ Icc 0 B.T) : ξ (B.point r s y) r = χ y • movingNormal B a s r :=
    ((lift_tube H.toIsMovingTube hr hp).1 s y hy).1
  have hE (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ContDiffOn ℝ ∞ (f s) (Icc 0 B.T) :=
    (H.frameSmooth f hf).comp (contDiffOn_const.prodMk contDiffOn_id) (fun r hr ↦ ⟨mem_univ _,hr⟩)
  have hF : ContDiffOn ℝ ∞ (movingNormal B a s) (Icc 0 B.T) :=
    ((hE B.e₁ (by simp)).const_smul (a s 0)).add ((hE B.e₂ (by simp)).const_smul (a s 1))
  have hD := ((hF.differentiableOn (by simp) t ht).hasDerivWithinAt.const_smul (χ y)).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun r ↦ ξ (B.point r s y) r) (Icc 0 B.T) t = _ at hd
  change derivWithin (fun r ↦ χ y • movingNormal B a s r) (Icc 0 B.T) t = _ at hD
  rw [derivWithin_congr he (he t ht),hD] at hd
  rw [← normalField_slice_deriv_eq H ha hp s hy (B.Y x t)]
  exact eq_sub_of_add_eq hd.symm

theorem movingNormal_time_jets {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (a : ℝ → ℝ²) (s : ℝ) :
    let S := Icc 0 B.T
    let F := movingNormal B a s
    let F₁ := derivWithin F S
    let F₂ := derivWithin F₁ S t
    HasDerivWithinAt F (F₁ t) S t ∧ HasDerivWithinAt F₁ F₂ S t ∧
      ‖F₁ t‖ ≤ 2*K*‖a s‖ ∧ ‖F₂‖ ≤ 2*K*‖a s‖ := by
  intro S F F₁ F₂
  let e (i : Fin 2) := StaticLift.liftFrame B i s
  let e₁ (i : Fin 2) := derivWithin (e i) S
  let e₂ (i : Fin 2) := derivWithin (e₁ i) S t
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hu := uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1
  have h (i : Fin 2) : HasDerivWithinAt (e i) (e₁ i t) S t ∧
      HasDerivWithinAt (e₁ i) (e₂ i) S t ∧ ‖e₁ i t‖ ≤ K ∧ ‖e₂ i‖ ≤ K := by
    have h := curve_time_jets H (StaticLift.liftFrame_mem B i) s 0 (by decide)
    exact ⟨by simpa only [e,e₁,iteratedDeriv_zero] using h.1,
      by simpa only [e,e₁,e₂,iteratedDeriv_zero] using h.2.1,
      by simpa only [e,e₁,iteratedDeriv_zero] using h.2.2.2.1,
      by simpa only [e,e₁,e₂,iteratedDeriv_zero] using h.2.2.2.2⟩
  have hS (i : Fin 2) : ContDiffOn ℝ ∞ (e i) S :=
    (H.frameSmooth _ (StaticLift.liftFrame_mem B i)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun r hr ↦ ⟨mem_univ _,hr⟩)
  have hF (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt F
       (a s 0 • e₁ 0 r+a s 1 • e₁ 1 r) S r := by
    have h₀ := (hS 0).differentiableOn (by simp) r hr
    have h₁ := (hS 1).differentiableOn (by simp) r hr
    exact (h₀.hasDerivWithinAt.const_smul (a s 0)).add (h₁.hasDerivWithinAt.const_smul (a s 1))
  have h₁ (r : ℝ) (hr : r ∈ S) : F₁ r = a s 0 • e₁ 0 r+a s 1 • e₁ 1 r :=
    (hF r hr).derivWithin (hu _ hr)
  have h₂ : HasDerivWithinAt F₁ (a s 0 • e₂ 0+a s 1 • e₂ 1) S t :=
    ((((h 0).2.1).const_smul (a s 0)).add (((h 1).2.1).const_smul (a s 1))).congr h₁ (h₁ t ht)
  have h₂' := h₂.derivWithin (hu _ ht)
  have hb (v : Fin 2 → ℝ³) (hV : ∀ i, ‖v i‖ ≤ K) : ‖a s 0 • v 0+a s 1 • v 1‖ ≤ 2*K*‖a s‖ := by
    have hg (i : Fin 2) : ‖a s i • v i‖ ≤ ‖a s‖*K := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (hV i) (norm_nonneg _) (norm_nonneg _)
    exact ((norm_add_le ..).trans (add_le_add (hg 0) (hg 1))).trans_eq (by ring)
  refine ⟨(hF t ht).congr_deriv (h₁ t ht).symm,h₂.congr_deriv h₂'.symm,?_,?_⟩
  · rw [h₁ t ht]
    exact hb (fun i ↦ e₁ i t) (fun i ↦ (h i).2.2.1)
  · dsimp only [F₂]
    rw [h₂']
    exact hb e₂ (fun i ↦ (h i).2.2.2)

/-- Frame components of a moving vector share its size and its first time derivative. -/
theorem moving_vector_frame_components {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {v : ℝ → ℝ³} {v₁ : ℝ³} (hv : HasDerivWithinAt v v₁ (Icc 0 B.T) t)
    {A : ℝ} (h₀ : ‖v t‖ ≤ A) (h₁ : ‖v₁‖ ≤ A) (s : ℝ) :
    let M := (1+K^2+K^4)*A
    (∃ z, HasDerivWithinAt (fun r ↦ ⟪v r,B.tangent r s⟫_ℝ) z (Icc 0 B.T) t ∧ |z| ≤ M) ∧
      ∀ i : Fin 2, ∃ z, HasDerivWithinAt (fun r ↦ ⟪v r,StaticLift.liftFrame B i s r⟫_ℝ)
        z (Icc 0 B.T) t ∧ |z| ≤ M := by
  intro M
  have Ht := H t ht
  have hK := gram_background_K Ht
  have hK₀ := zero_le_one.trans hK
  have hA := (norm_nonneg _).trans h₀
  have hSlope {e : ℝ → ℝ³} {z : ℝ³} (he : HasDerivWithinAt e z (Icc 0 B.T) t)
      (hn : ‖e t‖ = 1) (hz : ‖z‖ ≤ K^2+K^4) :
      ∃ z, HasDerivWithinAt (fun r ↦ ⟪v r,e r⟫_ℝ) z (Icc 0 B.T) t ∧ |z| ≤ M := by
    refine ⟨_,hv.inner ℝ he,?_⟩
    refine (abs_add_le ..).trans ?_
    have h₀' := (abs_real_inner_le_norm (v t) z).trans (mul_le_mul h₀ hz (norm_nonneg _) hA)
    have h₁' : |⟪v₁,e t⟫_ℝ| ≤ A := (abs_real_inner_le_norm v₁ (e t)).trans (by rw [hn,mul_one]; exact h₁)
    exact (add_le_add h₀' h₁').trans_eq (by unfold M; ring)
  obtain ⟨τ,hτ,hτB⟩ := tangent_time_le H ht s
  refine ⟨hSlope hτ (Ht.tube.framed.norm_tangent s) hτB,?_⟩
  intro i
  have he := curve_time_jets Ht (StaticLift.liftFrame_mem B i) s 0 (by decide)
  simp only [iteratedDeriv_zero] at he
  exact hSlope he.1 (StaticLift.frame_norm Ht i s)
    (he.2.2.2.1.trans (by nlinarith only [mul_nonneg hK₀ (sub_nonneg.mpr hK),pow_nonneg hK₀ 4]))

theorem movingNormal_axial_time {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (s : ℝ) :
    let F (r : ℝ) := deriv (movingNormal B a · r) s
    ∃ z, HasDerivWithinAt F z (Icc 0 B.T) t ∧
      ‖F t‖ ≤ 2*K*(‖a s‖+‖deriv a s‖) ∧ ‖z‖ ≤ 2*K*(‖a s‖+‖deriv a s‖) := by
  intro F
  let S := Icc 0 B.T
  let E (i : Fin 2) := StaticLift.liftFrame B i
  let A (i : Fin 2) := a s i
  let D (i : Fin 2) := deriv a s i
  let E₁ (i : Fin 2) (r : ℝ) := iteratedDeriv 1 (E i · r) s
  let Z (r : ℝ) := (D 0 • E 0 s r+A 0 • E₁ 0 r)+(D 1 • E 1 s r+A 1 • E₁ 1 r)
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hF (r : ℝ) (hr : r ∈ S) : F r = Z r := by
    have hE (i : Fin 2) : ContDiff ℝ ∞ (E i · r) := contDiffOn_univ.mp <|
      ((H r hr).frameSmooth _ (StaticLift.liftFrame_mem B i)).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ ⟨hu,hr⟩)
    have hA (i : Fin 2) : HasDerivAt (fun u ↦ a u i) (D i) s := by
      change HasDerivAt ((EuclideanSpace.proj i) ∘ a) (D i) s
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s (ha.differentiable (by simp) s).hasDerivAt
    have hD (i : Fin 2) := ((hA i).smul ((hE i).differentiable (by simp) s).hasDerivAt)
    have hh := ((hD 0).add (hD 1)).deriv
    change F r = _ at hh
    simpa only [Z,E₁,iteratedDeriv_one,A,add_comm] using hh
  have hJ (i : Fin 2) (k : ℕ) (hk : k ≤ 1) :=
    curve_time_jets Ht (StaticLift.liftFrame_mem B i) s k (by omega)
  have hJ₀ (i : Fin 2) := hJ i 0 (by decide)
  have hJ₁ (i : Fin 2) := hJ i 1 (by decide)
  simp only [iteratedDeriv_zero] at hJ₀
  let e (i : Fin 2) := derivWithin (E i s) S t
  let e₁ (i : Fin 2) := derivWithin (E₁ i) S t
  have hz (i : Fin 2) := ((hJ₀ i).1.const_smul (D i)).add ((hJ₁ i).1.const_smul (A i))
  have hh := ((hz 0).add (hz 1)).congr hF (hF t ht)
  have hB (v u : Fin 2 → ℝ³) (hv : ∀ i, ‖v i‖ ≤ K) (hu : ∀ i, ‖u i‖ ≤ K) :
      ‖(D 0 • v 0+A 0 • u 0)+(D 1 • v 1+A 1 • u 1)‖ ≤ 2*K*(‖a s‖+‖deriv a s‖) := by
    have hB' (x : ℝ²) (u : ℝ³) (i : Fin 2) (h : ‖u‖ ≤ K) :
        ‖x i • u‖ ≤ ‖x‖*K := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) h (norm_nonneg _) (norm_nonneg _)
    have h (i : Fin 2) : ‖D i • v i+A i • u i‖ ≤ ‖deriv a s‖*K+‖a s‖*K :=
      (norm_add_le ..).trans (add_le_add (hB' _ _ _ (hv i)) (hB' _ _ _ (hu i)))
    exact ((norm_add_le ..).trans (add_le_add (h 0) (h 1))).trans_eq (by ring)
  refine ⟨_,hh,?_,?_⟩
  · rw [hF t ht]
    exact hB (fun i ↦ E i s t) (fun i ↦ E₁ i t) (fun i ↦ (hJ₀ i).2.2.1) (fun i ↦ (hJ₁ i).2.2.1)
  · exact hB e e₁ (fun i ↦ (hJ₀ i).2.2.2.1) (fun i ↦ (hJ₁ i).2.2.2.1)

end GPFilament.LiftRate

end
