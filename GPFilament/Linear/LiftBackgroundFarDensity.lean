/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundFarJets
public import GPFilament.Linear.LiftBackgroundAdvection
public import GPFilament.Linear.LiftBackgroundDivergenceTime

/-! # The cut-velocity density rate from the physical amplitude jets -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def scaleSpaceTime (a : ℝ) : Q →L[ℝ] Q :=
  (a • fst ℝ ℝ³ ℝ).prod (snd ℝ ℝ³ ℝ)

theorem scaleSpaceTime_slab (a T : ℝ) : MapsTo (scaleSpaceTime a) (Slab T) (Slab T) :=
  fun _ hp ↦ ⟨mem_univ _,hp.2⟩

def physicalVelocity (B : FilamentData) (p : Q) : ℝ³ :=
  B.ε • B.Y (B.ε⁻¹ • p.1) p.2

theorem physical_velocity_bounds {B : FilamentData} {K t : ℝ} (hg : IsGaugeBackground K B t)
    (hT : 0 < B.T) (ht : t ∈ Icc 0 B.T) (_he₁ : B.ε ≤ 1) (he : 0 < B.ε) (x : ℝ³) :
    let p : Q := (B.ε • x,t)
    let W := physicalVelocity B
    ContDiffWithinAt ℝ ∞ W (Slab B.T) p ∧ ‖W p‖ ≤ K ∧
      ‖fderivWithin ℝ W (Slab B.T) p‖ ≤ 2*K := by
  intro p W
  let S := Slab B.T
  let L := scaleSpaceTime B.ε⁻¹
  have hp : p ∈ S := ⟨mem_univ _,ht⟩
  have hL : L p = (x,t) := by
    change (B.ε⁻¹ • (B.ε • x),t) = _
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hY := velocity_smooth hg
  have hYp := hY (x,t) ⟨mem_univ _,ht⟩
  have hSmooth : ContDiffWithinAt ℝ ∞ W S p :=
    ((hY.comp L.contDiff.contDiffOn (scaleSpaceTime_slab _ _)).const_smul _ p hp)
  have heq : W p = B.ε • B.Y x t := by
    change B.ε • uncurry B.Y (L p) = _
    rw [hL]
    rfl
  have hV := velocity_low hg he x
  have hK := (norm_nonneg _).trans hV.2.1
  refine ⟨hSmooth,?_,?_⟩
  · rw [heq,norm_smul,Real.norm_of_nonneg he.le]
    exact (mul_le_mul_of_nonneg_left hV.1 he.le).trans_eq (by field_simp)
  · have H := (hY (L p) (scaleSpaceTime_slab _ _ hp)).differentiableWithinAt
      (by simp) |>.hasFDerivWithinAt
    have H' := ((H.comp p L.hasFDerivAt.hasFDerivWithinAt
      (scaleSpaceTime_slab _ _)).const_smul B.ε).fderivWithin
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) p hp)
    change fderivWithin ℝ W S p = _ at H'
    rw [H',hL]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖B.ε • fderivWithin ℝ (uncurry B.Y) S (x,t) (B.ε⁻¹ • u.1,u.2)‖ ≤ _
    rw [slab_fderiv_split hT ht hYp,norm_smul,Real.norm_of_nonneg he.le,map_smul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) he.le).trans ?_
    simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
    have H₁ := ((fderiv ℝ (B.Y · t) x).le_opNorm u.1).trans
      (mul_le_mul hV.2.1 (norm_fst_le u) (norm_nonneg _) hK)
    have H₂ := mul_le_mul (norm_snd_le u) hV.2.2.2.1 (norm_nonneg _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left H₁ (inv_nonneg.mpr he.le)) H₂) he.le).trans_eq ?_
    field_simp
    ring

theorem physical_material_identity {B : FilamentData} {t : ℝ} {x : ℝ³}
    (hT : 0 < B.T) (ht : t ∈ Icc 0 B.T) (he : 0 < B.ε)
    (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T)) (hx : B.V x t ≠ 0) :
    scalarMotion B.T B.Y (logModulus B) x t =
      slabMotion B.T (physicalVelocity B) (physicalLogModulus B) (B.ε • x,t) := by
  let S := Slab B.T
  let p : Q := (x,t)
  let L := scaleSpaceTime B.ε
  let A := scaleSpaceTime B.ε⁻¹
  have hp : p ∈ S := ⟨mem_univ _,ht⟩
  have hAL : A (L p) = p := by
    change (B.ε⁻¹ • (B.ε • x),t) = (x,t)
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hG := logModulus_smooth_at ht hV hx
  have hForm : physicalLogModulus B = uncurry (logModulus B) ∘ A := rfl
  have hH : ContDiffWithinAt ℝ ∞ (uncurry (logModulus B)) S p := hG
  rw [← hAL] at hH
  have hP := hH.comp (L p) A.contDiff.contDiffWithinAt (scaleSpaceTime_slab _ _)
  have hExpr : physicalLogModulus B ∘ L = uncurry (logModulus B) := by
    funext p
    change logModulus B (B.ε⁻¹ • (B.ε • p.1)) p.2 = _
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    rfl
  have hD := ((hP.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p
    L.hasFDerivAt.hasFDerivWithinAt (scaleSpaceTime_slab _ _)).fderivWithin
      ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) p hp)
  change fderivWithin ℝ (physicalLogModulus B ∘ L) S p = _ at hD
  rw [hExpr] at hD
  rw [scalarMotion,← material_direction hT ht hG,show
    fderivWithin ℝ (uncurry (logModulus B)) S p = _ from hD]
  change fderivWithin ℝ (physicalLogModulus B) S (L p) (B.ε • B.Y x t,1) =
    fderivWithin ℝ (physicalLogModulus B) S (L p) (physicalVelocity B (L p),1)
  have hW : physicalVelocity B (L p) = B.ε • B.Y x t := by
    change B.ε • uncurry B.Y (A (L p)) = _
    rw [hAL]
    rfl
  rw [hW]

theorem far_density {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (P : ℕ)
    {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → 0 < B.T → 0 < B.ε → B.ε ≤ 1 → B.ε*K ≤ 4*d →
      (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T → IsGaugeBackground K B t →
      ∀ {x : ℝ³}, 4*d < B.ε*B.dist t x → B.ε*B.dist t x < 8*d →
        |scalarMotion B.T B.Y (logModulus B) x t| ≤ C ∧
          ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ C*B.ε ∧
          |scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) x t| ≤ C := by
  obtain ⟨J,hJ,hJets⟩ := physical_log_modulus_jets hK hd P hw
  let C := J*K + 6*J*K + 3*K + 6*J*K^2 + 3*K + 3*K^2
  have hKn := zero_le_one.trans hK
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ hBd hT he he₁ he₄ h t ht hg x hx₁ hx₂
  let S := Slab B.T
  let p : Q := (x,t)
  let L := scaleSpaceTime B.ε
  let P' := scaleSpaceTime B.ε⁻¹
  let a := slabMotion B.T (physicalVelocity B) (physicalLogModulus B)
  let k := densityMotion B.T B.V B.Y B.θ
  let divY (x : ℝ³) (t : ℝ) := fieldDivergence (B.Y · t) x
  have hp : p ∈ S := ⟨mem_univ _,ht⟩
  have hTube := h t ht
  have hx : B.V x t ≠ 0 := by
    have H : B.dist t x < 8*B.d/B.ε := by
      apply (lt_div_iff₀ he).mpr
      rwa [mul_comm,hBd]
    obtain ⟨s,y,rfl,hr⟩ := point_of_distance hTube.toIsMovingTube ht H
    have hr₁ : B.r₁ ≤ ‖y‖ := by
      rw [hr]
      have hh := mul_le_mul_of_nonneg_right hTube.scales.2.2.1 he.le
      have HH : B.r₁ * B.ε ≤ 4*d := hh.trans (by rw [mul_comm]; exact he₄)
      have H' : B.r₁ * B.ε < B.dist t (B.point t s y) * B.ε := by
        exact (HH.trans_lt hx₁).trans_eq (mul_comm _ _)
      exact (lt_of_mul_lt_mul_right H' he.le).le
    exact nonzero_at_point hw hTube s (by linarith only [hr₁,hTube.scales.2.1]) (hr.trans_lt H)
  have hV := hTube.fieldSmooth
  have hGs := logModulus_smooth_at ht hV hx
  have hPL : P' (L p) = p := by
    change (B.ε⁻¹ • (B.ε • x),t) = (x,t)
    rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hG : ContDiffWithinAt ℝ ∞ (physicalLogModulus B) S (L p) := by
    change ContDiffWithinAt ℝ ∞ (uncurry (logModulus B) ∘ P') S (L p)
    have H : ContDiffWithinAt ℝ ∞ (uncurry (logModulus B)) S p := hGs
    rw [← hPL] at H
    exact H.comp (L p) P'.contDiff.contDiffWithinAt (scaleSpaceTime_slab _ _)
  obtain ⟨hW,hW₀,hW₁⟩ := physical_velocity_bounds hg hT ht he₁ he x
  have H := hJets hBd hT he he₁ he₄ h ht hx₁ hx₂
  have hG₁ : ‖fderivWithin ℝ (physicalLogModulus B) S (L p)‖ ≤ J := by
    have H' := H 1 (by decide)
    change ‖iteratedFDerivWithin ℝ 1 (physicalLogModulus B) S (L p)‖ ≤ J at H'
    have hUD : UniqueDiffWithinAt ℝ S (L p) := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
      _ (scaleSpaceTime_slab _ _ hp)
    rwa [norm_iteratedFDerivWithin_one _ hUD] at H' 
  have hG₂ : ‖iteratedFDerivWithin ℝ 2 (physicalLogModulus B) S (L p)‖ ≤ J := H 2 (by decide)
  obtain ⟨ha,hda⟩ := slab_motion_bounds hT (scaleSpaceTime_slab _ _ hp) hG hW hW₀ hW₁ hG₁ hG₂
  rw [max_eq_left hK] at ha hda
  have hda' : ‖fderivWithin ℝ a S (L p)‖ ≤ 3*J*K := hda.trans_eq (by ring)
  have hAs := slab_motion_smooth hT (scaleSpaceTime_slab _ _ hp) hG hW
  have hEq : uncurry k =ᶠ[𝓝[S] p] fun q ↦ 2*a (L q) + uncurry divY q := by
    have hn : ∀ᶠ q in 𝓝[S] p, uncurry B.V q ≠ 0 :=
      (hV p hp).continuousWithinAt.eventually (isOpen_ne.mem_nhds hx)
    filter_upwards [hn,self_mem_nhdsWithin] with q hn hq
    change densityMotion B.T B.V B.Y B.θ q.1 q.2 = _
    rw [scalar_density_identity hT hq.2 hV hn, physical_material_identity hT hq.2 he hV hn]
    rfl
  have hEq₀ : uncurry k p = 2*a (L p) + uncurry divY p := hEq.eq_of_nhdsWithin hp
  have hD₁ := (hAs.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p
    L.hasFDerivAt.hasFDerivWithinAt (scaleSpaceTime_slab _ _)
  have hD₂ := ((divergence_smooth hg hT p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD := (((hD₁.const_smul (2:ℝ)).add hD₂).congr_of_eventuallyEq hEq hEq₀).fderivWithin
    ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) p hp)
  have hKs := (scalar_smooth_at hg hT hV ht hx).2
  have hdiv : ContDiffWithinAt ℝ ∞ (uncurry divY) S (x,t) := divergence_smooth hg hT p hp
  refine ⟨?_,?_,?_⟩
  · rw [physical_material_identity hT ht he hV hx]
    exact ha.trans (by unfold C; linarith [mul_nonneg hJ hKn,mul_nonneg hJ (sq_nonneg K),sq_nonneg K])
  · have hOp : ‖fderiv ℝ (k · t) x‖ ≤ (6*J*K+3*K)*B.ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      rw [← space_fderivWithin ht hKs,hD]
      change ‖2 * fderivWithin ℝ a S (L p) (B.ε • u,0) +
        fderivWithin ℝ (uncurry divY) S p (u,0)‖ ≤ _
      rw [space_fderivWithin ht hdiv]
      have hA := (fderivWithin ℝ a S (L p)).le_opNorm (B.ε • u,0)
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_of_nonneg he.le] at hA
      have hB : ‖2 * fderivWithin ℝ a S (L p) (B.ε • u,0)‖ ≤ 2*(3*J*K*(B.ε*‖u‖)) := by
        rw [norm_mul,Real.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (hA.trans
          (mul_le_mul_of_nonneg_right hda' (by positivity))) (by norm_num)
      have hD : ‖fderiv ℝ (divY · t) x u‖ ≤ 3*K*B.ε*‖u‖ :=
        ((fderiv ℝ (divY · t) x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (divergence_spatial hg ht he x).2 (norm_nonneg _))
      exact ((norm_add_le ..).trans (add_le_add hB hD)).trans_eq (by ring)
    have H : 6*J*K+3*K ≤ C := by
      unfold C
      nlinarith only [mul_nonneg hJ hKn,mul_nonneg hJ (sq_nonneg K),sq_nonneg K,hKn]
    exact hOp.trans (mul_le_mul_of_nonneg_right H he.le)
  · unfold scalarMotion
    rw [← material_direction hT ht hKs,hD]
    change |2 * fderivWithin ℝ a S (L p) (B.ε • B.Y x t,1) +
      fderivWithin ℝ (uncurry divY) S p (B.Y x t,1)| ≤ C
    rw [material_direction hT ht hdiv]
    have hW' : (B.ε • B.Y x t, (1:ℝ)) = (physicalVelocity B (L p),1) := by
      congr 1
      change B.ε • B.Y x t = B.ε • uncurry B.Y (P' (L p))
      rw [hPL]
      rfl
    rw [hW']
    have hN : ‖(physicalVelocity B (L p),(1:ℝ))‖ ≤ K := by
      rw [Prod.norm_def,norm_one]
      exact max_le hW₀ hK
    have hA := ((fderivWithin ℝ a S (L p)).le_opNorm _).trans
      (mul_le_mul hda' hN (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs] at hA
    have hB : |2 * fderivWithin ℝ a S (L p) (physicalVelocity B (L p),1)| ≤ 2*(3*J*K*K) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hA (by norm_num)
    have hDiv : |scalarMotion B.T B.Y divY x t| ≤ 3*K+3*K^2 :=
      divergence_material_bound hg hT ht he x
    exact ((abs_add_le ..).trans (add_le_add hB hDiv)).trans (by
      unfold C
      nlinarith only [mul_nonneg hJ hKn,hKn])

end GPFilament.LiftBackground
