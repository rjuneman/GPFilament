/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorData
public import GPFilament.Approximation.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section

open Set Function Metric

set_option maxRecDepth 2048
set_option synthInstance.maxSize 512
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament.TubeOperator

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev Inputs := Data × ℝ² × ℝ² × ℝ × ℝ × ℝ

def modelDomain : Set Inputs := {p | 0 < ‖tangent p.1‖ ∧ 0 < factor p.1 p.2.1}

def modelAlong (p : Inputs) : ℝ := p.2.2.2.1 * invMetric p.1 p.2.1 ^ 2

def modelMixed (j : Fin 2) (p : Inputs) : ℝ :=
  -2 * modelAlong p * omega p.1 * rotate p.2.2.1 j

def modelNormal (j l : Fin 2) (p : Inputs) : ℝ :=
  modelAlong p * omega p.1 ^ 2 * rotate p.2.2.1 j * rotate p.2.2.1 l

def modelParam (i : Fin 2) (p : Inputs) : ℂ :=
  if i = 0 then
    (p.2.2.2.1 * invMetric p.1 p.2.1 * invMetricHorizontal p.1 p.2.1 : ℝ) -
      Complex.I * (p.2.2.2.2.1 * axialVelocity p.1 p.2.1 : ℝ)
  else Complex.I * (p.2.2.2.2.1 * p.2.2.2.2.2 : ℝ)

def modelDrift (j : Fin 2) (p : Inputs) : ℂ :=
  (p.2.2.2.1 * driftReal p.1 p.2.1 j : ℝ) +
    Complex.I * (p.2.2.2.2.1 * driftImag p.1 p.2.1 j : ℝ)

theorem model_speed_smooth : ContDiffOn ℝ ∞ (fun p : Inputs ↦ ‖tangent p.1‖) modelDomain := by
  apply ContDiffOn.norm ℝ
  · unfold tangent
    fun_prop
  · intro p hp
    exact norm_pos_iff.mp hp.1

private theorem smooth_inner_data (f g : Data → ℝ³) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : Inputs ↦ ⟪f p.1,g p.1⟫_ℝ) :=
  (hf.comp contDiff_fst).inner ℝ (hg.comp contDiff_fst)

theorem model_curvature_smooth (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : Inputs ↦ curvature p.1 j) modelDomain := by
  have H (f : Data → ℝ³) (hf : ContDiff ℝ ∞ f) :=
    ((smooth_inner_data acceleration f (by unfold acceleration; fun_prop) hf).contDiffOn
      (s := modelDomain)).div (model_speed_smooth.pow 2) (fun p hp ↦ pow_ne_zero 2 hp.1.ne')
  fin_cases j
  · exact H firstFrame (by unfold firstFrame; fun_prop)
  · exact H secondFrame (by unfold secondFrame; fun_prop)

theorem model_curvatureSlope_smooth (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : Inputs ↦ curvatureSlope p.1 j) modelDomain := by
  have H (f g : Data → ℝ³) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    (((smooth_inner_data third f (by unfold third; fun_prop) hf).add
      (smooth_inner_data acceleration g (by unfold acceleration; fun_prop) hg)).contDiffOn
      (s := modelDomain)).div (model_speed_smooth.pow 2) (fun p hp ↦ pow_ne_zero 2 hp.1.ne')
  fin_cases j
  · exact H firstFrame firstSlope (by unfold firstFrame; fun_prop) (by unfold firstSlope; fun_prop)
  · exact H secondFrame secondSlope (by unfold secondFrame; fun_prop) (by unfold secondSlope; fun_prop)

theorem model_factor_smooth : ContDiffOn ℝ ∞ (fun p : Inputs ↦ factor p.1 p.2.1) modelDomain := by
  unfold factor
  exact contDiffOn_const.sub (ContDiffOn.sum (fun j _ ↦
    (model_curvature_smooth j).mul (by fun_prop)))

theorem model_invMetric_smooth : ContDiffOn ℝ ∞ (fun p : Inputs ↦ invMetric p.1 p.2.1) modelDomain :=
  (model_speed_smooth.mul model_factor_smooth).inv fun _ hp ↦ mul_ne_zero hp.1.ne' hp.2.ne'

theorem model_omega_smooth : ContDiffOn ℝ ∞ (fun p : Inputs ↦ omega p.1) modelDomain := by
  exact (smooth_inner_data firstSlope secondFrame (by unfold firstSlope; fun_prop)
    (by unfold secondFrame; fun_prop)).contDiffOn

theorem model_rotate_smooth (j : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ² ↦ rotate z j) := by
  fin_cases j <;> simp [rotate] <;> fun_prop

theorem model_invMetricHorizontal_smooth :
    ContDiffOn ℝ ∞ (fun p : Inputs ↦ invMetricHorizontal p.1 p.2.1) modelDomain := by
  unfold invMetricHorizontal
  exact ((model_invMetric_smooth.pow 2).mul model_speed_smooth).mul (ContDiffOn.sum
    (fun j _ ↦ ((model_curvatureSlope_smooth j).mul (by fun_prop)).sub
      ((model_omega_smooth.mul (model_curvature_smooth j)).mul
        ((model_rotate_smooth j).comp_contDiffOn (by fun_prop)))))

theorem model_axialVelocity_smooth :
    ContDiffOn ℝ ∞ (fun p : Inputs ↦ axialVelocity p.1 p.2.1) modelDomain := by
  unfold axialVelocity
  apply model_invMetric_smooth.mul
  apply ContDiffOn.inner
  · unfold velocity firstVelocity secondVelocity
    fun_prop
  · apply (model_speed_smooth.inv fun _ hp ↦ hp.1.ne').smul
    unfold tangent
    fun_prop

theorem model_driftReal_smooth (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : Inputs ↦ driftReal p.1 p.2.1 j) modelDomain := by
  have hR : ContDiffOn ℝ ∞ (fun p : Inputs ↦ rotate p.2.1 j) modelDomain :=
    (model_rotate_smooth j).comp_contDiffOn (by fun_prop)
  have hO : ContDiffOn ℝ ∞ (fun p : Inputs ↦ omegaSlope p.1) modelDomain := by
    exact ((smooth_inner_data firstAccel secondFrame (by unfold firstAccel; fun_prop)
      (by unfold secondFrame; fun_prop)).add
      (smooth_inner_data firstSlope secondSlope (by unfold firstSlope; fun_prop)
        (by unfold secondSlope; fun_prop))).contDiffOn
  unfold driftReal
  exact (((model_speed_smooth.neg.mul model_invMetric_smooth).mul (model_curvature_smooth j)).sub
    (((model_invMetric_smooth.mul model_invMetricHorizontal_smooth).mul model_omega_smooth).mul hR)).add
    ((model_invMetric_smooth.pow 2).mul
      ((hO.neg.mul hR).sub ((model_omega_smooth.pow 2).mul (by fun_prop))))

theorem model_driftImag_smooth (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : Inputs ↦ driftImag p.1 p.2.1 j) modelDomain := by
  have hO : ContDiffOn ℝ ∞ (fun p : Inputs ↦ omegaTime p.1) modelDomain := by
    exact (smooth_inner_data firstVelocity secondFrame (by unfold firstVelocity; fun_prop)
      (by unfold secondFrame; fun_prop)).contDiffOn
  have hV : ContDiffOn ℝ ∞ (fun p : Inputs ↦
      -⟪velocity p.1, ![firstFrame p.1,secondFrame p.1] j⟫_ℝ) modelDomain := by
    have H (f : Data → ℝ³) (hf : ContDiff ℝ ∞ f) :=
      (smooth_inner_data velocity f (by unfold velocity; fun_prop) hf).neg.contDiffOn (s := modelDomain)
    fin_cases j
    · exact H firstFrame (by unfold firstFrame; fun_prop)
    · exact H secondFrame (by unfold secondFrame; fun_prop)
  exact hV.add (((model_axialVelocity_smooth.mul model_omega_smooth).sub hO).mul
    ((model_rotate_smooth j).comp_contDiffOn (by fun_prop)))

theorem factor_continuousOn : ContinuousOn (fun p : Inputs ↦ factor p.1 p.2.1)
    {p | 0 < ‖tangent p.1‖} := by
  let S : Set Inputs := {p | 0 < ‖tangent p.1‖}
  have hnorm : Continuous (fun p : Inputs ↦ ‖tangent p.1‖) := by unfold tangent; fun_prop
  have h (j : Fin 2) : ContinuousOn (fun p : Inputs ↦ curvature p.1 j) S := by
    have H (f : Data → ℝ³) (hf : ContDiff ℝ ∞ f) :=
      (smooth_inner_data acceleration f (by unfold acceleration; fun_prop) hf).continuous.continuousOn.div
        (hnorm.pow 2).continuousOn (s := S) (fun p hp ↦ pow_ne_zero 2 (show 0 < ‖tangent p.1‖ from hp).ne')
    fin_cases j
    · exact H firstFrame (by unfold firstFrame; fun_prop)
    · exact H secondFrame (by unfold secondFrame; fun_prop)
  unfold factor
  exact continuousOn_const.sub (continuousOn_finsetSum _ (fun j _ ↦ (h j).mul (by fun_prop)))

theorem modelDomain_open : IsOpen modelDomain := by
  apply factor_continuousOn.isOpen_inter_preimage _ isOpen_Ioi
  unfold tangent
  exact isOpen_lt continuous_const (by fun_prop)

theorem modelAlong_smooth : ContDiffOn ℝ ∞ modelAlong modelDomain :=
  (by fun_prop : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.1) modelDomain).mul
    (model_invMetric_smooth.pow 2)

theorem modelMixed_smooth (j : Fin 2) : ContDiffOn ℝ ∞ (modelMixed j) modelDomain :=
  (((contDiffOn_const (c := (-2:ℝ))).mul modelAlong_smooth).mul model_omega_smooth).mul
    ((model_rotate_smooth j).comp_contDiffOn (by fun_prop))

theorem modelNormal_smooth (j l : Fin 2) : ContDiffOn ℝ ∞ (modelNormal j l) modelDomain :=
  ((modelAlong_smooth.mul (model_omega_smooth.pow 2)).mul
    ((model_rotate_smooth j).comp_contDiffOn (by fun_prop))).mul
    ((model_rotate_smooth l).comp_contDiffOn (by fun_prop))

theorem modelParam_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (modelParam i) modelDomain := by
  unfold modelParam
  split
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((by fun_prop : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.1) modelDomain).mul
        model_invMetric_smooth).mul model_invMetricHorizontal_smooth)).sub
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((by fun_prop : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.2.1) modelDomain).mul
          model_axialVelocity_smooth)))
  · have h₁ : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.2.1) modelDomain := by fun_prop
    have h₂ : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.2.2) modelDomain := by fun_prop
    exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (h₁.mul h₂))

theorem modelDrift_smooth (j : Fin 2) : ContDiffOn ℝ ∞ (modelDrift j) modelDomain := by
  unfold modelDrift
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((by fun_prop : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.1) modelDomain).mul
      (model_driftReal_smooth j))).add
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((by fun_prop : ContDiffOn ℝ ∞ (fun p : Inputs ↦ p.2.2.2.2.1) modelDomain).mul
        (model_driftImag_smooth j))))

def compactFactor (m : ℝ) (p : Inputs) : ℝ :=
  1 - ∑ j : Fin 2, (⟪acceleration p.1, ![firstFrame p.1,secondFrame p.1] j⟫_ℝ /
    (max m ‖tangent p.1‖)^2) * p.2.1 j

theorem compactFactor_continuous {m : ℝ} (hm : 0 < m) : Continuous (compactFactor m) := by
  have H (f : Data → ℝ³) (hf : ContDiff ℝ ∞ f) :
      Continuous (fun p : Inputs ↦ ⟪acceleration p.1,f p.1⟫_ℝ /
        (max m ‖tangent p.1‖)^2) := by
    have hnorm : Continuous (fun p : Inputs ↦ ‖tangent p.1‖) := by unfold tangent; fun_prop
    exact (smooth_inner_data acceleration f (by unfold acceleration; fun_prop) hf).continuous.div
      ((continuous_const.max hnorm).pow 2)
      (fun p ↦ pow_ne_zero _ (hm.trans_le (le_max_left _ _)).ne')
  unfold compactFactor
  apply continuous_const.sub
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ (by fun_prop)
  fin_cases j
  · exact H firstFrame (by unfold firstFrame; fun_prop)
  · exact H secondFrame (by unfold secondFrame; fun_prop)

theorem compactFactor_eq {m : ℝ} {p : Inputs} (hp : m ≤ ‖tangent p.1‖) :
    compactFactor m p = factor p.1 p.2.1 := by
  unfold compactFactor factor curvature
  rw [max_eq_right hp]

def modelCompact (m B : ℝ) : Set Inputs :=
  closedBall 0 B ∩ {p | m ≤ ‖tangent p.1‖} ∩ {p | 1/2 ≤ compactFactor m p}

theorem modelCompact_isCompact {m B : ℝ} (hm : 0 < m) :
    IsCompact (modelCompact m B) := by
  let : ProperSpace Inputs := FiniteDimensional.proper ℝ Inputs
  refine ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const ?_)).inter_right
    (isClosed_le continuous_const (compactFactor_continuous hm))
  unfold tangent
  fun_prop

theorem modelCompact_subset {m B : ℝ} (hm : 0 < m) : modelCompact m B ⊆ modelDomain := by
  intro p hp
  refine ⟨hm.trans_le hp.1.2,?_⟩
  have H := hp.2
  change 1/2 ≤ compactFactor m p at H
  rw [compactFactor_eq hp.1.2] at H
  exact (by norm_num : (0:ℝ) < 1/2).trans_le H

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem projectedJet {K : Set Q} {V : Set ℝ²} {k : ℕ} {u : Q → Data} {B : ℝ}
    (hu : UniqueDiffOn ℝ K) (hV : IsOpen V) (hb : JetBound k K u B) :
    JetBound k (K ×ˢ V) (fun p : Q × ℝ² ↦ u p.1) B := by
  let A := ContinuousLinearMap.fst ℝ Q ℝ²
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    change ‖p.1‖ ≤ 1*‖p‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _
  exact hb.affine A.toContinuousAffineMap hu (hu.prod hV.uniqueDiffOn) (fun _ hx ↦ hx.1) hA

theorem normalAffineBound {K : Set Q} {V : Set ℝ²} {k : ℕ} (hK : UniqueDiffOn ℝ K)
    (hV : IsOpen V) (z : ℝ²) (c B : ℝ) (hc : |c| ≤ B)
    (hb : ∀ η ∈ V, ‖z + c • η‖ ≤ B) :
    JetBound k (K ×ˢ V) (fun p : Q × ℝ² ↦ z + c • p.2) B := by
  let A := c • ContinuousLinearMap.snd ℝ Q ℝ²
  have hA : ‖A‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans hc
  have hE : EqOn (fderivWithin ℝ (fun p : Q × ℝ² ↦ z + c • p.2) (K ×ˢ V))
      (fun _ ↦ A) (K ×ˢ V) := by
    intro p hp
    exact (A.hasFDerivAt.const_add z).hasFDerivWithinAt.fderivWithin ((hK.prod hV.uniqueDiffOn) p hp)
  refine ⟨(abs_nonneg _).trans hc,by fun_prop,fun i hi p hp ↦ ?_⟩
  cases i with
  | zero => rw [norm_iteratedFDerivWithin_zero]; exact hb p.2 hp.2
  | succ i =>
    rw [← norm_iteratedFDerivWithin_fderivWithin (hK.prod hV.uniqueDiffOn) hp,
      hE.iteratedFDerivWithin i hp]
    exact ((JetBound.const (N := i) (S := K ×ˢ V) A).bound i le_rfl p hp).trans hA

theorem modelSymbol {F : Inputs → E} (hF : ContDiffOn ℝ ∞ F modelDomain)
    (k n : ℕ) {m B : ℝ} (hm : 0 < m) (hB : 2 ≤ B) :
    ∃ C ≥ 0, ∀ {K : Set Q} {R ε d r l a : ℝ} {u : Q → Data},
      UniqueDiffOn ℝ K → JetBound k K u B → 0 < ε → ε ≤ 1/2 → ε*R ≤ d → d ≤ 1 →
      |r| ≤ B → |l| ≤ B → |a| ≤ B →
      (∀ p ∈ K, m ≤ ‖tangent (u p)‖) →
      (∀ p ∈ K, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u p) (ε • y)) →
      (∀ (p : Inputs) (t : ℝ), F (p.1,p.2.1,t • p.2.2.1,p.2.2.2) = t^n • F p) →
      IsSymbol k C (n:ℝ) K (ball 0 R) (fun p y ↦ F (u p,ε • y,y,r,l,a)) := by
  obtain ⟨C,hC,hJ⟩ := compose_compact_model (H := Q × ℝ²) modelDomain_open
    (modelCompact_isCompact (B := B) hm) (modelCompact_subset hm) hF k
    (show 0 ≤ B by linarith)
  refine ⟨C,hC,?_⟩
  intro K R ε d r l a u hK hu hε hε' hd hd' hr hl ha ht hf hg
  have hmap : MapsTo (fun p : Q × ℝ² ↦ (u p.1,ε • p.2,p.2,r,l,a))
      (K ×ˢ ball 0 R) modelDomain := fun p hp ↦
    ⟨hm.trans_le (ht p.1 hp.1), (by norm_num : (0:ℝ) < 1/2).trans_le (hf p.1 hp.1 p.2 hp.2)⟩
  refine ⟨hF.comp ((hu.smooth.comp (by fun_prop : ContDiffOn ℝ ∞ (Prod.fst : Q × ℝ² → Q) (K ×ˢ ball 0 R))
    (fun p hp ↦ hp.1)).prodMk (by fun_prop)) hmap,?_⟩
  intro v hv y hy i hi
  let S := K ×ˢ (dilateAt (scale y) y ⁻¹' ball (0:ℝ²) R ∩ ball 0 1)
  let V := dilateAt (scale y) y ⁻¹' ball (0:ℝ²) R ∩ ball 0 1
  have hV : IsOpen V := (isOpen_ball.preimage (dilateAt _ _).continuous).inter isOpen_ball
  have h0 : (v,0) ∈ S := ⟨hv,by simpa [V,dilateAt] using hy⟩
  have hS : UniqueDiffOn ℝ S := hK.prod hV.uniqueDiffOn
  let w (p : Q × ℝ²) : Inputs := (u p.1, ε • (y + scale y • p.2),
    (scale y)⁻¹ • y + p.2,r,l,a)
  have he (η : ℝ²) : scale y • ((scale y)⁻¹ • y + η) = y + scale y • η := by
    rw [smul_add,smul_smul,mul_inv_cancel₀ (scale_pos y).ne',one_smul]
  have hR : ‖y‖ < R := mem_ball_zero_iff.mp hy
  have hN (η : ℝ²) (hη : η ∈ V) : ‖ε • (y + scale y • η)‖ ≤ B := by
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    have h := mem_ball_zero_iff.mp hη.1
    change ‖y + scale y • η‖ < R at h
    linarith [mul_le_mul_of_nonneg_left h.le hε.le]
  have hεs : |ε * scale y| ≤ B := by
    rw [abs_of_nonneg (mul_nonneg hε.le (scale_pos y).le),scale,mul_add,mul_one]
    linarith [mul_le_mul_of_nonneg_left hR.le hε.le]
  have hY (η : ℝ²) (hη : η ∈ V) : ‖(scale y)⁻¹ • y + (1:ℝ) • η‖ ≤ B := by
    have H := norm_add_le ((scale y)⁻¹ • y) η
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos y).le),inv_mul_eq_div] at H
    have Hy : ‖y‖ / scale y ≤ 1 := (div_le_one (scale_pos y)).mpr (by unfold scale; linarith)
    rw [one_smul]
    exact H.trans (by linarith [Hy,mem_ball_zero_iff.mp hη.2])
  have hZ := normalAffineBound (k := k) hK hV (ε • y) (ε*scale y) B hεs (by
    intro η hη
    simpa only [smul_add,smul_smul] using hN η hη)
  have hY' := normalAffineBound (k := k) hK hV ((scale y)⁻¹ • y) 1 B (by rw [abs_one]; linarith) hY
  have hconst : JetBound k S (fun _ ↦ (r,l,a)) B := (JetBound.const _).mono (by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using And.intro hr (And.intro hl ha))
  have hW : JetBound k S w B :=
    (((projectedJet hK hV hu).pair (hZ.pair (hY'.pair hconst hS) hS) hS).congr
      (fun p _ ↦ by simp only [w,smul_add,smul_smul,one_smul])).mono (by simp)
  have hWT : MapsTo w S (modelCompact m B) := by
    intro p hp
    have H := hf p.1 hp.1 _ hp.2.1
    refine ⟨⟨hW.mapsTo_ball hp,ht p.1 hp.1⟩,?_⟩
    change 1/2 ≤ compactFactor m (w p)
    rw [show compactFactor m (w p) = factor (u p.1) (ε • (y+scale y • p.2))
      from compactFactor_eq (ht p.1 hp.1)]
    exact H
  have H := hJ hS hWT hW
  have hlocal : S =ᶠ[nhds (v,0)] domain K (ball 0 R) y :=
    prod_eventuallyEq hV inter_subset_left v h0.2
  change ‖iteratedFDerivWithin ℝ i (fun p : Q × ℝ² ↦
    F (u p.1,ε • (y + scale y • p.2),y + scale y • p.2,r,l,a)) (domain K (ball 0 R) y) (v,0)‖ ≤ _
  rw [← iteratedFDerivWithin_congr_set hlocal]
  have hfun : (fun p : Q × ℝ² ↦ F (u p.1,ε • (y+scale y • p.2),y+scale y • p.2,r,l,a)) =
      scale y ^ n • (F ∘ w) := by
    funext p
    have H := hg (w p) (scale y)
    rw [he] at H
    exact H
  rw [hfun,iteratedFDerivWithin_const_smul_apply ((H.smooth (v,0) h0).of_le (by simp))
    hS h0,norm_smul,Real.norm_of_nonneg (pow_nonneg (scale_pos y).le _),Real.rpow_natCast,mul_comm C]
  exact mul_le_mul_of_nonneg_left (H.bound i hi _ h0) (pow_nonneg (scale_pos y).le _)

end GPFilament.TubeOperator
