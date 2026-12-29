/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.KernelJets

/-! # Smooth coefficient maps of the finite-dimensional kernel jets -/

@[expose] public section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem smoothOn_pairComponents {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x y : E → ℝ} (hx : ContDiffOn ℝ ∞ x U) (hy : ContDiffOn ℝ ∞ y U) :
    ContDiffOn ℝ ∞ (fun u => (!₂[x u, y u] : ℝ²)) U := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy

private theorem smoothOn_readComponents {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {e₁ e₂ v : E → ℝ³} (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun u => readComponents (e₁ u) (e₂ u) (v u)) U :=
  smoothOn_pairComponents (hv.inner ℝ h₁) (hv.inner ℝ h₂)

private theorem smoothOn_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {e₁ e₂ : E → ℝ³} {v : E → ℝ²} (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun u => columns (e₁ u) (e₂ u) (v u)) U := by
  rw [show (fun u => columns (e₁ u) (e₂ u) (v u)) = fun u => (v u) 0 • e₁ u + (v u) 1 • e₂ u by rfl]
  exact (((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hv).smul h₁).add
    (((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hv).smul h₂)

private theorem smoothOn_rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {θ : E → ℝ} {v : E → ℝ²} (hθ : ContDiffOn ℝ ∞ θ U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun u => rotate (θ u) (v u)) U := by
  simp only [rotate_apply]
  fun_prop

section Kernel

variable {n : ℕ}

local notation "U" => kernelJetDomain n

private theorem smoothOn_invSpeed : ContDiffOn ℝ ∞ (fun u : KernelJet n => (u.2.2.1)⁻¹) U :=
  (by fun_prop : ContDiff ℝ ∞ (fun u : KernelJet n => u.2.2.1)).contDiffOn.inv (fun u hu => hu.1.ne')

private theorem smoothOn_pointTangent {f : KernelJet n → CurvePointJet n} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun u => pointTangent (u.2.2.1) (f u)) U := by
  have hr : ContDiffOn ℝ ∞ (fun u => (f u).1 0) U := by fun_prop
  exact smoothOn_invSpeed.smul hr

private theorem smoothOn_pointFrameSecond {f : KernelJet n → CurvePointJet n} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun u => pointFrameSecond (u.2.2.1) (f u)) U :=
  (Field.cross.contDiff.comp_contDiffOn (smoothOn_pointTangent hf)).clm_apply hf.snd

private theorem smoothOn_pointCurvature {f : KernelJet n → CurvePointJet n} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun u => pointCurvature (u.2.2.1) (f u)) U := by
  have hsc : ContDiffOn ℝ ∞ (fun u : KernelJet n => (u.2.2.1 ^ 2)⁻¹) U := by
    simpa only [inv_pow] using (smoothOn_invSpeed (n := n)).pow 2
  have hΓ₂ : ContDiffOn ℝ ∞ (fun u => (f u).1 1) U := by fun_prop
  exact hsc.smul (smoothOn_readComponents hf.snd (smoothOn_pointFrameSecond hf) hΓ₂)

private theorem smoothOn_frameBase {v : KernelJet n → ℝ²} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun u => (kernelJetData u).frameBase (v u)) U := by
  have hf : ContDiffOn ℝ ∞ (fun u : KernelJet n => u.1.1) U := by fun_prop
  exact smoothOn_columns hf.snd (smoothOn_pointFrameSecond hf) hv

private theorem smoothOn_frameShift {v : KernelJet n → ℝ²} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun u => (kernelJetData u).frameShift (v u)) U := by
  have hf : ContDiffOn ℝ ∞ (fun u : KernelJet n => u.1.2) U := by fun_prop
  have ha : ContDiffOn ℝ ∞ (fun u : KernelJet n => -(u.2.2.2.1) * u.2.2.2.2) U := by fun_prop
  exact smoothOn_columns hf.snd (smoothOn_pointFrameSecond hf) (smoothOn_rotate ha hv)

private theorem smoothOn_projectBase {v : KernelJet n → ℝ³} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun u => (kernelJetData u).projectBase (v u)) U := by
  have hf : ContDiffOn ℝ ∞ (fun u : KernelJet n => u.1.1) U := by fun_prop
  exact smoothOn_readComponents hf.snd (smoothOn_pointFrameSecond hf) hv

private theorem smoothOn_inversePower (j : ℕ) : ContDiffOn ℝ ∞ (fun u : KernelJet n => inversePower (kernelJetData u) j) U := by
  have hQ : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).chord) U := smoothOn_invSpeed.smul (by fun_prop)
  have hne (u : KernelJet n) (hu : u ∈ U) : (kernelJetData u).chord ≠ 0 := smul_ne_zero (inv_ne_zero hu.1.ne') hu.2
  exact ((hQ.norm ℝ hne).pow j).inv (fun u hu => pow_ne_zero _ (norm_ne_zero_iff.mpr (hne u hu)))

/-- The first coefficient with its explicit factor of the parameter offset removed. -/
def kernelA (v : ℝ²) (u : KernelJet n) : ℝ² :=
  (-u.2.2.1 * inversePower (kernelJetData u) 3) • (kernelJetData u).projectBase (Field.cross ((kernelJetData u).frameShift v) ((kernelJetData u).chord))

theorem kernelA_smooth (v : ℝ²) : ContDiffOn ℝ ∞ (kernelA v : KernelJet n → ℝ²) U := by
  have hQ : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).chord) U := smoothOn_invSpeed.smul (by fun_prop)
  have hs : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).frameShift v) U := smoothOn_frameShift contDiffOn_const
  have hg : ContDiffOn ℝ ∞ (fun u : KernelJet n => -u.2.2.1 * inversePower (kernelJetData u) 3) U :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun u : KernelJet n => -u.2.2.1) U).mul (smoothOn_inversePower 3)
  exact hg.smul (smoothOn_projectBase ((Field.cross.contDiff.comp_contDiffOn hs).clm_apply hQ))

theorem kernelA_mul (v : ℝ²) (u : KernelJet n) : u.2.2.2.2 • kernelA v u = coeffA (kernelJetData u) v := by
  simp only [kernelA, coeffA, kernelJetData, smul_smul]
  congr 1
  ring

theorem kernelMiddle_smooth (v : ℝ²) :
    ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffB (kernelJetData u) v) U ∧
    ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffC (kernelJetData u) v) U ∧
    ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffD (kernelJetData u)) U ∧
    ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffE (kernelJetData u)) U ∧
    ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffF (kernelJetData u)) U := by
  have hQ : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).chord) U := smoothOn_invSpeed.smul (by fun_prop)
  have hB : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).tangentBase) U := smoothOn_pointTangent (by fun_prop)
  have hT : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).tangentShift) U := smoothOn_pointTangent (by fun_prop)
  have hZ : ContDiffOn ℝ ∞ (fun u : KernelJet n => crossChord (kernelJetData u)) U :=
    smoothOn_projectBase ((Field.cross.contDiff.comp_contDiffOn hT).clm_apply hQ)
  have hs : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).frameShift v) U := smoothOn_frameShift contDiffOn_const
  have hb : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).frameBase v) U := smoothOn_frameBase contDiffOn_const
  have hk : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).curvatureShift) U :=
    smoothOn_rotate (by fun_prop) (smoothOn_pointCurvature (by fun_prop))
  have hK := smoothOn_frameShift hk
  have h₃ := smoothOn_inversePower (n := n) 3
  have h₅ := smoothOn_inversePower (n := n) 5
  have ho : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).offset) U := by
    change ContDiffOn ℝ ∞ (fun u => u.2.2.1 * u.2.2.2.2) U
    fun_prop
  have radial {v : KernelJet n → ℝ³} (hv : ContDiffOn ℝ ∞ v U) :
      ContDiffOn ℝ ∞ (fun u => (3 * ⟪(kernelJetData u).chord, v u⟫_ℝ * inversePower (kernelJetData u) 5) • crossChord (kernelJetData u)) U :=
    (((contDiffOn_const.mul (hQ.inner ℝ hv)).mul h₅).smul hZ)
  have crossP {v w : KernelJet n → ℝ³} (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) :
      ContDiffOn ℝ ∞ (fun u => (kernelJetData u).projectBase (Field.cross (v u) (w u))) U :=
    smoothOn_projectBase ((Field.cross.contDiff.comp_contDiffOn hv).clm_apply hw)
  exact ⟨(h₃.neg.smul (crossP hT hs)).add (radial hs),
    (h₃.smul (crossP hT hb)).sub (radial hb), ((ho.neg.mul h₃).smul (crossP hK hQ)).add (radial hT),
    (h₃.smul (crossP hT hB)).sub (radial hB), (ho.mul h₃).smul hZ⟩

/-- The first coefficient, divided by its explicit offset factor, as a linear map. -/
def kernelALinear (u : KernelJet n) : ℝ² →L[ℝ] ℝ² :=
  let d := kernelJetData u
  (-u.2.2.1 * inversePower d 3) • d.projectBase.comp ((Field.cross.flip d.chord).comp d.frameShift)

theorem kernelALinear_apply (u : KernelJet n) (v : ℝ²) : kernelALinear u v = kernelA v u := rfl

theorem kernelALinear_smooth : ContDiffOn ℝ ∞ (@kernelALinear n) U :=
  contDiffOn_clm_apply.mpr fun v => kernelA_smooth v

theorem kernelALinear_mul (u : KernelJet n) :
    u.2.2.2.2 • kernelALinear u = coeffALinear (kernelJetData u) := by
  ext v : 1
  exact kernelA_mul v u

theorem kernelBLinear_smooth : ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffBLinear (kernelJetData u)) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  simp_rw [coeffBLinear_apply]
  exact (kernelMiddle_smooth v).1

def coeffCLinear (d : Data) : ℝ² →L[ℝ] ℝ² :=
  inversePower d 3 • d.projectBase.comp ((Field.cross d.tangentShift).comp d.frameBase) -
    (3 * inversePower d 5) • ((innerSL ℝ d.chord).smulRight (crossChord d)).comp d.frameBase

theorem coeffCLinear_apply (d : Data) (u : ℝ²) : coeffCLinear d u = coeffC d u := by
  change _ - (3 * inversePower d 5) • (⟪d.chord, d.frameBase u⟫_ℝ • crossChord d) = _
  rw [coeffC, smul_smul]
  congr 2
  ring

theorem kernelCLinear_smooth : ContDiffOn ℝ ∞ (fun u : KernelJet n => coeffCLinear (kernelJetData u)) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  simp_rw [coeffCLinear_apply]
  exact (kernelMiddle_smooth v).2.1

theorem kernelCurvature_smooth : ContDiffOn ℝ ∞ (fun u : KernelJet n => (kernelJetData u).curvatureShift) U :=
  smoothOn_rotate (by fun_prop) (smoothOn_pointCurvature (by fun_prop))

end Kernel

end GPFilament.NormalKernel
