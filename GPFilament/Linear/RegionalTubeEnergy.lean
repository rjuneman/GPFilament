/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalDisc

/-! # The transverse and longitudinal energies on tubes and shells -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior Moving PhaseForm DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def inEnergy (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ :=
  B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, splitEnergy w B.R (B.reduced t w h s)

def outDensity (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ‖V B t x‖^2 * (‖fderiv ℝ (ψ B t h) x‖^2 + ‖V B t x‖^2 * (ψ B t h x).im^2)

def outEnergy (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) : ℝ :=
  ∫ x in {x | B.R ≤ B.dist t x}, outDensity B t h x

theorem transverseEnergy_eq (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) :
    B.transverseEnergy t w h = inEnergy B t w h + outEnergy B t h := rfl

theorem inEnergy_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) :
    0 ≤ inEnergy B t w h :=
  mul_nonneg (inv_nonneg.mpr (scales H).2.1.le)
    (intervalIntegral.integral_nonneg H.scales.1.le (fun s _ ↦
      DiscPhase.splitEnergy_nonneg w (B.reduced t w h s) (scales H).2.2.2.1.le))

theorem outDensity_nonneg (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) :
    0 ≤ outDensity B t h x := by unfold outDensity; positivity

theorem outEnergy_nonneg (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) :
    0 ≤ outEnergy B t h := integral_nonneg (outDensity_nonneg B t h)

theorem transverseEnergy_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) :
    0 ≤ B.transverseEnergy t w h :=
  add_nonneg (inEnergy_nonneg H h) (outEnergy_nonneg B t h)

theorem norm_le_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℝ³) (A : ℝ³ →L[ℝ] E) :
    ‖A‖ ≤ ∑ j, ‖A (b j)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro x
  have he : x = ∑ j, (b.repr x j) • b j := (b.sum_repr x).symm
  have hrepr (j : ι) : ‖b.repr x j‖ ≤ ‖x‖ := (PiLp.norm_apply_le (b.repr x) j).trans_eq (b.repr.norm_map x)
  calc
    ‖A x‖ = ‖∑ j, (b.repr x j) • A (b j)‖ := by
      conv_lhs => rw [he,map_sum]
      simp only [map_smul]
    _ ≤ ∑ j, ‖(b.repr x j) • A (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A (b j)‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hrepr j) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

theorem norm_sq_le_frame (H : IsStaticBackground w K B t) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (A : ℝ³ →L[ℝ] E) :
    ‖A‖^2 ≤ 3*(‖A (B.tangent t s)‖^2 + (‖A (B.e₁ s t)‖^2 + ‖A (B.e₂ s t)‖^2)) := by
  have h := norm_le_frame (H.tube.framed.basis s) A
  simp only [H.tube.framed.basis_coe,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  change ‖A‖ ≤ ‖A (B.tangent t s)‖ + ‖A (B.e₁ s t)‖ + ‖A (B.e₂ s t)‖ at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hsq.trans ?_
  nlinarith [sq_nonneg (‖A (B.tangent t s)‖ - ‖A (B.e₁ s t)‖),
    sq_nonneg (‖A (B.tangent t s)‖ - ‖A (B.e₂ s t)‖),
    sq_nonneg (‖A (B.e₁ s t)‖ - ‖A (B.e₂ s t)‖)]

theorem quotientL2 (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖B.V x t‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    let S := {x | B.r₁ ≤ B.dist t x}
    IntegrableOn (fun x ↦ ‖ψ B t h x‖^2) S ∧
      IntegrableOn (fun x ↦ ‖fderiv ℝ (ψ B t h) x‖^2) S := by
  let S := {x | B.r₁ ≤ B.dist t x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  have hVC := slab_coefficient (S := S) H.scales.2.2.1 H.data.field (time_mem H)
  have hI := ((Coefficient.const Complex.I).mul hVC).inv ha (fun x hx ↦ by
    simpa only [norm_mul,Complex.norm_I,one_mul] using hV x hx)
  have hJ : JetEnvelope S 2 (ψ B t h) :=
    ((sobolev_jet hh).weighted hI (.inr rfl)).congr (fun _ _ ↦ .of_forall fun x ↦ by
      change _ = quotient (V B t) h x
      rw [quotient,div_eq_mul_inv,mul_comm])
  obtain ⟨Q,hQ,hQ₀,hQb⟩ := hJ.envelope
  have hψ := ψ_smooth_off_core H hh.1 ha hV
  have hne (x : ℝ³) (hx : x ∈ S) : V B t x ≠ 0 :=
    norm_ne_zero_iff.mp (ha.trans_le (hV x hx)).ne'
  let O := {x | V B t x ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (slice_smooth H).continuous continuous_const
  have hOS : S ⊆ O := hne
  have hp : ContDiffOn ℝ ∞ (ψ B t h) O := by
    have H₀ : ContDiff ℝ ∞ (fun x ↦ Complex.I * V B t x) := contDiff_const.mul (slice_smooth H)
    change ContDiffOn ℝ ∞ (fun x ↦ h x / (Complex.I * V B t x)) O
    simp only [div_eq_mul_inv]
    exact hh.1.contDiffOn.mul (H₀.contDiffOn.fun_inv (fun _ hx ↦ mul_ne_zero Complex.I_ne_zero hx))
  have hd := ((hp.fderiv_of_isOpen hO (by simp : (0:ℕ∞ω)+1 ≤ ∞)).continuousOn.mono hOS)
  refine ⟨hQ.integrableOn.mono' ((hψ.continuousOn.norm.pow 2).aestronglyMeasurable hS) ?_,
    (hQ.const_mul 9).integrableOn.mono' ((hd.norm.pow 2).aestronglyMeasurable hS) ?_⟩
  · filter_upwards [ae_restrict_mem hS] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hQb x hx).1
  · filter_upwards [ae_restrict_mem hS] with x hx
    let A := fderiv ℝ (ψ B t h) x
    have hA := norm_le_frame (EuclideanSpace.basisFun (Fin 3) ℝ) A
    simp only [EuclideanSpace.basisFun_apply,Fin.sum_univ_three] at hA
    have hb (i : Fin 3) : ‖A (e i)‖^2 ≤ Q x := (hQb x hx).2 i
    change ‖‖A‖^2‖ ≤ 9 * Q x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans ?_
    nlinarith [hb 0,hb 1,hb 2,sq_nonneg (‖A (e 0)‖ - ‖A (e 1)‖),
      sq_nonneg (‖A (e 0)‖ - ‖A (e 2)‖),sq_nonneg (‖A (e 1)‖ - ‖A (e 2)‖)]

theorem normal_grad_eq (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε ^ (3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) (hr : 2*B.r₁ < ‖y‖) (j : Fin 2) :
    fderiv ℝ (planarQuotient w (B.reduced t w h s)) y (EuclideanSpace.single j 1) =
      fderiv ℝ (ψ B t h) (B.point t s y) (if j = 0 then B.e₁ s t else B.e₂ s t) := by
  have he : planarQuotient w (B.reduced t w h s) =ᶠ[𝓝 y] ψ B t h ∘ B.point t s := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz hz'
    exact planarQuotient_eq H hw hε s hz' hz.le
  have hnv : B.V (B.point t s y) t ≠ 0 := by
    have h₀ := (modulus_bounds H hw hε s hy (by linarith [(scales H).2.2.1])).1
    rw [← norm_V_point H s hy] at h₀
    exact norm_ne_zero_iff.mp ((half_pos (hw.pos (by linarith [(scales H).2.2.1]))).trans_le h₀).ne'
  have hg := (smoothAt_quotient (slice_smooth H) hh hnv).differentiableAt (by simp)
  have hp := H.tube.framed.hasFDerivAt_tubePoint s y
  have hc : HasFDerivAt (B.point t s) _ y := hp.comp y (hasFDerivAt_prodMk_right s y)
  rw [he.fderiv_eq,fderiv_comp _ hg hc.differentiableAt,hc.fderiv]
  change fderiv ℝ (ψ B t h) (B.point t s y) (tubeLinear _ _ _ (0,EuclideanSpace.single j 1)) = _
  fin_cases j <;> simp [tubeLinear_apply,EuclideanSpace.single]

end GPFilament.Regional

end
