/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FinitePartIdentities
public import GPFilament.Curve.AreaBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The finite-part integral in arclength -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- The integrand of the finite-part field (`nonlocalfieldintro`) of a closed curve `c` of length `ℓ`, parametrised by arclength. -/
def arclengthIntegrand (ℓ : ℝ) (c : ℝ → ℝ³) (σ σ' : ℝ) : ℝ³ :=
  (‖c σ - c σ'‖ ^ 3)⁻¹ • (deriv c σ' ×ₑ (c σ - c σ')) - (2 * ⨅ q : ℤ, |σ - σ' + q * ℓ|)⁻¹ • (deriv c σ ×ₑ deriv (deriv c) σ)

private theorem periodDistance_add (ℓ x : ℝ) :
    (⨅ q : ℤ, |x - ℓ + q * ℓ|) = ⨅ q : ℤ, |x + q * ℓ| := by
  change sInf (range (fun q : ℤ ↦ |x - ℓ + q * ℓ|)) = sInf (range (fun q : ℤ ↦ |x + q * ℓ|))
  congr 1
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q - 1,?_⟩
    push_cast
    exact congrArg abs (by ring)
  · rintro ⟨q,rfl⟩
    refine ⟨q + 1,?_⟩
    push_cast
    exact congrArg abs (by ring)

private theorem periodDistance_half {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : |x| ≤ ℓ / 2) :
    (⨅ q : ℤ, |x + q * ℓ|) = |x| := by
  have hB : BddBelow (range (fun q : ℤ ↦ |x + q * ℓ|)) := by
    refine ⟨0,?_⟩
    rintro y ⟨q,rfl⟩
    exact abs_nonneg _
  refine le_antisymm (by simpa using ciInf_le hB (0 : ℤ)) (le_ciInf fun q ↦ ?_)
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq₁ : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hqℓ : ℓ ≤ |(q : ℝ) * ℓ| := by
    rw [abs_mul,abs_of_pos hℓ]
    exact le_mul_of_one_le_left hℓ.le hq₁
  have h := abs_sub (x + (q : ℝ) * ℓ) x
  rw [add_sub_cancel_left] at h
  linarith

private theorem arclengthIntegrand_periodic {ℓ : ℝ} {c : ℝ → ℝ³} (hc : Periodic c ℓ) (σ : ℝ) :
    Periodic (arclengthIntegrand ℓ c σ) ℓ := by
  intro u
  simp only [arclengthIntegrand,hc u,(Area.periodic_deriv hc) u,
    show σ - (u + ℓ) = σ - u - ℓ by ring,periodDistance_add]

set_option maxHeartbeats 650000 in
/-- F11: the finite part in the fixed parameter is the finite-part field of the paper after the change to arclength `σ = λ s`. -/
theorem finitePart_arclength {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³} (h : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    let lam := speed γ t
    let c := fun σ ↦ γ (σ / lam) t
    (∀ σ, ‖deriv c σ‖ = 1) ∧ Function.Periodic c (L * lam) ∧ IntervalIntegrable (arclengthIntegrand (L * lam) c (lam * s)) volume 0 (L * lam) ∧
      ∫ σ' in (0 : ℝ)..(L * lam), arclengthIntegrand (L * lam) c (lam * s) σ' = finitePart L γ s t := by
  intro lam c
  have hlam : 0 < lam := norm_pos_iff.mpr (h.embedded.deriv_ne_zero t ht 0)
  have hs : ContDiff ℝ ∞ (γ · t) := contDiff_slice h.embedded.smooth ht
  have hc' (σ : ℝ) : deriv c σ = lam⁻¹ • deriv (γ · t) (σ / lam) := by
    have H := ((hs.differentiable (by simp) (σ / lam)).hasDerivAt.scomp σ ((hasDerivAt_id' σ).div_const lam)).deriv
    change deriv c σ = _ at H
    simpa only [one_div] using H
  have hc'' (σ : ℝ) : deriv (deriv c) σ = (lam ^ 2)⁻¹ • deriv (deriv (γ · t)) (σ / lam) := by
    have hd := (hs.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).differentiable_deriv_two
    have H := (((hd (σ / lam)).hasDerivAt.scomp σ ((hasDerivAt_id' σ).div_const lam)).const_smul lam⁻¹).deriv
    change deriv (fun x ↦ lam⁻¹ • deriv (γ · t) (x / lam)) σ = _ at H
    rw [funext hc']
    simpa [smul_smul,pow_two,one_div,mul_inv] using H
  have hp : Periodic c (L * lam) := by
    intro σ
    change γ ((σ + L * lam) / lam) t = γ (σ / lam) t
    rw [add_div,mul_div_cancel_right₀ L hlam.ne']
    exact h.embedded.periodic t ht (σ / lam)
  refine ⟨fun σ ↦ ?_,hp,?_⟩
  · rw [hc',norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hlam.le),h.norm_deriv t ht]
    exact inv_mul_cancel₀ hlam.ne'
  let ℓ := L * lam
  let g := arclengthIntegrand ℓ c (lam * s)
  let f := finitePartIntegrand γ s t
  have hℓ : 0 < ℓ := mul_pos hL hlam
  have hgp : Periodic g ℓ := arclengthIntegrand_periodic hp _
  have hchange (r : ℝ) (hr : |r| ≤ L / 2) : g (lam * r + lam * s) = lam⁻¹ • f r := by
    have hσ : (lam * r + lam * s) / lam = s + r := by field_simp [hlam.ne']; ring
    have hsσ : (lam * s) / lam = s := mul_div_cancel_left₀ s hlam.ne'
    have hdist : |lam * s - (lam * r + lam * s)| = lam * |r| := by
      rw [show lam * s - (lam * r + lam * s) = -(lam * r) by ring,abs_neg,abs_mul,abs_of_pos hlam]
    have hhalf : |lam * s - (lam * r + lam * s)| ≤ ℓ / 2 := by
      rw [hdist]
      calc
        _ ≤ lam * (L / 2) := mul_le_mul_of_nonneg_left hr hlam.le
        _ = _ := by dsimp [ℓ]; ring
    have hi := periodDistance_half hℓ hhalf
    unfold g arclengthIntegrand f finitePartIntegrand
    rw [hi,hdist,hc',hc',hc'',hσ,hsσ]
    have hcs : c (lam * s) = γ s t := congrArg (· t) (congrArg γ hsσ)
    have hcr : c (lam * r + lam * s) = γ (s + r) t := congrArg (· t) (congrArg γ hσ)
    have hcross (a : ℝ) (x y : ℝ³) : Field.cross (a • x) y = a • Field.cross x y :=
      congrArg (fun F : ℝ³ →L[ℝ] ℝ³ ↦ F y) (Field.cross.map_smul a x)
    rw [hcs,hcr]
    simp only [← Field.cross_apply,unitTangent,curvature,
      show speed γ t = lam from rfl,hcross,
      smul_sub,smul_smul,mul_inv,mul_assoc,mul_left_comm,mul_comm]
  let u := lam * (-(L / 2)) + lam * s
  let v := lam * (L / 2) + lam * s
  have huv : v = u + ℓ := by dsimp [u,v,ℓ]; ring
  have hfi : IntervalIntegrable f volume (-(L / 2)) (L / 2) := (finitePartIntegrand_eq hL h ht s).2
  have hgi : IntervalIntegrable g volume u v := by
    have hI := (hfi.smul lam⁻¹).comp_mul_left (c := lam⁻¹)
    have hI' := hI.comp_sub_right (lam * s)
    have hleft : -(L / 2) / lam⁻¹ + lam * s = u := by simp [u,mul_comm]
    have hright : L / 2 / lam⁻¹ + lam * s = v := by simp [v,mul_comm]
    rw [hleft,hright] at hI'
    refine hI'.congr fun σ hσ' ↦ ?_
    have huv' : u ≤ v := by rw [huv]; linarith
    rw [uIoc_of_le huv'] at hσ'
    let r := lam⁻¹ * (σ - lam * s)
    have hr : |r| ≤ L / 2 := by
      rw [abs_le]
      change u < σ ∧ σ ≤ v at hσ'
      dsimp [u,v] at hσ'
      dsimp [r]
      rw [← div_eq_inv_mul,le_div_iff₀ hlam,div_le_iff₀ hlam]
      constructor <;> nlinarith [hσ'.1,hσ'.2]
    have hσ : lam * r + lam * s = σ := by dsimp [r]; rw [← mul_assoc,mul_inv_cancel₀ hlam.ne',one_mul]; ring
    change lam⁻¹ • f r = g σ
    simpa only [hσ] using (hchange r hr).symm
  refine ⟨hgp.intervalIntegrable hℓ.ne' (huv ▸ hgi) 0 ℓ,?_⟩
  change ∫ σ' in (0 : ℝ)..ℓ, g σ' = _
  rw [show (∫ σ' in (0 : ℝ)..ℓ, g σ') = ∫ σ' in u..v, g σ' by
    simpa only [zero_add,← huv] using hgp.intervalIntegral_add_eq 0 u]
  rw [← intervalIntegral.smul_integral_comp_mul_add (a := -(L / 2)) (b := L / 2) g lam (lam * s),
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by linarith : -(L / 2) ≤ L / 2)] at hr
  have hhalf : |r| ≤ L / 2 := abs_le.mpr hr
  change lam • g (lam * r + lam * s) = f r
  rw [hchange r hhalf,smul_smul,mul_inv_cancel₀ hlam.ne',one_smul]

end GPFilament
