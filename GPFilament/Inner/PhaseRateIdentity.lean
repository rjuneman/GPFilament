/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhase
import GPFilament.Phase.SolidAnglePhase

/-! # Differentiating the relative phase in the parameters -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.PhaseRate

open PhaseKernel SolidAngle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem scaled_periodic {L a : ℝ} {K : Set Q} {γ : ℝ → Q → ℝ³}
    (hper : ∀ v ∈ K, Periodic (γ · v) L) {v : Q} (hv : v ∈ K) (w : Q) :
    Periodic (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) K v w) L := by
  intro s
  have he : EqOn (γ (s+L)) (γ s) K := fun u hu ↦ hper u hu s
  change a⁻¹ • fderivWithin ℝ (γ (s+L)) K v w = a⁻¹ • fderivWithin ℝ (γ s) K v w
  rw [fderivWithin_congr' he hv]

set_option maxHeartbeats 600000 in
theorem rate_identity {L ρ a : ℝ} (hL : 0 < L) {K : Set Q} (hc : Convex ℝ K)
    (hu : UniqueDiffOn ℝ K) {γ e₁ e₂ : ℝ → Q → ℝ³} {Φ : ℝ → Q → ℝ² → ℝ}
    {β : ℝ → Q → ℝ} (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β)
    (hsm : ContDiffOn ℝ ∞ (fun p : (ℝ × Q) × ℝ² ↦ Φ p.1.1 p.1.2 p.2)
      ((univ ×ˢ K) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}))
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (univ ×ˢ K))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (univ ×ˢ K))
    (hper : ∀ v ∈ K, Periodic (γ · v) L)
    (s : ℝ) {v : Q} (hv : v ∈ K) {z : ℝ²} (hz : 0 < ‖z‖) (hzρ : ‖z‖ < ρ)
    (hsep : ∀ t, tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ t v) (w : Q) :
    let V (f : ℝ → Q → ℝ³) (s : ℝ) := a⁻¹ • fderivWithin ℝ (f s) K v w
    let x := tubePoint (γ · v) (e₁ · v) (e₂ · v) s z
    a⁻¹ * fderivWithin ℝ (Φ s · z) K v w =
      loopPhaseRate L (γ · v) (V γ) x +
      ⟪loopBiotSavart L (γ · v) x, V γ s + z 0 • V e₁ s + z 1 • V e₂ s⟫_ℝ := by
  intro V x
  let q (u : Q) := tubePoint (γ · u) (e₁ · u) (e₂ · u) s z
  let J (u : Q) := ((s,u),z)
  let A (f : ℝ → Q → ℝ³) := fderivWithin ℝ (f s) K v
  let B := A γ + z 0 • A e₁ + z 1 • A e₂
  have slice {f : ℝ → Q → ℝ³} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) :
      HasFDerivWithinAt (f s) (A f) K v :=
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hu ↦ ⟨mem_univ _,hu⟩) v hv).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hq : HasFDerivWithinAt q B K v :=
    ((slice hγ).add ((slice h₁).const_smul (z 0))).add ((slice h₂).const_smul (z 1))
  let p (u : Q) := (q u,u)
  let E := B.prod (ContinuousLinearMap.id ℝ Q)
  have hp : HasFDerivWithinAt p E K v := hq.prodMk (ContinuousLinearMap.id ℝ Q).hasFDerivWithinAt
  have he : p v ∈ curveExterior K γ := ⟨hv,hsep⟩
  have hleft := phase_affine_deriv hL hc hu hγ hper he hp (fun _ hx ↦ hx)
  have hleft' := DFunLike.congr_fun (hleft.fderivWithin (hu _ hv)) (a⁻¹ • w)
  rw [ContinuousLinearMap.comp_apply,(solid_angle_phase hL hc hu hγ hper).2 _ he |>.2] at hleft'
  have hJ : ContDiff ℝ ∞ J := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hφ : DifferentiableWithinAt ℝ (Φ s · z) K v :=
    ((hsm.comp hJ.contDiffOn (fun u hu ↦ ⟨⟨mem_univ _,hu⟩,hz,hzρ⟩)) v hv).differentiableWithinAt (by simp)
  let b := ((z 0 : ℂ) + (z 1 : ℂ)*Complex.I)/(‖z‖ : ℂ)
  have hright := (((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt v
    hφ.hasFDerivWithinAt).const_mul Complex.I).cexp).const_mul b
  have hright' := DFunLike.congr_fun (hright.fderivWithin (hu _ hv)) (a⁻¹ • w)
  have heq : EqOn (fun u ↦ loopPhase L (γ · u) (q u))
      (fun u ↦ b * Complex.exp (Complex.I * (Φ s u z : ℂ))) K :=
    fun u huv ↦ hΦ.phase u huv s z hz hzρ
  rw [fderivWithin_congr' heq hv] at hleft'
  change fderivWithin ℝ (fun y ↦ b * Complex.exp (Complex.I * (Φ s y z : ℂ))) K v (a⁻¹ • w) =
    b * (Complex.exp (Complex.I * (Φ s v z : ℂ)) *
    (Complex.I * (fderivWithin ℝ (Φ s · z) K v (a⁻¹ • w) : ℂ))) at hright'
  have hrw : fderivWithin ℝ (Φ s · z) K v (a⁻¹ • w) =
      a⁻¹ * fderivWithin ℝ (Φ s · z) K v w := map_smul _ _ _
  rw [hrw] at hright'
  rw [hright'] at hleft'
  let u := loopPhase L (γ · v) x
  have hu₀ : u ≠ 0 := by
    have H := (solid_angle_phase hL hc hu hγ hper).2 _ he |>.1
    change ‖u‖ = 1 at H
    exact norm_ne_zero_iff.mp (by rw [H]; norm_num)
  have hE₁ : (E (a⁻¹ • w)).1 = V γ s + z 0 • V e₁ s + z 1 • V e₂ s := by
    change B (a⁻¹ • w) = _
    simp [B,A,V,smul_smul,mul_comm]
  have hE₂ : (E (a⁻¹ • w)).2 = a⁻¹ • w := rfl
  change _ = Complex.I * ((⟪loopBiotSavart L (γ · v) x,(E (a⁻¹ • w)).1⟫_ℝ +
    loopPhaseRate L (γ · v) (fun s ↦ fderivWithin ℝ (γ s) K v (E (a⁻¹ • w)).2) x : ℝ) : ℂ) * u at hleft'
  rw [hE₁,hE₂] at hleft'
  have hP : b * Complex.exp (Complex.I * (Φ s v z : ℂ)) = u := (heq hv).symm
  have hV : (fun t ↦ fderivWithin ℝ (γ t) K v (a⁻¹ • w)) = V γ := by
    funext t
    exact map_smul _ _ _
  rw [hV] at hleft'
  have hrightForm :
      b * (Complex.exp (Complex.I * (Φ s v z : ℂ)) *
        (Complex.I * ((a⁻¹ * fderivWithin ℝ (Φ s · z) K v w : ℝ) : ℂ))) =
      Complex.I * ((a⁻¹ * fderivWithin ℝ (Φ s · z) K v w : ℝ) : ℂ) * u := by
    rw [← hP]
    ring
  rw [hrightForm] at hleft'
  have hh := mul_right_cancel₀ hu₀ hleft'
  exact (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hh)).trans (add_comm _ _)

end GPFilament.PhaseRate

end
