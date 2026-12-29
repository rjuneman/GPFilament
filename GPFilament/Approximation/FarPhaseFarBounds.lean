/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseDecay
public import GPFilament.Approximation.FarPhaseBiotBounds
public import GPFilament.Approximation.FarPhasePhaseBounds

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem phase_far_bounds {L B : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T A ε r ρ' : ℝ} {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ},
      0 < T → 0 ≤ ε → A ≤ 1 → 4*B < r → 2*ρ' < r →
      CurveJets (n+1) T γ (B-1) (ε*(B-1)) → CurveJets (n+1) T g A (ε*A) →
      (∀ x, ∀ t ∈ Icc 0 T, ρ' ≤ ‖x‖ → ζ x t = 1) →
      let Φ : ℝ³ → ℝ → ℝ := fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x
      let S : Set (ℝ³ × ℝ) := ((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) ×ˢ Icc 0 T
      (∀ j : Fin 3, Bounds n S (uncurry fun x t ↦ fderiv ℝ (Φ · t) x (EuclideanSpace.single j 1))
        (fun _ ↦ C*A*(r^3)⁻¹)) ∧
      Bounds n S (uncurry fun x ↦ derivWithin (Φ x) (Icc 0 T)) (fun _ ↦ C*(ε*A)*(r^2)⁻¹) := by
  obtain ⟨C,hC,h⟩ := phaseModel_tail_bounds hL hB (n+1) shiftedKernel_smooth
    (uniform_shifted_jets B (by linarith) (n+1) (A := max (5/4) B) (by positivity))
  refine ⟨3*C,by positivity,?_⟩
  intro T A ε r ρ' γ g ζ hT hε hA hr hρ' hγ hg hζ Φ S
  have hr₀ : 0 < r := by linarith
  have hr₁ : 1 ≤ r := by linarith
  have hμ : |r⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hr₀)]; exact inv_le_one_of_one_le₀ hr₁
  have hμ' : r⁻¹ ∈ Icc 0 ((4*B)⁻¹) :=
    ⟨inv_nonneg.mpr hr₀.le,inv_anti₀ (by linarith) hr.le⟩
  let f (z : ℝ³) (t : ℝ) := phaseModel L (fun x c ↦ shiftedKernel (x,r⁻¹,c)) γ g (z,t)
  have H := h hT hε hA hμ' hγ hg
  have hF : EqOn (uncurry Φ) (fun z : ℝ³ × ℝ ↦ (r^2)⁻¹ * f (r⁻¹ • z.1) z.2) S := by
    intro z hz
    have hc₁ : ContDiff ℝ ∞ (γ · z.2) := contDiffOn_univ.mp
      (hγ.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    have hc₂ : ContDiff ℝ ∞ (g · z.2) := contDiffOn_univ.mp
      (hg.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    have hfar := norm_lower_of_scaledAnnulus hr₀ hz.1
    change ζ z.1 z.2 * phaseIncrement L (γ · z.2) (g · z.2) z.1 = _
    rw [hζ z.1 z.2 hz.2 (by linarith),one_mul]
    exact phaseModel_shifted hr₀ z hc₁ hc₂
  constructor
  · intro j
    let v : ℝ³ := EuclideanSpace.single j 1
    have hv : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.1 _
    have H' := local_rescaled_space_bounds hT hμ scaledAnnulus_open (f := f) H.value hF v
    exact H'.mono (fun _ _ ↦ by
      rw [hv,abs_of_pos (inv_pos.mpr hr₀),abs_of_pos (inv_pos.mpr (pow_pos hr₀ _)),mul_one]
      have hp : (r^2)⁻¹ * r⁻¹ = (r^3)⁻¹ := by field_simp [hr₀.ne']
      have hA₀ := hg.position.nonneg
      calc
        _ = C*A*(r^3)⁻¹ := by rw [← mul_assoc,hp]; ring
        _ ≤ _ := by gcongr; linarith)
  · have H' := (local_rescaled_time_bounds hT hμ scaledAnnulus_open (f := f) H hF).1
    exact (H'.of_le_order (Nat.le_succ _)).mono (fun _ _ ↦ by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr₀ _))]
      ring_nf
      rfl)

set_option maxHeartbeats 1000000 in
theorem biot_cutoff_far {L B : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T r ρ' : ℝ} {γ : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ},
      0 < T → 4*B < r → 2*ρ' < r →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
      (∀ x, ∀ t ∈ Icc 0 T, ρ' ≤ ‖x‖ → ζ x t = 1) →
      Bounds n (((fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus) ×ˢ Icc 0 T)
        (uncurry fun x t ↦ ζ x t • loopBiotSavart L (γ · t) x) (fun _ ↦ C*(r^3)⁻¹) := by
  obtain ⟨C,hC,h⟩ := biotModel_tail_bounds hL (by linarith : 1 ≤ B) n
  refine ⟨C,hC,?_⟩
  intro T r ρ' γ ζ hT hr hρ' hγ hp hζ
  have hr₀ : 0 < r := by linarith
  have hr₁ : 1 ≤ r := by linarith
  have hμ : |r⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hr₀)]; exact inv_le_one_of_one_le₀ hr₁
  have hμ' : r⁻¹ ∈ Icc 0 ((4*B)⁻¹) :=
    ⟨inv_nonneg.mpr hr₀.le,inv_anti₀ (by linarith) hr.le⟩
  let W := (fun x : ℝ³ ↦ r⁻¹ • x) ⁻¹' scaledAnnulus
  have hW : IsOpen W := scaledAnnulus_open.preimage
    ((continuous_const (y := r⁻¹)).smul continuous_id)
  have hS := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have H := (((h hT hμ' hγ).rescale hT hμ scaledAnnulus_open).const_smul hS (r^3)⁻¹).congr
    (g := uncurry fun x t ↦ ζ x t • loopBiotSavart L (γ · t) x) (fun z hz ↦ by
      have hc : ContDiff ℝ ∞ (γ · z.2) := contDiffOn_univ.mp
        (hγ.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ hx ↦ ⟨hx,hz.2⟩))
      have ht s (_hs : s ∈ Icc 0 L) : ‖r⁻¹ • γ s z.2‖ < ‖r⁻¹ • z.1‖ := by
        have hz' : r⁻¹ • z.1 ∈ scaledAnnulus := hz.1
        have hγ₀ : ‖γ s z.2‖ ≤ B :=
          curve_value_bound hγ s hz.2
        have hμB : r⁻¹*B ≤ (1/4:ℝ) := by
          calc
            _ ≤ (4*B)⁻¹*B := mul_le_mul_of_nonneg_right hμ'.2 (by linarith)
            _ = _ := by field_simp [show B ≠ 0 by linarith]
        rw [norm_smul,Real.norm_of_nonneg hμ'.1]
        exact ((mul_le_mul_of_nonneg_left hγ₀ hμ'.1).trans hμB).trans_lt
          ((by norm_num : (1/4:ℝ) ≤ 3/4).trans_lt hz'.1)
      have hfar := norm_lower_of_scaledAnnulus hr₀ hz.1
      change ζ z.1 z.2 • loopBiotSavart L (γ · z.2) z.1 = _
      rw [hζ z.1 z.2 hz.2 (by linarith),one_smul,bs_exterior hL hr₀ hc (hp z.2 hz.2) ht]
      rfl)
  exact H.mono (fun _ _ ↦ by rw [abs_of_pos (inv_pos.mpr (pow_pos hr₀ _)),mul_comm])

end GPFilament.FarPhase
