/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualLocal
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.CycleGeometry

/-! # Slow physical jets of the first approximation in the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel TransferSymbol StageResidual CurveStep ModulationTime MotionTaylor _root_.GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slow_tube_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ {ε R T B : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
      {lam : ℝ → ℝ} {f : ℝ³ → ℝ → E} {u : (ℝ × ℝ) × ℝ² → E},
      0 < ε → ε ≤ 1 → 0 < T → ε * R ≤ d →
      IsTubeFamily L (n+2) M m₀ (Icc 0 T) lam γ e₁ e₂ →
      ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T) →
      JetBound n ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R) u B →
      (∀ s t, t ∈ Icc 0 T → ∀ y ∈ ball 0 R,
        f (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)) t = u ((s,t),y)) →
      ∀ x t, t ∈ Icc 0 T → (∃ s, ‖x - γ s t‖ < ε * R) → ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k (uncurry f) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ C * B / ε^k := by
  let M' (k : ℕ) := max (M k) (orderBound M (k+1))
  obtain ⟨d,hd,D,hGeom⟩ := tube_geometry hL hm₀ M'
  obtain ⟨r,hr,hRad⟩ := TubeCutoff.uniform_radius (P := ℝ) hL hm₀ M
  refine ⟨min d r,lt_min hd hr,?_⟩
  intro n
  obtain ⟨A,hA,V,hV,hGeom⟩ := hGeom n
  obtain ⟨C,hC,hTransfer⟩ := tube_transfer (E := ℝ³) (F := E) n (D := D) hA hV
  refine ⟨C,hC,?_⟩
  intro ε R T B γ e₁ e₂ lam f u hε hε₁ hT hd' hTube hf hu he x t ht hx k hk
  let K := Icc 0 T
  have hK := uniqueDiffOn_Icc hT
  have hR : 0 < ε * R := by
    obtain ⟨s,hs⟩ := hx
    exact (norm_nonneg _).trans_lt hs
  have hTube' : IsTubeFamily L (n+1) M' m₀ K lam γ e₁ e₂ :=
    ⟨hTube.framed,hTube.periodic,hTube.chord,
      finite_family_mono hTube.curve (by omega) (fun _ _ ↦ le_max_left _ _),
      finite_family_mono hTube.fst (by omega) (fun _ _ ↦ le_max_left _ _),
      finite_family_mono hTube.snd (by omega) (fun _ _ ↦ le_max_left _ _)⟩
  have hRate {g : ℝ → ℝ → ℝ³} (hg : IsBoundedFamily (n+2) M K g) :
      IsBoundedFamily n M' K (physicalRate T 1 g) := by
    have H (j : ℕ) (hj : j ≤ n) :=
      family_rate hT (family_orderBound (finite_family_mono hg (by omega : j+1 ≤ n+2)
        (fun _ _ ↦ le_rfl)))
    apply family_congr (f := fun s ↦ derivWithin (g s) (Icc 0 T))
    · exact ⟨(H n le_rfl).smooth,fun j hj p hp ↦
        ((H j hj).bound j le_rfl p hp).trans (le_max_right (M j) (orderBound M (j+1)))⟩
    · intro p _
      change physicalRate T 1 g p.1 p.2 = derivWithin (g p.1) (Icc 0 T) p.2
      simp only [physicalRate,inv_one,one_smul]
  obtain ⟨hX,hJ,hRateX,hInv⟩ := hGeom (hd'.trans (min_le_left _ _)) hT zero_lt_one
    hTube' (hRate hTube.curve) (hRate hTube.fst) (hRate hTube.snd)
  have hRadial := hRad (by omega : 2 ≤ n+2) hK hTube t ht (ε * R)
    ⟨hR,hd'.trans (min_le_right _ _)⟩
  obtain ⟨s,z,hz,hxz⟩ := covered_by_tube hL (hTube.framed t ht) (hTube.periodic t ht).1 hRadial hx
  let X := tubeMap γ e₁ e₂
  have hXZ : X ((s,z),t) = x := hxz
  have h₁ : ε ≤ 2 * (1:ℝ) := by linarith
  have hF : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 (1*T)) := by
    simpa only [one_mul] using hf
  have H := hTransfer (c := 1) (X := X) (a₀ := (s,z)) hε hε₁ zero_lt_one h₁ hT ht hz
    hX hJ hRateX hInv hu hF (fun q hq ↦ by
      have hy : ε⁻¹ • q.1.2 ∈ ball (0:ℝ²) R := by
        rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
          ← div_eq_inv_mul,div_lt_iff₀ hε]
        simpa only [mul_comm] using mem_ball_zero_iff.mp hq.1.2
      have hh := he q.1.1 q.2 hq.2 _ hy
      rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul] at hh
      simpa only [one_mul,uncurry_def,X,tubeMap] using hh) k hk
  simpa only [one_mul,hXZ] using H

end GPFilament.FirstApproximation
