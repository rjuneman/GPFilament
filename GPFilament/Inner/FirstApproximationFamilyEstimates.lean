/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationFamilyAssembly
import GPFilament.Approximation.FarSourceFamilyTerms

/-! # Wave, residual, and exterior estimates for the dressed family -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve
open ProfileUpdate FarSource CurveStep TubeComparison FirstApproximationFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem outer_factor_bound {V : Set P} {ε T c B Q : ℝ} {a b : P → Field} {j : ℕ}
    (hc : 0 < c) (hBQ : 2*B ≤ Q)
    (ha : OnJets V j a (HasSlabBound (T/c) j (ε^2*B)))
    (hb : OnJets V j b (HasSlabBound (T/c) j (ε^2*B))) :
    ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T →
      ‖Complex.I * ((FarResidual.rescale c (a p) x t : ℝ) : ℂ) - FarResidual.rescale c (b p) x t‖ ≤ ε^2*Q := by
  intro p hp x t ht
  have ht' : t/c ∈ Icc 0 (T/c) :=
    ⟨div_nonneg ht.1 hc.le,div_le_div_of_nonneg_right ht.2 hc.le⟩
  have ha' := (FarSourceFamily.onJets_value ha hp).2 0 (Nat.zero_le _) x (t/c) ht'
  have hb' := (FarSourceFamily.onJets_value hb hp).2 0 (Nat.zero_le _) x (t/c) ht'
  rw [norm_iteratedFDerivWithin_zero] at ha' hb'
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  refine (add_le_add ha' hb').trans ?_
  rw [show ε^2*B + ε^2*B = ε^2*(2*B) by ring]
  exact mul_le_mul_of_nonneg_left hBQ (sq_nonneg _)

theorem dressed_mixed {V : Set P} {ε T c Q D H : ℝ} {m : ℕ}
    {W : P → ℝ³ → ℝ → ℂ} (ho : IsOpen V) (hε : 0 < ε) (hT : 0 < T) (hc : 0 < c)
    (hQ : 1 ≤ Q) (hcQ : c/ε ≤ Q) (hDH : D*Q^(5+m) ≤ H)
    (hRes : PhysicalJet V ε T (2*m) (fun z ↦ gpResidual ε T (W z.2.2) z.1 z.2.1)
      (ε^2*(D*Q^5))) :
    ∀ q ≤ m, ∀ p ∈ V, ∀ v : Fin q → P, (∀ l, ‖v l‖ ≤ 1) → ∀ i j : ℕ, i+j ≤ m → ∀ x τ,
      τ ∈ Icc 0 (T/c) →
      ‖iteratedFDeriv ℝ j (fun x' ↦ iteratedDerivWithin i (fun τ' ↦
        iteratedFDerivWithin ℝ q (fun p' ↦ gpResidual ε T (W p') x' (c*τ')) V p v)
        (Icc 0 (T/c)) τ) x‖ ≤ ε^2*H/ε^j := by
  intro q hq p hp v hv i j hij x τ hτ
  refine (physical_mixed ho hε hT hc hQ hcQ hRes q hq p hp v hv i j hij x τ hτ).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show Q^m*(ε^2*(D*Q^5)) = ε^2*(D*Q^(5+m)) by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_left hDH (sq_nonneg _)

theorem family_far_value {L ϱ D : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (hD : 2 ≤ D) :
    ∃ C ≥ 1, ∀ {ε T G S : ℝ} {V : Set P} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {ζ : P → Field} {U : P → ℝ³ → ℝ → ℂ} {n : ℕ},
      IsOpen V → 0 < ε → ε < 1 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      2*ε^2*(C*G) ≤ 1 → C*G^2 ≤ S → 3 ≤ n →
      JetBound n (uSet (Icc 0 T ×ˢ V)) (uncurry γ) D →
      (∀ v ∈ Icc 0 T ×ˢ V, Periodic (γ · v) L) →
      (∀ p ∈ V, ∃ A, ∀ t ∈ Icc 0 T, vectorArea L (γ · (t,p)) = A) →
      (∀ p ∈ V, IsWaveCutoff L T ϱ (fun s t ↦ γ s (t,p))
        (fun s t ↦ e₁ s (t,p)) (fun s t ↦ e₂ s (t,p)) (ζ p)) →
      (∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → (∀ s, 2/3*ϱ ≤ ‖x - γ s (t,p)‖) →
        U p x t = loopPhase L (γ · (t,p)) x) →
      let c := FarResidual.scale ε
      let h := fastFamilyAmplitude (2/3*ϱ) L T ε γ ζ
      let f := fastFamilySource (2/3*ϱ) L T ε γ ζ
      let a := fun p ↦ kirchhoff (f p)
      let b := fun p ↦ waveAmplitude ε (T/c) (h p) (f p)
      (∀ p ∈ V, Cubic (T/c) 0 (ε^2*G) (h p)) →
      IsSmoothSlabFamily V (T/c) f →
      (∀ p ∈ V, Weighted (T/c) 3 (ε^2*G) (fun x ↦ (Wave.bracket x)⁻¹) (a p)) →
      (∀ p ∈ V, Weighted (T/c) 2 (ε^2*G) (fun x ↦ (Wave.bracket x)⁻¹) (b p)) →
      ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → (∀ s, 5/4*ϱ ≤ ‖x - γ s (t,p)‖) →
        ‖gpResidual ε T (outerCorrection (U p) (FarResidual.rescale c (a p))
          (FarResidual.rescale c (b p))) x t‖ ≤ S*(ε^4/(1+‖x‖)^4+ε^5/(1+‖x‖)) := by
  obtain ⟨C,hC,hFar⟩ := far_value hL hϱ hD
  refine ⟨C,hC,?_⟩
  intro ε T G S V γ e₁ e₂ ζ U n ho hε hε₁ hT hG hl hGate hCS hn hγ hPer hArea hζ hU
    c h f a b hh hf ha hb p hp x t ht hx
  let AP := axialSlice p
  have hAPm : MapsTo AP (uSet (Icc 0 T)) (uSet (Icc 0 T ×ˢ V)) :=
    fun _ hz ↦ ⟨hz.1,hz.2,hp⟩
  have hγp : JetBound 3 (uSet (Icc 0 T)) (uncurry fun s t ↦ γ s (t,p)) D :=
    (hγ.of_le_order hn).affine AP
      (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn))
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hAPm (axialSlice_norm p)
  obtain ⟨A,hA⟩ := hArea p hp
  have hf' : FarSource.Smooth (T/c) (f p) := CycleFamily.slice_smooth_family hf hp
  have hResult := hFar (γ := fun s t ↦ γ s (t,p)) (e₁ := fun s t ↦ e₁ s (t,p))
    (e₂ := fun s t ↦ e₂ s (t,p)) (ζ := ζ p) (A := A) (u := U p) hε hε₁ hT hG hl hGate hγp
    (fun t ht ↦ hPer (t,p) ⟨ht,hp⟩) hA (hζ p hp) (hU p hp)
    (hh p hp) hf' (ha p hp) (hb p hp) x t ht hx
  exact hResult.trans (mul_le_mul_of_nonneg_right hCS (by positivity))

end GPFilament.FirstApproximationFamily
