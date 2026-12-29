/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepCoordinates
public import GPFilament.Approximation.WaveResidualChart

/-! # The physical residual on each slice of a tube family -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1200000 in
theorem family_normalized_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T c m ε R : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε)
    {k : ℕ} {K : Set P} (hK : UniqueDiffOn ℝ K) {M : ℕ → ℝ} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hf : IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    (hR : ε*R ≤ m^2/(4*(m^2+|M 2|))) {U : P → ℝ³ → ℝ → ℂ}
    (hU : ∀ p ∈ K, ContDiffOn ℝ ∞ (uncurry (U p)) (univ ×ˢ Icc 0 (c*T)))
    {κ Ξ : Family (ℝ × P)} (hκ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) κ)
    (hΞ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) Ξ)
    {op₀ : TubeCoefficients (ℝ × P)} (hop : IsCurveOperator ε c R T K γ e₁ e₂ op₀)
    (he : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
      U v.2.2 (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (c*v.2.1) =
        Complex.exp (κ v y)*innerFactor w (Ξ v) y)
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ ball 0 R) :
    gpResidual ε (c*T) (U v.2.2) (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (c*v.2.1) /
      Complex.exp (κ v y+logPart w (Ξ v) y) = stageResidual w op₀ (Icc 0 T ×ˢ K) κ Ξ v y := by
  let S := Icc 0 T ×ˢ K
  let X (v : ℝ × (ℝ × P)) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  let g (v : ℝ × (ℝ × P)) (y : ℝ²) := Complex.exp (κ v y)*innerFactor w (Ξ v) y
  have hG : Smooth S (ball 0 R) g := by
    have hW : Smooth S (ball 0 R) (vortexFamily w) :=
      (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
    unfold g innerFactor
    exact hκ.cexp.mul ((hW.add (cutPart_smooth hΞ)).mul (logFamily_smooth hw isOpen_ball hΞ).cexp)
  let s := v.1
  let τ := v.2.1
  let q := v.2.2
  let t := c*τ
  let γP (s t : ℝ) := γ s (t/c,q)
  let eP₁ (s t : ℝ) := e₁ s (t/c,q)
  let eP₂ (s t : ℝ) := e₂ s (t/c,q)
  let gP (s : ℝ) (y : ℝ²) (t : ℝ) := g (s,(t/c,q)) y
  have ht : t ∈ Icc 0 (c*T) := ⟨mul_nonneg hc.le hv.2.1.1,mul_le_mul_of_nonneg_left hv.2.1.2 hc.le⟩
  have hdiv : t/c = τ := by dsimp [t]; field_simp [hc.ne']
  have hhat : (τ,q) = v.2 := Prod.eta _
  obtain ⟨hΓ,hframe⟩ := physical_frame hm hc hf hv.2.2
  have hfac := factor_lower (a := c) hL hm ((uniqueDiffOn_Icc hT).prod hK) hf hv.2 s (ε • y) (by
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hε.le).trans hR)
  have hF := hf.framed v.2 hv.2
  have hspeed : speed γP t = lam v.2 := by
    change ‖deriv (γ · (t/c,q)) 0‖ = lam v.2
    rw [hdiv,hhat]
    exact hF.speed 0
  have hpos : 0 < tubeFactor (speed γP t) (γP · t) (eP₁ · t) (eP₂ · t) s (ε • y) := by
    rw [hspeed]
    change 0 < tubeFactor (lam v.2) (γ · (t/c,q)) (e₁ · (t/c,q)) (e₂ · (t/c,q)) s (ε • y)
    rw [hdiv,hhat]
    apply (mul_pos_iff_of_pos_left hF.pos).mp
    change 0 < metricAt (lam v.2) ε (γ · v.2) (e₁ · v.2) (e₂ · v.2) s y
    rw [metric_sample (a := c) (K := S) hF]
    exact mul_pos hF.pos ((by norm_num : (0:ℝ) < 1/2).trans_le hfac)
  have hs : ContDiff ℝ ∞ (U q · t) := spatial_slice (hU q hv.2.2) ht
  have he' : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 (c*T)] ((s,y),t),
      U q (tubePoint (γP · p.2) (eP₁ · p.2) (eP₂ · p.2) p.1.1 (ε • p.1.2)) p.2 =
        gP p.1.1 p.1.2 p.2 := by
    have Hopen : IsOpen {p : (ℝ × ℝ²) × ℝ | p.1.2 ∈ ball (0:ℝ²) R} :=
      isOpen_ball.preimage (continuous_snd.comp continuous_fst)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Hopen.mem_nhds hy),self_mem_nhdsWithin] with p hp hpt
    have hpτ : p.2/c ∈ Icc 0 T := ⟨div_nonneg hpt.2.1 hc.le,
      (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hpt.2.2)⟩
    have H := he (p.1.1,(p.2/c,q)) ⟨mem_univ _,hpτ,hv.2.2⟩ p.1.2 hp
    change U q (tubePoint (γP · p.2) (eP₁ · p.2) (eP₂ · p.2) p.1.1 (ε • p.1.2))
      (c*(p.2/c)) = gP p.1.1 p.1.2 p.2 at H
    rwa [show c*(p.2/c) = p.2 by field_simp [hc.ne']] at H
  have hPhys := gpResidual_tube hL (mul_pos hc hT) hε hΓ hframe ht hpos
    (hs.contDiffAt.of_le (by simp)) ((hU q hv.2.2).differentiableOn (by simp) _ ⟨mem_univ _,ht⟩) he'
  have heX : tubePoint (γP · t) (eP₁ · t) (eP₂ · t) s (ε • y) = X v y := by
    dsimp only [γP,eP₁,eP₂,X]
    rw [hdiv,hhat]
  rw [heX] at hPhys
  have hOp : tubeResidual ε (c*T) γP eP₁ eP₂ gP s y t =
      op₀.apply S g v y + (1 - ‖g v y‖^2 : ℝ)*g v y := by
    simpa only [hhat,show (s,v.2)=v from Prod.eta _] using hop g hG s τ hv.2.1 q hv.2.2 y hy
  exact congrArg (fun z : ℂ ↦ z / Complex.exp (κ v y+logPart w (Ξ v) y)) (hPhys.trans hOp)

end GPFilament.TubeStep
