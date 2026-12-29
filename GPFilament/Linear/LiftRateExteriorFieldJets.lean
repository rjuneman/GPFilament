/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialCoefficients
public import GPFilament.Linear.StaticLiftFieldJets
import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.TerminalTubeTimeOps

/-! # Scaled spatial bounds for the dephased exterior field and its first time derivative -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open StaticLift LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem mixed_le_dilated_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Q → E} {D : Set ℝ²} (hD : IsOpen D) {s : ℝ} {y : ℝ²} (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) {d A : ℝ} (hd : 0 < d) {m i k : ℕ} (hm : k+i ≤ m)
    (hJ : StaticLift.JetAt m (f ∘ dilatedChart d y) (s,0) A) :
    d^i*‖iteratedDeriv k (fun u ↦ iteratedFDeriv ℝ i (fun v ↦ f (u,v)) y) s‖ ≤ A := by
  have H := PhaseKernel.scaled_mixed_bound uniqueDiffOn_univ hD (mem_univ s) hy hf k i hd
  rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at H
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ((PhaseKernel.dilateAt d y : ℝ² → ℝ²) ⁻¹' D)) :=
    isOpen_univ.prod (hD.preimage (PhaseKernel.dilateAt d y).continuous)
  have hU₀ : (s,(0:ℝ²)) ∈ (univ : Set ℝ) ×ˢ ((PhaseKernel.dilateAt d y : ℝ² → ℝ²) ⁻¹' D) := by
    refine ⟨mem_univ _,?_⟩
    change y+d • (0:ℝ²) ∈ D
    simpa only [smul_zero,add_zero] using hy
  rw [iteratedFDerivWithin_of_isOpen _ hU hU₀] at H
  exact H.trans (hJ.bound (k+i) hm)

theorem exterior_dephased_mixed_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R → ∀ i k q, i+k ≤ 2 → q ≤ 1 →
        (1+‖y‖)^i*‖tubeJet B.T B.v i k q s y t‖ ≤ C := by
  obtain ⟨D,hD,hDB⟩ := vortex_scaled_jet hw
  let k₀ := max 0 K
  let L := 32*(k₀*(4*(P.factorial:ℝ)*Real.exp 1)+4)
  let M := 32*(k₀*(4*(P.factorial:ℝ)*Real.exp 1)+6)
  have hL : 0 ≤ L := by unfold L k₀; positivity
  have hM : 0 ≤ M := by unfold M k₀; positivity
  obtain ⟨A,hA,hAB⟩ := FieldJet.exp_bound L hL
  let C := 4*D*A+4*(4*D*A)*M
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he₁ s y hr hy i k q hik hq
  let d := 1+‖y‖
  let S := Icc 0 B.T
  let U := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  let F (p : Q) := B.v p.1 p.2 t
  let G (p : Q) := μ p.1 p.2 t
  let m (p : Q) := derivWithin (μ p.1 p.2) S t
  let W (p : Q) := GLSolvability.vortex w p.2
  let R (p : Q) := W p*Complex.exp (G p)
  let a : ℝ² := 0
  have he := H.scales.2.2.2.1
  have hK := zero_le_one.trans (gram_background_K H)
  have hk₀ : k₀ = K := max_eq_right hK
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hd₀ : 0 < d := by unfold d; positivity
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyR := (mem_ball_zero_iff.mp hy).le
  have hY := (gram_scaled_radius H hd hyR).2
  have hyU : y ∈ U := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],hY⟩
  have ha : ‖a‖ ≤ 1 := by simp [a]
  have hJ : StaticLift.FieldJet G s y a L := by
    obtain ⟨h₀,h₁⟩ := modulus_scaled_jet H hd he₁ s hr hyR a ha
    refine ⟨?_,?_⟩
    · convert h₀ using 1
      unfold L k₀; ring
    · convert h₁ using 1
      unfold L k₀; ring
  have hW := (hDB s y a ha).1
  have hR : JetAt 2 (R ∘ dilatedChart d y) (s,0) (4*D*A) := by
    have h := StaticLift.FieldJet.mul_jets hW (hAB hJ).field
    rw [show (2:ℝ)^2 = 4 by norm_num] at h
    exact h
  have hf (p : Q) (hp : p ∈ (univ : Set ℝ) ×ˢ U) (r : ℝ) (hr : r ∈ S) :
      B.v p.1 p.2 r = W p*Complex.exp (μ p.1 p.2 r) :=
    (H.tubeField r hr p.1 p.2 (mem_ball_zero_iff.mpr hp.2.2)).2 hp.2.1
  have hD₁ : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hP : (s,y) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _,hyU⟩
  have hE : F =ᶠ[𝓝 (s,y)] R := Filter.Eventually.mono (hD₁.mem_nhds hP) (fun p hp ↦ hf p hp t ht)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ U) := H.tubeSmooth.2.1.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨⟨hp.1,mem_ball_zero_iff.mpr hp.2.2⟩,ht⟩)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
  · rw [tubeJet_zero_time]
    have h := hR.congr_nhds (eventuallyEq_dilated hE (d := d))
    exact (mixed_le_dilated_jet hU hyU hF hd₀ (by omega : k+i ≤ 2) h).trans
      (le_add_of_nonneg_right (by positivity))
  · have hJm := (exterior_modulus_rate_scaled_jet H hd he₁ s hr hyR a ha).1
    have hJm' : JetAt 2 (m ∘ dilatedChart d y) (s,0) M := by
      refine hJm.mono le_rfl ?_
      have h := mul_le_of_le_one_right hM he₁
      have heq : 4*(8*(max 0 K*(4*(P.factorial:ℝ)*Real.exp 1)+6)*B.ε) = M*B.ε := by unfold M k₀; ring
      rwa [heq]
    have hRATE : ContDiffOn ℝ ∞ (fun p : Q ↦ derivWithin (B.v p.1 p.2) S t) (univ ×ˢ U) := by
      have hsm := LiftBackground.tube_time_jet_smooth hT isOpen_ball H.tubeSmooth.2.1
      exact hsm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun p hp ↦ ⟨⟨hp.1,mem_ball_zero_iff.mpr hp.2.2⟩,ht⟩)
    have hEq (p : Q) (hp : p ∈ (univ : Set ℝ) ×ˢ U) :
        derivWithin (B.v p.1 p.2) S t = R p*m p := by
      have hpμ : ContDiffOn ℝ ∞ (μ p.1 p.2) S := H.tubeSmooth.2.2.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun r hr ↦ ⟨hp,hr⟩)
      have hv := (((hpμ.differentiableOn (by simp) t ht).hasDerivWithinAt).cexp.const_mul (W p)).congr
        (hf p hp) (hf p hp t ht)
      have hh := hv.derivWithin (uniqueDiffOn_Icc hT t ht)
      simpa only [R,m,G,mul_assoc] using hh
    have hnear : (fun p : Q ↦ derivWithin (B.v p.1 p.2) S t) =ᶠ[𝓝 (s,y)] fun p ↦ R p*m p :=
      Filter.Eventually.mono (hD₁.mem_nhds hP) (fun p hp ↦ hEq p hp)
    have h := (StaticLift.FieldJet.mul_jets hR hJm').congr_nhds (eventuallyEq_dilated hnear (d := d))
    have hh := mixed_le_dilated_jet hU hyU hRATE hd₀ (by omega : k+i ≤ 2) h
    have heq := TerminalTube.time_spatial_jet (f := fun p z ↦ B.v p.1 z p.2) (s := s)
      hT ht isOpen_ball (LiftBackground.tube_reorder H.tubeSmooth.2.1) (mem_ball_zero_iff.mpr hY) i k
    unfold tubeJet
    rw [iteratedDerivWithin_one,heq]
    refine hh.trans ?_
    unfold C
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact le_add_of_nonneg_left (by positivity)

end GPFilament.LiftRate

end
