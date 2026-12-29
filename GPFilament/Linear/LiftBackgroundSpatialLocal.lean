/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundPhysical
public import GPFilament.Linear.LiftBackgroundTubeJets
import GPFilament.Phase.Quantitative
import GPFilament.Approximation.CalculusJets

/-! # Pointwise spatial transfer and positive dilations -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.LiftBackground

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem physical_transfer_at {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ} {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) → 0 < B.T →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T →
      ∀ {U : Set Q}, IsOpen U → U ⊆ GaugeField.tube (8*d) →
      ∀ {f : Q → E} {g : ℝ³ → E} {A : ℝ}, 0 < A → ContDiffOn ℝ ∞ f U →
      EqOn (g ∘ uncurry (GaugeField.point B t)) f U →
      (∀ p ∈ U, ContDiffAt ℝ ∞ g (GaugeField.point B t p.1 p.2)) →
      ∀ p ∈ U, (∀ n ≤ 2, ‖iteratedFDeriv ℝ n f p‖ ≤ A) →
      ∀ n ≤ 2, ‖iteratedFDeriv ℝ n g (GaugeField.point B t p.1 p.2)‖ ≤ C*A := by
  obtain ⟨C,hC,hTransfer⟩ := spatial_transfer hK hd (E := E)
  refine ⟨2*C,by positivity,?_⟩
  intro w P B μ hBd h hT t ht U hU hUV f g A hA hf heq hg p hp hP n hn
  have hN (i : ℕ) (hi : i ≤ 2) : ∀ᶠ q in 𝓝 p, ‖iteratedFDeriv ℝ i f q‖ ≤ 2*A := by
    have H := hf.continuousOn_iteratedFDerivWithin (m := i) (by simp) hU.uniqueDiffOn
    have hEq : EqOn (iteratedFDeriv ℝ i f) (iteratedFDerivWithin ℝ i f U) U := fun q hq ↦
      (iteratedFDerivWithin_of_isOpen _ hU hq).symm
    have H' := ((H.congr hEq).norm p hp).continuousAt (hU.mem_nhds hp)
    exact (H'.eventually_lt continuousAt_const ((hP i hi).trans_lt (by linarith))).mono
      (fun q hq ↦ hq.le)
  have he : ∀ᶠ q in 𝓝 p, q ∈ U ∧ ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f q‖ ≤ 2*A := by
    filter_upwards [hU.mem_nhds hp,hN 0 (by decide),hN 1 (by decide),hN 2 (by decide)]
      with q hq h₀ h₁ h₂
    exact ⟨hq,fun i hi ↦ by interval_cases i <;> assumption⟩
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp he
  have hBU : ball p r ⊆ U := fun q hq ↦ (hB hq).1
  have hF : JetBound 2 (ball p r) f (2*A) := by
    refine ⟨by positivity,hf.mono hBU,?_⟩
    intro i hi q hq
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hq]
    exact (hB hq).2 i hi
  exact (hTransfer hBd h hT ht isOpen_ball (hBU.trans hUV) hF (heq.mono hBU)
    (fun q hq ↦ hg q (hBU hq)) p (mem_ball_self hr) n hn).trans_eq (by ring)

theorem spatial_pair_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ} (hA : 0 ≤ A) {D : Set ℝ²} (hD : IsOpen D)
    {f : ℝ → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ D))
    (s : ℝ) {y : ℝ²} (hy : y ∈ D)
    (hMixed : ∀ i k, i+k ≤ 2 →
      ‖iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (f s) y) s‖ ≤ A)
    (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (uncurry f) (s,y)‖ ≤ 4*A := by
  have hs : s ∈ (univ : Set ℝ) := mem_univ s
  have hm : (s,y) ∈ (univ : Set ℝ) ×ˢ D := ⟨hs,hy⟩
  rw [← iteratedFDerivWithin_of_isOpen _ (isOpen_univ.prod hD) hm]
  have H := joint_jet_bound uniqueDiffOn_univ hD hf hs hy n hA (fun j i hji a b ↦ by
    rw [mixed_eval uniqueDiffOn_univ hD hf hs hy a b]
    have H : ‖iteratedFDerivWithin ℝ j (fun s ↦ iteratedFDeriv ℝ i (f s) y) univ s‖ ≤ A := by
      rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hMixed i j (by omega)
    exact ContinuousMultilinearMap.le_of_opNorm_le (ContinuousMultilinearMap.le_of_opNorm_le H a) b)
  exact H.trans (mul_le_mul_of_nonneg_right (by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hA)

theorem spatial_dilate_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ} (ha : 0 ≤ a)
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f (a • x)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z ↦ f (a • z)) x‖ =
      a ^ n * ‖iteratedFDeriv ℝ n f (a • x)‖ := by
  have hfn : ContDiffWithinAt ℝ ∞ f univ (a • x) := hf.contDiffWithinAt
  obtain ⟨U,hU,hx,hFU⟩ := hfn.contDiffOn' (m := n) (by simp) (by simp)
  have hF : ContDiffOn ℝ n f U := by simpa using hFU
  let A : E →ᴬ[ℝ] E := (a • ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  have hV : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have hXm : x ∈ A ⁻¹' U := hx
  change ‖iteratedFDeriv ℝ n (f ∘ A) x‖ = _
  rw [← iteratedFDerivWithin_of_isOpen _ hV hXm,affine_iterated A hU.uniqueDiffOn hV.uniqueDiffOn
    (mapsTo_preimage _ _) hXm hF,iteratedFDerivWithin_of_isOpen _ hU (show A x ∈ U from hx)]
  have he : (iteratedFDeriv ℝ n f (A x)).compContinuousLinearMap (fun _ ↦ A.contLinear) =
      a ^ n • iteratedFDeriv ℝ n f (A x) := by
    ext v
    change iteratedFDeriv ℝ n f (A x) (fun i ↦ a • v i) = a ^ n • iteratedFDeriv ℝ n f (A x) v
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (iteratedFDeriv ℝ n f (A x)).map_smul_univ (fun _ ↦ a) v
  rw [he,norm_smul,Real.norm_of_nonneg (pow_nonneg ha _)]
  rfl

end GPFilament.LiftBackground
