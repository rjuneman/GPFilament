/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CutSource
public import GPFilament.Approximation.Transfer
import GPFilament.Approximation.Calculus
import GPFilament.Approximation.CalculusRules
public import GPFilament.Approximation.TransferSourceTime
import GPFilament.Approximation.TransferSymbol

/-! # Cutoff symbol bounds and the zero germ in the tube -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.CutSourceTube

open SymbolCalculus PhaseKernel TransferSymbol TransferSource

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem cutoff_symbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (N : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen D →
      IsSymbol N B 0 K D (fun _ y ↦ 1 - matchingCutoff 8 y) := by
  let f (y : ℝ²) := 1 - matchingCutoff 8 y
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (Matching.cutoff_smooth _)
  obtain ⟨B,hB,hJ⟩ := compact_model_bound (V := univ) (T := closedBall (0:ℝ²) 8)
    isOpen_univ (isCompact_closedBall _ _) (subset_univ _) hf.contDiffOn N
  obtain ⟨C,hC⟩ := IsSymbol.of_jets (Q := Q) (E := ℝ) (m := N) 0
  let A := max 1 (B * (9:ℝ)^N)
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  refine ⟨max 0 (C*A),le_max_left _ _,fun hK hD ↦
    (hC (B := A) hK hD hf.contDiffOn ?_).mono le_rfl (le_max_right _ _)⟩
  intro j hj y _
  by_cases hy : ‖y‖ ≤ 8
  · have H := hJ j hj y (mem_closedBall_zero_iff.mpr hy)
    rw [iteratedFDerivWithin_univ] at H
    refine H.trans ?_
    rw [zero_sub,Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) (show 1 + ‖y‖ ≤ 9 by linarith) j).trans
        (pow_le_pow_right₀ (by norm_num) hj)) hB).trans (le_max_right _ _)
  · have he : f =ᶠ[𝓝 y] fun _ ↦ 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (8:ℝ) < ‖y‖ from lt_of_not_ge hy)] with z hz
      have hz' : 15 / 16 * (8:ℝ) ≤ ‖z‖ := by
        change (8:ℝ) < ‖z‖ at hz
        linarith
      simp [f,Matching.cutoff_zero (by norm_num : (0:ℝ)<8) hz']
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simpa [norm_iteratedFDeriv_zero] using (show 1 ≤ A from le_max_left _ _)
    | succ j =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      exact mul_nonneg hA (Real.rpow_nonneg (by positivity) _)

theorem symbol_congr {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {N : ℕ} {B p : ℝ} {S : Set Q} {D : Set ℝ²} {f g : Q → ℝ² → ℝ}
    (hf : IsSymbol N B p S D f) (he : ∀ v ∈ S, ∀ y ∈ D, g v y = f v y) :
    IsSymbol N B p S D g := by
  refine ⟨hf.smooth.congr (fun z hz ↦ he z.1 hz.1 z.2 hz.2),fun v hv y hy n hn ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ n (uncurry g ∘ rescale y) (domain S D y) (v,0)‖ ≤ _
  have hEq : EqOn (uncurry g ∘ rescale y) (uncurry f ∘ rescale y) (domain S D y) :=
    fun z hz ↦ he z.1 hz.1 _ hz.2
  rw [iteratedFDerivWithin_congr hEq (center_mem hv hy)]
  exact symbol_bound hf hv hy hn

theorem core_neighborhood {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ε R : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε → ε * R ≤ d →
    IsTubeFamily L 3 M m K lam γ e₁ e₂ →
    ∀ (s : ℝ) {v : P}, v ∈ K → ∀ {y : ℝ²}, ‖y‖ < R → ‖y‖ < 7 →
      ∀ᶠ z in 𝓝[(univ : Set ℝ³) ×ˢ K] (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y),v),
      ∃ (s' : ℝ) (y' : ℝ²), z.2 ∈ K ∧ ‖y'‖ < R ∧ ‖y'‖ < 7 ∧
        tubePoint (γ · z.2) (e₁ · z.2) (e₂ · z.2) s' (ε • y') = z.1 := by
  obtain ⟨d,hd,hd₁,D,hD⟩ := tube_deriv_invertible (P := P) hL hm M
  obtain ⟨B,hB,hJ⟩ := tubeMap_jet (P := P) 3 M hd₁
  obtain ⟨_,_,hI⟩ := local_inverse_jet (H := ℝ × ℝ²) (X := ℝ³) (P := P) 0 (D := D) hB
  refine ⟨d,hd,?_⟩
  intro ε R K lam γ e₁ e₂ hK hKu hε hερ hf s v hv y hyR hy
  let a := (s,ε • y)
  let x := forward (tubeMap γ e₁ e₂) (a,v)
  have ha : a ∈ tubeDomain d := by
    refine ⟨mem_univ _,?_⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left hyR hε).trans_le hερ
  obtain ⟨V,hV,hx,I,hi,hmap,hs,hr,_⟩ := hI (isOpen_univ.prod isOpen_ball)
    (convex_univ.prod (convex_ball _ _)) hK hKu ha hv
    ((hJ hKu hf).of_le_order (by omega)) (hD (by omega) hKu hf)
  let Y (z : ℝ³ × P) := ε⁻¹ • (I z).1.2
  have hyx : Y x = y := by
    simp [Y,x,hi,a,smul_smul,hε.ne']
  have hcont : ContinuousWithinAt Y (V ∩ univ ×ˢ K) x :=
    ((hs.continuousOn x ⟨hx,mem_univ _,hv⟩).fst.snd.const_smul ε⁻¹)
  have hnear : ∀ᶠ z in 𝓝[V ∩ univ ×ˢ K] x, ‖Y z‖ < min R 7 :=
    hcont.norm.tendsto (Iio_mem_nhds (by rw [hyx]; exact lt_min hyR hy))
  change ∀ᶠ z in 𝓝[(univ : Set ℝ³) ×ˢ K] x, _
  rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx))]
  filter_upwards [hnear,self_mem_nhdsWithin] with z hz hzV
  have hrz := hr z hzV
  have hp := congrArg Prod.snd hrz
  have hxz := congrArg Prod.fst hrz
  have hY : ε • Y z = (I z).1.2 := by simp [Y,smul_smul,hε.ne']
  refine ⟨(I z).1.1,Y z,hzV.2.2,hz.trans_le (min_le_left _ _),
    hz.trans_le (min_le_right _ _),?_⟩
  rw [hY,← hp]
  exact hxz

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem rate_slice {T : ℝ} {K : Set P} {H : ℝ³ → ℝ × P → ℝ}
    {z : ℝ³ × (ℝ × P)} (hz : z ∈ physicalSet T K)
    (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K))
    (hH : DifferentiableWithinAt ℝ (uncurry H) (physicalSet T K) z) :
    fderivWithin ℝ (H z.1) (Icc 0 T ×ˢ K) z.2 (1,0) = materialTime T K H z := by
  have hm : MapsTo (fun u ↦ (z.1,u)) (Icc 0 T ×ˢ K) (physicalSet T K) :=
    fun u hu ↦ ⟨mem_univ _,hu⟩
  have hd := hH.hasFDerivWithinAt.comp z.2
    (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt hm
  exact congrArg (fun A : (ℝ × P) →L[ℝ] ℝ ↦ A (1,0))
    (hd.fderivWithin (hK _ hz.2))

theorem zero_germ {ε c T : ℝ} {K : Set P} {χ : P → ℝ³ → ℝ → ℝ}
    {U : P → ℝ³ → ℝ → ℂ} {z : ℝ³ × (ℝ × P)}
    (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T)
    (hK : UniqueDiffOn ℝ (Icc 0 T ×ˢ K))
    (he : ∀ᶠ q in 𝓝[physicalSet T K] z, χ q.2.2 q.1 (c*q.2.1) = 1) :
    let H : ℝ³ → ℝ × P → ℝ :=
      physical c (fun p x t ↦ (cutResidual ε (c*T) (χ p) (U p) x t).im)
    (uncurry H =ᶠ[𝓝[physicalSet T K] z] fun _ ↦ 0) ∧
    ((fun q : ℝ³ × (ℝ × P) ↦ fderivWithin ℝ (H q.1) (Icc 0 T ×ˢ K) q.2 (1,0))
      =ᶠ[𝓝[physicalSet T K] z] fun _ ↦ 0) ∧
    ((fun q : ℝ³ × (ℝ × P) ↦ cutSource ε (c*T) (χ q.2.2) (U q.2.2) q.1 (c*q.2.1))
      =ᶠ[𝓝[physicalSet T K] z] fun _ ↦ 0) := by
  intro H
  have hzero : uncurry H =ᶠ[𝓝[physicalSet T K] z] fun _ ↦ 0 := by
    filter_upwards [he] with q hq
    simp [H,uncurry,cutResidual,hq]
  have hw : ∀ᶠ q in 𝓝[physicalSet T K] z, uncurry H =ᶠ[𝓝[physicalSet T K] q] fun _ ↦ 0 :=
    eventually_eventually_nhdsWithin.mpr hzero
  have hD (q : ℝ³ × (ℝ × P)) (hq : q ∈ physicalSet T K)
      (hg : uncurry H =ᶠ[𝓝[physicalSet T K] q] fun _ ↦ 0) :
      DifferentiableWithinAt ℝ (uncurry H) (physicalSet T K) q ∧
      materialTime T K H q = 0 := by
    refine ⟨(contDiffWithinAt_const.congr_of_eventuallyEq hg (hg.self_of_nhdsWithin hq)
      : ContDiffWithinAt ℝ ∞ (uncurry H) (physicalSet T K) q).differentiableWithinAt (by simp),?_⟩
    simp [materialTime,hg.fderivWithin_eq_of_mem hq]
  refine ⟨hzero,?_,?_⟩
  · filter_upwards [hw,self_mem_nhdsWithin] with q hq hqm
    rw [rate_slice hqm hK (hD q hqm hq).1,(hD q hqm hq).2]
  · filter_upwards [hw,self_mem_nhdsWithin,he] with q hq hqm hχ
    have hm : MapsTo (fun x : ℝ³ ↦ (x,q.2)) univ (physicalSet T K) :=
      fun x _ ↦ ⟨mem_univ _,hqm.2⟩
    have hcont : ContinuousWithinAt (fun x : ℝ³ ↦ (x,q.2)) univ q.1 :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have ht := hcont.tendsto_nhdsWithin hm
    rw [nhdsWithin_univ] at ht
    have hs : (fun x ↦ H x q.2) =ᶠ[𝓝 q.1] fun _ ↦ 0 := hq.comp_tendsto ht
    have hg : gradient (fun x ↦ H x q.2) q.1 = 0 :=
      (congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ ℝ³).symm L)
        (hs.fderiv_eq (𝕜 := ℝ))).trans (gradient_const _ _)
    have htime := physicalTime_eq (H := fun p x t ↦ (cutResidual ε (c*T) (χ p) (U p) x t).im)
      hc hT hε hqm (hD q hqm hq).1
    change cutSource ε (c*T) (χ q.2.2) (U q.2.2) q.1 (c*q.2.1) = 0
    simp only [cutSource]
    rw [htime,show materialTime T K (physical c
      (fun p x t ↦ (cutResidual ε (c*T) (χ p) (U p) x t).im)) q = 0 from (hD q hqm hq).2]
    change _ + ⟪_, gradient (fun x ↦ H x q.2) q.1⟫_ℝ - _ = _
    simp [hg,cutResidual,hχ]

end GPFilament.CutSourceTube

end
