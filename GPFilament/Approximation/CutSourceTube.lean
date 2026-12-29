/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CutSource
public import GPFilament.Approximation.Transfer
import GPFilament.Approximation.CutSourceTubeAux
import GPFilament.Approximation.CalculusRules
public import GPFilament.Approximation.TransferSourceTime
import GPFilament.Approximation.TransferSymbol
import GPFilament.Approximation.TubeOperatorIdentity
import GPFilament.Phase.IntegratedRest

/-! # Bounds for the cut source throughout the tube -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

open SymbolCalculus TransferSource CutSourceTube TubeOperator PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A7: the source of the wave and the imaginary part of the residual in the tube, with the cutoff at the core. The residual, divided by `i U`, has a real part of the size `B₁` and the order `a` and
an imaginary part of the size `B₂` and the order `b`. The derivatives are those in the point and in all parameters. The time is `t = c τ`, with `c = 1` for slow data. -/
theorem cut_source_tube {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ d > 0, ∀ (k : ℕ) (a b : ℝ), (k : ℝ) ≤ a → (k : ℝ) + 2 ≤ b → ∃ (k' p : ℕ) (C : ℝ), ∀ {ε c R T G B₁ B₂ : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ} {U : P → ℝ³ → ℝ → ℂ} {χ : P → ℝ³ → ℝ → ℝ}, c = 1 ∨ c = ε * |Real.log ε| / √2 → 0 < T → ε ≤ 1 / 2 → ε * R ≤ d → |Real.log ε| ≤ G →
      IsStageScale G ε R (Icc 0 T ×ˢ K) → IsTubeFamily L (k' + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k' M (Icc 0 T ×ˢ K) fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      let S : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)
      let E : ℝ × (ℝ × P) → ℝ² → ℂ := fun v y ↦ gpResidual ε (c * T) (U v.2.2) (X v y) (c * v.2.1) / (Complex.I * U v.2.2 (X v y) (c * v.2.1))
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, U v.2.2 (X v y) (c * v.2.1) = Complex.exp (κ v y) * innerFactor w (Ξ v) y ∧ χ v.2.2 (X v y) (c * v.2.1) = matchingCutoff 8 y) →
      IsSymbol k' B₁ a S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (E v y).re) → IsSymbol k' B₂ b S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (E v y).im) →
      let H : ℝ³ → ℝ × P → ℝ := fun x u ↦ (cutResidual ε (c * T) (χ u.2) (U u.2) x (c * u.1)).im
      let H' : ℝ³ → ℝ × P → ℝ := fun x u ↦ fderivWithin ℝ (H x) (Icc 0 T ×ˢ K) u (1, 0)
      let F : ℝ³ → ℝ × P → ℝ := fun x u ↦ cutSource ε (c * T) (χ u.2) (U u.2) x (c * u.1)
      ∀ v ∈ S, ∀ y ∈ Metric.ball (0 : ℝ²) R, let D : (ℝ³ → ℝ × P → ℝ) → ℕ → ℝ := fun f n ↦ ‖iteratedFDerivWithin ℝ n (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)‖
        (∀ f ∈ ({H, H', F} : Set (ℝ³ → ℝ × P → ℝ)), ContDiffWithinAt ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)) ∧
        ∀ n ≤ k, D H n ≤ C * G ^ p * (B₂ * ε ^ (-b)) ∧ D H' n ≤ C * G ^ p * (B₂ * ε ^ (-b)) ∧
          D F n ≤ C * G ^ p * (B₁ * ε ^ (-a - 2) + B₂ * ε ^ (-b) * (1 + |Real.log ε| / c)) := by
  obtain ⟨ds,hds,hsrc⟩ := source_transfer (P := P) hL hm M hw
  obtain ⟨dh,hdh,htrans⟩ := symbol_transfer (P := ℝ × P) (E := ℝ) hL hm M
  obtain ⟨dz,hdz,hcore⟩ := core_neighborhood (P := ℝ × P) hL hm M
  refine ⟨min ds (min dh dz),lt_min hds (lt_min hdh hdz),?_⟩
  intro k a b ha hb
  obtain ⟨j,p,Cf,hsrc⟩ := hsrc k a b ha hb
  obtain ⟨Ch,htrans⟩ := htrans (k+1) b (by push_cast; linarith)
  let N := max j (k+1)
  obtain ⟨A,hA,hcut⟩ := cutoff_symbol (Q := ℝ × (ℝ × P)) N
  obtain ⟨J,hJ⟩ := IsSymbol.bilinear (Q := ℝ × (ℝ × P)) (ContinuousLinearMap.mul ℝ ℝ) N
  let B := max 0 J * A
  let C := (max 0 Cf + max 0 Ch) * B
  have hB : 0 ≤ B := mul_nonneg (le_max_left _ _) hA
  have hC : 0 ≤ C := mul_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) hB
  refine ⟨N,p,C,?_⟩
  intro ε c R T G B₁ B₂ K lam γ e₁ e₂ κ Ξ U χ hc hT hε' hεR hLog hScale hTube hVel hBg X S E hU h₁ h₂ H H' F v hv y hy D
  let Kt := Icc 0 T ×ˢ K
  let W := physicalSet T K
  let z := (X v y,v.2)
  have hz : z ∈ W := ⟨mem_univ _,hv.2⟩
  have hε := hScale.scales.2.1
  have hG := hScale.scales.1
  have hc₀ := time_scale_pos hε hε' hc
  have hR := hScale.scales.2.2.2.1
  have hyR := mem_ball_zero_iff.mp hy
  let y₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) 6
  have hy₀ : y₀ ∈ annulus R := by
    have hnorm : ‖y₀‖ = 6 := by norm_num [y₀]
    exact ⟨by rw [hnorm]; norm_num,by rw [hnorm]; linarith⟩
  have nonneg {B₀ r : ℝ} {f : (ℝ × (ℝ × P)) → ℝ² → ℝ}
      (hf : IsSymbol N B₀ r S (annulus R) f) : 0 ≤ B₀ :=
    (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (scale_pos y₀) r)).mp
      (bound_nonneg hf hv hy₀)
  have hB₁ := nonneg h₁
  have hB₂ := nonneg h₂
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  by_cases hy₇ : ‖y‖ < 7
  · have hn := hcore hScale.convex hScale.unique hε
      (hεR.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (PhaseKernel.IsTubeFamily.of_le hTube (by omega)) v.1 hv.2 hyR hy₇
    have he : ∀ᶠ q in 𝓝[W] z, χ q.2.2 q.1 (c*q.2.1) = 1 := by
      filter_upwards [hn] with q hq
      obtain ⟨s',y',hqK,hy',hy'₇,hx⟩ := hq
      have hh := (hU (s',q.2) ⟨mem_univ _,hqK⟩ y' (mem_ball_zero_iff.mpr hy')).2
      change χ q.2.2 (tubePoint (γ · q.2) (e₁ · q.2) (e₂ · q.2) s' (ε • y')) _ = _ at hh
      rw [hx,Matching.cutoff_one (y := y') (by norm_num : (0:ℝ)<8) (by linarith)] at hh
      exact hh
    obtain ⟨hHz,hH'z,hFz⟩ := zero_germ (U := U) hε hc₀ hT hScale.unique he
    have hs (f : ℝ³ → ℝ × P → ℝ) (hf : uncurry f =ᶠ[𝓝[W] z] fun _ ↦ 0) :
        ContDiffWithinAt ℝ ∞ (uncurry f) W z ∧ ∀ n, D f n = 0 := by
      refine ⟨contDiffWithinAt_const.congr_of_eventuallyEq hf (hf.self_of_nhdsWithin hz),?_⟩
      intro n
      change ‖iteratedFDerivWithin ℝ n (uncurry f) W z‖ = 0
      rw [hf.iteratedFDerivWithin_eq (hf.self_of_nhdsWithin hz)]
      cases n with
      | zero => simp
      | succ n => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    obtain ⟨hHs,hHj⟩ := hs H hHz
    obtain ⟨hH's,hH'j⟩ := hs H' hH'z
    obtain ⟨hFs,hFj⟩ := hs F hFz
    refine ⟨?_,fun n _ ↦ ?_⟩
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro f (rfl | rfl | rfl)
      · exact hHs
      · exact hH's
      · exact hFs
    · rw [hHj,hH'j,hFj]
      exact ⟨by positivity,by positivity,by positivity⟩
  · have hy₅ : 5 < ‖y‖ := by linarith [le_of_not_gt hy₇]
    have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hScale.unique
    let H₁ (p : P) (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) (χ p) (U p) x t).re
    let H₂ (p : P) (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) (χ p) (U p) x t).im
    have cut {B₀ r : ℝ} {f : (ℝ × (ℝ × P)) → ℝ² → ℝ}
        (hf : IsSymbol N B₀ r S (annulus R) f) :
        IsSymbol N (B * B₀) r S (annulus R)
          (fun v y ↦ (1 - matchingCutoff 8 y) * f v y) := by
      have h := hJ hS (annulus_open R) (hcut hS (annulus_open R)) hf
      have hle : J*A*B₀ ≤ B*B₀ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) (nonneg hf)
      simpa only [zero_add,ContinuousLinearMap.mul_apply'] using h.mono le_rfl hle
    have h₁' : IsSymbol N (B*B₁) a S (annulus R) (fun v y ↦ H₁ v.2.2 (X v y) (c*v.2.1)) :=
      symbol_congr (cut h₁) (fun v hv y hy ↦ by
        simp [H₁,cutResidual,E,(hU v hv y (mem_ball_zero_iff.mpr hy.2)).2,Complex.mul_re])
    have h₂' : IsSymbol N (B*B₂) b S (annulus R) (fun v y ↦ H₂ v.2.2 (X v y) (c*v.2.1)) :=
      symbol_congr (cut h₂) (fun v hv y hy ↦ by
        simp [H₂,cutResidual,E,(hU v hv y (mem_ball_zero_iff.mpr hy.2)).2,Complex.mul_im])
    have hj : j ≤ N := le_max_left _ _
    have hk : k+1 ≤ N := le_max_right _ _
    have hBg' : IsSmallBackground w j G ε Kt R κ Ξ :=
      ⟨hBg.smooth,hBg.modulus.mono hj le_rfl,fun i ↦ (hBg.normal i).mono hj le_rfl,
        hBg.along.mono hj le_rfl,fun u hu ↦ (hBg.param u hu).mono hj le_rfl,
        ⟨hBg.correction.core.mono hj le_rfl,hBg.correction.phase.mono hj le_rfl,
          hBg.correction.amplitude.mono hj le_rfl⟩⟩
    obtain ⟨hFs,hFj⟩ := hsrc (H₁ := H₁) (H₂ := H₂) hc hT hε' (hεR.trans (min_le_left _ _)) hLog hScale
      (PhaseKernel.IsTubeFamily.of_le hTube (by omega)) (fun f hf ↦ ⟨(hVel f hf).smooth,
        fun n hn ↦ (hVel f hf).bound n (hn.trans hj)⟩) hBg'
      (fun v hv y hy ↦ (hU v hv y hy).1) (h₁'.mono hj le_rfl) (h₂'.mono hj le_rfl)
      v hv y hy₅ hyR
    obtain ⟨hHs,hHj⟩ := htrans (F := H) hScale.convex hScale.unique hε (by linarith)
      (hεR.trans ((min_le_right _ _).trans (min_le_left _ _))) (PhaseKernel.IsTubeFamily.of_le hTube (by omega))
      (h₂'.mono hk le_rfl) (fun _ _ _ _ _ _ ↦ rfl) v.1 v.2 hv.2 y hy₅ hyR
    have he : uncurry H' =ᶠ[𝓝[W] z] materialTime T K H := by
      have hh := (hHs.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
      rw [insert_eq_of_mem hz] at hh
      filter_upwards [hh,self_mem_nhdsWithin] with q hq hqm
      exact rate_slice hqm hScale.unique (hq.differentiableWithinAt (by simp))
    have hH's := (materialTime_smooth hScale.unique hz hHs).congr_of_eventuallyEq he (he.self_of_nhdsWithin hz)
    have hCh : Ch * B ≤ C := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))) hB
    have hCf : Cf * B ≤ C := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))) hB
    have rateBound : Ch*(B*B₂)*ε^(-b) ≤ C*G^p*(B₂*ε^(-b)) := calc
      _ = (Ch*B)*(B₂*ε^(-b)) := by ring
      _ ≤ C*(B₂*ε^(-b)) := mul_le_mul_of_nonneg_right hCh (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (one_le_pow₀ hG)) (by positivity)
    refine ⟨?_,fun n hn ↦ ⟨(hHj n (by omega)).trans rateBound,?_,?_⟩⟩
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro f (rfl | rfl | rfl)
      · exact hHs
      · exact hH's
      · exact hFs
    · change ‖iteratedFDerivWithin ℝ n (uncurry H') W z‖ ≤ _
      rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hz)]
      exact (materialTime_jet hScale.unique hz hHs n).trans ((hHj (n+1) (by omega)).trans rateBound)
    · apply (hFj n hn).trans
      let u := B₁ * ε ^ (-a - 2) + B₂ * ε ^ (-b) * (1 + |Real.log ε| / c)
      have hu : 0 ≤ u := by dsimp [u]; positivity
      calc
        _ = (Cf*B)*G^p*u := by dsimp [u]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf (by positivity)) hu

end GPFilament

end
