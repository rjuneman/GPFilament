/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseLimit

/-! # The mixed symbol estimates for the integrated transverse error -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology Interval

namespace GPFilament.RelativePhase

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
theorem radialRemainder_continuous {S : Set H} {ρ C : ℝ} {g : H × ℝ² → ℝ²}
    (hg : ContinuousOn g (S ×ˢ puncturedDisc ρ))
    (hbound : ∀ p ∈ S, ∀ z ∈ puncturedDisc ρ, ‖g (p,z)‖ ≤ C*‖z‖*logWeight ‖z‖) :
    ContinuousOn (fun q : H × ℝ² ↦ radialRemainder g q.1 q.2) (S ×ˢ puncturedDisc ρ) := by
  let V := puncturedDisc ρ
  let W := S ×ˢ V
  let I := Icc (0:ℝ) 1
  let μ : Measure I := Field.intervalMeasure
  let f (q : H × ℝ²) (t : I) := radialIntegrand g q.1 q.2 t
  let val (q : (H × ℝ²) × I) : ℝ := q.2.val
  let j (q : (H × ℝ²) × I) := val q * ‖q.1.2‖
  have hc : Continuous val := continuous_subtypeVal.comp continuous_snd
  have hj : Continuous j := hc.mul continuous_fst.snd.norm
  have hmap (q : (H × ℝ²) × I) (hq : q ∈ W ×ˢ univ) (ht : 0 < val q) : val q • q.1.2 ∈ V := by
    change 0 < ‖val q • q.1.2‖ ∧ ‖val q • q.1.2‖ < ρ
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact ⟨mul_pos ht hq.1.2.1,(mul_le_of_le_one_left hq.1.2.1.le q.2.property.2).trans_lt hq.1.2.2⟩
  have hF : ContinuousOn (uncurry f) (W ×ˢ univ) := by
    intro q hq
    by_cases h0 : val q = 0
    · have hq0 : (uncurry f) q = 0 := by
        change radialIntegrand g q.1.1 q.1.2 (val q) = 0
        rw [radialIntegrand,ite_eq_left h0]
      rw [ContinuousWithinAt,hq0,tendsto_zero_iff_norm_tendsto_zero]
      let B (p : (H × ℝ²) × I) := (C*‖p.1.2‖) * (j p*logWeight (j p))
      have hB : Continuous B := (continuous_const.mul continuous_fst.snd.norm).mul
        (continuous_mul_logWeight.comp hj)
      have hb₀ : B q = 0 := by simp [B,j,h0]
      refine squeeze_zero' (g := B) (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        by_cases ht : val p = 0
        · change ‖radialIntegrand g p.1.1 p.1.2 (val p)‖ ≤ B p
          simp [radialIntegrand,ht,B,j]
        · have ht' : 0 < val p := lt_of_le_of_ne p.2.property.1 (Ne.symm ht)
          change ‖radialIntegrand g p.1.1 p.1.2 (val p)‖ ≤ B p
          rw [radialIntegrand,ite_eq_right ht]
          refine (norm_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right (hbound p.1.1 hp.1.1 _ (hmap p hp ht')) (norm_nonneg _)).trans_eq ?_)
          rw [norm_smul,Real.norm_of_nonneg ht'.le]
          dsimp [B,j]
          ring
      · have HH := hB.continuousAt.continuousWithinAt (s := W ×ˢ univ) (x := q)
        rwa [ContinuousWithinAt,hb₀] at HH
    · let Z := {p : (H × ℝ²) × I | 0 < val p}
      have hZ : IsOpen Z := isOpen_lt continuous_const hc
      have hqZ : q ∈ Z := lt_of_le_of_ne q.2.property.1 (Ne.symm h0)
      let A (p : (H × ℝ²) × I) := (p.1.1,val p • p.1.2)
      have hm : MapsTo A ((W ×ˢ univ) ∩ Z) (S ×ˢ V) :=
        fun p hp ↦ ⟨hp.1.1.1,hmap p hp.1 hp.2⟩
      have HS := (hg.comp (continuous_fst.fst.prodMk (hc.smul continuous_fst.snd)).continuousOn hm).inner (𝕜 := ℝ)
        continuous_fst.snd.continuousOn
      have HE : ContinuousOn (uncurry f) ((W ×ˢ univ) ∩ Z) := HS.congr (fun p hp ↦ by
        change radialIntegrand g p.1.1 p.1.2 (val p) = _
        rw [radialIntegrand,ite_eq_right (show 0 < val p from hp.2).ne']
        rfl)
      exact (HE q ⟨hq,hqZ⟩).congr_set
        (mem_nhdsWithin_iff_eventuallyEqSet.mp (nhdsWithin_le_nhds (hZ.mem_nhds hqZ))).symm
  exact (integral_continuousOn μ hF).congr (fun q _ ↦
    (Field.integral_intervalMeasure zero_le_one (radialIntegrand g q.1 q.2)).symm)

theorem real_lift_smooth_of_continuous {S : Set H} (hc : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    {f : H → ℝ} (hf : ContinuousOn f S) {b : H → ℂ}
    (hb : ContDiffOn ℝ ∞ b S) (he : EqOn (unitExp ∘ f) b S) :
    ContDiffOn ℝ ∞ f S := by
  intro p hp
  have hunit (q : H) (hq : q ∈ S) : ‖b q‖ = 1 := by rw [← he hq]; exact unitExp_norm _
  obtain ⟨g,hg,hge,_⟩ := lift_unit_phase hc hu hp hb hunit
  let d := f p-g p
  have hzero : unitExp d = 1 := by
    change unitExp (f p + -g p) = 1
    have hh : unitExp (f p) = b p := he hp
    rw [unitExp_add,unitExp_neg,hh,hge p hp,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hunit p hp]; norm_num))]
  let G (q : H) := g q+d
  have hG : ContDiffOn ℝ ∞ G S := hg.add contDiffOn_const
  have heq : ∀ᶠ q in 𝓝[S] p, unitExp (f q) = unitExp (G q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    change unitExp (f q) = unitExp (g q+d)
    rw [unitExp_add,hge q hq,hzero,mul_one]
    exact he hq
  have hval : f p = G p := by unfold G d; ring
  exact (hG p hp).congr_of_eventuallyEq
    (unitExp_eventually_eq (hf p hp) (hG.continuousOn p hp) hval heq) hval

theorem radialRemainder_smooth {S : Set H} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    {ρ C : ℝ} {g : H × ℝ² → ℝ²} {U : H × ℝ² → ℂ} {b : H → ℂ}
    (hg : ContDiffOn ℝ ∞ g (S ×ˢ puncturedDisc ρ))
    (hbound : ∀ p ∈ S, ∀ z ∈ puncturedDisc ρ, ‖g (p,z)‖ ≤ C*‖z‖*logWeight ‖z‖)
    (hU : ContDiffOn ℝ ∞ U (S ×ˢ puncturedDisc ρ)) (hb : ContDiffOn ℝ ∞ b S)
    (hbunit : ∀ p ∈ S, ‖b p‖ = 1)
    (hrep : ∀ p ∈ S, ∀ z ∈ puncturedDisc ρ, U (p,z) = b p * unitExp (radialRemainder g p z)) :
    ContDiffOn ℝ ∞ (fun q : H × ℝ² ↦ radialRemainder g q.1 q.2) (S ×ˢ puncturedDisc ρ) := by
  let V := puncturedDisc ρ
  let H₀ (q : H × ℝ²) := (b q.1)⁻¹ * U q
  have hV : IsOpen V := puncturedDisc_open ρ
  have hfst : MapsTo (Prod.fst : H × ℝ² → H) (S ×ˢ V) S := fun _ h ↦ h.1
  have hbn (p : H) (hp : p ∈ S) : b p ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hbunit p hp]; norm_num)
  have HB : ContDiffOn ℝ ∞ H₀ (S ×ˢ V) :=
    ((hb.inv hbn).comp contDiff_fst.contDiffOn hfst).mul hU
  have hc := radialRemainder_continuous hg.continuousOn hbound
  intro q hq
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hV q.2 hq.2
  let Z := S ×ˢ Metric.ball q.2 ε
  have hMaps : Z ⊆ S ×ˢ V := fun _ h ↦ ⟨h.1,hsub h.2⟩
  have he : EqOn (unitExp ∘ fun q : H × ℝ² ↦ radialRemainder g q.1 q.2) H₀ Z := by
    intro p hp
    symm
    change (b p.1)⁻¹ * U p = unitExp (radialRemainder g p.1 p.2)
    rw [hrep p.1 hp.1 p.2 (hsub hp.2),← mul_assoc,inv_mul_cancel₀ (hbn p.1 hp.1),one_mul]
  have hQ := real_lift_smooth_of_continuous (hS.prod (convex_ball _ _))
    (hu.prod Metric.isOpen_ball.uniqueDiffOn) (hc.mono hMaps) (HB.mono hMaps) he
  have hset : Z =ᶠ[𝓝 q] S ×ˢ V := by
    filter_upwards [continuous_snd.continuousAt (x := q) (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε))] with p hp
    exact ⟨fun h ↦ hMaps h,fun h ↦ ⟨h.1,hp⟩⟩
  exact (hQ q ⟨hq.1,Metric.mem_ball_self hε⟩).congr_set hset

theorem unitExp_hasFDerivWithinAt {S : Set H} {f : H → ℝ} {D : H →L[ℝ] ℝ} {p : H}
    (h : HasFDerivWithinAt f D S p) :
    ∃ B : H →L[ℝ] ℂ, HasFDerivWithinAt (unitExp ∘ f) B S p ∧
      ∀ w, B w = Complex.I * (D w : ℂ) * unitExp (f p) := by
  have H := ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt p h).const_mul Complex.I).cexp
  refine ⟨_,H,fun w ↦ ?_⟩
  change unitExp (f p) * (Complex.I * (D w : ℂ)) = _
  ring

theorem radialRemainder_deriv {ρ : ℝ} {g : ℝ² → ℝ²} {U : ℝ² → ℂ} {b : ℂ} {R : ℝ² → ℝ}
    (hb : b ≠ 0) {z : ℝ²} (hz : z ∈ puncturedDisc ρ)
    (hR : DifferentiableAt ℝ R z)
    (hrep : EqOn U (fun y ↦ b * unitExp (R y)) (puncturedDisc ρ))
    (hU : ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt U D z ∧
      ∀ w, D w = Complex.I * (⟪g z,w⟫_ℝ : ℂ) * U z) :
    fderiv ℝ R z = innerSL ℝ (g z) := by
  obtain ⟨D,hD,hA⟩ := hU
  obtain ⟨B,hB,hbB⟩ := unitExp_hasFDerivWithinAt (S := univ) hR.hasFDerivAt.hasFDerivWithinAt
  have HH := (hB.hasFDerivAt univ_mem).const_mul b
  have HE : (fun y ↦ b * unitExp (R y)) =ᶠ[𝓝 z] U :=
    Filter.eventually_of_mem ((puncturedDisc_open ρ).mem_nhds hz) (fun y hy ↦ (hrep hy).symm)
  have he := (HH.congr_of_eventuallyEq HE.symm).fderiv.symm.trans hD.fderiv
  ext w
  have hc := DFunLike.congr_fun he w
  change b * B w = D w at hc
  rw [hbB,hA,hrep hz] at hc
  have hE : unitExp (R z) ≠ 0 := norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num)
  have hc' : Complex.I * ((fderiv ℝ R z w : ℝ) : ℂ) * (b * unitExp (R z)) =
      Complex.I * (⟪g z,w⟫_ℝ : ℂ) * (b * unitExp (R z)) :=
    (by linear_combination hc)
  have H := mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ (mul_ne_zero hb hE) hc')
  exact Complex.ofReal_injective H

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem radialRemainder_symbol {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    {ρ C : ℝ} {N : ℕ} (hC : 0 ≤ C) {g : (ℝ × P) × ℝ² → ℝ²}
    (hg : IsTubeSymbol N C ρ 1 1 K (fun s v z ↦ g ((s,v),z)))
    (hs : ContDiffOn ℝ ∞ (fun q : (ℝ × P) × ℝ² ↦ radialRemainder g q.1 q.2)
      ((univ ×ˢ K) ×ˢ puncturedDisc ρ))
    (hD : ∀ p : ℝ × P, p ∈ univ ×ˢ K → ∀ z ∈ puncturedDisc ρ,
      fderiv ℝ (radialRemainder g p) z = innerSL ℝ (g (p,z))) :
    IsTubeSymbol N (2*C) ρ 2 1 K (fun s v z ↦ radialRemainder g (s,v) z) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := puncturedDisc ρ
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := puncturedDisc_open ρ
  refine ⟨hs,fun n k hnk s v hv z hz hzρ ↦ ?_⟩
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hzV : z ∈ V := ⟨hz,hzρ⟩
  rcases k with _ | k
  · rw [mixed_zero_norm hSu hp z n]
    simpa only [Nat.cast_zero,sub_zero,zpow_ofNat,pow_one,logWeight] using
      (radialRemainder_family_base hK hu hC hg hzV).2 n (by omega) (s,v) hp
  · let Q := continuousMultilinearCurryRightEquiv' ℝ k ℝ² ℝ
    let A : ℝ² →ₗᵢ[ℝ] (ℝ² →L[ℝ] ℝ) :=
      { toLinearMap := (innerSL ℝ).toLinearMap
        norm_map' := innerSL_apply_norm ℝ }
    let B := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k ↦ ℝ²) ℝ² (ℝ² →L[ℝ] ℝ) A.toContinuousLinearMap
    let F (p : ℝ × P) := iteratedFDeriv ℝ k (fun y ↦ g (p,y)) z
    have hB (w : ℝ² [×k]→L[ℝ] ℝ²) : ‖B w‖ = ‖w‖ :=
      A.norm_compContinuousMultilinearMap w
    have hF : ContDiffOn ℝ ∞ F S := partial_iterated_smooth hSu hV hzV hg.smooth k
    have he : EqOn (fun p ↦ iteratedFDeriv ℝ (k+1) (radialRemainder g p) z)
        (Q.symm ∘ B ∘ F) S := by
      intro p hp
      change iteratedFDeriv ℝ (k+1) (radialRemainder g p) z = Q.symm (B (F p))
      rw [iteratedFDeriv_succ_eq_comp_right]
      change Q.symm (iteratedFDeriv ℝ k (fderiv ℝ (radialRemainder g p)) z) = Q.symm (B (F p))
      congr 1
      rw [← iteratedFDerivWithin_of_isOpen k hV hzV, (show EqOn (fderiv ℝ (radialRemainder g p)) (fun y ↦ innerSL ℝ (g (p,y))) V from hD p hp).iteratedFDerivWithin k hzV,
        iteratedFDerivWithin_of_isOpen k hV hzV]
      have hgc : ContDiffOn ℝ ∞ (fun z ↦ g (p,z)) V :=
        hg.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun q hq ↦ ⟨hp,hq⟩)
      exact A.toContinuousLinearMap.iteratedFDeriv_comp_left
        ((hgc z hzV).contDiffAt (hV.mem_nhds hzV)) (by simp : (k : ℕ∞ω) ≤ ∞)
    let D : (ℝ² [×k]→L[ℝ] ℝ²) →ₗᵢ[ℝ] (ℝ² [×(k+1)]→L[ℝ] ℝ) :=
      { toLinearMap := Q.symm.toLinearEquiv.toLinearMap.comp B.toLinearMap
        norm_map' := fun w ↦ (Q.symm.norm_map (B w)).trans (hB w) }
    have he' : EqOn (fun p ↦ iteratedFDeriv ℝ (k+1) (radialRemainder g p) z) (D ∘ F) S := he
    rw [he'.iteratedFDerivWithin n hp]
    have hn : ‖iteratedFDerivWithin ℝ n (D ∘ F) S (s,v)‖ =
        ‖iteratedFDerivWithin ℝ n F S (s,v)‖ := by
      change ‖iteratedFDerivWithin ℝ n (D.toContinuousLinearMap ∘ F) S (s,v)‖ = _
      rw [D.toContinuousLinearMap.iteratedFDerivWithin_comp_left
        (hF (s,v) hp) hSu hp (by simp : (n : ℕ∞ω) ≤ ∞)]
      exact D.norm_compContinuousMultilinearMap _
    rw [hn]
    have H := hg.bound n k (by omega) s v hv z hz hzρ
    simp only [pow_one] at H ⊢
    rw [show (2:ℤ)-(↑(k+1):ℤ) = 1-k by omega]
    exact H.trans (by gcongr; linarith)

end GPFilament.RelativePhase

end
