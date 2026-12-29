/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! # Local inverses in the spatial variable of a parameter-dependent chart -/

@[expose] public noncomputable section

open Set Metric Filter Function ContinuousLinearMap
open scoped Topology ContDiff NNReal

namespace GPFilament.TransferSymbol

variable {H X P : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def fiberDeriv (G : H × P → X) (U : Set H) (K : Set P) (q : H × P) : H →L[ℝ] X :=
  (fderivWithin ℝ G (U ×ˢ K) q).comp (inl ℝ H P)

def forward (G : H × P → X) (q : H × P) : X × P := (G q,q.2)

/-- A local right inverse is continuous on a relative neighborhood. Only the
spatial fiber used to solve the equation needs to be complete. -/
theorem local_rightInverse [CompleteSpace H] [NontrivialTopology H]
    {G : H × P → X} {U : Set H} {K : Set P} {a : H} {v : P} {b : H ≃L[ℝ] X} {C : ℝ≥0}
    (hU : IsOpen U) (ha : a ∈ U) (hv : v ∈ K) (hG : ContDiffOn ℝ ∞ G (U ×ˢ K))
    (hK : UniqueDiffOn ℝ K) (hLip : LipschitzOnWith C G (U ×ˢ K))
    (hb : fiberDeriv G U K (a,v) = (b : H →L[ℝ] X)) :
    ∃ V : Set (X × P), IsOpen V ∧ forward G (a,v) ∈ V ∧
      ∃ I : X × P → H × P, I (forward G (a,v)) = (a,v) ∧
        MapsTo I (V ∩ univ ×ˢ K) (U ×ˢ K) ∧ ContinuousOn I (V ∩ univ ×ˢ K) ∧
        ∀ x ∈ V ∩ univ ×ˢ K, forward G (I x) = x := by
  classical
  have hD := (hG.fderivWithin (hU.uniqueDiffOn.prod hK) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousOn
  have hA : ContinuousOn (fiberDeriv G U K) (U ×ˢ K) := by
    exact (continuous_id.clm_comp_const (inl ℝ H P)).comp_continuousOn hD
  let N := ‖(b.symm : X →L[ℝ] H)‖₊
  have hN : 0 < N := by
    apply nnNorm_pos.mpr
    intro he
    obtain ⟨u,hu⟩ := exists_norm_ne_zero H
    have h := DFunLike.congr_fun he (b u)
    change b.symm (b u) = (0 : H) at h
    exact hu (by rw [← b.symm_apply_apply u,h,norm_zero])
  let c : ℝ≥0 := N⁻¹ / 2
  have hc : c < N⁻¹ := by
    dsimp only [c]
    exact half_lt_self (inv_pos.mpr hN)
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hsmall : ‖fiberDeriv G U K (a,v) - (b : H →L[ℝ] X)‖ < (c : ℝ) := by
    simpa only [hb,sub_self,norm_zero] using NNReal.coe_pos.mpr hc₀
  have hnear : {q | ‖fiberDeriv G U K q - (b : H →L[ℝ] X)‖ < (c : ℝ)} ∈ 𝓝[U ×ˢ K] (a,v) :=
    (((hA (a,v) ⟨ha,hv⟩).sub continuousWithinAt_const).norm).tendsto
      (Iio_mem_nhds hsmall)
  obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  obtain ⟨r₀,hr₀,hr₀U⟩ := Metric.isOpen_iff.mp hU a ha
  let r := min (δ/2) (r₀/2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hr₀)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hball : closedBall a r ⊆ U := fun w hw ↦ hr₀U
    ((mem_closedBall.mp hw).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
  have haa : a ∈ closedBall a r := mem_closedBall_self hr.le
  let B := closedBall a r
  have happrox (p : P) (hp : p ∈ K) (hpr : p ∈ ball v r) :
      ApproximatesLinearOn (fun u ↦ G (u,p)) (b : H →L[ℝ] X) B c := by
    apply LipschitzOnWith.approximatesLinearOn
    apply (convex_closedBall a r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun u ↦ fiberDeriv G U K (u,p) - b.toContinuousLinearMap)
    · intro u hu
      have hd := (hG.differentiableOn (by simp) (u,p) ⟨hball hu,hp⟩).hasFDerivWithinAt
      have hinc : MapsTo (fun w : H ↦ (w,p)) B (U ×ˢ K) := fun w hw ↦ ⟨hball hw,hp⟩
      exact (hd.comp u (hasFDerivAt_prodMk_left u p).hasFDerivWithinAt hinc).sub
        b.toContinuousLinearMap.hasFDerivWithinAt
    · intro u hu
      apply NNReal.coe_le_coe.mp
      apply le_of_lt
      exact hδA ⟨by
        rw [← ball_prod_same]
        exact ⟨(mem_closedBall.mp hu).trans_lt hrδ,(mem_ball.mp hpr).trans hrδ⟩,
        ⟨hball hu,hp⟩⟩
  let μ := ((N⁻¹ : ℝ≥0) : ℝ) - (c : ℝ)
  have hμ : 0 < μ := sub_pos.mpr (by exact_mod_cast hc)
  let R := μ*r
  have hR : 0 < R := mul_pos hμ hr
  let x₀ := G (a,v)
  have hCp : ContinuousWithinAt (fun p ↦ G (a,p)) K v :=
    (hG.continuousOn (a,v) ⟨ha,hv⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt (fun p hp ↦ ⟨ha,hp⟩)
  obtain ⟨δ',hδ',hclose⟩ := Metric.mem_nhdsWithin_iff.mp
    (hCp.tendsto (ball_mem_nhds x₀ (half_pos hR)))
  let V := ball x₀ (R/2) ×ˢ ball v (min r δ')
  let S := V ∩ (univ : Set X) ×ˢ K
  have hV : IsOpen V := isOpen_ball.prod isOpen_ball
  have hV₀ : forward G (a,v) ∈ V :=
    ⟨mem_ball_self (half_pos hR),mem_ball_self (lt_min hr hδ')⟩
  have hx₀ : forward G (a,v) ∈ S := ⟨hV₀,mem_univ _,hv⟩
  have hpar (x : X × P) (hx : x ∈ S) : x.2 ∈ ball v r :=
    ball_subset_ball (min_le_left _ _) hx.1.2
  have hsurj (x : X × P) (hx : x ∈ S) : ∃ w ∈ B, G (w,x.2) = x.1 := by
    have hc' : G (a,x.2) ∈ ball x₀ (R/2) :=
      hclose ⟨ball_subset_ball (min_le_right _ _) hx.1.2,hx.2.2⟩
    have hdist : x.1 ∈ closedBall (G (a,x.2)) R := by
      apply mem_closedBall.mpr
      exact (dist_triangle x.1 x₀ _).trans
        (by rw [dist_comm x₀]; linarith [mem_ball.mp hx.1.1,mem_ball.mp hc'])
    exact (happrox x.2 hx.2.2 (hpar x hx)).surjOn_closedBall_of_nonlinearRightInverse
      b.toNonlinearRightInverse hr.le Subset.rfl hdist
  let w (x : X × P) := if hx : x ∈ S then (hsurj x hx).choose else a
  have hw (x : X × P) (hx : x ∈ S) : w x ∈ B ∧ G (w x,x.2) = x.1 := by
    simpa only [w,dite_eq_left hx] using (hsurj x hx).choose_spec
  let I (x : X × P) : H × P := (w x,x.2)
  have hI : MapsTo I S (U ×ˢ K) := fun x hx ↦ ⟨hball (hw x hx).1,hx.2.2⟩
  have he (x : X × P) (hx : x ∈ S) : forward G (I x) = x :=
    Prod.ext (hw x hx).2 rfl
  have hie : I (forward G (a,v)) = (a,v) := by
    refine Prod.ext ((happrox v hv (mem_ball_self hr)).injOn (Or.inr hc)
      (hw _ hx₀).1 haa (hw _ hx₀).2) rfl
  let L' := (N⁻¹ - c)⁻¹
  have hlipw : LipschitzOnWith (L'*(1+C)) w S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hy' : (w y,x.2) ∈ U ×ˢ K := ⟨(hI hy).1,hx.2.2⟩
    have hcross := hLip.dist_le_mul _ hy' _ (hI hy)
    have hprod : dist (w y,x.2) (w y,y.2) = dist x.2 y.2 := by simp [Prod.dist_eq]
    rw [hprod,(hw y hy).2] at hcross
    have h₁ : dist x.1 y.1 ≤ dist x y := by simpa only [Prod.dist_eq] using le_max_left (dist x.1 y.1) (dist x.2 y.2)
    have h₂ : dist x.2 y.2 ≤ dist x y := by simpa only [Prod.dist_eq] using le_max_right (dist x.1 y.1) (dist x.2 y.2)
    have hh := (happrox x.2 hx.2.2 (hpar x hx)).antilipschitzWith (Or.inr hc)
    have ha' := hh.le_mul_dist ⟨w x,(hw x hx).1⟩ ⟨w y,(hw y hy).1⟩
    change dist (w x) (w y) ≤ (L' : ℝ) * dist (G (w x,x.2)) (G (w y,x.2)) at ha'
    rw [(hw x hx).2] at ha'
    have hdist : dist x.1 (G (w y,x.2)) ≤ dist x y + (C : ℝ) * dist x y := by
      refine (dist_triangle _ y.1 _).trans ?_
      rw [dist_comm y.1]
      exact add_le_add h₁ (hcross.trans (mul_le_mul_of_nonneg_left h₂ C.coe_nonneg))
    exact (ha'.trans (mul_le_mul_of_nonneg_left hdist L'.coe_nonneg)).trans_eq (by push_cast; ring)
  exact ⟨V,hV,hV₀,I,hie,hI,hlipw.continuousOn.prodMk continuous_snd.continuousOn,he⟩

end GPFilament.TransferSymbol

end
