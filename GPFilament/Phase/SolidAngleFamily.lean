/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngleGauge
public import GPFilament.Phase.SolidAngleCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The solid-angle phase on the exterior of a smooth family -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Laplacian Topology Interval

namespace GPFilament

open SolidAngle PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The points outside the curves of a family with parameters in `K`. -/
def curveExterior (K : Set P) (γ : ℝ → P → ℝ³) : Set (ℝ³ × P) := {p | p.2 ∈ K ∧ ∀ s, p.1 ≠ γ s p.2}

namespace SolidAngle

variable {L : ℝ} {K : Set P} {γ : ℝ → P → ℝ³}

def separation (γ : ℝ → P → ℝ³) (p : ℝ³ × P) (s : ℝ) : ℝ³ := p.1-γ s p.2

theorem separation_smooth (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) :
    ContDiffOn ℝ ∞ (uncurry (separation γ)) ((univ ×ˢ K) ×ˢ univ) := by
  exact contDiffOn_fst.fst.sub (hγ.comp (contDiff_snd.prodMk contDiff_fst.snd).contDiffOn
    (fun p hp ↦ ⟨mem_univ _,hp.1.2⟩))

theorem smooth_slice (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) {p : P} (hp : p ∈ K) :
    ContDiff ℝ ∞ (γ · p) :=
  contDiffOn_univ.mp (hγ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _,hp⟩)

theorem ray_neighborhood (hL : 0 < L)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) (hp : ∀ v ∈ K, Periodic (γ · v) L)
    {p : ℝ³ × P} (hpK : p.2 ∈ K) {e : ℝ³} (he : IsFreeRay (γ · p.2) p.1 e) :
    ∃ U : Set (ℝ³ × P), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ (univ ×ˢ K) ∩ U, IsFreeRay (γ · q.2) q.1 e := by
  let S : Set (ℝ³ × P) := univ ×ˢ K
  let I := Icc 0 L
  let D := rayDomain e
  let F : (ℝ³ × P) × ℝ → ℝ³ := uncurry (separation γ)
  have hc : ContinuousOn F (S ×ˢ I) :=
    (separation_smooth hγ).continuousOn.mono (Set.prod_mono_right (subset_univ _))
  have hFD (s : ℝ) (_ : s ∈ I) : F (p,s) ∈ D := he.2 s
  obtain ⟨U,hU,hpU,hu⟩ := tube_open (S := S) (I := I) (F := F) (D := D)
    isCompact_Icc (show p ∈ S from ⟨mem_univ _,hpK⟩) hc (rayDomain_open e) hFD
  refine ⟨U,hU,hpU,?_⟩
  intro q hq
  refine ⟨he.1,?_⟩
  intro s
  obtain ⟨s',hs',hs⟩ := (hp q.2 hq.1.2).exists_mem_Ico₀ hL s
  have hh : F (q,s') ∈ D := hu (show (q,s') ∈ (S ∩ U) ×ˢ I from ⟨hq,Ico_subset_Icc_self hs'⟩)
  change γ s q.2 = γ s' q.2 at hs
  change q.1 - γ s' q.2 ∈ D at hh
  change q.1 - γ s q.2 ∈ D
  rw [hs]
  exact hh

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem ray_neighborhood_exterior {U : Set (ℝ³ × P)} {e : ℝ³}
    (h : ∀ q ∈ (univ ×ˢ K) ∩ U, IsFreeRay (γ · q.2) q.1 e) :
    (univ ×ˢ K) ∩ U ⊆ curveExterior K γ := by
  intro q hq
  exact ⟨hq.1.2,fun s ↦ sub_ne_zero.mp (rayDomain_ne ((h q hq).2 s))⟩

private theorem separation_fderiv (hK : UniqueDiffOn ℝ K)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) (s : ℝ) {p : ℝ³ × P} (hp : p.2 ∈ K) (w : ℝ³ × P) :
    fderivWithin ℝ (fun q ↦ separation γ q s) (univ ×ˢ K) p w =
      w.1-fderivWithin ℝ (γ s) K p.2 w.2 := by
  let S : Set (ℝ³ × P) := univ ×ˢ K
  let D := fderivWithin ℝ (γ s) K p.2
  have hd : HasFDerivWithinAt (γ s) D K p.2 :=
    (partial_second hγ hp s).congr_fderiv ((partial_second hγ hp s).fderivWithin (hK _ hp)).symm
  have hsnd : HasFDerivWithinAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ³ P) S p :=
    (ContinuousLinearMap.snd ℝ ℝ³ P).hasFDerivAt.hasFDerivWithinAt
  have hfst : HasFDerivWithinAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ³ P) S p :=
    (ContinuousLinearMap.fst ℝ ℝ³ P).hasFDerivAt.hasFDerivWithinAt
  have hf := hfst.sub (hd.comp p hsnd (fun q hq ↦ hq.2))
  have hdiff : UniqueDiffWithinAt ℝ S p := uniqueDiffOn_univ.prod hK p ⟨mem_univ _,hp⟩
  have H := DFunLike.congr_fun (hf.fderivWithin hdiff) w
  exact H

set_option maxHeartbeats 800000 in
theorem rayPhase_family (hL : 0 < L) (hconv : Convex ℝ K) (hK : UniqueDiffOn ℝ K)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) (hp : ∀ v ∈ K, Periodic (γ · v) L)
    {U : Set (ℝ³ × P)} (hU : IsOpen U) {e : ℝ³}
    (he : ∀ q ∈ (univ ×ˢ K) ∩ U, IsFreeRay (γ · q.2) q.1 e) :
    let V := (univ ×ˢ K) ∩ U
    ContDiffOn ℝ ∞ (fun q ↦ rayPhase L (γ · q.2) e q.1) V ∧
      ∀ p ∈ V, ∀ w : ℝ³ × P,
      fderivWithin ℝ (fun q ↦ rayPhase L (γ · q.2) e q.1) V p w =
        ⟪loopBiotSavart L (γ · p.2) p.1,w.1⟫_ℝ +
          loopPhaseRate L (γ · p.2) (fun s ↦ fderivWithin ℝ (γ s) K p.2 w.2) p.1 := by
  let S : Set (ℝ³ × P) := univ ×ˢ K
  let V := S ∩ U
  let a := fun s q ↦ separation γ q s
  let a' := fun s q ↦ deriv (a · q) s
  let F (q : ℝ³ × P) (s : ℝ) := omega e (a s q) (a' s q)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : UniqueDiffOn ℝ V := hS.inter hU
  have ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ S) :=
    (separation_smooth hγ).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2,hp.1⟩
  have ha' := partial_first_smooth hS ha
  have hF : ContDiffOn ℝ ∞ (uncurry F) (V ×ˢ Icc 0 L) := by
    have H₁ : ContDiffOn ℝ ∞ (fun p : (ℝ³ × P) × ℝ ↦ a p.2 p.1) (V ×ˢ Icc 0 L) :=
      ha.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨mem_univ _,hp.1.1⟩
    have H₂ : ContDiffOn ℝ ∞ (fun p : (ℝ³ × P) × ℝ ↦ a' p.2 p.1) (V ×ˢ Icc 0 L) :=
      ha'.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨mem_univ _,hp.1.1⟩
    exact ((omega_smooth e).comp H₁ (fun p hp ↦ (he p.1 hp.1).2 p.2)).clm_apply H₂
  have hFint := interval_integral_contDiffOn (convex_univ.prod hconv) hU hV hL hF
  have hprime (s : ℝ) (q : ℝ³ × P) (hq : q ∈ S) : a' s q = -deriv (γ · q.2) s :=
    (((smooth_slice hγ hq.2).differentiable (by simp) s).hasDerivAt.const_sub q.1).deriv
  have hf (q : ℝ³ × P) (hq : q ∈ V) : rayPhase L (γ · q.2) e q.1 = ∫ s in (0:ℝ)..L, F q s := by
    rw [rayPhase_eq_omega]
    apply intervalIntegral.integral_congr
    intro s _
    change omega e (a s q) (-deriv (γ · q.2) s) = omega e (a s q) (a' s q)
    rw [hprime s q hq.1]
  refine ⟨hFint.congr hf,fun p hpV w ↦ ?_⟩
  rw [fderivWithin_congr hf (hf p hpV),interval_fderiv_apply (convex_univ.prod hconv) hU hV hL hF hpV]
  let b (s : ℝ) := fderivWithin ℝ (a s) S p w
  have hb (s : ℝ) : b s = w.1 - fderivWithin ℝ (γ s) K p.2 w.2 :=
    separation_fderiv hK hγ s hpV.1.2 w
  have hb' (s : ℝ) : HasDerivAt b (fderivWithin ℝ (a' s) S p w) s :=
    partial_commute (convex_univ.prod hconv) hS ha hpV.1 s w
  let G (s : ℝ) := omega e (a s p) (b s)
  have hG (s : ℝ) : HasDerivAt G
      (fderiv ℝ (omega e) (a s p) (a' s p) (b s) + omega e (a s p) (fderivWithin ℝ (a' s) S p w)) s := by
    have hω := (((omega_smooth e) _ ((he p hpV).2 s)).contDiffAt
      ((rayDomain_open e).mem_nhds ((he p hpV).2 s))).differentiableAt (by simp)
    have H := partial_first hS ha hpV.1 s
    have H' : HasDerivAt (a · p) (a' s p) s := H.congr_deriv H.deriv.symm
    exact (hω.hasFDerivAt.comp_hasDerivAt s H').clm_apply (hb' s)
  have hperB : Periodic b L := by
    intro s
    have h (q : ℝ³ × P) (hq : q ∈ S) : a (s+L) q = a s q := by
      change q.1-γ (s+L) q.2 = q.1-γ s q.2
      exact congrArg (q.1 - ·) (hp q.2 hq.2 s)
    exact DFunLike.congr_fun (fderivWithin_congr (𝕜 := ℝ) h (h p hpV.1)) w
  have hperA : Periodic (a · p) L := fun s ↦ by
    change p.1-γ (s+L) p.2 = p.1-γ s p.2
    exact congrArg (p.1 - ·) (hp p.2 hpV.1.2 s)
  have hperG : Periodic G L := fun s ↦ by simp only [G,hperA s,hperB s]
  have hGs : ContDiff ℝ ∞ G := by
    have hA := contDiffOn_univ.mp (ha.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q _ ↦ show (q,p) ∈ univ ×ˢ S from ⟨mem_univ _,hpV.1⟩))
    have hB := contDiffOn_univ.mp ((partial_second_smooth hS ha w).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun q _ ↦ show (q,p) ∈ univ ×ˢ S from ⟨mem_univ _,hpV.1⟩))
    exact contDiffOn_univ.mp (((omega_smooth e).comp hA.contDiffOn
      (fun s _ ↦ (he p hpV).2 s)).clm_apply hB.contDiffOn)
  have hGi : Continuous (deriv G) := hGs.continuous_deriv (by simp)
  have hGint : (∫ s in (0:ℝ)..L, deriv G s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((hGs.differentiable (by simp)) s).hasDerivAt) (hGi.intervalIntegrable _ _)]
    simpa only [zero_add,sub_eq_zero] using hperG 0
  have hcalc (s : ℝ) :
      fderivWithin ℝ (F · s) V p w =
        deriv G s - ⟪a s p,Field.cross (b s) (a' s p)⟫_ℝ / (2*‖a s p‖^3) := by
    have hω := (((omega_smooth e) _ ((he p hpV).2 s)).contDiffAt
      ((rayDomain_open e).mem_nhds ((he p hpV).2 s))).differentiableAt (by simp)
    have H₁ : HasFDerivWithinAt (a s) (fderivWithin ℝ (a s) S p) S p :=
      (partial_second ha hpV.1 s).congr_fderiv
        ((partial_second ha hpV.1 s).fderivWithin (hS _ hpV.1)).symm
    have H₂ : HasFDerivWithinAt (a' s) (fderivWithin ℝ (a' s) S p) S p :=
      (partial_second ha' hpV.1 s).congr_fderiv
        ((partial_second ha' hpV.1 s).fderivWithin (hS _ hpV.1)).symm
    have hVS : V ⊆ S := inter_subset_left
    have H := (hω.hasFDerivAt.comp_hasFDerivWithinAt p (H₁.mono hVS)).clm_apply
      (H₂.mono hVS)
    have Hd := DFunLike.congr_fun (H.fderivWithin (hV p hpV)) w
    change fderivWithin ℝ (F · s) V p w =
      omega e (a s p) (fderivWithin ℝ (a' s) S p w) + fderiv ℝ (omega e) (a s p) (b s) (a' s p) at Hd
    rw [Hd,(hG s).deriv]
    have X := omega_exterior (he p hpV).1 ((he p hpV).2 s) (b s) (a' s p)
    change fderiv ℝ (omega e) (a s p) (b s) (a' s p) -
      fderiv ℝ (omega e) (a s p) (a' s p) (b s) =
      -⟪a s p,Field.cross (b s) (a' s p)⟫_ℝ / (2*‖a s p‖^3) at X
    rw [neg_div] at X
    linarith only [X]
  let B (s : ℝ) := (‖p.1-γ s p.2‖^3)⁻¹ • Field.cross (deriv (γ · p.2) s) (p.1-γ s p.2)
  let C (s : ℝ) := (‖p.1-γ s p.2‖^3)⁻¹ * ⟪Field.cross (fderivWithin ℝ (γ s) K p.2 w.2) (p.1-γ s p.2),deriv (γ · p.2) s⟫_ℝ
  have heval (s : ℝ) (_hs : s ∈ uIcc 0 L) :
      fderivWithin ℝ (F · s) V p w = deriv G s + (1/2:ℝ)*⟪B s,w.1⟫_ℝ + (1/2:ℝ)*C s := by
    rw [hcalc s,hb,hprime s p hpV.1]
    let v := a s p
    let T := deriv (γ · p.2) s
    let X := fderivWithin ℝ (γ s) K p.2 w.2
    change deriv G s - ⟪v,Field.cross (w.1-X) (-T)⟫_ℝ / (2*‖v‖^3) = _
    have H₁ : ⟪v,Field.cross w.1 T⟫_ℝ = ⟪Field.cross T v,w.1⟫_ℝ := by
      rw [real_inner_comm (Field.cross w.1 T) v,triple_cycle]
    have H₂ : ⟪v,Field.cross X T⟫_ℝ = -⟪Field.cross X v,T⟫_ℝ := calc
      _ = ⟪Field.cross X T,v⟫_ℝ := real_inner_comm _ _
      _ = ⟪Field.cross T v,X⟫_ℝ := triple_cycle _ _ _
      _ = -⟪Field.cross v T,X⟫_ℝ := by rw [Field.cross_flip T v,inner_neg_left]
      _ = -⟪Field.cross X v,T⟫_ℝ := congrArg Neg.neg (triple_cycle X v T).symm
    rw [map_neg, map_sub,sub_apply,inner_neg_right,inner_sub_right,H₁,H₂]
    simp only [B,C,real_inner_smul_left,div_eq_mul_inv,mul_inv_rev]
    change _ = deriv G s + (1/2:ℝ)*((‖v‖^3)⁻¹*⟪Field.cross T v,w.1⟫_ℝ) +
      (1/2:ℝ)*((‖v‖^3)⁻¹*⟪Field.cross X v,T⟫_ℝ)
    ring
  have hdc := (smooth_slice hγ hpV.1.2).continuous_deriv (by simp)
  have hac : Continuous (a · p) := continuous_const.sub (smooth_slice hγ hpV.1.2).continuous
  have hnorm : Continuous (fun s ↦ (‖a s p‖ ^ 3)⁻¹) :=
    (hac.norm.pow 3).inv₀ (fun s ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (rayDomain_ne ((he p hpV).2 s))))
  have hBc : Continuous B := hnorm.smul ((Field.cross.continuous.comp hdc).clm_apply hac)
  have hCc : Continuous C := hnorm.mul (((Field.cross.continuous.comp
    (continuousOn_univ.mp ((partial_second_smooth hK hγ w.2).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨mem_univ _,hpV.1.2⟩)))).clm_apply hac).inner hdc)
  have hi₁ : IntervalIntegrable (fun s ↦ (1/2:ℝ) * ⟪B s,w.1⟫_ℝ) volume 0 L :=
    ((hBc.inner continuous_const).const_mul (1/2:ℝ)).intervalIntegrable 0 L
  have hi₂ := (hCc.const_mul (1/2:ℝ)).intervalIntegrable (μ := volume) 0 L
  rw [intervalIntegral.integral_congr heval,intervalIntegral.integral_add ((hGi.intervalIntegrable _ _).add hi₁) hi₂,
    intervalIntegral.integral_add (hGi.intervalIntegrable _ _) hi₁,hGint,zero_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  let A : ℝ³ →L[ℝ] ℝ := innerSL ℝ w.1
  have H := A.intervalIntegral_comp_comm (hBc.intervalIntegrable (μ := volume) 0 L)
  simp_rw [show ∀ x : ℝ³, A x = ⟪x,w.1⟫_ℝ from fun x ↦ real_inner_comm x w.1] at H
  rw [H]
  simp [loopBiotSavart,loopPhaseRate,B,C,real_inner_smul_left]

end SolidAngle

end GPFilament

end
