/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionGeometry
public import GPFilament.Approximation.ChartMotionModel
public import GPFilament.Approximation.ChartMotionJets

/-! # Chart input families and their affine segments -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ChartMotion

open MotionTaylor PhaseKernel FieldRecovery FieldMaps FieldChart Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P}

def chartInputFamily (d : ℝ × P → BackgroundJet) (u : ℝ → P → ℝ² × ℝ) :
    ℝ × P → InputJet := fun x ↦ (stateFamily u x,d x)

theorem inputFamily_jet {d : ℝ × P → BackgroundJet} {u : ℝ → P → ℝ² × ℝ} {k : ℕ} {B : ℝ}
    (hK : UniqueDiffOn ℝ K) (hu : JetBound (k+8) (Domain K) (uncurry u) B)
    (hd : JetBound k (Domain K) d B) : JetBound k (Domain K) (chartInputFamily d u) B :=
  ((stateFamily_bound hK hu).pair hd (uniqueDiffOn_univ.prod hK)).mono (max_le le_rfl le_rfl)

omit [Fact (0 < L)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem inputFamily_periodic {u : ℝ → P → ℝ² × ℝ} {d : ℝ × P → BackgroundJet} {L : ℝ}
    (hu : PeriodicFamily L K (uncurry u)) (hd : PeriodicFamily L K d) :
    PeriodicFamily L K (chartInputFamily d u) :=
  fun v hv s ↦ Prod.ext (stateFamily_periodic hu v hv s) (hd v hv s)

theorem inputFamily_smooth {d : ℝ × P → BackgroundJet} {u : ℝ → P → ℝ² × ℝ}
    (hK : UniqueDiffOn ℝ K) (hu : ContDiffOn ℝ ∞ (uncurry u) (Domain K))
    (hd : ContDiffOn ℝ ∞ d (Domain K)) :
    ContDiffOn ℝ ∞ (chartInputFamily d u) (Domain K) := by
  have hf : ContDiffOn ℝ ∞ (fun x : ℝ × P ↦ (u x.1 x.2).1) (Domain K) :=
    contDiff_fst.comp_contDiffOn hu
  have hj : ContDiffOn ℝ ∞ (fun x : ℝ × P ↦
      fun i : Fin 9 ↦ iteratedDeriv (i : ℕ) (fun s ↦ (u s x.2).1) x.1) (Domain K) :=
    contDiffOn_pi.mpr fun i ↦ spatial_iterate_smooth hK hf i
  exact (hj.prodMk (contDiff_snd.comp_contDiffOn hu)).prodMk hd

theorem inputFamily_rate {d : ℝ × P → BackgroundJet} {u : ℝ → P → ℝ² × ℝ}
    (hK : UniqueDiffOn ℝ K) (hu : ContDiffOn ℝ ∞ (uncurry u) (Domain K))
    (hd : ContDiffOn ℝ ∞ d (Domain K)) (e : P) :
    EqOn (parameterRate K e (chartInputFamily d u))
      (chartInputFamily (parameterRate K e d) (curry (parameterRate K e (uncurry u)))) (Domain K) := by
  intro x hx
  have Hs : ContDiffOn ℝ ∞ (stateFamily u) (Domain K) :=
    (inputFamily_smooth hK hu hd).fst
  have H := ((Hs x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have H' := ((hd x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD := (H.prodMk H').fderivWithin ((uniqueDiffOn_univ.prod hK) x hx)
  change fderivWithin ℝ (chartInputFamily d u) (Domain K) x = _ at hD
  unfold parameterRate
  rw [hD]
  apply Prod.ext
  · exact stateFamily_rate hK hu e hx
  · rfl

theorem inputOrbit_rate_bound {d : ℝ × P → BackgroundJet} {u : ℝ → P → ℝ² × ℝ} {k : ℕ} {B : ℝ}
    (hKc : Convex ℝ K) (hK : UniqueDiffOn ℝ K)
    (hsm : ContDiffOn ℝ ∞ (uncurry u) (Domain K)) (hdsm : ContDiffOn ℝ ∞ d (Domain K))
    (hp : PeriodicFamily L K (chartInputFamily d u)) (e : P)
    (hu : JetBound (k+8) (Domain K) (parameterRate K e (uncurry u)) B)
    (hd : JetBound k (Domain K) (parameterRate K e d) B) :
    JetBound k (Domain K) (parameterRate K e (circleFamily L (chartInputFamily d u))) B := by
  have h := inputFamily_jet hK (u := curry (parameterRate K e (uncurry u))) hu hd
  have he := inputFamily_rate hK hsm hdsm e
  have hs := inputFamily_smooth hK hsm hdsm
  have hR : JetBound k (Domain K) (parameterRate K e (chartInputFamily d u)) B :=
    ⟨h.nonneg,h.smooth.congr he,fun j hj x hx ↦ by
      rw [he.iteratedFDerivWithin j hx]; exact h.bound j hj x hx⟩
  have hC := circleFamily_bound hKc hK hR (parameterRate_periodic hK hs hp e)
  have he' : EqOn (parameterRate K e (circleFamily L (chartInputFamily d u)))
      (circleFamily L (parameterRate K e (chartInputFamily d u))) (Domain K) :=
    fun _ hx ↦ circleFamily_rate hKc hK hs hp e hx
  exact ⟨hC.nonneg,hC.smooth.congr he',fun j hj x hx ↦ by
    rw [he'.iteratedFDerivWithin j hx]; exact hC.bound j hj x hx⟩

omit [Fact (0 < L)] in
theorem inputOrbit_add_smul {d : ℝ × P → BackgroundJet} {u h : ℝ → P → ℝ² × ℝ} (t : ℝ)
    (hu : ContDiffOn ℝ ∞ (uncurry u) (Domain K)) (hh : ContDiffOn ℝ ∞ (uncurry h) (Domain K))
    (hp : ContDiffOn ℝ ∞ (chartInputFamily d u) (Domain K))
    (ha : ContDiffOn ℝ ∞ (chartInputFamily 0 h) (Domain K))
    (hpp : PeriodicFamily L K (chartInputFamily d u)) (hap : PeriodicFamily L K (chartInputFamily 0 h))
    {x : ℝ × P} (hx : x ∈ Domain K) :
    circleFamily L (chartInputFamily d (u+t • h)) x =
      circleFamily L (chartInputFamily d u) x + t • circleFamily L (chartInputFamily 0 h) x := by
  let p := chartInputFamily d u
  let a := chartInputFamily 0 h
  have H : EqOn (chartInputFamily d (u+t • h)) (fun x ↦ p x+t • a x) (Domain K) := by
    intro z hz
    unfold chartInputFamily
    rw [stateFamily_add (g := t • h) hu (hh.const_smul t) hz,stateFamily_smul hh t hz]
    exact Prod.ext rfl (by change d z = d z+t • (0 : BackgroundJet); simp)
  have hq : ContDiffOn ℝ ∞ (chartInputFamily d (u+t • h)) (Domain K) :=
    (hp.add (ha.const_smul t)).congr H
  have hqp : PeriodicFamily L K (chartInputFamily d (u+t • h)) := fun v hv s ↦ by
    change chartInputFamily d (u+t • h) (s+L,v) = chartInputFamily d (u+t • h) (s,v)
    rw [H (show (s+L,v) ∈ Domain K from ⟨mem_univ _,hv⟩),
      H (show (s,v) ∈ Domain K from ⟨mem_univ _,hv⟩)]
    change p (s+L,v) + t • a (s+L,v) = p (s,v) + t • a (s,v)
    exact congrArg₂ (fun x y ↦ x + t • y) (hpp v hv s) (hap v hv s)
  apply ContinuousMap.ext
  intro a₀
  obtain ⟨s,rfl⟩ := Quotient.exists_rep a₀
  rw [circleFamily_apply hq.continuousOn hqp hx, H (shift_mem _ hx)]
  change _ = circleFamily L p x (s : AddCircle L) + t • circleFamily L a x (s : AddCircle L)
  rw [circleFamily_apply hp.continuousOn hpp hx,circleFamily_apply ha.continuousOn hap hx]

omit [Fact (0 < L)] in
theorem graph_segment {u h : ℝ → P → ℝ² × ℝ} {r : ℝ}
    (hu : IsGraphFamily L r K u) (hh : IsGraphFamily L r K (u+h))
    (hus : ContDiffOn ℝ ∞ (uncurry u) (Domain K)) (hhs : ContDiffOn ℝ ∞ (uncurry h) (Domain K))
    {t : ℝ} (ht : t ∈ MotionTaylor.unitInterval) : IsGraphFamily L r K (u+t • h) := by
  intro v hv
  have hrepr : ((u+t • h) · v) = (1-t) • (u · v) + t • ((u+h) · v) := by
    funext s
    change u s v + t • h s v = (1-t) • u s v + t • (u s v+h s v)
    rw [sub_smul,one_smul,smul_add]
    abel
  refine ⟨?_,?_,?_⟩
  · rw [hrepr]
    exact ((hu v hv).1.smul (1-t)).add ((hh v hv).1.smul t)
  · intro s
    have ha := congrFun hrepr s
    have hb := congrFun hrepr 0
    rw [ha,hb]
    change (1-t) • (u s v).2 + t • ((u+h) s v).2 =
      (1-t) • (u 0 v).2 + t • ((u+h) 0 v).2
    rw [(hu v hv).2.1 s,(hh v hv).2.1 s]
  · intro s i hi
    rw [hrepr]
    have hu' : ContDiff ℝ ∞ (u · v) := slice_smooth hus hv
    have hv' : ContDiff ℝ ∞ ((u+h) · v) := slice_smooth (hus.add hhs) hv
    have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have h₁ := ht.1
    have hdu : ContDiffAt ℝ i ((1-t) • (u · v)) s :=
      (hu'.const_smul (1-t)).contDiffAt.of_le (by simp)
    have hdv : ContDiffAt ℝ i (t • ((u+h) · v)) s :=
      (hv'.const_smul t).contDiffAt.of_le (by simp)
    rw [iteratedDeriv_add hdu hdv,
      iteratedDeriv_const_smul (hu'.contDiffAt.of_le (by simp)) (1-t),
      iteratedDeriv_const_smul (hv'.contDiffAt.of_le (by simp)) t]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg h₁]
    by_cases h : t = 1
    · simpa only [h,sub_self,zero_mul,zero_add,one_mul] using (hh v hv).2.2 s i hi
    · have hpos : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 h)
      have H := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((hu v hv).2.2 s i hi) hpos)
        (mul_le_mul_of_nonneg_left ((hh v hv).2.2 s i hi).le h₁)
      exact H.trans_le (le_of_eq (by ring))

omit [Fact (0 < L)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem graph_increment_periodic {u h : ℝ → P → ℝ² × ℝ}
    {r : ℝ} (hu : IsGraphFamily L r K u) (hh : IsGraphFamily L r K (u+h)) :
    PeriodicFamily L K (uncurry h) := by
  intro v hv s
  have H := (hh v hv).1 s
  change u (s+L) v + h (s+L) v = u s v + h s v at H
  have hu₀ : u (s+L) v = u s v := (hu v hv).1 s
  rw [hu₀] at H
  exact add_left_cancel H

end GPFilament.ChartMotion
