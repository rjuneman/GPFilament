/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseBase
import GPFilament.Inner.RelativePhasePeriodic
import GPFilament.Inner.RelativePhaseLift
import GPFilament.Phase.Geometry

/-! # Uniqueness of the lifted relative phase and of the frame winding -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff InnerProductSpace Matrix Real Topology

namespace GPFilament

open RelativePhase EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem ray_norm_limit (z : ℝ²) :
    Tendsto (fun t : ℝ ↦ ‖t • z‖) (𝓝[>] 0) (𝓝 0) := by
  have H : Continuous (fun t : ℝ ↦ ‖t • z‖) :=
    (continuous_id.smul continuous_const).norm
  have H' := (H.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simpa only [zero_smul,norm_zero] using H'

private theorem eventually_ray_mem {ρ : ℝ} (hρ : 0 < ρ) {z : ℝ²} (hz : 0 < ‖z‖) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t • z ∈ puncturedDisc ρ := by
  filter_upwards [self_mem_nhdsWithin,(ray_norm_limit z).eventually (gt_mem_nhds hρ)] with t ht htρ
  exact ⟨by rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ t from ht.le)]; exact mul_pos ht hz,htρ⟩

private theorem phase_ray_limit {L ρ C : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (hB : IsPhaseBounded L ρ 0 C K lam γ e₁ e₂ Φ β)
    {v : P} (hv : v ∈ K) (hLam : 0 < lam v) (s : ℝ) {z : ℝ²} (hz : 0 < ‖z‖) :
    Tendsto (fun t : ℝ ↦ Φ s v (t • z)) (𝓝[>] 0) (𝓝 (β s v)) := by
  let J := phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s
  let R (t : ℝ) := Φ s v (t • z) - β s v - J (t • z)
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have H₀ : Tendsto (fun t : ℝ ↦ t*‖z‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t*‖z‖) := continuous_id.mul continuous_const
      have hh := (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      simpa only [zero_mul] using hh
    have H := (((radial_weight_limit ‖z‖).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul H₀).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t ↦ C * ((t*‖z‖)*logWeight (t*‖z‖)*(t*‖z‖)))
      (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,eventually_ray_mem hρ hz] with t (ht : 0 < t) htρ
      have hh := hB.rest.bound 0 0 (by decide) s v hv (t • z) htρ.1 htρ.2
      simp only [norm_iteratedFDerivWithin_zero,norm_iteratedFDeriv_zero,Nat.cast_zero,
        sub_zero,zpow_ofNat,pow_one] at hh
      refine hh.trans_eq ?_
      rw [norm_smul,Real.norm_of_nonneg ht.le,logWeight]
      ring
    · simpa only [mul_zero] using H
  have H := ((hR.add (phaseJet_ray_limit hL hLam (γ · v) (e₁ · v) (e₂ · v) s hz)).const_add (β s v))
  simp only [add_zero] at H
  exact H.congr (fun t ↦ by dsimp [R]; ring)

private theorem phase_continuous_punctured {L ρ C : ℝ}
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (hB : IsPhaseBounded L ρ 0 C K lam γ e₁ e₂ Φ β)
    {v : P} (hv : v ∈ K) (hL : 0 < L) (hLam : 0 < lam v) (s : ℝ) :
    ContinuousOn (Φ s v) (puncturedDisc ρ) := by
  let V := puncturedDisc ρ
  let J := phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s
  have hNorm : ContinuousOn (fun z : ℝ² ↦ ‖z‖) V := continuous_norm.continuousOn
  have hlog : ContinuousOn (fun z : ℝ² ↦ Real.log (L * lam v / ‖z‖)) V :=
    (continuousOn_const.div hNorm (fun z hz ↦ (show 0 < ‖z‖ from hz.1).ne')).log
      (fun z hz ↦ (div_pos (mul_pos hL hLam) hz.1).ne')
  have hj : ContinuousOn J V := by
    have k (i : Fin 2) : Continuous (fun z : ℝ² ↦ z i) :=
      (EuclideanSpace.proj i (𝕜 := ℝ)).continuous
    have hκ : Continuous (fun z : ℝ² ↦
        ⟪rotPlane (normalCurvature (lam v) (γ · v) (e₁ · v) (e₂ · v) s),z⟫_ℝ) :=
      continuous_const.inner continuous_id
    have hBf : Continuous (fun z : ℝ² ↦ ⟪loopField L (γ · v) s,z 0 • e₁ s v + z 1 • e₂ s v⟫_ℝ) :=
      continuous_const.inner (((k 0).smul continuous_const).add ((k 1).smul continuous_const))
    exact ((hκ.continuousOn.mul hlog).add hBf.continuousOn).const_mul (1/2)
  let j (z : ℝ²) : (ℝ × P) × ℝ² := ((s,v),z)
  have hjc : Continuous j := continuous_const.prodMk continuous_id
  have hr : ContinuousOn (fun z ↦ Φ s v z - β s v - J z) V :=
    hB.rest.smooth.continuousOn.comp hjc.continuousOn (fun _ hz ↦ ⟨⟨mem_univ _,hv⟩,hz⟩)
  have hβ : ContinuousOn (fun _ : ℝ² ↦ β s v) V := continuousOn_const
  refine ((hr.add hj).add hβ).congr (fun z _ ↦ ?_)
  change Φ s v z = Φ s v z - β s v - J z + J z + β s v
  ring

private theorem phase_exponential {L ρ : ℝ} {K : Set P} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β) {v : P} (hv : v ∈ K) (s : ℝ)
    {z : ℝ²} (hz : z ∈ puncturedDisc ρ) :
    loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) =
      polarUnit z * unitExp (Φ s v z) := by
  simpa only [polarUnit,planeToComplex_apply,unitExp] using hΦ.phase v hv s z hz.1 hz.2

private theorem loop_ray_limit_of_phase {L ρ C : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β) (hB : IsPhaseBounded L ρ 0 C K lam γ e₁ e₂ Φ β)
    {v : P} (hv : v ∈ K) (hLam : 0 < lam v) (s : ℝ) {z : ℝ²} (hz : 0 < ‖z‖) :
    Tendsto (fun t : ℝ ↦ loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (t • z)))
      (𝓝[>] 0) (𝓝 (polarUnit z * unitExp (β s v))) := by
  have hE : Continuous unitExp := by unfold unitExp; fun_prop
  have H := ((hE.continuousAt.tendsto.comp (phase_ray_limit hL hρ hB hv hLam s hz))).const_mul (polarUnit z)
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_ray_mem hρ hz] with t (ht : 0 < t) htρ
  rw [phase_exponential hΦ hv s htρ,polarUnit_smul ht]
  rfl

private theorem unitExp_difference {a b : ℝ} (h : unitExp a = unitExp b) :
    unitExp (a-b) = unitExp 0 := by
  have hb : unitExp b ≠ 0 := norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num)
  rw [sub_eq_add_neg,unitExp_add,unitExp_neg,h,mul_inv_cancel₀ hb]
  simp [unitExp]

private theorem constant_exponential {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) {f : E → ℝ}
    (hf : ContinuousOn f S) (he : ∀ x ∈ S, unitExp (f x) = unitExp 0)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hd (p : E) (hp : p ∈ S) : HasFDerivWithinAt f (0 : E →L[ℝ] ℝ) S p := by
    have H : ∀ᶠ q in 𝓝[S] p, unitExp (f q) = unitExp (f p) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (he q hq).trans (he p hp).symm
    have hl := unitExp_eventually_eq (hf p hp) continuousWithinAt_const rfl H
    exact (hasFDerivWithinAt_const (f p) p S).congr_of_eventuallyEq hl rfl
  exact hS.is_const_of_fderivWithin_eq_zero
    (fun p hp ↦ (hd p hp).differentiableWithinAt)
    (fun p hp ↦ (hd p hp).fderivWithin (hu p hp)) hx hy

set_option maxHeartbeats 1600000 in
/-- I1: the relative phase is unique up to a multiple of `2π`, and so is the number of turns of the frame. -/
theorem relative_phase_unique {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m ρ₀ : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ₀ : 0 < ρ₀) {M C : ℝ} {M' : ℕ → ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ Φ' : ℝ → P → ℝ² → ℝ} {β β' : ℝ → P → ℝ} {n n' : ℤ} (hK : Convex ℝ K) (hK' : K.Nonempty) (hu : UniqueDiffOn ℝ K) (hγ : IsTubeFamily L 7 M' m K lam γ e₁ e₂) :
    let f : ℤ → ℝ → P → ℝ³ × ℝ³ := fun n s v ↦ ((turnFrame L n (e₁ · v) (e₂ · v)).1 s, (turnFrame L n (e₁ · v) (e₂ · v)).2 s)
    IsRelativePhase L ρ₀ K γ (fun s v ↦ (f n s v).1) (fun s v ↦ (f n s v).2) Φ β → IsRelativePhase L ρ₀ K γ (fun s v ↦ (f n' s v).1) (fun s v ↦ (f n' s v).2) Φ' β' →
    IsPhaseBounded L ρ₀ 0 M K lam γ (fun s v ↦ (f n s v).1) (fun s v ↦ (f n s v).2) Φ β → IsPhaseBounded L ρ₀ 0 C K lam γ (fun s v ↦ (f n' s v).1) (fun s v ↦ (f n' s v).2) Φ' β' →
      n = n' ∧ ∃ j : ℤ, ∀ s, ∀ v ∈ K, β' s v = β s v + 2 * Real.pi * j ∧ ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → Φ' s v z = Φ s v z + 2 * Real.pi * j := by
  intro f hΦ hΦ' hB hB'
  let a (s : ℝ) := turnFrequency L n*s
  let a' (s : ℝ) := turnFrequency L n'*s
  let q (s : ℝ) := a s-a' s
  let D (p : ℝ × P) := q p.1 + β' p.1 p.2 - β p.1 p.2
  have speed_pos (v : P) (hv : v ∈ K) : 0 < lam v :=
    hm.trans_le (PhaseKernel.chord_speed_lower hL hγ hv 0)
  have hD (s : ℝ) (v : P) (hv : v ∈ K) : unitExp (D (s,v)) = unitExp 0 := by
    let z := radialAnchor ρ₀
    let z' := planeRotation (q s) z
    have hz : 0 < ‖z‖ := (radialAnchor_mem hρ₀).1
    have hz' : 0 < ‖z'‖ := by rw [show ‖z'‖ = ‖z‖ from (planeRotation (q s)).norm_map z]; exact hz
    have H := loop_ray_limit_of_phase hL hρ₀ hΦ hB hv (speed_pos v hv) s hz
    have H' := loop_ray_limit_of_phase hL hρ₀ hΦ' hB' hv (speed_pos v hv) s hz'
    have hTube (t : ℝ) :
        tubePoint (γ · v) (fun u ↦ (f n u v).1) (fun u ↦ (f n u v).2) s (t • z) =
        tubePoint (γ · v) (fun u ↦ (f n' u v).1) (fun u ↦ (f n' u v).2) s (t • z') := by
      change tubePoint (γ · v) (turnFrame L n (e₁ · v) (e₂ · v)).1
          (turnFrame L n (e₁ · v) (e₂ · v)).2 s (t • z) =
        tubePoint (γ · v) (turnFrame L n' (e₁ · v) (e₂ · v)).1
          (turnFrame L n' (e₁ · v) (e₂ · v)).2 s (t • z')
      rw [turn_tubePoint,turn_tubePoint,map_smul,map_smul]
      change _ = tubePoint (γ · v) (e₁ · v) (e₂ · v) s
        (t • planeRotation (a' s) (planeRotation (q s) z))
      rw [← planeRotation_add,show a' s+q s = a s by dsimp [q]; ring]
    have hSame := tendsto_nhds_unique
      (H.congr (fun t ↦ congrArg (loopPhase L (γ · v)) (hTube t))) H'
    have he : unitExp (β s v) = unitExp (q s + β' s v) := by
      apply mul_left_cancel₀ (polarUnit_nonzero hz)
      simpa only [z',polarUnit_rotation,unitExp_add,mul_assoc,mul_left_comm (unitExp (q s))] using hSame
    exact unitExp_difference he.symm
  have hq : Continuous q := (continuous_const.mul continuous_id).sub (continuous_const.mul continuous_id)
  have hDc : ContinuousOn D (univ ×ˢ K) :=
    (((hq.comp continuous_fst).continuousOn).add hΦ'.smooth_axis.continuousOn).sub
      hΦ.smooth_axis.continuousOn
  have hDexp (p : ℝ × P) (hp : p ∈ univ ×ˢ K) : unitExp (D p) = unitExp 0 := hD p.1 p.2 hp.2
  obtain ⟨v₀,hv₀⟩ := hK'
  have hv₀' : ((0:ℝ),v₀) ∈ univ ×ˢ K := ⟨mem_univ _,hv₀⟩
  obtain ⟨j,hj⟩ := unitExp_eq_iff.mp (hD 0 v₀ hv₀)
  have hDconst (s : ℝ) (v : P) (hv : v ∈ K) : D (s,v) = 2*Real.pi*j := by
    exact (constant_exponential (convex_univ.prod hK) (uniqueDiffOn_univ.prod hu)
      hDc hDexp ⟨mem_univ _,hv⟩ hv₀').trans (by simpa only [zero_add] using hj)
  have hTurn : n = n' := by
    have hshift : D (0+L,v₀) = D (0,v₀) := (hDconst (0+L) v₀ hv₀).trans (hDconst 0 v₀ hv₀).symm
    change (turnFrequency L n * (0+L) - turnFrequency L n' * (0+L)) +
      β' (0+L) v₀ - β (0+L) v₀ =
      (turnFrequency L n * 0 - turnFrequency L n' * 0) + β' 0 v₀ - β 0 v₀ at hshift
    rw [turnAngle_shift hL,turnAngle_shift hL,(hΦ.periodic v₀ hv₀ 0).1,
      (hΦ'.periodic v₀ hv₀ 0).1] at hshift
    have ht : (n:ℝ) * (2*Real.pi) = (n':ℝ) * (2*Real.pi) := by linarith only [hshift]
    exact_mod_cast mul_right_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) ht
  refine ⟨hTurn,j,fun s v hv ↦ ?_⟩
  have hAxis : β' s v = β s v + 2*Real.pi*j := by
    have H := hDconst s v hv
    change (turnFrequency L n*s-turnFrequency L n'*s) + β' s v - β s v = _ at H
    rw [hTurn,sub_self,zero_add] at H
    linarith only [H]
  refine ⟨hAxis,fun z hz hzρ ↦ ?_⟩
  have hExp (y : ℝ²) (hy : y ∈ puncturedDisc ρ₀) : unitExp (Φ' s v y) = unitExp (Φ s v y) := by
    have h₀ := phase_exponential hΦ hv s hy
    have h₁ := phase_exponential hΦ' hv s hy
    rw [hTurn] at h₀
    exact mul_left_cancel₀ (polarUnit_nonzero hy.1) (h₁.symm.trans h₀)
  let I := Ioo (0:ℝ) (ρ₀/‖z‖)
  have hI : (1:ℝ) ∈ I := ⟨zero_lt_one,(lt_div_iff₀ hz).2 (by simpa using hzρ)⟩
  have hMap : MapsTo (fun t : ℝ ↦ t • z) I (puncturedDisc ρ₀) := by
    intro t ht
    change 0 < ‖t • z‖ ∧ ‖t • z‖ < ρ₀
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact ⟨mul_pos ht.1 hz,(lt_div_iff₀ hz).mp ht.2⟩
  let d (t : ℝ) := Φ' s v (t • z)-Φ s v (t • z)
  have hLam := (speed_pos v hv)
  have hd : ContinuousOn d I :=
    ((phase_continuous_punctured hB' hv hL hLam s).comp
      (continuous_id.smul continuous_const).continuousOn hMap).sub
    ((phase_continuous_punctured hB hv hL hLam s).comp
      (continuous_id.smul continuous_const).continuousOn hMap)
  have hDE (t : ℝ) (ht : t ∈ I) : unitExp (d t) = unitExp 0 :=
    unitExp_difference (hExp _ (hMap ht))
  have hdConst (t : ℝ) (ht : t ∈ I) : d t = d 1 :=
    constant_exponential (convex_Ioo 0 _) (uniqueDiffOn_Ioo _ _) hd hDE ht hI
  have hdLimit := (phase_ray_limit hL hρ₀ hB' hv hLam s hz).sub (phase_ray_limit hL hρ₀ hB hv hLam s hz)
  have hevent : d =ᶠ[𝓝[>] 0] fun _ ↦ d 1 := by
    have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ρ₀/‖z‖ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hρ₀ hz))
    filter_upwards [self_mem_nhdsWithin,hupper] with t ht ht' using hdConst t ⟨ht,ht'⟩
  have hEq : d 1 = β' s v-β s v := tendsto_nhds_unique
    (tendsto_const_nhds.congr' hevent.symm) hdLimit
  dsimp only [d] at hEq
  simp only [one_smul] at hEq
  linarith only [hEq,hAxis]

end GPFilament
