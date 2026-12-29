/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartVariationMotion
public import GPFilament.Approximation.ChartVariationModel
import GPFilament.Curve.FieldBounds

/-! # Chart variation estimates for the velocity defect -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff NNReal

namespace GPFilament

open ChartVariation ChartMotion MotionTaylor PhaseKernel FieldRecovery FieldMaps FieldChart Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem empty_variation {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {B : ℕ → ℝ} {w : ℝ → P → ℝ³} :
    IsBoundedFamily n B (∅ : Set P) w := by
  refine ⟨?_,fun _ _ _ hp ↦ (Set.notMem_empty _ hp.2).elim⟩
  rw [Set.prod_empty]
  exact contDiffOn_empty

private theorem input_bounded {L R r 𝔞 δ 𝔠 β : ℝ} [Fact (0 < L)] {b : Background}
    {f : ℝ → ℝ²} (hb : b.IsSmooth L 𝔞) (hB : b.IsBounded L R δ 𝔠)
    (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (h₀ : ∀ s, ‖f s‖ < r)
    (h₁ : ∀ s, ‖deriv f s‖ < r) (hβ : |β| < r) :
    input L b f β δ 𝔠 ∈ FieldClosed.bounded L r R := by
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [read_input L hb hf hp]
  exact ⟨fun i hi ↦ (chart_low_strict (h₀ s) (h₁ s) hβ i hi).le, chart_high_bound hb hB f β s⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
/-- A7: the variations of a family of curves with given components `F`. They have the size of `F`, and an increment `h` of the states of size `η` changes them by at most `C η`
times this size. -/
theorem chart_variation_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {δ 𝔠 η a : ℝ} {K : Set P} {b : P → Background} {u h F : ℝ → P → ℝ² × ℝ} {g g' θ θ' : ℝ → P → ℝ} {lam lam' : P → ℝ},
      δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ → 0 ≤ η → η ≤ 1 → 0 ≤ a → Convex ℝ K → UniqueDiffOn ℝ K → IsBackgroundFamily L R 𝔞 δ 𝔠 (k + 1) N K b →
      IsGraphFamily L r K u → IsGraphFamily L r K (u + h) → IsBoundedFamily (k + 9) (fun _ ↦ N) K u → IsBoundedFamily (k + 9) (fun _ ↦ η) K h →
      IsChartFamily L ρ₁ K b u g lam → IsChartFamily L ρ₁ K b (u + h) g' lam' →
      (∀ v ∈ K, Periodic (F · v) L ∧ ∀ s, (F s v).2 = (F 0 v).2) → IsBoundedFamily (k + 9) (fun _ ↦ a) K F →
      (∀ v ∈ K, (b v).IsChartVariation L (fun s ↦ (u s v).1) (g · v) (fun s ↦ (F s v).1) (F 0 v).2 (θ · v)) →
      (∀ v ∈ K, (b v).IsChartVariation L (fun s ↦ ((u + h) s v).1) (g' · v) (fun s ↦ (F s v).1) (F 0 v).2 (θ' · v)) →
      let W : (ℝ → P → ℝ) → ℝ → P → ℝ³ := fun θ s v ↦ (b v).variation (fun s ↦ (F s v).1) (θ · v) s
      IsBoundedFamily k (fun _ ↦ C * a) K (W θ) ∧ IsBoundedFamily k (fun _ ↦ C * a * η) K (W θ' - W θ) := by
  by_cases hR : 0 < R
  swap
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,fun _ _ ↦ ⟨0,?_⟩⟩
    intro δ 𝔠 η a K b u h F g g' θ θ' lam lam' _ _ _ _ _ _ _ hb
    have hKe : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun v hv ↦
      hR ((background_bound_one (hb.slice v hv).1 (hb.slice v hv).2).trans' zero_lt_one))
    subst K
    intros
    exact ⟨empty_variation,empty_variation⟩
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,hrσ,hrec⟩ := exists_recoveredGraph S h𝔾 hR hσ
  refine ⟨r,hr,hrρ,?_⟩
  intro k N
  let B := max N 0
  let D := B+1
  let D₀ : NNReal := ⟨D,by dsimp [D,B]; linarith [le_max_right N (0:ℝ)]⟩
  let Base : Set (Path L InputJet) := {u | (∀ x, ‖u x‖ ≤ D₀) ∧ LipschitzWith D₀ u}
  let Mid := Base ∩ FieldClosed.bounded L r R
  let O := chartSet L σ (R+1)
  have hMid : IsCompact Mid := (compact_lipschitz_circle D₀).inter_right (FieldClosed.bounded_closed r R)
  have hMidO : Mid ⊆ O := fun u hu ↦ (FieldClosed.bounded_ready S hrσ hu.2).1
  have hO : IsOpen O := chartSet_open σ (R+1)
  have hDF := fderiv_smoothOn hO (displacementEval_smooth S)
  obtain ⟨C,hC,hcomp⟩ := compose_compact_model (H := ℝ × P) hO hMid hMidO hDF k
    (show 0 ≤ B by exact le_max_right _ _)
  obtain ⟨I,hI,hinc⟩ := compact_difference (Z := ℝ × P) hO hDF hMid hMidO k
    (show 0 ≤ B by exact le_max_right _ _)
  let C₁ := (2:ℝ)^k * (C+I)
  have hC₀ : (2:ℝ)^k*C ≤ C₁ := by dsimp [C₁]; gcongr; exact le_add_of_nonneg_right hI
  have hC₁ : (2:ℝ)^k*I ≤ C₁ := by dsimp [C₁]; gcongr; exact le_add_of_nonneg_left hC
  refine ⟨C₁,?_⟩
  intro δ 𝔠 η a K b u h F g g' θ θ' lam lam' _ _ hη hη₁ ha hK hKu hb hu hh hJu hJh hc hc' hFp hJF hθ hθ'
  by_cases hKne : K.Nonempty
  swap
  · have hKe : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    subst K
    exact ⟨empty_variation,empty_variation⟩
  let Z := Domain K
  have hZ : UniqueDiffOn ℝ Z := uniqueDiffOn_univ.prod hKu
  have hZc : Convex ℝ Z := convex_univ.prod hK
  let d (x : ℝ × P) := backgroundJet (b x.2) δ 𝔠 x.1
  let OJ (u : ℝ → P → ℝ² × ℝ) := circleFamily L (chartInputFamily d u)
  have hd : JetBound (k+1) Z d B := (familyJet hKne hb.jet).mono (le_max_left N 0)
  have hdp : PeriodicFamily L K d := backgroundFamily_periodic (fun v hv ↦ (hb.slice v hv).1)
  have orbit (u₀ : ℝ → P → ℝ² × ℝ) (hu₀ : IsGraphFamily L r K u₀)
      (hus : JetBound (k+9) Z (uncurry u₀) D) :
      JetBound (k+1) Z (OJ u₀) D ∧ MapsTo (OJ u₀) Z Mid := by
    have hstate := inputFamily_jet hKu hus (hd.mono (by dsimp [D]; linarith))
    have hper := inputFamily_periodic (L := L) (fun v hv ↦ (hu₀ v hv).1) hdp
    refine ⟨circleFamily_bound hK hKu hstate hper,?_⟩
    intro x hx
    let J₀ := input L (b x.2) (fun s ↦ (u₀ s x.2).1) (u₀ 0 x.2).2 δ 𝔠
    have he : OJ u₀ x = translateCircle x.1 J₀ :=
      circleFamily_state hstate.smooth hper (fun v hv ↦ (hu₀ v hv).2.1) hx
    have hs := state_small hus.smooth (fun v hv ↦ (hu₀ v hv).2.2) 1 (by norm_num) hx.2
    have H₀ (s : ℝ) : ‖(u₀ s x.2).1‖ < r := by simpa only [one_smul,iteratedDeriv_zero] using hs.1 s 0 (by decide)
    have H₁ (s : ℝ) : ‖deriv (fun s ↦ (u₀ s x.2).1) s‖ < r := by
      simpa only [one_smul,iteratedDeriv_one] using hs.1 s 1 (by decide)
    have hf := contDiff_fst.comp (slice_smooth hus.smooth hx.2)
    have hfp : Periodic (fun s ↦ (u₀ s x.2).1) L := fun s ↦ congrArg Prod.fst ((hu₀ x.2 hx.2).1 s)
    have hβ : |(u₀ 0 x.2).2| < r := by simpa only [one_mul] using hs.2
    have hInside : J₀ ∈ FieldClosed.bounded L r R :=
      input_bounded (hb.slice x.2 hx.2).1 (hb.slice x.2 hx.2).2 hf hfp H₀ H₁ hβ
    exact ⟨circleFamily_compact hKu (hstate.of_le_order (by omega)) hper hx,
      he.symm ▸ FieldClosed.bounded_translate x.1 hInside⟩
  have huB : JetBound (k+9) Z (uncurry u) B := (familyJet hKne hJu).mono (le_max_left N 0)
  have hp0 : JetBound (k+1) Z (chartInputFamily d u) B := inputFamily_jet hKu huB hd
  let p := OJ u
  have hp : JetBound (k+1) Z p B := circleFamily_bound hK hKu hp0
    (inputFamily_periodic (L := L) (fun v hv ↦ (hu v hv).1) hdp)
  let w := circleFamily L (chartInputFamily 0 h)
  have hhB := familyJet hKne hJh
  have hhP : PeriodicFamily L K (uncurry h) := graph_increment_periodic hu hh
  have hAZ := inputFamily_jet hKu hhB ((JetBound.const (N := k+1) (S := Z) (0 : BackgroundJet)).mono (by simpa using hη))
  have hw : JetBound (k+1) Z w η := circleFamily_bound hK hKu hAZ (inputFamily_periodic hhP (fun _ _ _ ↦ rfl))
  have hs' : ∀ t ∈ MotionTaylor.unitInterval, JetBound (k+9) Z (uncurry (u+t • h)) D :=
    fun t ht ↦ (huB.add (jet_const_smul hhB hZ (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)) hZ).mono (by dsimp [D]; linarith)
  have hseg (x : ℝ × P) (hx : x ∈ Z) (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) : p x+t • w x ∈ Mid := by
    rw [← inputOrbit_add_smul t hJu.smooth hJh.smooth hp0.smooth hAZ.smooth
      (inputFamily_periodic (fun v hv ↦ (hu v hv).1) hdp)
      (inputFamily_periodic hhP (fun _ _ _ ↦ rfl)) hx]
    exact (orbit _ (graph_segment hu hh hJu.smooth hJh.smooth ht) (hs' t ht)).2 hx
  have hnext : EqOn (OJ (u+h)) (p+w) Z := fun x hx ↦ by
    simpa only [one_smul,Pi.add_apply] using inputOrbit_add_smul 1 hJu.smooth hJh.smooth hp0.smooth hAZ.smooth
      (inputFamily_periodic (fun v hv ↦ (hu v hv).1) hdp)
      (inputFamily_periodic hhP (fun _ _ _ ↦ rfl)) hx
  let v := circleFamily L (chartInputFamily 0 F)
  have hFB := familyJet hKne hJF
  have hFP : PeriodicFamily L K (uncurry F) := fun v hv ↦ (hFp v hv).1
  have hFZ := inputFamily_jet hKu hFB
    ((JetBound.const (N := k+1) (S := Z) (0 : BackgroundJet)).mono (by simpa using ha))
  have hperF : PeriodicFamily L K (chartInputFamily 0 F) :=
    inputFamily_periodic hFP (fun _ _ _ ↦ rfl)
  have hv := circleFamily_bound hK hKu hFZ hperF
  have hvEq (z : ℝ × P) (hz : z ∈ Z) : v z =
      translateCircle z.1 (perturbationJet L (fun s ↦ (F s z.2).1) (F 0 z.2).2) := by
    exact circleFamily_state hFZ.smooth hperF (fun w hw ↦ (hFp w hw).2) hz
  have hW (u₀ : ℝ → P → ℝ² × ℝ) (hu₀ : IsGraphFamily L r K u₀)
      (hus : ContDiffOn ℝ ∞ (uncurry u₀) Z) {g₀ θ₀ : ℝ → P → ℝ} {l₀ : P → ℝ}
      (hc₀ : IsChartFamily L ρ₁ K b u₀ g₀ l₀)
      (hθ₀ : ∀ v ∈ K, (b v).IsChartVariation L (fun s ↦ (u₀ s v).1) (g₀ · v)
        (fun s ↦ (F s v).1) (F 0 v).2 (θ₀ · v)) :
      EqOn (uncurry fun s v ↦ (b v).variation (fun s ↦ (F s v).1) (θ₀ · v) s)
        (fun z ↦ fderiv ℝ (displacementEval S) (OJ u₀ z) (v z)) Z := by
    intro z hz
    have hf : IsSmoothPeriodic L (fun s ↦ (u₀ s z.2).1) :=
      ⟨contDiff_fst.comp (slice_smooth hus hz.2),fun s ↦ congrArg Prod.fst ((hu₀ z.2 hz.2).1 s)⟩
    have hy : IsSmoothPeriodic L (fun s ↦ (F s z.2).1) :=
      ⟨contDiff_fst.comp (slice_smooth hJF.smooth hz.2),fun s ↦ congrArg Prod.fst ((hFp z.2 hz.2).1 s)⟩
    have hp₀ := inputFamily_smooth hKu hus hd.smooth
    have hper := inputFamily_periodic (L := L) (fun v hv ↦ (hu₀ v hv).1) hdp
    have he : OJ u₀ z = translateCircle z.1
        (input L (b z.2) (fun s ↦ (u₀ s z.2).1) (u₀ 0 z.2).2 δ 𝔠) :=
      circleFamily_state hp₀ hper (fun v hv ↦ (hu₀ v hv).2.1) hz
    have hs := state_small hus (fun w hw ↦ (hu₀ w hw).2.2) 1 (by norm_num) hz.2
    change (b z.2).variation (fun s ↦ (F s z.2).1) (θ₀ · z.2) z.1 =
      fderiv ℝ (displacementEval S) (OJ u₀ z) (v z)
    rw [he,hvEq z hz]
    exact (displacementEval_deriv S h𝔾 hrρ hrec (hb.slice z.2 hz.2).1 (hb.slice z.2 hz.2).2
      hf hy (by simpa only [one_smul] using hs.1) (by simpa only [one_mul] using hs.2)
      (hc₀ z.2 hz.2) (hθ₀ z.2 hz.2) z.1).symm
  have hm : MapsTo p Z Mid := fun z hz ↦ by
    simpa only [zero_smul,add_zero] using hseg z hz 0 ⟨le_rfl,zero_le_one⟩
  have hbase := hcomp hZ hm (hp.of_le_order (show k ≤ k+1 by omega))
  have hid := hinc hZc hZ hη₁ (hp.of_le_order (show k ≤ k+1 by omega))
    (hw.of_le_order (show k ≤ k+1 by omega)) hseg
  let W := fun (θ : ℝ → P → ℝ) s v ↦ (b v).variation (fun s ↦ (F s v).1) (θ · v) s
  change IsBoundedFamily k (fun _ ↦ C₁*a) K (W θ) ∧ IsBoundedFamily k (fun _ ↦ C₁*a*η) K (W θ'-W θ)
  have hfirst := (jet_eval hbase (hv.of_le_order (show k ≤ k+1 by omega)) hZ).congr
    (hW u hu hJu.smooth hc hθ)
  have hdiff := (jet_eval hid (hv.of_le_order (show k ≤ k+1 by omega)) hZ).congr
    (g := uncurry (W θ'-W θ)) (fun z hz ↦ by
      change W θ' z.1 z.2-W θ z.1 z.2 = _
      rw [show W θ' z.1 z.2 = _ from hW (u+h) hh (hJu.smooth.add hJh.smooth) hc' hθ' hz,
        show W θ z.1 z.2 = _ from hW u hu hJu.smooth hc hθ hz]
      change fderiv ℝ (displacementEval S) (OJ (u+h) z) (v z) -
        fderiv ℝ (displacementEval S) (p z) (v z) = _
      rw [show OJ (u+h) z = p z+w z from hnext hz]
      rfl)
  exact ⟨⟨hfirst.smooth,fun i hi z hz ↦ (hfirst.bound i hi z hz).trans (mul_le_mul_of_nonneg_right hC₀ ha)⟩,
    ⟨hdiff.smooth,fun i hi z hz ↦ (hdiff.bound i hi z hz).trans (by
      calc
        _ = ((2:ℝ)^k*I)*a*η := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ ha) hη)⟩⟩

end GPFilament
