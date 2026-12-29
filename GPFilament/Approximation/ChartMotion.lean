/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionForced
public import GPFilament.Approximation.ChartMotionFamilyRates

/-! # The geometry and physical rates of a family of charts -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff NNReal

namespace GPFilament

open ChartMotion MotionTaylor PhaseKernel FieldRecovery FieldMaps FieldChart Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem empty_geometry {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (B : ℕ → ℝ)
    (f : ℝ → P → E) : IsBoundedFamily k B ∅ f :=
  ⟨fun _ h ↦ False.elim h.2,fun _ _ _ h ↦ False.elim h.2⟩

private theorem empty_chart {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L ρ₁ : ℝ} {k : ℕ} {C : ℝ} {m : ℝ} {b : P → Background} {u : ℝ → P → ℝ² × ℝ} :
    ∃ (g : ℝ → P → ℝ) (lam : P → ℝ), IsChartFamily L ρ₁ ∅ b u g lam ∧
      IsTubeFamily L k (fun _ ↦ C) m ∅ lam (fun s v ↦ (chartGeometry L b u g lam s v).1)
        (fun s v ↦ (chartGeometry L b u g lam s v).2.1.1)
        (fun s v ↦ (chartGeometry L b u g lam s v).2.1.2) := by
  refine ⟨0,0,fun _ h ↦ False.elim h,⟨fun _ h ↦ False.elim h,fun _ h ↦ False.elim h,
    fun _ h ↦ False.elim h, empty_geometry .., empty_geometry .., empty_geometry ..⟩⟩

private theorem input_bounded {L R r 𝔞 δ 𝔠 β : ℝ} [Fact (0 < L)] {b : Background}
    {f : ℝ → ℝ²} (hb : b.IsSmooth L 𝔞) (hB : b.IsBounded L R δ 𝔠)
    (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (h₀ : ∀ s, ‖f s‖ < r)
    (h₁ : ∀ s, ‖deriv f s‖ < r) (hβ : |β| < r) :
    input L b f β δ 𝔠 ∈ FieldClosed.bounded L r R := by
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [read_input L hb hf hp]
  exact ⟨fun i hi ↦ (chart_low_strict (h₀ s) (h₁ s) hβ i hi).le, chart_high_bound hb hB f β s⟩

set_option maxHeartbeats 6000000 in
/-- A7: the curves, frames and speeds of a family of small states. They have the bounds of the states, also for a rate `κ ∂_e` in a direction `e` of the parameters, and an
increment `h` of the states of size `η` changes them and their rates by at most `C η`. -/
theorem chart_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∃ m > 0, ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {δ 𝔠 : ℝ} {K : Set P} {b : P → Background} {u : ℝ → P → ℝ² × ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ →
      Convex ℝ K → UniqueDiffOn ℝ K → IsBackgroundFamily L R 𝔞 δ 𝔠 (k + 1) N K b → IsGraphFamily L r K u → IsBoundedFamily (k + 9) (fun _ ↦ N) K u →
      let HasRate : ℝ → P → Prop := fun κ e ↦ IsBoundedFamily (k + 1) (fun _ ↦ N) K (fun s v ↦ κ • fderivWithin ℝ (fun v ↦ (backgroundJet (b v) δ 𝔠 s, (b v).c s)) K v e) ∧
        IsBoundedFamily (k + 9) (fun _ ↦ N) K (fun s v ↦ κ • fderivWithin ℝ (u s) K v e)
      ∃ (g : ℝ → P → ℝ) (lam : P → ℝ), IsChartFamily L ρ₁ K b u g lam ∧
        IsTubeFamily L k (fun _ ↦ C) m K lam (fun s v ↦ (chartGeometry L b u g lam s v).1) (fun s v ↦ (chartGeometry L b u g lam s v).2.1.1)
          (fun s v ↦ (chartGeometry L b u g lam s v).2.1.2) ∧
        IsBoundedFamily k (fun _ ↦ C) K (chartGeometry L b u g lam) ∧
        (∀ κ e, HasRate κ e → IsBoundedFamily k (fun _ ↦ C) K fun s v ↦ κ • fderivWithin ℝ (chartGeometry L b u g lam s) K v e) ∧
        ∀ {η : ℝ} {h : ℝ → P → ℝ² × ℝ} {g' : ℝ → P → ℝ} {lam' : P → ℝ}, 0 ≤ η → η ≤ 1 → IsGraphFamily L r K (u + h) → IsBoundedFamily (k + 9) (fun _ ↦ η) K h →
          IsChartFamily L ρ₁ K b (u + h) g' lam' →
          let D : ℝ → P → ℝ³ × (ℝ³ × ℝ³) × ℝ := chartGeometry L b (u + h) g' lam' - chartGeometry L b u g lam
          IsBoundedFamily k (fun _ ↦ C * η) K D ∧
          ∀ κ e, HasRate κ e → IsBoundedFamily (k + 9) (fun _ ↦ η) K (fun s v ↦ κ • fderivWithin ℝ (h s) K v e) →
            IsBoundedFamily k (fun _ ↦ C * η) K fun s v ↦ κ • fderivWithin ℝ (D s) K v e := by
  classical
  by_cases hR : 0 < R
  swap
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,1,zero_lt_one,fun k N ↦ ⟨1,?_⟩⟩
    intro δ 𝔠 K b u _ _ _ _ hb _ _ HasRate
    have hK : K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hR ((background_bound_one (hb.slice v hv).1 (hb.slice v hv).2).trans' zero_lt_one)
    subst K
    obtain ⟨g,lam,hg,ht⟩ := empty_chart (L := L) (ρ₁ := ρ₁) (k := k) (C := 1) (m := 1) (b := b) (u := u)
    exact ⟨g,lam,hg,ht,empty_geometry ..,fun _ _ _ ↦ empty_geometry ..,
      fun _ _ _ _ _ ↦ ⟨empty_geometry .., fun _ _ _ _ ↦ empty_geometry ..⟩⟩
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,hrσ,hrec⟩ := exists_recoveredGraph S h𝔾 hR hσ
  refine ⟨r,hr,hrρ,R⁻¹/2,by positivity,?_⟩
  intro k N
  let B := max N 0
  let D := B+1
  let D₀ : NNReal := ⟨D,by dsimp [D,B]; linarith [le_max_right N (0:ℝ)]⟩
  let Base : Set (Path L InputJet) := {u | (∀ x, ‖u x‖ ≤ D₀) ∧ LipschitzWith D₀ u}
  let Mid := Base ∩ FieldClosed.bounded L r R
  let T := Mid ∩ frameMargin S
  let O := loopFrameDomain S
  have hMid : IsCompact Mid := (compact_lipschitz_circle D₀).inter_right (FieldClosed.bounded_closed r R)
  have hMidO : Mid ⊆ chartReady S := fun u hu ↦ FieldClosed.bounded_ready S hrσ hu.2
  have hT : IsCompact T := frameMargin_compact S hMid hMidO
  have hTO : T ⊆ O := fun u hu ↦ frameMargin_subset S ⟨hMidO hu.1,hu.2⟩
  have hO : IsOpen O := loopFrameDomain_open S
  let F : Path L InputJet → GeometryValue :=
    (ContinuousMap.evalCLM ℝ (0 : AddCircle L)) ∘ geometryMap S
  have hF : ContDiffOn ℝ ∞ F O :=
    (ContinuousMap.evalCLM ℝ (0 : AddCircle L)).contDiff.comp_contDiffOn (geometryMap_built S).1
  obtain ⟨C,hC,hcomp⟩ := compact_composition (Z := ℝ × P) hO hF hT hTO k
    (show 0 ≤ B by exact le_max_right _ _)
  let C₁ := C+B
  have hC₁ : C ≤ C₁ := by
    dsimp only [C₁]
    linarith [le_max_right N (0:ℝ)]
  refine ⟨C₁,?_⟩
  intro δ 𝔠 K b u _ _ hK hKu hb hu hJu HasRate
  by_cases hKne : K.Nonempty
  swap
  · have hKe : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    subst K
    obtain ⟨g,lam,hg,ht⟩ := empty_chart (L := L) (ρ₁ := ρ₁) (k := k) (C := C₁) (m := R⁻¹/2) (b := b) (u := u)
    exact ⟨g,lam,hg,ht,empty_geometry ..,fun _ _ _ ↦ empty_geometry ..,
      fun _ _ _ _ _ ↦ ⟨empty_geometry .., fun _ _ _ _ ↦ empty_geometry ..⟩⟩
  let Z := Domain K
  have hZ : UniqueDiffOn ℝ Z := uniqueDiffOn_univ.prod hKu
  have hZc : Convex ℝ Z := convex_univ.prod hK
  let d (x : ℝ × P) := backgroundJet (b x.2) δ 𝔠 x.1
  let base := baseGeometry b
  have hBG : ContDiffOn ℝ ∞ (backgroundPair b δ 𝔠) Z := hb.jet.smooth.prodMk hb.curve.smooth
  let OJ (u : ℝ → P → ℝ² × ℝ) := circleFamily L (chartInputFamily d u)
  have hd : JetBound (k+1) Z d B := (familyJet hKne hb.jet).mono (le_max_left N 0)
  have hbase : JetBound k Z base B := by
    have H := ((familyJet hKne hb.curve).of_le_order (by omega : k ≤ k+1)).mono (le_max_left N 0)
    have H₀ : JetBound k Z (fun _ ↦ (0 : (ℝ³ × ℝ³) × ℝ)) 0 := by
      simpa only [norm_zero] using JetBound.const (N := k) (S := Z) (0 : (ℝ³ × ℝ³) × ℝ)
    exact (H.pair H₀ hZ).mono (max_le le_rfl H.nonneg)
  have hdp : PeriodicFamily L K d := backgroundFamily_periodic (fun v hv ↦ (hb.slice v hv).1)
  have prep (u₀ : ℝ → P → ℝ² × ℝ) (hu₀ : IsGraphFamily L r K u₀)
      (hus : ContDiffOn ℝ ∞ (uncurry u₀) Z) :
      ∃ (g₀ : ℝ → P → ℝ) (l₀ : P → ℝ), IsChartFamily L ρ₁ K b u₀ g₀ l₀ := by
    have H (v : P) (hv : v ∈ K) : ∃ p : (ℝ → ℝ) × ℝ,
        (b v).IsChart L ρ₁ (fun s ↦ (u₀ s v).1) (u₀ 0 v).2 p.1 p.2 := by
      have hs := state_small hus (fun w hw ↦ (hu₀ w hw).2.2) 1 (by norm_num) hv
      exact (h𝔾.chart (hb.slice v hv).1 (hb.slice v hv).2
        (f := fun s ↦ (u₀ s v).1) (β := (u₀ 0 v).2)
        (contDiff_fst.comp (slice_smooth hus hv)) (fun s ↦ congrArg Prod.fst ((hu₀ v hv).1 s))
        (fun s i hi ↦ (by simpa only [one_smul] using (hs.1 s i hi).trans_le hrρ))
        (by simpa only [one_mul] using hs.2.trans_le hrρ)).2.exists
    let Q (v : P) := if hv : v ∈ K then (H v hv).choose else (0,0)
    exact ⟨fun s v ↦ (Q v).1 s,fun v ↦ (Q v).2,fun v hv ↦ by
      dsimp only [Q]
      rw [dite_eq_left hv]
      exact (H v hv).choose_spec⟩
  have recovered (u₀ : ℝ → P → ℝ² × ℝ) (hu₀ : IsGraphFamily L r K u₀)
      (hus : ContDiffOn ℝ ∞ (uncurry u₀) Z)
      {g₀ : ℝ → P → ℝ} {l₀ : P → ℝ} (hc : IsChartFamily L ρ₁ K b u₀ g₀ l₀)
      {v : P} (hv : v ∈ K) :
      RecoveredGraph S (b v) (fun s ↦ (u₀ s v).1) (g₀ · v) (u₀ 0 v).2 (l₀ v) δ 𝔠 := by
    have hs := state_small hus (fun w hw ↦ (hu₀ w hw).2.2) 1 (by norm_num) hv
    exact hrec (hb.slice v hv).1 (hb.slice v hv).2 (hc v hv) (by simpa only [one_smul] using hs.1)
      (by simpa only [one_mul] using hs.2)
  have orbit (u₀ : ℝ → P → ℝ² × ℝ) (hu₀ : IsGraphFamily L r K u₀)
      (hus : JetBound (k+9) Z (uncurry u₀) D) :
      JetBound (k+1) Z (OJ u₀) D ∧ MapsTo (OJ u₀) Z T := by
    have hstate := inputFamily_jet hKu hus (hd.mono (by dsimp [D]; linarith))
    have hper := inputFamily_periodic (L := L) (fun v hv ↦ (hu₀ v hv).1) hdp
    refine ⟨circleFamily_bound hK hKu hstate hper,?_⟩
    obtain ⟨g₀,l₀,hc⟩ := prep u₀ hu₀ hus.smooth
    intro x hx
    have hR₀ := recovered u₀ hu₀ hus.smooth hc hx.2
    let J₀ := input L (b x.2) (fun s ↦ (u₀ s x.2).1) (u₀ 0 x.2).2 δ 𝔠
    have he : OJ u₀ x = translateCircle x.1 J₀ :=
      circleFamily_state hstate.smooth hper (fun v hv ↦ (hu₀ v hv).2.1) hx
    have hs := state_small hus.smooth (fun v hv ↦ (hu₀ v hv).2.2) 1 (by norm_num) hx.2
    have H₀ (s : ℝ) : ‖(u₀ s x.2).1‖ < r := by simpa only [one_smul,iteratedDeriv_zero] using hs.1 s 0 (by decide)
    have H₁ (s : ℝ) : ‖deriv (fun s ↦ (u₀ s x.2).1) s‖ < r := by
      simpa only [one_smul,iteratedDeriv_one] using hs.1 s 1 (by decide)
    have hf := (hc x.2 hx.2).graph_smooth
    have hβ : |(u₀ 0 x.2).2| < r := by simpa only [one_mul] using hs.2
    have hInside : J₀ ∈ FieldClosed.bounded L r R :=
      input_bounded (hb.slice x.2 hx.2).1 (hb.slice x.2 hx.2).2 hf.1 hf.2 H₀ H₁ hβ
    have hmargin := frameMargin_actual S (hb.slice x.2 hx.2).1 (hb.slice x.2 hx.2).2 (hc x.2 hx.2) hR₀
    exact ⟨⟨circleFamily_compact hKu (hstate.of_le_order (by omega)) hper hx,
      he.symm ▸ FieldClosed.bounded_translate x.1 hInside⟩,
      he.symm ▸ frameMargin_translate S x.1 hR₀.loopDomain.1 hmargin⟩
  have eval (u₀ : ℝ → P → ℝ² × ℝ) (hu₀ : IsGraphFamily L r K u₀)
      (hus : ContDiffOn ℝ ∞ (uncurry u₀) Z) {g₀ : ℝ → P → ℝ} {l₀ : P → ℝ}
      (hc : IsChartFamily L ρ₁ K b u₀ g₀ l₀) :
      EqOn (uncurry (chartGeometry L b u₀ g₀ l₀)) (fun x ↦ F (OJ u₀ x) + base x) Z := by
    have hrp := inputFamily_periodic (L := L) (fun v hv ↦ (hu₀ v hv).1) hdp
    intro x hx
    have h := recovered u₀ hu₀ hus hc hx.2
    have hf := (hc x.2 hx.2).graph_smooth
    let J₀ := input L (b x.2) (fun s ↦ (u₀ s x.2).1) (u₀ 0 x.2).2 δ 𝔠
    have hs : ContDiffOn ℝ ∞ (chartInputFamily d u₀) Z :=
      (inputFamily_smooth hKu hus hd.smooth)
    have he : OJ u₀ x = translateCircle x.1 J₀ :=
      circleFamily_state hs hrp (fun v hv ↦ (hu₀ v hv).2.1) hx
    change chartGeometry L b u₀ g₀ l₀ x.1 x.2 = geometryMap S (OJ u₀ x) 0 + base x
    rw [he,(geometryMap_built S).2 x.1 J₀ h.loopDomain,translateCircle_apply,zero_add,
      geometryMap_eval S (hb.slice x.2 hx.2).1 hf.1 hf.2 h]
    simp [chartGeometry,base,baseGeometry,sub_add_cancel]

  have huB : JetBound (k+9) Z (uncurry u) B := (familyJet hKne hJu).mono (le_max_left N 0)
  have hp0 : JetBound (k+1) Z (chartInputFamily d u) B := inputFamily_jet hKu huB hd
  let p := OJ u
  have hp : JetBound (k+1) Z p B := circleFamily_bound hK hKu hp0
    (inputFamily_periodic (L := L) (fun v hv ↦ (hu v hv).1) hdp)
  have hM := (orbit u hu (huB.mono (by dsimp [D]; linarith))).2
  obtain ⟨g,lam,hc⟩ := prep u hu hJu.smooth
  have he := eval u hu hJu.smooth hc
  have hz0 : JetBound k Z (fun _ : ℝ × P ↦ (0 : Path L InputJet)) 0 := by
    simpa only [norm_zero] using JetBound.const (N := k) (S := Z) (0 : Path L InputJet)
  have hbG := hcomp (p := p) (a := 0) (v := 0) (w := 0) hZc hZ (show (0:ℝ) ≤ 1 by norm_num) (hp.of_le_order (show k ≤ k+1 by omega)) hz0
    (fun x hx t ht ↦ by
      simpa only [Pi.zero_apply,smul_zero,add_zero] using hM hx)
  have hg0 := jet_congr ((hbG.1.add hbase hZ)) he
  refine ⟨g,lam,hc,?_, ⟨hg0.smooth,hg0.bound⟩, ?_, ?_⟩
  · have hrec (v : P) (hv : v ∈ K) := recovered u hu hJu.smooth hc hv
    refine ⟨fun v hv ↦ (hrec v hv).framed.framed,
      fun v hv ↦ ⟨(hrec v hv).framed.periodic,(hrec v hv).framed.periodic_fst,(hrec v hv).framed.periodic_snd⟩,
      ?_, ?_, ?_, ?_⟩
    · intro v hv s h hh
      have hdd := (hrec v hv).chord_lower s h (abs_le.mp hh)
      have hd' := congrArg norm (dividedDiff_eq (hrec v hv).framed.framed.smooth s h)
      rw [norm_smul, Real.norm_eq_abs] at hd'
      rw [mul_comm]
      change |h| * (R⁻¹ / 2) ≤ ‖(b v).graph (fun s ↦ (u s v).1) (g · v) (s+h) -
        (b v).graph (fun s ↦ (u s v).1) (g · v) s‖
      rw [← hd']
      exact mul_le_mul_of_nonneg_left hdd (abs_nonneg h)
    · exact family_clm_fst hZ hg0
    · exact family_clm_snd_fst_fst hZ hg0
    · exact family_clm_snd_fst_snd hZ hg0
  · intro κ e hRate
    let v := parameterRate K (κ • e) p
    have hv := (chart_rate_jets hK hKu hKne hBG huB.smooth hu (d := d) rfl hdp hRate.1 hRate.2).mono (le_max_left N 0)
    have hbaseR := (background_curve_rate hKu hKne hBG hRate.1).mono (le_max_left N 0)
    have huse := hcomp (p := p) (a := 0) (v := v) (w := 0) hZc hZ (show (0:ℝ) ≤ 1 by norm_num)
      (hp.of_le_order (show k ≤ k+1 by omega)) hz0 (fun x hx t ht ↦ by
      simpa only [Pi.zero_apply,smul_zero,add_zero] using hM hx)
    have hfb := huse.2.2.1 hv
    have hR := jet_congr (hfb.add hbaseR hZ) (fun x hx ↦ geometry_rate_eval hKu hO hF hp.smooth hbase.smooth
      (fun z hz ↦ hTO (hM hz)) he κ e hx)
    exact ⟨hR.smooth,hR.bound⟩
  · intro η h g' lam' hη hη₁ hh hJh hc'
    let a := circleFamily L (chartInputFamily 0 h)
    have hhB := familyJet hKne hJh
    have hhP : PeriodicFamily L K (uncurry h) := graph_increment_periodic hu hh
    have hAZ := inputFamily_jet hKu hhB ((JetBound.const (N := k+1) (S := Z) (0 : BackgroundJet)).mono (by simpa using hη))
    have ha : JetBound (k+1) Z a η := circleFamily_bound hK hKu hAZ (inputFamily_periodic hhP (fun _ _ _ ↦ rfl))
    have hs' : ∀ t ∈ MotionTaylor.unitInterval, JetBound (k+9) Z (uncurry (u+t • h)) D :=
      fun t ht ↦ (huB.add (jet_const_smul hhB hZ (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)) hZ).mono (by dsimp [D]; linarith)
    have hseg (x : ℝ × P) (hx : x ∈ Z) (t : ℝ) (ht : t ∈ MotionTaylor.unitInterval) : p x+t • a x ∈ T := by
      rw [← inputOrbit_add_smul t hJu.smooth hJh.smooth hp0.smooth hAZ.smooth
        (inputFamily_periodic (fun v hv ↦ (hu v hv).1) hdp)
        (inputFamily_periodic hhP (fun _ _ _ ↦ rfl)) hx]
      exact (orbit _ (graph_segment hu hh hJu.smooth hJh.smooth ht) (hs' t ht)).2 hx
    have hnext : EqOn (OJ (u+h)) (p+a) Z := fun x hx ↦ by
      simpa only [one_smul,Pi.add_apply] using inputOrbit_add_smul 1 hJu.smooth hJh.smooth hp0.smooth hAZ.smooth
        (inputFamily_periodic (fun v hv ↦ (hu v hv).1) hdp)
        (inputFamily_periodic hhP (fun _ _ _ ↦ rfl)) hx
    let Δ := uncurry (chartGeometry L b (u+h) g' lam' - chartGeometry L b u g lam)
    have he' := eval (u+h) hh (hJu.smooth.add hJh.smooth) hc'
    have hΔ : EqOn Δ (fun x ↦ F (p x+a x)-F (p x)) Z := by
      intro x hx
      change chartGeometry L b (u+h) g' lam' x.1 x.2 - chartGeometry L b u g lam x.1 x.2 = _
      rw [show chartGeometry L b (u+h) g' lam' x.1 x.2 = _ from he' hx,
        show chartGeometry L b u g lam x.1 x.2 = _ from he hx]
      change F (OJ (u+h) x) + base x - (F (p x) + base x) = F (p x+a x) - F (p x)
      rw [hnext hx,Pi.add_apply]
      abel
    have hcomp' := hcomp (p := p) (a := a) (v := 0) (w := 0) hZc hZ hη₁ (hp.of_le_order (show k ≤ k+1 by omega)) (ha.of_le_order (show k ≤ k+1 by omega)) hseg
    have hD := (jet_congr hcomp'.2.1 hΔ).mono
      (mul_le_mul_of_nonneg_right hC₁ hη)
    refine ⟨⟨hD.smooth,hD.bound⟩,?_⟩
    intro κ e hRate hRate'
    have hv := (chart_rate_jets hK hKu hKne hBG huB.smooth hu (d := d) rfl hdp hRate.1 hRate.2).mono (le_max_left N 0)
    have hw := increment_rate_jets hK hKu hKne hJh.smooth hhP hRate'
    have huse := hcomp (p := p) (a := a) (v := parameterRate K (κ • e) p) (w := parameterRate K (κ • e) a)
      hZc hZ hη₁ (hp.of_le_order (show k ≤ k+1 by omega)) (ha.of_le_order (show k ≤ k+1 by omega)) hseg
    have hrate := huse.2.2.2 hv hw
    have hrate' := (jet_congr hrate (fun x hx ↦ increment_rate_eval hKu hO hF hp.smooth ha.smooth
      hΔ (fun y hy ↦ hTO (hM hy)) (fun y hy ↦ hTO (by simpa using hseg y hy 1 ⟨zero_le_one,le_rfl⟩))
      κ e hx)).mono (mul_le_mul_of_nonneg_right hC₁ hη)
    exact ⟨hrate'.smooth,hrate'.bound⟩

end GPFilament
