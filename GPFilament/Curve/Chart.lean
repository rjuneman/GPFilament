/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartPoint
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-! # The constant-speed chart -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix NNReal

noncomputable section

namespace GPFilament

open ChartPrimitive ChartPoint

private abbrev Input (L : ℝ) := C(AddCircle L, ChartJet)

private abbrev Unknown (L : ℝ) := C(AddCircle L, ℝ) × ℝ

variable {L : ℝ} [Fact (0 < L)]

private def values : Input L × Unknown L →L[ℝ] C(AddCircle L, Point) :=
  pair.comp ((ContinuousLinearMap.fst ℝ (Input L) (Unknown L)).prod
    (pair.comp (((ContinuousLinearMap.fst ℝ C(AddCircle L, ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Input L) (Unknown L))).prod
      ((ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)).comp
        ((ContinuousLinearMap.snd ℝ C(AddCircle L, ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Input L) (Unknown L)))))))

private theorem values_apply (u : Input L) (z : Unknown L) (x : AddCircle L) :
    values (u,z) x = (u x, z.1 x,z.2) := rfl

private def boundedDomain : Set (Input L × Unknown L) := {p | ∀ x, values p x ∈ safe}

private theorem boundedDomain_open : IsOpen (boundedDomain (L := L)) :=
  (isOpen_forall_mem safe_open).preimage values.continuous

private def source (u : Input L) (z : Unknown L) : C(AddCircle L, ℝ) :=
  superposition safe correction (values (u,z))

private theorem source_apply {u : Input L} {z : Unknown L} (h : (u,z) ∈ boundedDomain)
    (x : AddCircle L) : source u z x = correction (u x,z.1 x,z.2) :=
  (superposition_apply correction_smooth.continuousOn h x).trans (congrArg correction (values_apply u z x))

private def bMean : Input L →L[ℝ] ℝ :=
  mean.comp ((EuclideanSpace.proj 4 : ChartJet →L[ℝ] ℝ).compLeftContinuous ℝ (AddCircle L))

private def baseTerm : Input L →L[ℝ] Unknown L :=
  ((ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)).comp bMean).prod 0

private def response : C(AddCircle L, ℝ) →L[ℝ] Unknown L := primitive.prod (-mean)

private def step (u : Input L) (z : Unknown L) : Unknown L := baseTerm u + response (source u z)

private theorem step_smooth : ContDiffOn ℝ ∞ (fun p : Input L × Unknown L ↦ step p.1 p.2) boundedDomain := by
  have hb : ContDiff ℝ ∞ (fun p : Input L × Unknown L ↦ baseTerm p.1) :=
    (baseTerm (L := L)).contDiff.comp (contDiff_fst (F := Unknown L))
  have hv : ContDiffOn ℝ ∞ (fun p : Input L × Unknown L ↦ values (p.1,p.2)) boundedDomain :=
    (values (L := L)).contDiff.contDiffOn
  have hh : ContDiffOn ℝ ∞ (superposition (K := AddCircle L) safe correction)
      {u | ∀ x, u x ∈ safe} :=
    contDiffOn_superposition safe_open correction_smooth
      (fun _ hu x ↦ superposition_apply correction_smooth.continuousOn hu x)
  have hs : ContDiffOn ℝ ∞ (fun p : Input L × Unknown L ↦ source p.1 p.2) boundedDomain :=
    hh.comp hv fun _ hp ↦ hp
  exact hb.contDiffOn.add ((response (L := L)).contDiff.comp_contDiffOn hs)

private theorem bMean_eq (u : Input L) :
    bMean u = circleMean L (fun s : ℝ ↦ u s 4) := rfl

private theorem baseTerm_norm {u : Input L} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, |u x 4| ≤ δ) : ‖baseTerm u‖ ≤ δ := by
  have hb : |bMean u| ≤ δ := by
    rw [bMean_eq]
    exact mean_le fun s _ ↦ h (s : AddCircle L)
  rw [Prod.norm_def, max_le_iff]
  exact ⟨(ContinuousMap.norm_le _ hδ).mpr (fun _ ↦ hb), by simpa [baseTerm] using hδ⟩

private theorem response_bound (g : C(AddCircle L, ℝ)) :
    ‖response g‖ ≤ max (4*L) 1 * ‖g‖ := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(norm_primitive_le g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g)), ?_⟩
  change ‖-mean g‖ ≤ _
  rw [norm_neg]
  exact (norm_mean_le g).trans (by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_max_right (4*L) 1) (norm_nonneg g)))

private theorem domain_open {ρ R : ℝ} : IsOpen (chartDomain L ρ R) := by
  let O : Set ChartJet := {u | (∀ i : Fin 8, i.val < 5 → |u i| < ρ) ∧ ∀ i : Fin 8, 5 ≤ i.val → |u i| < R}
  have e : O = (⋂ i : {i : Fin 8 // i.val < 5}, {u | |u i| < ρ}) ∩
      (⋂ i : {i : Fin 8 // 5 ≤ i.val}, {u | |u i| < R}) := by ext u; simp [O]
  apply isOpen_forall_mem (O := O)
  rw [e]
  refine (isOpen_iInter_of_finite (fun (i : {i : Fin 8 // i.val < 5}) ↦ ?_)).inter
    (isOpen_iInter_of_finite (fun (i : {i : Fin 8 // 5 ≤ i.val}) ↦ ?_))
  · exact isOpen_lt (coord_smooth i.val).continuous.abs continuous_const
  · exact isOpen_lt (coord_smooth i.val).continuous.abs continuous_const

private theorem norm_le_sub_add {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (x-y) y

private theorem invertible_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} (h : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ E - A).IsInvertible := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ↑u⁻¹) ?_ ?_
  · change (1 - A) * (↑u⁻¹ : E →L[ℝ] E) = 1
    rw [← hu, Units.mul_inv]
  · change (↑u⁻¹ : E →L[ℝ] E) * (1 - A) = 1
    rw [← hu, Units.inv_mul]

private theorem solve_smooth {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {D : Set X} (hD : IsOpen D) {U : Set (X × Y)} (hU : IsOpen U)
    {G : X → Y → Y} (hG : ContDiffOn ℝ ∞ (fun p : X × Y ↦ G p.1 p.2) U)
    {r : ℝ} {w : X → Y} (hU' : ∀ x ∈ D, ∀ y, ‖y‖ ≤ r → (x,y) ∈ U)
    (hw : ∀ x ∈ D, ‖w x‖ < r ∧ G x (w x) = w x)
    (hLip : ∀ x ∈ D, ∀ {y z}, ‖y‖ ≤ r → ‖z‖ ≤ r →
      ‖G x y - G x z‖ ≤ (1/2) * ‖y-z‖) : ContDiffOn ℝ ∞ w D := by
  intro x hx
  let y := w x
  have hy : ‖y‖ < r := (hw x hx).1
  let G' (p : X × Y) := G p.1 p.2
  let F (p : X × Y) := p.2 - G' p
  have hg := hG.contDiffAt (hU.mem_nhds (hU' x hx y hy.le))
  have hf : ContDiffAt ℝ ∞ F (x,y) := contDiffAt_snd.sub hg
  have hL : LipschitzOnWith (1/2 : ℝ≥0) (G x) (Metric.closedBall 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have ha' : ‖a‖ ≤ r := by simpa using ha
    have hb' : ‖b‖ ≤ r := by simpa using hb
    simpa [dist_eq_norm] using hLip x hx ha' hb'
  have hn := norm_fderiv_le_of_lipschitzOn ℝ
    (Metric.closedBall_mem_nhds_of_mem (by simpa using hy)) hL
  have hf' : HasFDerivAt F (ContinuousLinearMap.snd ℝ X Y - fderiv ℝ G' (x,y)) (x,y) :=
    (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.sub (hg.differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (G x) y = (fderiv ℝ G' (x,y)).comp (ContinuousLinearMap.inr ℝ X Y) := by
    exact ((hg.differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv
  have hi : ((fderiv ℝ F (x,y)).comp (ContinuousLinearMap.inr ℝ X Y)).IsInvertible := by
    rw [hf'.fderiv, ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr, ← he]
    exact invertible_sub (hn.trans_lt (by norm_num))
  let v := hf.implicitFunction (by simp) hi
  have hv : ContDiffAt ℝ ∞ v x := hf.contDiffAt_implicitFunction (by simp) hi
  have hvx : v x = y := hf.implicitFunction_apply_self (by simp) hi
  have hEq : w =ᶠ[𝓝 x] v := by
    filter_upwards [hD.mem_nhds hx, hf.eventually_apply_implicitFunction (by simp) hi,
      hv.continuousAt.eventually_mem (s := {z : Y | ‖z‖ < r})
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (by
          change ‖v x‖ < r
          rw [hvx]
          exact hy))] with z hz hzE hzv
    have hzero : F (x,y) = 0 := sub_eq_zero.mpr (hw x hx).2.symm
    have hvfix : G z (v z) = v z := (sub_eq_zero.mp (hzE.trans hzero)).symm
    have h := hLip z hz (hw z hz).1.le hzv.le
    rw [(hw z hz).2, hvfix] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w z-v z)]))
  exact (hv.congr_of_eventuallyEq hEq).contDiffWithinAt

private theorem fixed_in_ball {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    {G : Y → Y} {r : ℝ} (hr : 0 < r) (h0 : ‖G 0‖ < r/2)
    (hLip : ∀ {a b}, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖G a - G b‖ ≤ (1/2) * ‖a-b‖) :
    ∃ z, ‖z‖ < r ∧ G z = z := by
  let S := Metric.closedBall (0 : Y) r
  have hz : (0 : Y) ∈ S := by simpa [S] using hr.le
  have hmap : MapsTo G S S := by
    intro z hz'
    have hzr : ‖z‖ ≤ r := by simpa [S] using hz'
    have he := hLip hzr (show ‖(0 : Y)‖ ≤ r by simpa using hr.le)
    have h' := norm_le_sub_add (G z) (G 0)
    simp only [sub_zero] at he
    simpa [S] using (show ‖G z‖ ≤ r by linarith)
  have hc : ContractingWith (1/2 : ℝ≥0) (hmap.restrict G S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    have ha : ‖(a : Y)‖ ≤ r := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp a.2
    have hb : ‖(b : Y)‖ ≤ r := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp b.2
    change dist (G (a : Y)) (G (b : Y)) ≤ _ * dist (a : Y) (b : Y)
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hLip ha hb
  obtain ⟨z,hz',hf,-⟩ := hc.exists_fixedPoint' (IsClosed.isComplete (show IsClosed S from Metric.isClosed_closedBall)) hmap hz (edist_ne_top _ _)
  have he := hLip (show ‖z‖ ≤ r by simpa [S] using hz') (show ‖(0 : Y)‖ ≤ r by simpa using hr.le)
  rw [hf, sub_zero] at he
  exact ⟨z, by linarith [norm_le_sub_add z (G 0)], hf⟩

private theorem step_spec {u : Input L} {z : Unknown L} (h : (u,z) ∈ boundedDomain) :
    step u z = z ↔
      (∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ z.1 s) (chartSpeedRhs (u s) (z.1 s) (1+z.2)) s) ∧
        circleMean L (fun s ↦ z.1 s) = circleMean L (fun s ↦ u s 4) := by
  let q := source u z
  have hq : Continuous (fun s : ℝ ↦ q s) := coe_continuous q
  have hsource (s : ℝ) : chartSpeedRhs (u s) (z.1 s) (1+z.2) = q s + z.2 :=
    (correction_eq _ _).trans (congrArg (· + z.2) (source_apply h _).symm)
  have hfirst (s : ℝ) : (step u z).1 (s : AddCircle L) =
      bMean u + meanPrimitive L (fun r ↦ q r) s := by
    change bMean u + primitive q (s : AddCircle L) = _
    rw [primitive_apply]
  have hsecond : (step u z).2 = -mean q := by simp [step, baseTerm, response, q]
  constructor
  · intro hf
    have hφ (s : ℝ) : z.1 (s : AddCircle L) = bMean u + meanPrimitive L (fun r ↦ q r) s :=
      hf ▸ hfirst s
    have hμ : z.2 = -mean q := hf ▸ hsecond
    refine ⟨fun s ↦ ?_, ?_⟩
    · rw [show (fun t : ℝ ↦ z.1 t) = _ from funext hφ, hsource, hμ, ← sub_eq_add_neg]
      exact (primitive_hasDerivAt (L := L) hq s).const_add _
    · rw [show (fun s : ℝ ↦ z.1 s) = _ from funext hφ, mean_add continuous_const (primitive_continuous hq),
        mean_const, primitive_mean hq, add_zero, bMean_eq]
  · rintro ⟨hd,hM⟩
    have hd' (s : ℝ) : HasDerivAt (fun t : ℝ ↦ z.1 t) (q s + z.2) s := hsource s ▸ hd s
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd' s)
      ((hq.add continuous_const).intervalIntegrable 0 L)
    have hper : z.1 (L : AddCircle L) = z.1 ((0 : ℝ) : AddCircle L) := by
      simpa only [zero_add] using coe_periodic z.1 0
    rw [hper, sub_self] at hh
    have hμ : z.2 = -mean q := by
      have hh' : circleMean L (fun s : ℝ ↦ q s + z.2) = 0 := by rw [circleMean, hh, mul_zero]
      rw [mean_add hq continuous_const, mean_const, mean_apply] at *
      linarith
    have hdiff : (fun s : ℝ ↦ z.1 s - bMean u) = meanPrimitive L (fun s ↦ q s) := by
      refine primitive_unique hq (fun s ↦ ?_) ?_
      · have hd₀ := (hd' s).sub_const (bMean u)
        rwa [hμ, ← sub_eq_add_neg] at hd₀
      · rw [mean_sub (coe_continuous z.1) continuous_const, mean_const, hM, bMean_eq, sub_self]
    apply Prod.ext
    · apply ContinuousMap.ext
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        rw [hfirst]
        linarith [congrFun hdiff s]
    · exact hsecond.trans hμ.symm

private theorem step_translate {u : Input L} {z : Unknown L} (h : (u,z) ∈ boundedDomain) (a : ℝ) :
    step (translateCircle a u) (translateCircle a z.1,z.2) =
      (translateCircle a (step u z).1,(step u z).2) := by
  have hh : (translateCircle a u, (translateCircle a z.1,z.2)) ∈ boundedDomain := by
    intro x
    rw [values_apply, translateCircle_apply, translateCircle_apply, ← values_apply]
    exact h _
  have hs : source (translateCircle a u) (translateCircle a z.1,z.2) = translateCircle a (source u z) := by
    ext x
    rw [source_apply hh, translateCircle_apply a (source u z), source_apply h]
    rfl
  have hb : bMean (translateCircle a u) = bMean u := by
    rw [bMean_eq, bMean_eq]
    simp only [translateCircle_apply, ← AddCircle.coe_add]
    exact mean_translate (L := L) (g := fun s : ℝ ↦ u s 4)
      (fun s ↦ congrArg (fun v : ChartJet ↦ v 4) (coe_periodic u s)) a
  apply Prod.ext
  · ext x
    change bMean (translateCircle a u) + primitive (source _ _) x =
      bMean u + primitive (source u z) (x + (a : AddCircle L))
    rw [hb, hs, primitive_translateCircle, translateCircle_apply]
  · change (0 : ℝ) + -mean (source _ _) = 0 + -mean (source u z)
    rw [hs, mean_translateCircle]

set_option maxHeartbeats 1000000 in
/-- The constant-speed constraint determines the tangential graph and common speed. -/
theorem constant_speed_chart {L R : ℝ} [Fact (0 < L)] (hR : 0 < R) :
    ∃ ρ₁ > 0, ∃ ρ > 0, ∃ C : ℝ, ∃ (φ : C(AddCircle L, ChartJet) → C(AddCircle L, ℝ)) (lam : C(AddCircle L, ChartJet) → ℝ),
      ContDiffOn ℝ ∞ φ (chartDomain L ρ R) ∧ ContDiffOn ℝ ∞ lam (chartDomain L ρ R) ∧
      TranslationEquivariant (chartDomain L ρ R) φ ∧ (∀ a, ∀ u ∈ chartDomain L ρ R, lam (translateCircle a u) = lam u) ∧
      ∀ u ∈ chartDomain L ρ R,
        (‖φ u‖ ≤ ρ₁ ∧ |lam u - 1| ≤ ρ₁) ∧
        (∀ x, (chartNormal (u x) (φ u x)).1 ^ 2 + (chartNormal (u x) (φ u x)).2 ^ 2 ≤ 1 / 4 ∧ 1 / 2 < lam u) ∧
        (∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ φ u s) (chartSpeedRhs (u s) (φ u s) (lam u)) s) ∧
        circleMean L (fun s ↦ φ u s) = circleMean L (fun s ↦ u s 4) ∧
        (∀ δ : ℝ, (∀ x, ∀ i : Fin 8, i.val < 5 → |u x i| ≤ δ) → ‖φ u‖ ≤ C * δ ∧ |lam u - 1| ≤ C * δ) ∧
        ∀ (φ' : C(AddCircle L, ℝ)) (lam' : ℝ), ‖φ'‖ ≤ ρ₁ → |lam' - 1| ≤ ρ₁ →
          (∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ φ' s) (chartSpeedRhs (u s) (φ' s) lam') s) →
          circleMean L (fun s ↦ φ' s) = circleMean L (fun s ↦ u s 4) → φ' = φ u ∧ lam' = lam u := by
  classical
  let K := max (4*L) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  let ε := (2*K)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hκε : K * ε = 1/2 := by dsimp [ε]; field_simp
  obtain ⟨r, hr, M, hM, hcontrol⟩ := uniform_control hR.le hε
  let A := 1 + K * (3*M)
  have hA : 0 < A := by dsimp [A]; positivity
  let ρ := min (r/4) (r/(4*A))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : 3*ρ ≤ r := by linarith [min_le_left (r/4) (r/(4*A))]
  have hρA : A*ρ < r/2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (r/4) (r/(4*A))) hA.le
    change A*ρ ≤ A*(r/(4*A)) at h
    rw [show A*(r/(4*A)) = r/4 by field_simp] at h
    linarith
  let D := chartDomain L ρ R
  have hb (u : Input L) (hu : u ∈ D) (x : AddCircle L) :
      (base (u x),0) ∈ background R ∧ ‖u x-base (u x)‖ ≤ r :=
    ⟨base_mem _ hR.le fun i hi ↦ ((hu x).2 i hi).le,
      (base_small _ hρ.le fun i hi ↦ ((hu x).1 i hi).le).trans hρr⟩
  have hs (u : Input L) (hu : u ∈ D) (z : Unknown L) (hz : ‖z‖ ≤ r) : (u,z) ∈ boundedDomain := by
    intro x
    rw [values_apply]
    apply (hcontrol (hb u hu x).1 ?_).1
    have hzz := (max_le_iff.mp (show max ‖z.1‖ ‖z.2‖ ≤ r from hz))
    change max ‖u x-base (u x)‖ (max ‖z.1 x - 0‖ ‖z.2 - 0‖) ≤ r
    simp only [sub_zero, max_le_iff]
    exact ⟨(hb u hu x).2, (z.1.norm_coe_le_norm x).trans hzz.1,hzz.2⟩
  have hLip (u : Input L) (hu : u ∈ D) {v w : Unknown L} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
      ‖step u v - step u w‖ ≤ (1/2) * ‖v-w‖ := by
    have hl (x : AddCircle L) : ‖source u v x - source u w x‖ ≤ ε * ‖v-w‖ := by
      rw [source_apply (hs u hu v hv), source_apply (hs u hu w hw)]
      let f (z : ℝ × ℝ) := correction (u x,z)
      have hd (z : ℝ × ℝ) (hz : z ∈ Metric.closedBall 0 r) :
          HasFDerivAt f (unknownDerivative (u x,z)) z ∧ ‖unknownDerivative (u x,z)‖ ≤ ε := by
        have ht := hcontrol (hb u hu x).1 (show ‖(u x,z) - (base (u x),0)‖ ≤ r from
          max_le (hb u hu x).2 (by simpa using hz))
        have hh := ((correction_smooth.differentiableOn (by simp) _ ht.1).differentiableAt
          (safe_open.mem_nhds ht.1)).hasFDerivAt
        exact ⟨hh.comp z ((hasFDerivAt_const (u x) z).prodMk (hasFDerivAt_id z)),ht.2.1⟩
      have he (z : Unknown L) (hz : ‖z‖ ≤ r) : (z.1 x,z.2) ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        exact ⟨(z.1.norm_coe_le_norm x).trans (le_max_left _ _ |>.trans hz), (le_max_right _ _).trans hz⟩
      have he' : ‖(v.1 x,v.2) - (w.1 x,w.2)‖ ≤ ‖v-w‖ :=
        max_le_max ((v.1-w.1).norm_coe_le_norm x) le_rfl
      exact ((convex_closedBall (0 : ℝ × ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (hd z hz).1.hasFDerivWithinAt) (fun z hz ↦ (hd z hz).2)
        (he w hw) (he v hv)).trans (mul_le_mul_of_nonneg_left he' hε.le)
    have hsrc : ‖source u v - source u w‖ ≤ ε * ‖v-w‖ :=
      (ContinuousMap.norm_le _ (by positivity)).mpr hl
    have he : step u v - step u w = response (source u v - source u w) := by
      simp only [step, map_sub, add_sub_add_left_eq_sub]
    rw [he]
    exact (response_bound _).trans (by
      calc
        K * ‖source u v - source u w‖ ≤ K * (ε * ‖v-w‖) := mul_le_mul_of_nonneg_left hsrc hK.le
        _ = _ := by rw [← mul_assoc, hκε])
  have hstep0 (u : Input L) (hu : u ∈ D) {δ : ℝ} (hδ : 0 ≤ δ)
      (hd : ∀ x, ∀ i : Fin 8, i.val < 5 → |u x i| ≤ δ) : ‖step u 0‖ ≤ A*δ := by
    have hz : ‖(0 : Unknown L)‖ ≤ r := by simpa using hr.le
    have hq : ‖source u 0‖ ≤ (3*M)*δ := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      rw [source_apply (hs u hu 0 hz)]
      let p : Point := (base (u x),0)
      have hp := (hb u hu x).1
      have hs' (z : Point) (hz : z ∈ Metric.closedBall p r) :=
        hcontrol hp (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
      have hpu : (u x, (0 : ℝ × ℝ)) ∈ Metric.closedBall p r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [p, Prod.norm_def] using (hb u hu x).2
      have he := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((correction_smooth.differentiableOn (by simp) z (hs' z hz).1).differentiableAt
          (safe_open.mem_nhds (hs' z hz).1))) (fun z hz ↦ (hs' z hz).2.2)
        (Metric.mem_closedBall_self hr.le) hpu
      rw [background_zero hp, sub_zero] at he
      change ‖correction (u x,0)‖ ≤ _
      refine he.trans ?_
      change M * ‖(u x, (0 : ℝ × ℝ)) - (base (u x),0)‖ ≤ _
      rw [show ‖(u x, (0 : ℝ × ℝ)) - (base (u x),0)‖ = ‖u x-base (u x)‖ by simp [Prod.norm_def]]
      nlinarith [mul_le_mul_of_nonneg_left (base_small _ hδ (hd x)) hM.le]
    exact (norm_add_le _ _).trans ((add_le_add (baseTerm_norm hδ (fun x ↦ hd x 4 (by decide)))
      ((response_bound _).trans (mul_le_mul_of_nonneg_left hq hK.le))).trans_eq (by dsimp [A,K]; ring))
  have hex (u : Input L) (hu : u ∈ D) : ∃ z, ‖z‖ < r ∧ step u z = z :=
    fixed_in_ball hr ((hstep0 u hu hρ.le (fun x i hi ↦ ((hu x).1 i hi).le)).trans_lt hρA) (hLip u hu)
  let sol (u : Input L) : Unknown L := if h : u ∈ D then Classical.choose (hex u h) else 0
  have hsol (u : Input L) (hu : u ∈ D) : ‖sol u‖ < r ∧ step u (sol u) = sol u := by
    simpa only [sol, dite_eq_left hu] using Classical.choose_spec (hex u hu)
  have huniq (u : Input L) (hu : u ∈ D) (z : Unknown L) (hz : ‖z‖ ≤ r) (hf : step u z = z) : z = sol u := by
    have h := hLip u hu hz (hsol u hu).1.le
    rw [hf, (hsol u hu).2] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-sol u)]))
  have hsm : ContDiffOn ℝ ∞ sol D :=
    solve_smooth (G := step) (r := r) domain_open boundedDomain_open step_smooth hs hsol hLip
  have ht (a : ℝ) (u : Input L) (hu : u ∈ D) : translateCircle a u ∈ D ∧
      sol (translateCircle a u) = (translateCircle a (sol u).1,(sol u).2) := by
    let u' : Input L := translateCircle a u
    let z : Unknown L := sol u
    let z' : Unknown L := (translateCircle a z.1,z.2)
    have htu : u' ∈ D := fun x ↦ hu _
    have hnorm : ‖z'.1‖ ≤ ‖z.1‖ :=
      (ContinuousMap.norm_le z'.1 (norm_nonneg z.1)).mpr fun x ↦ z.1.norm_coe_le_norm (x+(a : AddCircle L))
    have hz : ‖z‖ ≤ r := (hsol u hu).1.le
    have hz' : ‖z'‖ ≤ r := by
      change max ‖z'.1‖ ‖z.2‖ ≤ r
      change max ‖z.1‖ ‖z.2‖ ≤ r at hz
      exact (max_le_max hnorm (le_refl ‖z.2‖)).trans hz
    have hfix : step u z = z := (hsol u hu).2
    have htr := step_translate (hs u hu z hz) a
    rw [hfix] at htr
    have he : z' = sol u' := huniq u' htu z' hz' htr
    exact ⟨htu, he.symm⟩

  have hl (a : ℝ) (u : Input L) (hu : u ∈ D) :
      1+(sol (translateCircle a u)).2 = 1+(sol u).2 := by
    rw [(ht a u hu).2]

  have hφt : TranslationEquivariant D (fun u ↦ (sol u).1) := by
    intro a u hu
    refine ⟨(ht a u hu).1, ?_⟩
    change (sol (translateCircle a u)).1 = translateCircle a (sol u).1
    rw [(ht a u hu).2]
  refine ⟨r,hr,ρ,hρ,2*A,(fun u ↦ (sol u).1),(fun u ↦ 1+(sol u).2), hsm.fst,
    contDiffOn_const.add hsm.snd, hφt, hl, fun u hu ↦ ?_⟩
  have hn := (max_le_iff.mp (show max ‖(sol u).1‖ ‖(sol u).2‖ ≤ r from (hsol u hu).1.le))
  have hp := hs u hu _ (hsol u hu).1.le
  have hd := (step_spec hp).mp (hsol u hu).2
  refine ⟨⟨hn.1, by simpa using hn.2⟩, fun x ↦ ?_, hd.1, hd.2, fun δ hδ ↦ ?_, ?_⟩
  · have hh : (u x,(sol u).1 x,(sol u).2) ∈ safe := values_apply u (sol u) x ▸ hp x
    refine ⟨hh.1.le, ?_⟩
    linarith [(abs_lt.mp hh.2).1]
  · have hδ₀ := (abs_nonneg (u 0 0)).trans (hδ 0 0 (by decide))
    have hz : ‖(0 : Unknown L)‖ ≤ r := by simpa using hr.le
    have he := hLip u hu (hsol u hu).1.le hz
    rw [(hsol u hu).2, sub_zero] at he
    have hf : ‖sol u‖ ≤ 2*A*δ := by
      linarith [norm_le_sub_add (sol u) (step u 0), hstep0 u hu hδ₀ hδ]
    exact ⟨(le_max_left _ _).trans hf, by simpa using (le_max_right ‖(sol u).1‖ ‖(sol u).2‖).trans hf⟩
  · intro ψ speed hψ hspeed hderiv haverage
    let z : Unknown L := (ψ,speed-1)
    have hz : ‖z‖ ≤ r := max_le hψ hspeed
    have hf : step u z = z := (step_spec (hs u hu z hz)).mpr ⟨(fun s ↦ by
      change HasDerivAt (fun s : ℝ ↦ ψ s) (chartSpeedRhs (u s) (ψ s) (1+(speed-1))) s
      rw [show 1 + (speed-1) = speed by ring]
      exact hderiv s),haverage⟩
    have H := huniq u hu z hz hf
    exact ⟨congrArg Prod.fst H, by have e := congrArg Prod.snd H; change speed-1 = _ at e; linarith⟩

end GPFilament

end
