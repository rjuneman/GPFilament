/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.ODE.Parameters
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Joint smoothness of linear propagators -/

@[expose] public section

open Set Function Filter
open scoped Topology

noncomputable section

namespace GPFilament.Prelim

universe u v

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ F] [NormedSpace ℝ X] in
private theorem continuousOn_sections {a b : ℝ} {W : Set F} {G : ℝ → F → X}
    (hG : ContinuousOn (uncurry G) (Icc a b ×ˢ W)) {g : F → C(Icc a b, X)}
    (hg : ∀ p ∈ W, ∀ θ : Icc a b, g p θ = G θ p) : ContinuousOn g W := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  let f (z : F × Icc a b) : ℝ × F := (z.2, z.1)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : MapsTo f (W ×ˢ (univ : Set (Icc a b))) (Icc a b ×ˢ W) :=
    fun z hz => ⟨z.2.property, hz.1⟩
  exact (hG.comp hc.continuousOn hm).congr (fun z hz => hg z.1 hz.1 z.2)

private def sectionFamily {a b : ℝ} {W : Set F} {G : ℝ → F → X}
    (hG : ContinuousOn (uncurry G) (Icc a b ×ˢ W)) (p : F) : C(Icc a b, X) := by
  classical
  exact if hp : p ∈ W then
    ⟨fun θ => G θ p, by
      have hf : Continuous (fun θ : Icc a b => (θ.val, p)) := by fun_prop
      exact continuousOn_univ.mp
        (hG.comp hf.continuousOn (fun θ _ => ⟨θ.property, hp⟩))⟩
    else 0

omit [NormedSpace ℝ F] [NormedSpace ℝ X] in
private theorem sectionFamily_apply {a b : ℝ} {W : Set F} {G : ℝ → F → X}
    (hG : ContinuousOn (uncurry G) (Icc a b ×ˢ W)) {p : F} (hp : p ∈ W) (θ : Icc a b) :
    sectionFamily hG p θ = G θ p := by simp [sectionFamily, hp]

private def evaluateSection {a b : ℝ} (f : C(Icc a b, F →L[ℝ] X)) (v : F) :
    C(Icc a b, X) :=
  ⟨fun θ => f θ v, f.continuous.clm_apply continuous_const⟩

private def sectionDerivative (a b : ℝ) :
    C(Icc a b, F →L[ℝ] X) →L[ℝ] F →L[ℝ] C(Icc a b, X) := by
  let : NormedAddCommGroup C(Icc a b, F →L[ℝ] X) := inferInstance
  let : NormedSpace ℝ C(Icc a b, F →L[ℝ] X) := inferInstance
  let : NormedAddCommGroup C(Icc a b, X) := inferInstance
  let : NormedSpace ℝ C(Icc a b, X) := inferInstance
  let L : C(Icc a b, F →L[ℝ] X) →ₗ[ℝ] F →ₗ[ℝ] C(Icc a b, X) :=
    LinearMap.mk₂ ℝ evaluateSection
      (fun f g v => ContinuousMap.ext fun θ => by
        change (f θ + g θ) v = f θ v + g θ v
        rfl)
      (fun c f v => ContinuousMap.ext fun θ => by
        change (c • f θ) v = c • f θ v
        rfl)
      (fun f v w => ContinuousMap.ext fun θ => (f θ).map_add v w)
      (fun c f v => ContinuousMap.ext fun θ => (f θ).map_smul c v)
  have hL (f : C(Icc a b, F →L[ℝ] X)) (v : F) : ‖L f v‖ ≤ 1 * ‖f‖ * ‖v‖ := by
    change ‖evaluateSection f v‖ ≤ 1 * ‖f‖ * ‖v‖
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    intro θ
    exact ((f θ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm θ) (norm_nonneg _))
  exact L.mkContinuous₂ 1 hL

private theorem sectionDerivative_apply {a b : ℝ}
    (f : C(Icc a b, F →L[ℝ] X)) (v : F) (θ : Icc a b) :
    sectionDerivative a b f v θ = f θ v := rfl

private theorem hasFDerivWithinAt_sections {a b : ℝ} {W : Set F} (hW : Convex ℝ W)
    {G : ℝ → F → X} {D : ℝ → F → F →L[ℝ] X}
    (hD : ∀ θ ∈ Icc a b, ∀ p ∈ W, HasFDerivWithinAt (G θ) (D θ p) W p)
    {g : F → C(Icc a b, X)} (hg : ∀ p ∈ W, ∀ θ : Icc a b, g p θ = G θ p)
    {d : F → C(Icc a b, F →L[ℝ] X)} (hd : ∀ p ∈ W, ∀ θ : Icc a b, d p θ = D θ p)
    (hc : ContinuousOn d W) {p : F} (hp : p ∈ W) :
    HasFDerivWithinAt g (sectionDerivative a b (d p)) W p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let : NormedAddCommGroup C(Icc a b, F →L[ℝ] X) := inferInstance
  have hsubc : ContinuousWithinAt (fun q => d q - d p) W p :=
    (hc p hp).sub continuousWithinAt_const
  have hn : Tendsto (fun q => ‖d q - d p‖) (𝓝[W] p) (𝓝 0) := by
    simpa only [ContinuousWithinAt, sub_self, norm_zero] using hsubc.norm
  have hnear : ∀ᶠ q in 𝓝[W] p, ‖d q - d p‖ < ε := hn.eventually_lt tendsto_const_nhds hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let S := W ∩ Metric.ball p r
  have hpS : p ∈ S := ⟨hp, Metric.mem_ball_self hr⟩
  have hs : Convex ℝ S := hW.inter (convex_ball _ _)
  filter_upwards [show S ∈ 𝓝[W] p from inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr))] with q hq
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro θ
  have hsub (x : F) (hx : x ∈ S) :
      ‖D θ x - D θ p‖ ≤ ε := by
    rw [← hd x hx.1 θ, ← hd p hp θ]
    exact ((d x - d p).norm_coe_le_norm θ).trans (hball ⟨hx.2, hx.1⟩).le
  have hfun (x : F) (hx : x ∈ S) :
      HasFDerivWithinAt (fun y => G θ y - D θ p (y - p)) (D θ x - D θ p) S x := by
    exact ((hD θ θ.property x hx.1).sub
      ((D θ p).hasFDerivAt.comp_hasFDerivWithinAt x
        ((hasFDerivWithinAt_id x W).sub_const p))).mono inter_subset_left
  have hv := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hfun hsub hpS hq
  change ‖g q θ - g p θ - sectionDerivative a b (d p) (q - p) θ‖ ≤ _
  rw [hg q hq.1, hg p hp, sectionDerivative_apply, hd p hp]
  convert hv using 1
  simp only [sub_self, map_zero, sub_zero]
  congr 1
  abel

-- Keeping the target universe above that of F makes the induction closed under F →L[ℝ] X.
private theorem contDiffOn_sections_nat {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) {W : Set F} (hW : Convex ℝ W) (hWi : (interior W).Nonempty)
    (n : ℕ) :
    ∀ {Y : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : ℝ → F → Y},
      ContDiffOn ℝ n (uncurry G) (Icc a b ×ˢ W) → ∀ {g : F → C(Icc a b, Y)},
      (∀ p ∈ W, ∀ θ : Icc a b, g p θ = G θ p) → ContDiffOn ℝ n g W := by
  induction n with
  | zero =>
    intro Y _ _ G hG g hg
    exact contDiffOn_zero.mpr (continuousOn_sections hG.continuousOn hg)
  | succ n ih =>
    intro Y _ _ G hG g hg
    have hu := uniqueDiffOn_convex hW hWi
    have hup := (uniqueDiffOn_Icc hab).prod hu
    let j := ContinuousLinearMap.inr ℝ ℝ F
    let D (θ : ℝ) (p : F) :=
      (fderivWithin ℝ (uncurry G) (Icc a b ×ˢ W) (θ, p)).comp j
    have hDs : ContDiffOn ℝ n (uncurry D) (Icc a b ×ˢ W) :=
      (hG.fderivWithin hup (by exact_mod_cast (le_refl (n + 1)))).clm_comp contDiffOn_const
    have hD (θ : ℝ) (hθ : θ ∈ Icc a b) (p : F) (hp : p ∈ W) :
        HasFDerivWithinAt (G θ) (D θ p) W p := by
      have hh := (hG.differentiableOn (by simp) (θ, p) ⟨hθ, hp⟩).hasFDerivWithinAt
      have hi : HasFDerivAt (fun x : F => (θ, x)) j p :=
        (hasFDerivAt_const (c := θ) p).prodMk (hasFDerivAt_id p)
      have hm : MapsTo (fun x : F => (θ, x)) W (Icc a b ×ˢ W) := fun x hx => ⟨hθ, hx⟩
      exact hh.comp p hi.hasFDerivWithinAt hm
    let d := sectionFamily hDs.continuousOn
    have hd (p : F) (hp : p ∈ W) (θ : Icc a b) : d p θ = D θ p :=
      sectionFamily_apply hDs.continuousOn hp θ
    have hdc : ContinuousOn d W := continuousOn_sections hDs.continuousOn hd
    have hder (p : F) (hp : p ∈ W) :
        HasFDerivWithinAt g (sectionDerivative a b (d p)) W p :=
      hasFDerivWithinAt_sections hW hD hg hd hdc hp
    have hdiff : ContDiffOn ℝ n (fun p => sectionDerivative a b (d p)) W := by
      let : NormedAddCommGroup C(Icc a b, Y) := inferInstance
      let : NormedSpace ℝ C(Icc a b, Y) := inferInstance
      let l : C(Icc a b, F →L[ℝ] Y) →L[ℝ] F →L[ℝ] C(Icc a b, Y) := sectionDerivative a b
      exact l.contDiff.comp_contDiffOn (ih hDs hd)
    apply (contDiffOn_succ_iff_fderivWithin (n := (n : WithTop ℕ∞)) hu).2
    exact ⟨fun p hp => (hder p hp).differentiableWithinAt, by simp,
      hdiff.congr (fun p hp => (hder p hp).fderivWithin (hu p hp))⟩

/-- Smoothness on a product with a compact interval gives smoothness into the sup-norm space. -/
theorem contDiffOn_continuousMap {F : Type u} {X : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (hab : a < b) {k : ℕ∞} {W : Set F} (hW : Convex ℝ W)
    (hWi : (interior W).Nonempty) {G : ℝ → F → X}
    (hG : ContDiffOn ℝ k (uncurry G) (Icc a b ×ˢ W)) {g : F → C(Icc a b, X)}
    (hg : ∀ p ∈ W, ∀ θ : Icc a b, g p θ = G θ p) : ContDiffOn ℝ k g W := by
  let e : ULift.{u} X ≃ₗᵢ[ℝ] X := LinearIsometryEquiv.ulift ℝ X
  let up := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let down := e.toContinuousLinearEquiv.toContinuousLinearMap
  let G' (θ : ℝ) (p : F) := up (G θ p)
  let g' (p : F) : C(Icc a b, ULift.{u} X) :=
    ContinuousLinearMap.compLeftContinuous ℝ (Icc a b) up (g p)
  have hG' : ContDiffOn ℝ k (uncurry G') (Icc a b ×ˢ W) :=
    up.contDiff.comp_contDiffOn hG
  have hg' (p : F) (hp : p ∈ W) (θ : Icc a b) : g' p θ = G' θ p :=
    congrArg up (hg p hp θ)
  have hs : ContDiffOn ℝ k g' W :=
    contDiffOn_iff_forall_nat_le.mpr fun n hn =>
      contDiffOn_sections_nat hab hW hWi n (hG'.of_le (by exact_mod_cast hn)) hg'
  have hh := (ContinuousLinearMap.compLeftContinuous ℝ (Icc a b) down).contDiff.comp_contDiffOn hs
  apply hh.congr
  intro p _
  exact ContinuousMap.ext fun θ => (e.apply_symm_apply (g p θ)).symm

private theorem scaled_isPropagator {a b s t : ℝ} {A : ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E →L[ℝ] E} (hU : IsPropagator A a b U)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IsPropagator (fun θ => (t - s) • A (s + θ * (t - s))) 0 1
      (fun θ η => U (s + θ * (t - s)) (s + η * (t - s))) := by
  have hm : MapsTo (fun θ : ℝ => s + θ * (t - s)) (Icc 0 1) (Icc a b) := by
    intro θ hθ
    simpa [AffineMap.lineMap_apply_ring', add_comm] using
      (convex_Icc a b).lineMap_mem hs ht hθ
  refine ⟨fun η hη => hU.self _ (hm hη), fun η hη θ hθ => ?_⟩
  have hd : HasDerivAt (fun x : ℝ => s + x * (t - s)) (t - s) θ := by
    simpa using ((hasDerivAt_id θ).mul_const (t - s)).const_add s
  have hh := (hU.hasDerivWithinAt _ (hm hη) _ (hm hθ)).scomp θ hd.hasDerivWithinAt hm
  exact hh.congr_deriv (by rw [Algebra.smul_mul_assoc])

private theorem joint_on_ball [CompleteSpace E] {a b : ℝ} (hab : a < b) {k : ℕ∞} {V : Set F}
    {A : ℝ → F → E →L[ℝ] E} (hA : ContDiffOn ℝ k (uncurry A) (Icc a b ×ˢ V))
    {U : F → ℝ → ℝ → E →L[ℝ] E}
    (hU : ∀ q ∈ V, IsPropagator (fun t => A t q) a b (U q))
    {q₀ : F} {r : ℝ} (hr : 0 < r) (hrV : Metric.ball q₀ r ⊆ V) :
    ContDiffOn ℝ k (fun p : (ℝ × ℝ) × F => U p.2 p.1.1 p.1.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Metric.ball q₀ r) := by
  let W := (Icc a b ×ˢ Icc a b) ×ˢ Metric.ball q₀ r
  let dur (p : (ℝ × ℝ) × F) := p.1.1 - p.1.2
  let time (θ : ℝ) (p : (ℝ × ℝ) × F) := p.1.2 + θ * dur p
  let G (θ : ℝ) (p : (ℝ × ℝ) × F) := dur p • A (time θ p) p.2
  have hW : Convex ℝ W := ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_ball _ _)
  have hWi : (interior W).Nonempty := by
    let m := (a + b) / 2
    refine ⟨((m, m), q₀), ?_⟩
    change ((m, m), q₀) ∈ interior ((Icc a b ×ˢ Icc a b) ×ˢ Metric.ball q₀ r)
    rw [interior_prod_eq, interior_prod_eq, Metric.isOpen_ball.interior_eq, interior_Icc]
    exact ⟨⟨⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩,
      ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩⟩, Metric.mem_ball_self hr⟩
  have hmap (p : (ℝ × ℝ) × F) (hp : p ∈ W) (θ : ℝ) (hθ : θ ∈ Icc 0 1) :
      time θ p ∈ Icc a b := by
    simpa [time, dur, AffineMap.lineMap_apply_ring', add_comm] using
      (convex_Icc a b).lineMap_mem hp.1.2 hp.1.1 hθ
  have hG : ContDiffOn ℝ k (uncurry G) (Icc 0 1 ×ˢ W) := by
    let f (z : ℝ × ((ℝ × ℝ) × F)) : ℝ × F := (time z.1 z.2, z.2.2)
    have hf : ContDiff ℝ k f := by unfold f time dur; fun_prop
    have hm : MapsTo f (Icc 0 1 ×ˢ W) (Icc a b ×ˢ V) :=
      fun z hz => ⟨hmap z.2 hz.2 z.1 hz.1, hrV hz.2.2⟩
    have hd : ContDiff ℝ k (fun z : ℝ × ((ℝ × ℝ) × F) => dur z.2) := by
      unfold dur
      fun_prop
    exact hd.contDiffOn.smul (hA.comp hf.contDiffOn hm)
  let g := sectionFamily hG.continuousOn
  have hg (p : (ℝ × ℝ) × F) (hp : p ∈ W) (θ : Icc (0 : ℝ) 1) :
      g p θ = G θ p := sectionFamily_apply hG.continuousOn hp θ
  have hgc := contDiffOn_continuousMap zero_lt_one hW hWi hG hg
  let U' (p : (ℝ × ℝ) × F) (θ η : ℝ) := U p.2 (time θ p) (time η p)
  have he (p : (ℝ × ℝ) × F) (hp : p ∈ W) (θ : ℝ) (hθ : θ ∈ Icc 0 1) :
      IccExtend zero_le_one (g p) θ = G θ p := by
    rw [IccExtend_of_mem _ _ hθ]
    exact hg p hp ⟨θ, hθ⟩
  have hU' (p : (ℝ × ℝ) × F) (hp : p ∈ W) :
      IsPropagator (IccExtend zero_le_one (g p)) 0 1 (U' p) := by
    have hu := scaled_isPropagator (hU p.2 (hrV hp.2)) hp.1.2 hp.1.1
    refine ⟨hu.self, fun η hη θ hθ => ?_⟩
    rw [he p hp θ hθ]
    exact hu.hasDerivWithinAt η hη θ hθ
  have hh := IsPropagator.contDiffOn_param zero_le_one hgc hU'
    (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hzero (p : (ℝ × ℝ) × F) : time 0 p = p.1.2 := by simp [time]
  have hone (p : (ℝ × ℝ) × F) : time 1 p = p.1.1 := by simp [time, dur]
  simpa only [U', hzero, hone] using hh

/-- A coefficient of class `C^k` gives joint regularity of class `C^k` in the times and parameter. -/
theorem IsPropagator.contDiffOn_joint [CompleteSpace E] {a b : ℝ} (hab : a < b) {k : ℕ∞}
    {V : Set F} (hV : IsOpen V) {A : ℝ → F → E →L[ℝ] E}
    (hA : ContDiffOn ℝ k (uncurry A) (Icc a b ×ˢ V)) {U : F → ℝ → ℝ → E →L[ℝ] E}
    (hU : ∀ q ∈ V, IsPropagator (fun t => A t q) a b (U q)) :
    ContDiffOn ℝ k (fun p : (ℝ × ℝ) × F => U p.2 p.1.1 p.1.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ V) := by
  intro p hp
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV p.2 hp.2
  have hj := joint_on_ball hab hA hU hr hrV p ⟨hp.1, Metric.mem_ball_self hr⟩
  apply hj.mono_of_mem_nhdsWithin
  have hm : {z : (ℝ × ℝ) × F | z.2 ∈ Metric.ball p.2 r} ∈ 𝓝 p :=
    continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds p.2 hr)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with z hz hz'
  exact ⟨hz'.1, hz⟩

end GPFilament.Prelim
