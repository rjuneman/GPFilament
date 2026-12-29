/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularExterior
public import GPFilament.Approximation.StageRegularWave
import GPFilament.Approximation.FarResidualPhase
import GPFilament.Inner.FarFieldPhase
public import GPFilament.Approximation.CutSource
import GPFilament.Linear.MovingCalculus

/-! # The stage source and finite energy of the field -/

@[expose] public noncomputable section

open Set MeasureTheory Function Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian InnerProductSpace Topology

namespace GPFilament.StageRegular

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

variable {W : Set ℝ³} {T : ℝ}

private theorem restrict_direction (hW : IsOpen W) (hT : 0 < T)
    {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (domain univ T))
    (v : Point) :
    EqOn (direction W T v f) (direction univ T v f) (domain W T) := by
  intro p hp
  have hd := ((hf p ⟨mem_univ _,hp.2⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have he := (hd.mono (prod_mono_left (subset_univ _))).fderivWithin (unique hW hT p hp)
  exact DFunLike.congr_fun he v

private theorem linear_direction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hu : UniqueDiffOn ℝ (domain W T))
    {f : Point → E} (hf : ContDiffOn ℝ ∞ f (domain W T)) (A : E →L[ℝ] F)
    {q : Point} (hq : q ∈ domain W T) (v : Point) :
    direction W T v (A ∘ f) q = A (direction W T v f q) := by
  have h := A.hasFDerivAt.comp_hasFDerivWithinAt q
    ((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact DFunLike.congr_fun (h.fderivWithin (hu q hq)) v

private theorem add_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : UniqueDiffOn ℝ (domain W T)) {f g : Point → E}
    (hf : ContDiffOn ℝ ∞ f (domain W T)) (hg : ContDiffOn ℝ ∞ g (domain W T))
    {q : Point} (hq : q ∈ domain W T) (v : Point) :
    direction W T v (f+g) q = direction W T v f q + direction W T v g q := by
  have h := ((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.add
    ((hg q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact DFunLike.congr_fun (h.fderivWithin (hu q hq)) v

theorem square_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
    (hT : 0 < T) (hf : Square univ T f) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ n f (domain univ T) (x,t)‖^2) ∧
      ∫ x, ‖iteratedFDerivWithin ℝ n f (domain univ T) (x,t)‖^2 ≤ (hf.2 n).choose := by
  obtain ⟨a,ha,hA,hh⟩ := (hf.2 n).choose_spec t ht
  rw [integrableOn_univ] at ha
  rw [setIntegral_univ] at hA
  have hc : Continuous (fun x : ℝ³ ↦ ‖iteratedFDerivWithin ℝ n f (domain univ T) (x,t)‖^2) := by
    have hu : UniqueDiffOn ℝ (domain univ T) := unique isOpen_univ hT
    exact ((hf.1.continuousOn_iteratedFDerivWithin (m := n) (by simp) hu).norm.pow 2).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _,ht⟩)
  have he x := pow_le_pow_left₀ (norm_nonneg _) (hh n le_rfl x (mem_univ _)) 2
  have hi := ha.mono' hc.aestronglyMeasurable (.of_forall fun x ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he x))
  exact ⟨hi,(integral_mono hi ha he).trans hA⟩

private theorem memLp_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
    (hT : 0 < T) (hf : Square univ T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun x ↦ f (x,t)) 2 := by
  have hm : MapsTo (fun x : ℝ³ ↦ (x,t)) univ (domain univ T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
  have hc : Continuous (fun x : ℝ³ ↦ f (x,t)) := hf.1.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ hm (mem_univ _))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simpa only [norm_iteratedFDerivWithin_zero] using (square_slice hT hf ht 0).1

private theorem norm_fderiv_bound (D : ℝ³ →L[ℝ] ℂ) : ‖D‖ ≤ ∑ j : Fin 3, ‖D (e j)‖ := by
  apply D.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro x
  rw [Moving.along_eq_sum D x]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_right
    (PiLp.norm_apply_le x j) (norm_nonneg (D (e j)))).trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
/-- The exterior source, the slab bounds, and the energy of the field. -/
theorem field_estimates {L ε r : ℝ} [Fact (0 < L)] (hT : 0 < T) (hε : 0 < ε) (hε₁ : ε < 1)
    {Γ γ : ℝ → ℝ → ℝ³} {B : ℝ} (hB : 1 ≤ B) (hr : r ≤ B)
    (hΓ : ∀ t ∈ Icc 0 (FarResidual.scale ε*T), ∀ s, ‖Γ s t‖ ≤ B)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc 0 T, Periodic (γ · t) L) (hγb : ∀ t ∈ Icc 0 T, ∀ s, ‖γ s t‖ ≤ B)
    {α β : ℝ³ → ℝ → ℝ} (ha : IsOuterRegular T α) (hb : IsOuterRegular T β)
    (hbs : ∀ k, ∃ A, HasSobolevBound T k A β)
    {χ : ℝ³ → ℝ → ℝ} {a : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (domain univ (FarResidual.scale ε*T)))
    (hχ : ContDiffOn ℝ ∞ (uncurry χ) (domain univ (FarResidual.scale ε*T)))
    (hzero : ∀ x, ∀ t ∈ Icc 0 (FarResidual.scale ε*T), U x t = 0 →
      ∀ᶠ p in 𝓝[domain univ (FarResidual.scale ε*T)] (x,t), uncurry χ p = 1)
    (hf : IsExteriorField L T (FarResidual.scale ε) (2/3*r) Γ γ α β χ U)
    (hw : let H (x : ℝ³) (τ : ℝ) := cutResidual ε (FarResidual.scale ε*T) χ U x (FarResidual.scale ε*τ)
      IsExteriorWave L T ε (3/4*r) Γ γ α β (fun x t ↦ (H x t).re) (fun x t ↦ (H x t).im) a)
    (hwave : ∀ x, ∀ t ∈ Icc 0 T, -slabRate T (slabRate T a) x t + (Δ (a · t)) x =
      cutSource ε (FarResidual.scale ε*T) χ U x (FarResidual.scale ε*t)) :
    let c := FarResidual.scale ε
    let H₂ (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) χ U x (c*t)).im
    Square univ T (fast c (cutSource ε (c*T) χ U)) ∧
    Square univ T (uncurry H₂) ∧ Bounded univ T (uncurry H₂) ∧ IsSlabBounded (c*T) U ∧
    IsSlabSobolev (c*T) (gpResidual ε (c*T) U) ∧
    ∀ t ∈ Icc 0 (c*T), MemLp (fderiv ℝ (U · t)) 2 ∧ MemLp (fun x ↦ 1 - ‖U x t‖^2) 2 := by
  intro c H₂
  have hL : 0 < L := Fact.out
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  have hslow := mul_pos hc hT
  let W := exterior (2*B)
  let θ (p : Point) := farPhase L (γ · p.2) p.1
  have hW : IsOpen W := exterior_open _
  have hu := unique hW hT
  have hU' := fast_smooth hc hU
  have hcut := cut_source_smooth hε hslow hU hχ hzero
  have hR := fast_smooth hc (CutSource.residual_smooth hslow hU (ε := ε))
  have hC := fast_smooth hc hcut.1
  have hF := fast_smooth hc hcut.2.1
  let H₁ (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) χ U x (c*t)).re
  have hgap {p : Point} (hp : p ∈ domain W T) (s : ℝ) : B ≤ ‖p.1 - Γ s (c*p.2)‖ := by
    have H := hΓ _ (FarResidual.mul_mem hc hp.2) s
    have hn := norm_le_norm_sub_add p.1 (Γ s (c*p.2))
    have hx : 2*B < ‖p.1‖ := hp.1
    linarith
  have hfield {p : Point} (hp : p ∈ domain W T) :=
    hf p.1 p.2 hp.2 (fun s ↦ (show (2/3:ℝ)*r ≤ B by linarith).trans (hgap hp s))
  have hfar := farPhase_eq hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hper hγb
  have hphase {p : Point} (hp : p ∈ domain W T) :=
    hfar.2 p.2 hp.2 p.1 ((show B ≤ 2*B by linarith).trans_lt hp.1)
  obtain ⟨hθ,hθs⟩ := phase_exterior hL hT hB hγ hper hγb
  let C₁ := ContinuousLinearMap.mul ℝ ℂ Complex.I ∘L Complex.ofRealCLM
  let C₂ := -Complex.ofRealCLM
  let P : Point → ℂ := C₁ ∘ (uncurry α + θ) + C₂ ∘ uncurry β
  let V (p : Point) := 1 - Real.exp (-2*β p.1 p.2)
  let u := Complex.exp ∘ P
  have huEq : EqOn (fast c U) u (domain W T) := by
    intro p hp
    change U p.1 (c*p.2) = Complex.exp (Complex.I * ((α p.1 p.2 + θ p : ℝ) : ℂ) - (β p.1 p.2 : ℂ))
    rw [(hfield hp).2,(hphase hp).1,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hA := (outerBounded ha).restrict hW
  have hβ := (outerBounded hb).restrict hW
  have hβs := (square_of_sobolev hT hb.smooth hbs).restrict hW
  have hP : Bounded W T P := ((hA.add hu hθ).clm hu C₁).add hu (hβ.clm hu C₂)
  have hV : Bounded W T V := hβ.comp hu (G := fun r : ℝ ↦ 1-Real.exp (-2*r)) (by fun_prop)
  have hVs : Square W T V := potential_regular hu hβ hβs
  obtain ⟨haS,haT⟩ := outerDirections hT ha
  have hD (v : Point) (h : Square univ T (direction univ T v (uncurry α))) :
      Square W T (direction W T v P) := by
    have H := (h.restrict hW).congr (restrict_direction hW hT ha.smooth v)
    refine (((H.add hW.measurableSet hu (hθs.dir hu v)).clm hu C₁).add hW.measurableSet hu
      ((hβs.dir hu v).clm hu C₂)).congr (fun p hp ↦ ?_)
    let A₁ : Point → ℝ := uncurry α + θ
    have hA₁ : ContDiffOn ℝ ∞ A₁ (domain W T) := hA.smooth.add hθ.smooth
    change direction W T v ((C₁ ∘ A₁) + (C₂ ∘ uncurry β)) p =
      C₁ (direction W T v (uncurry α) p + direction W T v θ p) +
        C₂ (direction W T v (uncurry β) p)
    rw [add_direction (f := C₁ ∘ A₁) (g := C₂ ∘ uncurry β) hu
        (C₁.contDiff.comp_contDiffOn hA₁) (C₂.contDiff.comp_contDiffOn hβ.smooth) hp,
      linear_direction hu hA₁ C₁ hp,linear_direction hu hβ.smooth C₂ hp,
      show direction W T v A₁ p = _ from add_direction (f := uncurry α) (g := θ) hu hA.smooth hθ.smooth hp v,
      restrict_direction hW hT ha.smooth v hp]
  have hUb : Bounded W T u := hP.comp hu ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ)
  have hpot : EqOn V (fun p ↦ 1 - ‖u p‖^2) (domain W T) := by
    intro p _
    change 1 - Real.exp (-2*β p.1 p.2) =
      1 - ‖Complex.exp (Complex.I * ((α p.1 p.2 + θ p : ℝ) : ℂ) - (β p.1 p.2 : ℂ))‖^2
    rw [Complex.norm_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,sub_zero,zero_sub]
    rw [pow_two,← Real.exp_add]
    ring_nf
  let Q := quotientModel W ε T P V
  have hQs : Square W T Q := quotient_regular hW hT ε hP (fun j ↦ hD _ (haS j)) (hD _ haT) hVs
  have hQb : Bounded W T Q := quotient_bounded hu ε hP hV
  have hRe : EqOn (fast c (gpResidual ε (c*T) U))
      (fun p ↦ Complex.I * u p * Q p) (domain W T) :=
    fun p hp ↦ fast_residual hW hT hc hP.smooth huEq hpot hp
  have hCe : EqOn (fast c (cutResidual ε (c*T) χ U)) Q (domain W T) := by
    intro p hp
    unfold fast cutResidual
    rw [(hfield hp).1]
    simp only [sub_zero,Complex.ofReal_one,one_mul]
    rw [show U p.1 (c*p.2) = u p from huEq hp,show gpResidual ε (c*T) U p.1 (c*p.2) =
      Complex.I * u p * Q p from hRe hp]
    exact mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
  have hHs₁ := square_glue hT hC hQs hCe |>.clm (unique isOpen_univ hT) Complex.reCLM
  have hHs₂ := square_glue hT hC hQs hCe |>.clm (unique isOpen_univ hT) Complex.imCLM
  have hHb₂ := bounded_glue hT hC hQb hCe |>.clm (unique isOpen_univ hT) Complex.imCLM
  have hFext : Square W T (fast c (cutSource ε (c*T) χ U)) := by
    let B₀ := direction W T timeDir (uncurry H₂)
    let B₁ (j : Fin 3) := direction W T (spaceDir j) (uncurry α + θ)
    let B₂ (j : Fin 3) := direction W T (spaceDir j) (uncurry H₂)
    have hH : Square W T (uncurry H₂) := hHs₂.restrict hW
    have hS (j : Fin 3) : Square W T (B₁ j * B₂ j) := by
      refine (Square.bilinear hu (ContinuousLinearMap.mul ℝ ℝ)
        ((hA.add hu hθ).dir hu (spaceDir j)) (hH.dir hu (spaceDir j))).congr ?_
      intro p _
      change B₁ j p * B₂ j p = _
      exact (ContinuousLinearMap.mul_apply' ℝ ℝ (B₁ j p) (B₂ j p)).symm
    have H := ((hH.dir hu timeDir).scale hu (√2*ε)⁻¹).add hW.measurableSet hu
      (Square.sum hW.measurableSet hu Finset.univ (fun j _ ↦ hS j))
    refine (H.add hW.measurableSet hu ((hHs₁.restrict hW).scale hu (-(ε^2)⁻¹))).congr ?_
    intro p hp
    have hr' (s : ℝ) : 3/4*r ≤ ‖p.1 - Γ s (c*p.2)‖ :=
      (show (3/4:ℝ)*r ≤ B by linarith).trans (hgap hp s)
    have he := (hw p.1 p.2 hp.2 hr').2
    change -slabRate T (slabRate T a) p.1 p.2 + (Δ (a · p.2)) p.1 =
      slabRate T H₂ p.1 p.2 / (√2*ε) +
        ⟪loopBiotSavart L (γ · p.2) p.1 + gradient (α · p.2) p.1,gradient (H₂ · p.2) p.1⟫_ℝ -
          H₁ p.1 p.2 / ε^2 at he
    change cutSource ε (c*T) χ U p.1 (c*p.2) = (√2*ε)⁻¹ * B₀ p +
      (∑ j : Fin 3, B₁ j p * B₂ j p) + (-(ε^2)⁻¹)*H₁ p.1 p.2
    rw [← hwave p.1 p.2 hp.2,he,FarResidual.inner_coords]
    have h₀ : B₀ p = slabRate T H₂ p.1 p.2 := time_direction hT hp hH.1
    have h₁ (j : Fin 3) : B₁ j p = (loopBiotSavart L (γ · p.2) p.1 + gradient (α · p.2) p.1) j := by
      rw [show B₁ j = direction W T (spaceDir j) (uncurry α + θ) from rfl,add_direction hu hA.smooth hθ.smooth hp,
        space_direction hW hp hA.smooth,space_direction hW hp hθ.smooth,(hphase hp).2.1,
        EuclideanSpace.inner_single_right,← FarResidual.gradient_coord,PiLp.add_apply]
      simp only [conj_trivial,one_mul,add_comm,uncurry]
    have h₂ (j : Fin 3) : B₂ j p = gradient (H₂ · p.2) p.1 j :=
      (space_direction hW hp hH.1 j).trans (FarResidual.gradient_coord _ _ _).symm
    rw [h₀]
    simp_rw [h₁,h₂]
    simp only [div_eq_mul_inv]
    ring
  have hRb : Square W T (fun p ↦ Complex.I * u p * Q p) := by
    simpa only [Function.comp_apply,ContinuousLinearMap.mul_apply'] using
      (Square.bilinear hu (ContinuousLinearMap.mul ℝ ℂ)
        (hUb.clm hu (ContinuousLinearMap.mul ℝ ℂ Complex.I)) hQs)
  have hUall := (bounded_glue hT hU' hUb huEq).rescale isOpen_univ hT hc
  have hRall := (square_glue hT hR hRb hRe).rescale isOpen_univ hT hc
  have toSlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ³ → ℝ → E) :
      rescaled c (fast c f) = uncurry f := by
    funext p
    have H : c*(p.2/c) = p.2 := by field_simp [hc.ne']
    simp [rescaled,fast,H,uncurry]
  rw [toSlow] at hUall hRall
  refine ⟨square_glue hT hF hFext (fun _ _ ↦ rfl),hHs₂,hHb₂,
    ⟨hUall.smooth,fun n ↦ ⟨_,fun x t ht ↦ (hUall n).choose_spec.bound n le_rfl _ ⟨mem_univ _,ht⟩⟩⟩,
    ⟨hRall.1,fun k ↦ ⟨_,fun t ht ↦ square_slice hslow hRall ht k⟩⟩,?_⟩
  intro t ht
  let τ := t/c
  have hτ := FarResidual.div_mem hc ht
  have htime : c*(t/c) = t := by field_simp [hc.ne']
  have hd (j : Fin 3) : Square univ T (direction univ T (spaceDir j) (fast c U)) := by
    have hSq : Square W T (fun p ↦ u p * direction W T (spaceDir j) P p) := by
      simpa only [ContinuousLinearMap.mul_apply'] using
        (Square.bilinear hu (ContinuousLinearMap.mul ℝ ℂ) hUb (hD _ (haS j)))
    have hs : ContDiffOn ℝ ∞ (direction univ T (spaceDir j) (fast c U)) (domain univ T) :=
      (ContinuousLinearMap.apply ℝ ℂ (spaceDir j)).contDiff.comp_contDiffOn
        (hU'.fderivWithin (unique isOpen_univ hT) (by simp))
    refine square_glue hT hs hSq (fun p hp ↦ ?_)
    change direction univ T (spaceDir j) (fast c U) p =
      Complex.exp (P p) * direction W T (spaceDir j) P p
    rw [space_direction isOpen_univ ⟨mem_univ _,hp.2⟩ hU',← exp_direction hu hP.smooth hp,
      space_direction hW hp hUb.smooth]
    exact DFunLike.congr_fun ((FarResidual.germs hp.2
      (f := curry (fast c U)) (g := curry u) (fast_germ hW hp huEq)).1.fderiv_eq (𝕜 := ℝ)) _
  have hdL (j : Fin 3) : MemLp (fun x ↦ fderiv ℝ (U · t) x (e j)) 2 := by
    have H := memLp_slice hT (hd j) hτ
    convert H using 1
    funext x
    rw [space_direction isOpen_univ ⟨mem_univ _,hτ⟩ hU']
    simp only [fast,htime]
  have hDom : MemLp (fun x ↦ ∑ j : Fin 3, ‖fderiv ℝ (U · t) x (e j)‖) 2 :=
    memLp_finsetSum _ (fun j _ ↦ (hdL j).norm)
  have hslice := FarResidual.space_slice hU ht
  have hpotS : Square univ T (fun p ↦ 1-‖fast c U p‖^2) := by
    have hs : ContDiffOn ℝ ∞ (fun p ↦ 1-‖fast c U p‖^2) (domain univ T) :=
      contDiffOn_const.sub ((contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hU')
    exact square_glue hT hs hVs (fun p hp ↦ by
      rw [huEq hp]
      exact (hpot hp).symm)
  refine ⟨hDom.mono' (hslice.continuous_fderiv (by simp)).aestronglyMeasurable
    (.of_forall (fun x ↦ norm_fderiv_bound (fderiv ℝ (U · t) x))),?_⟩
  simpa only [fast,htime] using memLp_slice hT hpotS hτ

end GPFilament.StageRegular
