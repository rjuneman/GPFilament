/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughSlab
public import GPFilament.Analysis.MildEquation
import all GPFilament.Analysis.RoughDuhamel
import all GPFilament.Analysis.SchrodingerCompactData
import all GPFilament.Analysis.SchrodingerCutoff
import all GPFilament.Analysis.SchrodingerLinear
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerFourierDecay
import all GPFilament.Analysis.SobolevCutoff
import all GPFilament.Analysis.Sobolev

/-! # Smooth Schrödinger solutions satisfy the mild equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real Interval

namespace GPFilament.Rough

open Schrodinger Sobolev

set_option maxHeartbeats 1500000

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private def compactFreeSource (c : ℝ) (W : P → ℂ) (p : P) :=
  Complex.I * c * timeDerivative W p + (Δ fun x ↦ W (x,p.2)) p.1

private theorem compactFreeSource_smooth {c : ℝ} {W : P → ℂ} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (compactFreeSource c W) := by
  let e := stdOrthonormalBasis ℝ ℝ³
  have he (p : P) : (Δ fun x ↦ W (x,p.2)) p.1 =
      ∑ i, iteratedFDeriv ℝ 2 (fun x ↦ W (x,p.2)) p.1 ![e i,e i] :=
    congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) p.1
  unfold compactFreeSource
  simp_rw [he]
  refine (contDiff_const.mul (timeDerivative_smooth hW)).add (ContDiff.sum fun i _ ↦ ?_)
  let m : Fin 2 → ℝ³ := ![e i,e i]
  let L : (ℝ³ [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (∏ j, ‖m j‖) (fun A ↦ (A.le_opNorm m).trans_eq (mul_comm _ _))
  exact L.contDiff.comp (spatialJet_smooth hW 2)

private theorem compactFreeSource_support {c : ℝ} {W : P → ℂ} {K : Set ℝ³} (hK : IsClosed K)
    (hs : ∀ x ∉ K, ∀ s, W (x,s) = 0) : ∀ x ∉ K, ∀ s, compactFreeSource c W (x,s) = 0 := by
  intro x hx s
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ Kᶜ := hK.isOpen_compl.mem_nhds hx
  have hW : (fun y ↦ W (y,s)) =ᶠ[𝓝 x] (0 : ℝ³ → ℂ) :=
    hmem.mono fun y hy ↦ hs y hy s
  change Complex.I * c * timeDerivative W (x,s) + (Δ fun y ↦ W (y,s)) x = 0
  rw [timeDerivative_support hs x hx s,mul_zero,zero_add]
  rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (fun y ↦ W (y,s))) x]
  rw [(hW.iteratedFDeriv ℝ 2).eq_of_nhds]
  simp

private theorem zero_slab_equation {c T : ℝ} {a b F W : ℝ³ → ℝ → ℂ}
    (h : IsSchrodingerSolution c T a b F W) : IsSchrodingerSolution c T 0 0 (F-zeroth a b W) W := by
  intro x s hs
  have hh := h x s hs
  simp only [zeroth,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,zero_mul,add_zero]
  linear_combination hh

private theorem compactFreeSource_eq {c T : ℝ} (hT : 0 < T) {W G : ℝ³ → ℝ → ℂ} {V : P → ℂ}
    (hV : ContDiff ℝ ∞ V) (he : EqOn (uncurry W) V (slab T))
    (hsol : IsSchrodingerSolution c T 0 0 G W) (x : ℝ³) {s : ℝ} (hs : s ∈ Icc 0 T) :
    compactFreeSource c V (x,s) = G x s := by
  have hd : derivWithin (W x) (Icc 0 T) s = timeDerivative V (x,s) := by
    have hg : ContDiff ℝ ∞ (fun r ↦ V (x,r)) := hV.comp (contDiff_const.prodMk contDiff_id)
    have hh : EqOn (W x) (fun r ↦ V (x,r)) (Icc 0 T) :=
      fun r hr ↦ he (show (x,r) ∈ slab T from ⟨mem_univ _,hr⟩)
    change derivWithin (W x) (Icc 0 T) s = deriv (fun r ↦ V (x,r)) s
    rw [derivWithin_congr hh (hh hs),
      (hg.differentiable (by simp) s).derivWithin (uniqueDiffOn_Icc hT s hs)]
  have heq : (fun y ↦ V (y,s)) = (W · s) := funext fun y ↦ (he ⟨mem_univ y,hs⟩).symm
  simpa only [compactFreeSource,heq,hd,Pi.zero_apply,zero_mul,add_zero] using hsol x s hs

private theorem compactFreeSource_error {T c : ℝ} (hT : 0 < T) {W : ℝ³ → ℝ → ℂ} {V : P → ℂ}
    (hW : IsSlabSobolev T W) (hV : ContDiff ℝ ∞ V) (he : EqOn (uncurry W) V (slab T))
    (x : ℝ³) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖compactFreeSource c V (x,s)‖ ≤ ‖(c : ℂ)‖ * ‖slabJet T 1 W x s‖ +
      3 * ‖slabJet T 2 W x s‖ := by
  let G (y : ℝ³) (r : ℝ) := Complex.I * c * derivWithin (W y) (Icc 0 T) r + (Δ (W · r)) y
  have hsol : IsSchrodingerSolution c T 0 0 G W := by
    intro y r _
    simp [G]
  rw [compactFreeSource_eq hT hV he hsol x hs]
  dsimp only [G]
  rw [time_from_jet hT hW.1 x hs,lap_from_jet hT hW.1 x hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [norm_mul,Complex.norm_I,one_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [timeDir_norm])
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3, ‖slabJet T 2 W x s‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by
          simp [Fin.prod_univ_two, spaceDir_norm])
      _ = _ := by simp

private theorem compactFreeSource_sub (c : ℝ) {W V : P → ℂ}
    (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V) (x : ℝ³) (s : ℝ) :
    compactFreeSource c (W-V) (x,s) = compactFreeSource c W (x,s) - compactFreeSource c V (x,s) := by
  have hg (U : P → ℂ) (hU : ContDiff ℝ ∞ U) :
      DifferentiableAt ℝ (fun r ↦ U (x,r)) s :=
    (hU.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s
  have hx (U : P → ℂ) (hU : ContDiff ℝ ∞ U) :
      ContDiff ℝ 2 (fun y ↦ U (y,s)) :=
    (hU.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have he : (fun y ↦ (W-V) (y,s)) = (fun y ↦ W (y,s)) - (fun y ↦ V (y,s)) := rfl
  unfold compactFreeSource timeDerivative
  rw [he, (hx W hW).contDiffAt.laplacian_sub (hx V hV).contDiffAt]
  change Complex.I * c * deriv ((fun r ↦ W (x,r)) - (fun r ↦ V (x,r))) s + _ = _
  rw [deriv_sub (hg W hW) (hg V hV)]
  ring

private theorem free_duhamel {T c : ℝ} (hc : 0 < c) (hT : 0 < T)
    {W G : ℝ³ → ℝ → ℂ} (hW : IsSlabSobolev T W) (hG : IsSlabSobolev T G)
    (h₀ : ∀ x, W x 0 = 0) (hsol : IsSchrodingerSolution c T 0 0 G W)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    sobolevToL2 (slabSobolev hT hW t) = ∫ s in 0..t, schrodingerFlow c (t-s)
      (sourceFactor c • sobolevToL2 (slabSobolev hT hG s)) := by
  obtain ⟨V,hV,hVe⟩ := extend_slab hT hW.1
  let Vn (n : ℕ) (p : P) := GPFilament.cutoff n p.1 * V p
  let Gn (n : ℕ) := compactFreeSource c (Vn n)
  let K (n : ℕ) := tsupport (GPFilament.cutoff n)
  have hK (n : ℕ) : IsCompact (K n) := (GPFilament.cutoff_compact n).isCompact
  have hVn (n : ℕ) : ContDiff ℝ ∞ (Vn n) :=
    ((GPFilament.cutoff_smooth n).comp contDiff_fst).mul hV
  have hVs (n : ℕ) : ∀ x ∉ K n, ∀ s, Vn n (x,s) = 0 := by
    intro x hx s
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  have hGn (n : ℕ) : ContDiff ℝ ∞ (Gn n) := compactFreeSource_smooth (hVn n)
  have hGs (n : ℕ) := compactFreeSource_support (hK n).isClosed (hVs n) (c := c)
  let Wn (n : ℕ) := compactSlice (hK n) (hVn n) (hVs n)
  let Hn (n : ℕ) := compactSlice (hK n) (hGn n) (hGs n)
  let L2W (s : ℝ) := sobolevToL2 (slabSobolev hT hW s)
  let L2G (s : ℝ) := sobolevToL2 (slabSobolev hT hG s)
  let R (n : ℕ) := W - cutSource n W
  have hR (n : ℕ) : IsSlabSobolev T (R n) := slab_sub hT hW (cutSource_sobolev hT n hW)
  have hRe (n : ℕ) : EqOn (uncurry (R n)) (V - Vn n) (slab T) := by
    intro p hp
    change W p.1 p.2 - GPFilament.cutoff n p.1 * W p.1 p.2 =
      V p - GPFilament.cutoff n p.1 * V p
    have hh := hVe hp
    change W p.1 p.2 = V p at hh
    rw [hh]
  have hL2W {s : ℝ} (hs : s ∈ Icc 0 T) :
      L2W s = smoothToL2 (smooth_slab_slice hT hW hs) := by
    dsimp only [L2W]
    rw [slabSobolev_apply hT hW hs,smoothSobolev_incl]
  have hL2G {s : ℝ} (hs : s ∈ Icc 0 T) :
      L2G s = smoothToL2 (smooth_slab_slice hT hG hs) := by
    dsimp only [L2G]
    rw [slabSobolev_apply hT hG hs,smoothSobolev_incl]
  have hWnorm (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖L2W s - (Wn n s).toLp 2 (volume : Measure ℝ³)‖ =
      √(∫ x, ‖slabJet T 0 (R n) x s‖^2) := by
    let r := smooth_slab_slice hT (hR n) hs
    have heq : L2W s - (Wn n s).toLp 2 (volume : Measure ℝ³) = smoothToL2 r := by
      rw [hL2W hs]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (smoothToL2 (smooth_slab_slice hT hW hs))
          ((Wn n s).toLp 2 (volume : Measure ℝ³)),
        (memLp_smooth (smooth_slab_slice hT hW hs)).coeFn_toLp,
        (Wn n s).coeFn_toLp (p := 2) (by simp) (volume : Measure ℝ³),
        (memLp_smooth r).coeFn_toLp] with x h₁ h₂ h₃ h₄
      rw [h₁,Pi.sub_apply]
      change (↑((memLp_smooth (smooth_slab_slice hT hW hs)).toLp _) : ℝ³ → ℂ) x -
        ((Wn n s).toLp 2 (volume : Measure ℝ³) : ℝ³ → ℂ) x =
        (↑((memLp_smooth r).toLp _) : ℝ³ → ℂ) x
      rw [h₂,h₃,h₄]
      have hx := hVe (show (x,s) ∈ slab T from ⟨mem_univ _,hs⟩)
      change W x s = V (x,s) at hx
      change W x s - GPFilament.cutoff n x * V (x,s) =
        W x s - GPFilament.cutoff n x * W x s
      rw [← hx]
    rw [heq,smoothToL2,norm_toLp_eq_sqrt]
    simp only [slabJet,norm_iteratedFDerivWithin_zero]
    rfl
  have hGnorm (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖L2G s - (Hn n s).toLp 2 (volume : Measure ℝ³)‖ ≤
      ‖(c : ℂ)‖ * √(∫ x, ‖slabJet T 1 (R n) x s‖^2) +
        3 * √(∫ x, ‖slabJet T 2 (R n) x s‖^2) := by
    have hpt (x : ℝ³) : ‖G x s - Gn n (x,s)‖ ≤ ‖(c : ℂ)‖ * ‖slabJet T 1 (R n) x s‖ +
        3 * ‖slabJet T 2 (R n) x s‖ := by
      dsimp only [Gn]
      rw [← compactFreeSource_eq hT hV hVe hsol x hs, ← compactFreeSource_sub c hV (hVn n) x s]
      exact compactFreeSource_error hT (hR n) (hV.sub (hVn n)) (hRe n) x hs
    let d (k : ℕ) (x : ℝ³) := ‖slabJet T k (R n) x s‖
    have hm (k : ℕ) : MemLp (d k) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (slice_continuous hT (hR n).1 k hs).norm.aestronglyMeasurable).mpr
        (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using ((hR n).2 k).choose_spec s hs |>.1)
    have hD (k : ℕ) : ‖(hm k).toLp (d k)‖ = √(∫ x, (d k x)^2) := by
      rw [Lp.norm_toLp,(hm k).eLpNorm_eq_integral_rpow_norm (by simp) (by simp), Real.sqrt_eq_rpow]
      norm_num [ENNReal.toReal_ofReal, Real.norm_of_nonneg (norm_nonneg _)]
      positivity
    rw [hD 1 |>.symm,hD 2 |>.symm]
    have hn := norm_add_le (‖(c : ℂ)‖ • (hm 1).toLp (d 1)) ((3:ℝ) • (hm 2).toLp (d 2))
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at hn
    refine le_trans ?_ hn
    change ‖L2G s - (Hn n s).toLp 2 (volume : Measure ℝ³)‖ ≤
      ‖‖(c : ℂ)‖ • (hm 1).toLp (d 1) + (3:ℝ) • (hm 2).toLp (d 2)‖
    rw [hL2G hs]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (smoothToL2 (smooth_slab_slice hT hG hs))
      ((Hn n s).toLp 2 (volume : Measure ℝ³)), (memLp_smooth (smooth_slab_slice hT hG hs)).coeFn_toLp,
      (Hn n s).coeFn_toLp (p := 2) (by simp) (volume : Measure ℝ³),
      Lp.coeFn_add (‖(c : ℂ)‖ • (hm 1).toLp (d 1)) ((3:ℝ) • (hm 2).toLp (d 2)),
      Lp.coeFn_smul ‖(c : ℂ)‖ ((hm 1).toLp (d 1)), Lp.coeFn_smul (3:ℝ) ((hm 2).toLp (d 2)),
      (hm 1).coeFn_toLp,(hm 2).coeFn_toLp] with x ha hb hcc hd he hf hg hh
    rw [ha,Pi.sub_apply]
    simp only [smoothToL2,hb,hcc,hd,he,hf,hg,hh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  have hmod (k : ℕ) {η : ℝ} (hη : 0 < η) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc 0 T, √(∫ x, ‖slabJet T k (R n) x s‖^2) ≤ η := by
    obtain ⟨N,hN⟩ := cutoff_error_uniform hT hW k (sq_pos_of_pos hη)
    exact eventually_atTop.mpr ⟨N,fun n hn s hs ↦
      (Real.sqrt_le_sqrt (hN n hn s hs).2).trans_eq (Real.sqrt_sq hη.le)⟩
  let J (s : ℝ) := schrodingerFlow c (t-s) (sourceFactor c • L2G s)
  let Jn (n : ℕ) (s : ℝ) := schrodingerFlow c (t-s)
    (sourceFactor c • (Hn n s).toLp 2 (volume : Measure ℝ³))
  have hcI : ContinuousOn (fun s ↦ L2G s) (Icc 0 T) := by
    let Q := slabSobolev hT hG
    have hh := sobolevIncl.continuous.comp_continuousOn (continuousOn_slabSobolev hT hG)
    exact hh.congr (fun s _ ↦ (sobolevIncl_apply (Q s)).symm)
  have hJ : IntervalIntegrable J volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hi := ((hcI.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      (μ := volume)).fun_smul (sourceFactor c)
    exact integrable_flow_comp hi.1 c t
  have hJn (n : ℕ) : IntervalIntegrable (Jn n) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hi := ((continuousOn_compactSliceLp (T := t) (hK n) (hGn n) (hGs n)).intervalIntegrable_of_Icc
      ht.1 (μ := volume)).fun_smul (sourceFactor c)
    exact integrable_flow_comp hi.1 c t
  have hcomp (n : ℕ) : (Wn n t).toLp 2 (volume : Measure ℝ³) = ∫ s in 0..t, Jn n s :=
    compact_duhamel (hK n) hc (hVn n) (hGn n) (hVs n) (hGs n)
      (fun x ↦ by
        have hx := hVe (show (x,(0:ℝ)) ∈ slab T from ⟨mem_univ _,le_rfl,hT.le⟩)
        change W x 0 = V (x,0) at hx
        simp [Vn,← hx,h₀]) (fun _ _ _ ↦ rfl) ht
  change L2W t = ∫ s in 0..t, J s
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    (f := fun n ↦ (Wn n t).toLp 2 (volume : Measure ℝ³))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_order.mpr ⟨fun η hη ↦ .of_forall fun _ ↦ hη.trans_le (norm_nonneg _),fun η hη ↦ ?_⟩
    filter_upwards [hmod 0 (half_pos hη)] with n hn
    rw [norm_sub_rev,hWnorm n t ht]
    exact (hn t ht).trans_lt (half_lt_self hη)
  · apply Tendsto.congr (fun n ↦ (hcomp n).symm)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_order.mpr ⟨fun η hη ↦ .of_forall fun _ ↦ hη.trans_le (norm_nonneg _),fun η hη ↦ ?_⟩
    let C : ℝ := ‖sourceFactor c‖ * (‖(c : ℂ)‖ + 3)
    let δ := η / (2 * (1 + C) * (1 + T))
    have hδ : 0 < δ := by dsimp [δ,C]; positivity
    filter_upwards [hmod 1 hδ,hmod 2 hδ] with n hn₁ hn₂
    rw [norm_sub_rev,← intervalIntegral.integral_sub hJ (hJn n)]
    have hb (s : ℝ) (hs : s ∈ Icc 0 T) : ‖J s - Jn n s‖ ≤ C * δ := by
      dsimp only [J,Jn,C]
      simp only [← flowCLM_apply,← map_sub,← smul_sub]
      simp only [flowCLM_apply,norm_flow,norm_smul]
      have h := hGnorm n s hs
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
      rw [add_mul]
      gcongr
      · exact hn₁ s hs
      · exact hn₂ s hs
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact hb s ⟨hs.1.le,hs.2.trans ht.2⟩)).trans_lt
    rw [sub_zero,abs_of_nonneg ht.1]
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hδeq : δ * (2 * (1+C) * (1+T)) = η := by dsimp [δ]; field_simp
    have hsmall : C * δ * t ≤ δ * (C * T) := by
      rw [mul_comm C δ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 hC) hδ.le
    have hlarge : δ * (C * T) < δ * (2 * (1+C) * (1+T)) := by
      apply mul_lt_mul_of_pos_left _ hδ
      nlinarith [mul_nonneg hC hT.le]
    exact hsmall.trans_lt (hlarge.trans_eq hδeq)

theorem smooth_mild {T c : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F W : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hF : IsSlabSobolev T F)
    (hW : IsSlabSobolev T W) (h₀ : ∀ x, W x 0 = 0) (hsol : IsSchrodingerSolution c T a b F W) :
    IsMildSolution c T a b (slabSobolev hT hF) (slabSobolev hT hW) := by
  have hG : IsSlabSobolev T (F-zeroth a b W) := slab_sub hT hF (zeroth_sobolev hT ha hb hW)
  intro t ht
  rw [free_duhamel hc hT hW hG h₀ (zero_slab_equation hsol) ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
  dsimp only
  rw [slabSobolev_apply hT hG hs',slabSobolev_apply hT hF hs',slabSobolev_apply hT hW hs']
  simp only [smoothSobolev_incl]
  congr 1
  have hma := (continuous_space_symbol ha hs').aestronglyMeasurable (μ := (volume : Measure ℝ³))
  have hmb := (continuous_space_symbol hb hs').aestronglyMeasurable (μ := (volume : Measure ℝ³))
  obtain ⟨A,_,hA⟩ := symbol_bound ha
  obtain ⟨B,_,hB⟩ := symbol_bound hb
  let u := smoothToL2 (smooth_slab_slice hT hW hs')
  let f := smoothToL2 (smooth_slab_slice hT hF hs')
  let g := smoothToL2 (smooth_slab_slice hT hG hs')
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (sourceFactor c) g,
    Lp.coeFn_smul (Complex.I / c : ℂ) (mulL2 (a · s) u + mulL2 (b · s) (star u) - f),
    Lp.coeFn_sub (mulL2 (a · s) u + mulL2 (b · s) (star u)) f,
    Lp.coeFn_add (mulL2 (a · s) u) (mulL2 (b · s) (star u)),
    coe_mulL2 (memLp_mul hma (ae_of_all _ fun x ↦ hA x s hs') u),
    coe_mulL2 (memLp_mul hmb (ae_of_all _ fun x ↦ hB x s hs') (star u)),
    Lp.coeFn_star u,(memLp_smooth (smooth_slab_slice hT hW hs')).coeFn_toLp,
    (memLp_smooth (smooth_slab_slice hT hF hs')).coeFn_toLp,
    (memLp_smooth (smooth_slab_slice hT hG hs')).coeFn_toLp]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  change ((sourceFactor c • g : L²) : ℝ³ → ℂ) x =
    (((Complex.I / c : ℂ) • (mulL2 (a · s) u + mulL2 (b · s) (star u) - f) : L²) : ℝ³ → ℂ) x
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul]
  change sourceFactor c * g x = (Complex.I / c) * (a x s * u x + b x s * star (u x) - f x)
  dsimp only [u,f,g,smoothToL2]
  rw [h₈,h₉,h₁₀]
  simp only [sourceFactor, neg_div, Pi.sub_apply,zeroth,Pi.add_apply,Pi.mul_apply,Complex.star_def]
  ring

end GPFilament.Rough

end
