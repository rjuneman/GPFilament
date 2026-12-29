/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.DipoleJets
import GPFilament.Wave.Family
import all GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.DipoleJets
import all GPFilament.Wave.Pointwise

/-! # Time traces of waves driven by Newtonian potentials -/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped ContDiff

noncomputable section

namespace GPFilament.Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

private def potentialWave (η : ℝ³ → ℝ) (c : ℝ → ℝ) : P → ℝ :=
  uncurry (kirchhoff fun x t ↦ c t * newtonPotential η x)

private def densityDir (η : ℝ³ → ℝ) (i : Fin 3) : ℝ³ → ℝ :=
  fun x ↦ fderiv ℝ η x (EuclideanSpace.single i 1)

private theorem densityDir_smooth {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (i : Fin 3) :
    ContDiff ℝ ∞ (densityDir η i) := smooth_direction hη _

private theorem densityDir_compact {η : ℝ³ → ℝ} (hs : HasCompactSupport η) (i : Fin 3) :
    HasCompactSupport (densityDir η i) := directional_compact hs _

private theorem densityDir_comm {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (i j : Fin 3) :
    densityDir (densityDir η j) i = densityDir (densityDir η i) j := by
  have hh := dir_comm (hη.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P → ℝ³)))
    (spatial i) (spatial j)
  have hd {f : ℝ³ → ℝ} (hf : ContDiff ℝ ∞ f) (v : Fin 3) :
      dir (spatial v) (fun p : P ↦ f p.1) = fun p ↦ densityDir f v p.1 := by
    funext p
    exact (dir_space (hf.comp contDiff_fst) p.1 p.2 v).symm
  change dir (spatial i) (dir (spatial j) (fun p : P ↦ η p.1)) =
    dir (spatial j) (dir (spatial i) (fun p : P ↦ η p.1)) at hh
  rw [hd hη j,hd hη i,hd (densityDir_smooth hη j) i,hd (densityDir_smooth hη i) j] at hh
  exact funext fun x ↦ congrFun hh (x,0)

private theorem potentialSource_smooth {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun p : P ↦ c p.2 * newtonPotential η p.1) :=
  (hc.comp contDiff_snd).mul ((potential_smooth_deriv hη hs).1.comp contDiff_fst)

private theorem potentialWave_smooth {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (potentialWave η c) := smooth_kirchhoff (potentialSource_smooth hη hs hc)

private theorem potentialSource_decay {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (n d : ℕ) (hcharge : d = 1 ∨ (d = 2 ∧ (∫ x, η x) = 0)) :
    ∃ C ≥ 0, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T → 0 ≤ A → ContDiff ℝ ∞ c →
      (∀ k ≤ n, ∀ t ∈ Icc 0 T, |iteratedDeriv k c t| ≤ A) →
      JetBound (slab T) n (fun p ↦ C * A * decayWeight d p.1) (fun p ↦ c p.2*newtonPotential η p.1) := by
  obtain ⟨C,hC,h⟩ := lifted_potential_decay hη hs n d hcharge
  refine ⟨(2:ℝ)^n*C, by positivity,fun {T A c} _ hA hc hAc ↦ ?_⟩
  have h' : JetBound (slab T) n (fun p ↦ C * decayWeight d p.1) (fun p ↦ newtonPotential η p.1) :=
    fun k hk p _ ↦ h k hk p (mem_univ _)
  have he := (time_jet_bound hc n hAc).mul (hc.comp contDiff_snd)
    ((potential_smooth_deriv hη hs).1.comp contDiff_fst) (fun _ _ ↦ hA)
    (fun p _ ↦ mul_nonneg hC (decayWeight_pos _ _).le) h'
  exact fun k hk p hp ↦ (he k hk p hp).trans_eq (by ring)

private theorem potentialWave_decay {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {T : ℝ} (hT : 0 < T) (n d : ℕ)
    (hcharge : d = 1 ∨ (d = 2 ∧ (∫ x, η x) = 0)) :
    ∃ C ≥ 0, JetBound (slab T) n (fun p ↦ C * decayWeight d p.1) (potentialWave η c) := by
  obtain ⟨C,hC,h⟩ := potentialSource_decay hη hs n d hcharge
  have hB (k : ℕ) := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    ((hc.continuous_iteratedDeriv k (by simp : (k : ℕ∞ω) ≤ ∞)).continuousOn)
  choose B hB using hB
  let A := ∑ k ∈ Finset.range (n+1), |B k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hAc (k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
      |iteratedDeriv k c t| ≤ A :=
    (hB k t ht).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |B i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))))
  have hS := h hT hA hc hAc
  have h' := kirchhoff_jet_decay hT.le (mul_nonneg hC hA) (F := fun x t ↦ c t*newtonPotential η x)
    (potentialSource_smooth hη hs hc) n d hS
  refine ⟨(4*Real.pi)⁻¹*(2:ℝ)^(3*n)*(1+T^2)*(2+T)^d*
    GPFilament.averagingMeasure.real GPFilament.averagingSet*(C*A), by positivity, h'⟩


private theorem potentialWave_space {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i : Fin 3) {p : P} (ht : 0 ≤ p.2) :
    dir (spatial i) (potentialWave η c) p = potentialWave (densityDir η i) c p := by
  let T := p.2+1
  have hT : 0 < T := by dsimp [T]; linarith
  let F (a y : ℝ³) (t : ℝ) := c t * newtonPotential η (a+y)
  have hF : ContDiff ℝ ∞ (fun w : ℝ³ × ℝ³ × ℝ ↦ F w.1 w.2.1 w.2.2) :=
    (hc.comp (contDiff_snd.comp contDiff_snd)).mul
      ((potential_smooth_deriv hη hs).1.comp (contDiff_fst.add (contDiff_fst.comp contDiff_snd)))
  have htT : p.2 ∈ Icc 0 T := ⟨ht,by dsimp [T]; linarith⟩
  have h := (kirchhoff_family (U := (univ : Set ℝ³)) convex_univ uniqueDiffOn_univ hT hF.contDiffOn).2
    p.1 (mem_univ _) (EuclideanSpace.single i 1) 0 p.2 htT
  have he (a : ℝ³) : kirchhoff (F a) 0 p.2 = kirchhoff (fun x t ↦ c t*newtonPotential η x) a p.2 := by
    unfold kirchhoff F
    simp only [zero_add]
  simp_rw [he,fderivWithin_univ] at h
  have hD (y : ℝ³) (t : ℝ) : fderiv ℝ (fun a ↦ F a y t) p.1 (EuclideanSpace.single i 1) =
      c t * newtonPotential (densityDir η i) (p.1+y) := by
    have hh := ((((potential_smooth_deriv hη hs).1.differentiable (by simp) (p.1+y)).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).add_const y)).const_mul (c t)).fderiv
    have he := congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hh
    change fderiv ℝ (fun a ↦ F a y t) p.1 (EuclideanSpace.single i 1) =
      c t*fderiv ℝ (newtonPotential η) (p.1+y) (EuclideanSpace.single i 1) at he
    exact he.trans (congrArg (c t * ·) ((potential_smooth_deriv hη hs).2 _ _))
  simp_rw [hD] at h
  rw [← dir_space (potentialWave_smooth hη hs hc)]
  exact h.trans (by simp [potentialWave,kirchhoff,uncurry_def])

private theorem potentialWave_temporal {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (x : ℝ³) (t : ℝ) :
    dir temporal (potentialWave η c) (x,t) = -(4*Real.pi)⁻¹ *
      ∫ s in (0:ℝ)..t, c s * deriv (fun r ↦ radialPotential η (x,r)) (t-s) := by
  let N (r : ℝ) := radialPotential η (x,r)
  let G (r s : ℝ) := c s * N r
  have hN : ContDiff ℝ ∞ N := (radialPotential_smooth hη hs).comp (contDiff_const.prodMk contDiff_id)
  have hG : ContDiff ℝ ∞ (uncurry G) := (hc.comp contDiff_snd).mul (hN.comp contDiff_fst)
  have he : (fun u ↦ potentialWave η c (x,u)) =
      fun u ↦ -(4*Real.pi)⁻¹ * ∫ s in (0:ℝ)..u, G (u-s) s := by
    funext u
    rw [show potentialWave η c (x,u) = kirchhoff (fun y s ↦ c s * newtonPotential η y) x u from rfl, kirchhoff_duhamel]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change (u-s) * (∫ z : sphere (0 : ℝ³) 1, c s * newtonPotential η (x+(u-s)•(z:ℝ³)) ∂
      (volume : Measure ℝ³).toSphere) = c s * ((u-s)*sphericalMean (fun z ↦ newtonPotential η (x+z)) (u-s))
    rw [integral_const_mul]
    unfold sphericalMean
    ring
  rw [← (dir_time (potentialWave_smooth hη hs hc) x t).deriv,he]
  have hdiff : Differentiable ℝ (fun u ↦ ∫ s in (0:ℝ)..u, G (u-s) s) :=
    ((interval_smooth (H := fun u s ↦ G (u-s) s)
      (hG.comp (f := fun p : ℝ × ℝ ↦ (p.1-p.2,p.2)) (by fun_prop))).comp
        (contDiff_id.prodMk contDiff_id)).differentiable (by simp)
  rw [deriv_const_mul _ (hdiff t),duhamel_deriv hG]
  have hzero : G 0 t = 0 := by simp [G,N,radialPotential]
  rw [hzero,zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact (((hN.differentiable (by simp) (t-s)).hasDerivAt).const_mul (c s)).deriv

private theorem potentialWave_temporal_le {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {R : ℝ} (hR : 1 ≤ R) (hB : tsupport η ⊆ closedBall (0 : ℝ³) R) :
    ∃ C ≥ 0, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T → ContDiff ℝ ∞ c →
      (∀ s ∈ Icc 0 T, |c s| ≤ A) →
      ∀ x ∈ closedBall (0 : ℝ³) R, ∀ t ∈ Icc 0 T, |dir temporal (potentialWave η c) (x,t)| ≤ C*A := by
  let D (p : P) := dir temporal (radialPotential η) p
  have hD : Continuous D := (dir_smooth (radialPotential_smooth hη hs) _).continuous
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0 : ℝ³) R).prod (isCompact_Icc (a := 0) (b := 2*R))).exists_bound_of_continuousOn
    hD.continuousOn
  let C := (4*Real.pi)⁻¹*(2*R*max M 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun {T A c} hT hc hAc x hx t ht ↦ ?_⟩
  have hA := (abs_nonneg _).trans (hAc 0 ⟨le_rfl,hT.le⟩)
  rw [potentialWave_temporal hη hs hc,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (4*Real.pi)⁻¹)]
  let l := max 0 (t-2*R)
  have hlt : l ≤ t := max_le ht.1 (by linarith)
  have hL : Ioc l t ⊆ Ioc (0:ℝ) t := fun _ h ↦ ⟨(le_max_left _ _).trans_lt h.1,h.2⟩
  rw [intervalIntegral.integral_of_le ht.1,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hL]
  · have hb := norm_setIntegral_le_of_norm_le_const
      (measure_Ioc_lt_top (μ := volume) (a := l) (b := t)) (C := A*max M 0)
      (f := fun s ↦ c s * deriv (fun r ↦ radialPotential η (x,r)) (t-s)) ?_
    · rw [Real.volume_real_Ioc_of_le hlt] at hb
      have hh : t-l ≤ 2*R := by dsimp [l]; linarith [le_max_right (0:ℝ) (t-2*R)]
      exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
        (by positivity)).trans_eq (by dsimp [C]; ring)
    · intro s hs
      rw [norm_mul,(dir_time (radialPotential_smooth hη ‹_›) x (t-s)).deriv]
      have hts : t-s ∈ Icc 0 (2*R) := ⟨sub_nonneg.mpr hs.2, by
        have hsl : l < s := hs.1
        exact (sub_le_sub_left ((le_max_right 0 (t-2*R)).trans hsl.le) t).trans_eq (by ring)⟩
      exact mul_le_mul (hAc s ⟨(hL hs).1.le,hs.2.trans ht.2⟩)
        ((hM (x,t-s) ⟨hx,hts⟩).trans (le_max_left _ _)) (norm_nonneg _) hA
  · intro s hs'
    have hts : 2*R ≤ t-s := by
      have hh : s ≤ l := le_of_not_gt (fun h ↦ hs'.2 ⟨h,hs'.1.2⟩)
      change s ≤ max 0 (t-2*R) at hh
      rcases le_or_gt (t-2*R) 0 with h | h
      · rw [max_eq_left h] at hh
        exact (hh.not_gt hs'.1.1).elim
      · rw [max_eq_right h.le] at hh
        linarith
    have he : deriv (fun r ↦ radialPotential η (x,r)) (t-s) = 0 := by
      have hcont : Continuous (deriv (fun r ↦ radialPotential η (x,r))) :=
        (((radialPotential_smooth hη ‹HasCompactSupport η›).comp
          (contDiff_const.prodMk contDiff_id)).deriv' (n := ∞)).continuous
      have hh : EqOn (deriv (fun r ↦ radialPotential η (x,r))) 0 (Ioi (2*R)) :=
        fun r hr ↦ radialPotential_exterior hη ‹HasCompactSupport η› hR hB (mem_closedBall_zero_iff.mp hx) r hr
      have hcl := hh.closure hcont continuous_const
      rw [closure_Ioi] at hcl
      exact hcl hts
    rw [he,mul_zero]

end GPFilament.Wave

end
