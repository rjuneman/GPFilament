/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StageSlowTime
public import GPFilament.Approximation.StageData
import GPFilament.Approximation.CurveStepBounds
public import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Inner.RelativePhaseJets

/-! # The stage state on a slow-time, fast-time and amplitude box -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap MeasureTheory
open scoped ContDiff Topology

namespace GPFilament.StageSlow

open PhaseKernel ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "State" => ℝ² × ℝ

noncomputable def offsetBound (n : ℕ) : ℝ := ‖lsmul ℝ ℝ (E := State)‖ * (2:ℝ)^n

def offset (σ τ₀ : ℝ) (h : ℝ → ℝ → State) (s τ : ℝ) : State :=
  σ⁻¹ • (h s τ - h s τ₀)

def boxState (σ τ₀ : ℝ) (u h : ℝ → ℝ → State) (s : ℝ) (v : Parameter) : State :=
  u s v.1 + h s τ₀ + v.2.2 • offset σ τ₀ h s v.2.1

theorem boxState_diagonal {σ τ₀ t τ : ℝ} (hσ : 0 < σ) (u h : ℝ → ℝ → State) (s : ℝ) :
    boxState σ τ₀ u h s (t,τ,σ) = u s t + h s τ := by
  simp only [boxState,offset,smul_smul,mul_inv_cancel₀ hσ.ne',one_smul]
  abel

theorem boxState_zero (σ τ₀ : ℝ) (u h : ℝ → ℝ → State) (s t τ : ℝ) :
    boxState σ τ₀ u h s (t,τ,0) = u s t + h s τ₀ := by simp [boxState]

private theorem integral_secant {σ T τ₀ : ℝ} {h : ℝ → ℝ → State}
    (_hσ : 0 < σ) (hs : ContDiffOn ℝ ∞ (uncurry h) (Slab T))
    {s τ : ℝ} (ht : τ ∈ Icc 0 T) (ht₀ : τ₀ ∈ Icc 0 T)
    (hR : ContDiffOn ℝ ∞ (uncurry fun s t ↦ derivWithin (h s) (Icc 0 T) t) (Slab T)) :
    offset σ τ₀ h s τ =
      (τ-τ₀) • ∫ v in (0:ℝ)..1, σ⁻¹ • derivWithin (h s) (Icc 0 T) (τ₀+v*(τ-τ₀)) := by
  let V := Icc (0:ℝ) 1
  let g (v : ℝ) := τ₀+v*(τ-τ₀)
  let d (v : ℝ) := derivWithin (h s) (Icc 0 T) (g v)
  have hg (v : ℝ) (hv : v ∈ V) : g v ∈ Icc 0 T := by
    have H := (convex_Icc 0 T) ht₀ ht (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel _ _)
    change (1-v) • τ₀ + v • τ ∈ Icc 0 T at H
    change (1-v)*τ₀+v*τ ∈ Icc 0 T at H
    simpa only [show (1-v)*τ₀+v*τ = g v by dsimp [g]; ring] using H
  have hg' (v : ℝ) : HasDerivAt g (τ-τ₀) v := by
    simpa only [g,one_mul] using ((hasDerivAt_id' v).mul_const (τ-τ₀)).const_add τ₀
  have hd : ContinuousOn d V :=
    (time_slice hR s).continuousOn.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hg
  have hcomp (v : ℝ) (hv : v ∈ V) :
      HasDerivWithinAt (h s ∘ g) ((τ-τ₀) • d v) V v := by
    exact (((time_slice hs s) _ (hg v hv)).differentiableWithinAt (by simp)).hasDerivWithinAt.scomp
      v (hg' v).hasDerivWithinAt hg
  have hFTC : (∫ v in (0:ℝ)..1, (τ-τ₀) • d v) = h s τ - h s τ₀ := by
    have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := h s ∘ g)
      (by norm_num : (0:ℝ) ≤ 1) (fun v hv ↦ (hcomp v hv).continuousWithinAt)
      (fun v hv ↦ ((hcomp v (Ioo_subset_Icc_self hv)).hasDerivAt (mem_of_superset (Ioo_mem_nhds hv.1 hv.2) Ioo_subset_Icc_self)).hasDerivWithinAt)
      ((continuousOn_const (c := τ-τ₀)).smul hd |>.intervalIntegrable_of_Icc zero_le_one)
    simpa [g] using H
  rw [offset,← hFTC,intervalIntegral.integral_smul,intervalIntegral.integral_smul,
    smul_smul,smul_smul,mul_comm]

set_option maxHeartbeats 850000 in
theorem offset_jet {σ T τ₀ : ℝ} {h : ℝ → ℝ → State} {n : ℕ}
    (hT : 0 < T) (ht₀ : τ₀ ∈ Icc 0 T) (hσ : 0 < σ)
    (hs : ContDiffOn ℝ ∞ (uncurry h) (Slab T))
    (hR : JetBound n (Slab T) (uncurry fun s t ↦ derivWithin (h s) (Icc 0 T) t) σ) :
    JetBound n (univ ×ˢ localInterval T τ₀ 1) (uncurry (offset σ τ₀ h)) (offsetBound n) := by
  let I := localInterval T τ₀ 1
  let D := (univ : Set ℝ) ×ˢ I
  let V := Icc (0:ℝ) 1
  let d (p : ℝ × ℝ) := σ⁻¹ • derivWithin (h p.1) (Icc 0 T) p.2
  let g (p : ℝ × ℝ) (v : ℝ) := (p.1,τ₀+v*(p.2-τ₀))
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (local_nontrivial hT ht₀ zero_lt_one))
  have hDc : Convex ℝ D := convex_univ.prod (convex_Icc _ _)
  have hg (p : ℝ × ℝ) (hp : p ∈ D) (v : ℝ) (hv : v ∈ V) : g p v ∈ Slab T := by
    have H := (convex_Icc 0 T) ht₀ (local_subset hp.2)
      (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel _ _)
    refine ⟨mem_univ _,?_⟩
    change (1-v) • τ₀+v • p.2 ∈ Icc 0 T at H
    change (1-v)*τ₀+v*p.2 ∈ Icc 0 T at H
    simpa only [show (1-v)*τ₀+v*p.2 = τ₀+v*(p.2-τ₀) by ring] using H
  have hd : JetBound n (Slab T) d 1 := by
    have H := DefectIncrement.scale_jet (unique hT) hR σ⁻¹
    rw [abs_of_pos (inv_pos.mpr hσ),inv_mul_cancel₀ hσ.ne'] at H
    exact H
  have hgS : ContDiff ℝ ∞ (uncurry g) :=
    contDiff_fst.fst.prodMk (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const)))
  have hJ (v : ℝ) (hv : v ∈ V) : JetBound n D (fun p ↦ d (g p v)) 1 := by
    let A := (fst ℝ ℝ ℝ).prod (v • snd ℝ ℝ ℝ)
    have hA : ‖A‖ ≤ 1 := by
      refine A.opNorm_le_bound zero_le_one fun p ↦ ?_
      change max ‖p.1‖ ‖v*p.2‖ ≤ 1 * ‖p‖
      rw [one_mul,norm_mul,Real.norm_of_nonneg hv.1]
      exact max_le (norm_fst_le p) ((mul_le_of_le_one_left (norm_nonneg _) hv.2).trans (norm_snd_le p))
    let J := shift A ((0:ℝ),τ₀-v*τ₀)
    have hJ : ∀ p : ℝ × ℝ, J p = g p v := by
      intro p
      change (p.1+0,v*p.2+(τ₀-v*τ₀)) = _
      simp only [g,add_zero]
      congr 1
      ring
    exact ((hd.affine J (unique hT) hDu (fun p hp ↦ by rw [hJ]; exact hg p hp v hv) hA)).congr
      (fun p _ ↦ congrArg d (hJ p).symm)
  have hInt := RelativePhase.jet_integral (F := fun p v ↦ d (g p v)) hDc hDu zero_lt_one zero_le_one
    (hd.smooth.comp hgS.contDiffOn (fun p hp ↦ hg p.1 hp.1 p.2 hp.2)) hJ
  rw [sub_zero,mul_one] at hInt
  let A := shift (snd ℝ ℝ ℝ) (-τ₀)
  have hA : JetBound n (Icc (-(1:ℝ)) 1) (ContinuousLinearMap.id ℝ ℝ) 1 :=
    JetBound.linear (ContinuousLinearMap.id ℝ ℝ) (uniqueDiffOn_Icc (by norm_num)) (by simp)
      (fun x hx ↦ abs_le.mpr hx)
  have hSub : JetBound n D (fun p ↦ p.2-τ₀) 1 :=
    hA.affine A (uniqueDiffOn_Icc (by norm_num)) hDu (fun p hp ↦ by
      change p.2 + -τ₀ ∈ Icc (-(1:ℝ)) 1
      exact ⟨by linarith [(le_max_right _ _).trans hp.2.1],by linarith [hp.2.2.trans (min_le_right _ _)]⟩)
      (norm_snd_le ..)
  have H := hSub.bilinear (lsmul ℝ ℝ (E := State)) hInt hDu
  rw [mul_one,mul_one] at H
  exact H.congr (fun p hp ↦ integral_secant hσ hs (local_subset hp.2) ht₀ hR.smooth)


def fastProjection : Parameter →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

def amplitudeProjection : Parameter →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

theorem fastProjection_norm : ‖fastProjection‖ ≤ 1 :=
  (opNorm_comp_le ..).trans ((mul_le_mul_of_nonneg_right (norm_fst_le ℝ ℝ ℝ) (norm_nonneg _)).trans (by rw [one_mul]; exact norm_snd_le ..))

theorem amplitudeProjection_norm : ‖amplitudeProjection‖ ≤ 1 :=
  (opNorm_comp_le ..).trans ((mul_le_mul_of_nonneg_right (norm_snd_le ℝ ℝ ℝ) (norm_nonneg _)).trans (by rw [one_mul]; exact norm_snd_le ..))

theorem pull_family_affine {P Q E : Type} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedAddCommGroup E] [NormedSpace ℝ P] [NormedSpace ℝ Q] [NormedSpace ℝ E]
    {K : Set P} {J : Set Q} {f : ℝ → P → E} {B : ℝ} {n : ℕ}
    (hK : UniqueDiffOn ℝ K) (hJ : UniqueDiffOn ℝ J) (A : Q →ᴬ[ℝ] P)
    (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A J K)
    (hf : JetBound n (univ ×ˢ K) (uncurry f) B) :
    JetBound n (univ ×ˢ J) (uncurry fun s v ↦ f s (A v)) B :=
  hf.affine (TubeStep.paramAffine A) (uniqueDiffOn_univ.prod hK) (uniqueDiffOn_univ.prod hJ)
    (fun p (hp : p ∈ (univ : Set ℝ) ×ˢ J) ↦ ⟨hp.1, hm hp.2⟩) (TubeStep.paramAffine_norm A hA)

def stateBound (n : ℕ) (B : ℝ) : ℝ := B+1+offsetBound n * offsetBound n

theorem boxState_jet {σ τ₀ a T T₀ B : ℝ} {n : ℕ} {u h : ℝ → ℝ → State}
    (hT : 0 < T) (hT₀ : 0 < T₀) (hτ₀ : τ₀ ∈ Icc 0 T) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hU : JetBound n (Slab T₀) (uncurry u) B) (hH : JetBound n (Slab T) (uncurry h) 1)
    (hOff : JetBound n (univ ×ˢ localInterval T τ₀ 1) (uncurry (offset σ τ₀ h)) (offsetBound n)) :
    JetBound n (univ ×ˢ box (Icc 0 T₀) (localInterval T τ₀ 1) a)
      (uncurry (boxState σ τ₀ u h)) (stateBound n B) := by
  let I := localInterval T τ₀ 1
  let K := box (Icc 0 T₀) I a
  let D := (univ : Set ℝ) ×ˢ K
  have hI := uniqueDiffOn_Icc (local_nontrivial hT hτ₀ zero_lt_one)
  have hK := box_unique (uniqueDiffOn_Icc hT₀) hI ha
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod hK
  have hU' := pull_family_affine (uniqueDiffOn_Icc hT₀) hK
    (fst ℝ ℝ (ℝ × ℝ)).toContinuousAffineMap (norm_fst_le ..) (fun _ hv ↦ hv.1) hU
  have hH' := pull_family_affine (uniqueDiffOn_Icc hT) hK
    (shift (0 : Parameter →L[ℝ] ℝ) τ₀) (by change ‖(0 : Parameter →L[ℝ] ℝ)‖ ≤ 1; simp)
    (fun v _ ↦ by change (0:ℝ)+τ₀ ∈ Icc 0 T; simpa using hτ₀) hH
  have hOff' := pull_family_affine hI hK fastProjection.toContinuousAffineMap fastProjection_norm
    (fun _ hv ↦ hv.2.1) hOff
  let C := amplitudeProjection.comp (snd ℝ ℝ Parameter)
  have hC : ‖C‖ ≤ 1 :=
    (opNorm_comp_le ..).trans ((mul_le_mul_of_nonneg_right amplitudeProjection_norm (norm_nonneg _)).trans (by rw [one_mul]; exact norm_snd_le ..))
  have hAmp : JetBound n D C 1 :=
    JetBound.linear C hD hC (fun p hp ↦ by
      change |p.2.2.2| ≤ 1
      rw [abs_of_nonneg hp.2.2.2.1]
      exact hp.2.2.2.2.trans ha₁)
  have H := (hU'.add hH' hD).add (hAmp.bilinear (lsmul ℝ ℝ (E := State)) hOff' hD) hD
  rw [mul_one] at H
  exact H.congr (fun p _ ↦ by simp [uncurry,boxState,C,fastProjection,amplitudeProjection,shift])

theorem boxState_graph {σ τ₀ a T T₀ L r r₀ η : ℝ} {u h : ℝ → ℝ → State}
    (hT : 0 < T) (hT₀ : 0 < T₀) (hτ₀ : τ₀ ∈ Icc 0 T) (_ha : 0 < a)
    (hr : r₀ ≤ r) (hη : η ≤ r/4) (haSmall : a*offsetBound 3 < r/4)
    (hU : JetBound 3 (Slab T₀) (uncurry u) (r₀/2)) (hH : JetBound 3 (Slab T) (uncurry h) η)
    (hOff : JetBound 3 (univ ×ˢ localInterval T τ₀ 1) (uncurry (offset σ τ₀ h)) (offsetBound 3))
    (hPerU : ∀ t ∈ Icc 0 T₀, Periodic (u · t) L ∧ ∀ s, (u s t).2 = (u 0 t).2)
    (hPerH : ∀ τ ∈ Icc 0 T, Periodic (h · τ) L ∧ ∀ s, (h s τ).2 = (h 0 τ).2) :
    IsGraphFamily L r (box (Icc 0 T₀) (localInterval T τ₀ 1) a) (boxState σ τ₀ u h) := by
  intro v hv
  obtain ⟨hu₁,hu₂⟩ := hPerU v.1 hv.1
  obtain ⟨hh₁,hh₂⟩ := hPerH τ₀ hτ₀
  obtain ⟨ht₁,ht₂⟩ := hPerH v.2.1 (local_subset hv.2.1)
  have hV : 0 ≤ v.2.2 := hv.2.2.1
  refine ⟨fun s ↦ by simp only [boxState,offset,hu₁ s,hh₁ s,ht₁ s],
    fun s ↦ by
      change (u s v.1).2 + (h s τ₀).2 + v.2.2 * (σ⁻¹ * ((h s v.2.1).2 - (h s τ₀).2)) = _
      rw [hu₂ s,hh₂ s,ht₂ s]
      rfl, ?_⟩
  intro s j hj
  have freeze {J : Set ℝ} {f : ℝ → ℝ → State} {B p : ℝ} (hu : UniqueDiffOn ℝ J)
      (hp : p ∈ J) (hf : JetBound 3 (univ ×ˢ J) (uncurry f) B) :
      JetBound 3 univ (f · p) B :=
    hf.affine (freezeRight p) (uniqueDiffOn_univ.prod hu) uniqueDiffOn_univ
      (fun x _ ↦ ⟨mem_univ _,hp⟩) (norm_inl_le_one ℝ ℝ ℝ)
  have U := freeze (uniqueDiffOn_Icc hT₀) hv.1 hU
  have H := freeze (uniqueDiffOn_Icc hT) hτ₀ hH
  have O := freeze (uniqueDiffOn_Icc (local_nontrivial hT hτ₀ zero_lt_one)) hv.2.1 hOff
  have Sm := DefectIncrement.scale_jet uniqueDiffOn_univ O v.2.2
  rw [abs_of_nonneg hV] at Sm
  have Z := (U.add H uniqueDiffOn_univ).add Sm uniqueDiffOn_univ
  have B : r₀/2+η+v.2.2*offsetBound 3 < r := by
    have H := (mul_le_mul_of_nonneg_right hv.2.2.2 O.nonneg).trans_lt haSmall
    linarith
  simpa only [boxState, iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    (Z.bound j hj s (mem_univ _)).trans_lt B

open CurveStep in
theorem stage_small_gate {L T r₀ r ρ G : ℝ} {S : StageSetting} {b : ℝ → Background}
    {N : ℕ → ℝ} {m : ℕ} (hS : IsStageSetting L T r₀ ρ N b m G S) {a : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hGate : (max 3 (max a⁻¹ (4/r))) * G^1 * S.ε^(1/4:ℝ) ≤ 1) :
    let η := S.ε^(5/4:ℝ)*G
    let σ := S.c*η
    0 < σ ∧ σ ∈ Icc 0 a ∧ σ ≤ S.c^2 ∧ η ≤ r/4 ∧ η ≤ 1 := by
  intro η σ
  obtain ⟨hc,hc₁,he,he₁,_,_,_,_,_,_⟩ := curve_scales hS
  have hG := zero_lt_one.trans_le hS.logs.1
  have hq : 0 < S.ε^(1/4:ℝ) := Real.rpow_pos_of_pos he _
  let ν := G*S.ε^(1/4:ℝ)
  have hν : 0 ≤ ν := mul_nonneg hG.le hq.le
  have hBound (x : ℝ) (hx : x ≤ max 3 (max a⁻¹ (4/r))) : x*ν ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hν).trans (by simpa only [ν,pow_one,mul_assoc] using hGate)
  have hη : η = S.ε*ν := by
    dsimp [η,ν]
    rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add he,Real.rpow_one]
    ring
  have hη₀ : 0 < η := mul_pos (Real.rpow_pos_of_pos he _) hG
  have hην : η ≤ ν := hη.trans_le (mul_le_of_le_one_left hν he₁.le)
  have hσν : σ ≤ ν := (mul_le_of_le_one_left hη₀.le hc₁).trans hην
  have hLog : 2/3 ≤ |Real.log S.ε| := by
    rw [abs_of_neg (Real.log_neg he he₁)]
    linarith [Real.log_le_sub_one_of_pos he,hS.scale.2.1]
  have hεc : S.ε ≤ 3*S.c := by
    have hs : √(2:ℝ) ≤ 2 := by norm_num
    have hn : 0 < √(2:ℝ) := by positivity
    unfold StageSetting.c
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hn).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs he.le,mul_le_mul_of_nonneg_left hLog he.le]
  have hν₃ := hBound 3 (le_max_left _ _)
  have hνr := hBound (4/r) ((le_max_right _ _).trans (le_max_right _ _))
  have hνa := hBound a⁻¹ ((le_max_left _ _).trans (le_max_right _ _))
  have hηc : η ≤ S.c := by
    rw [hη]
    nlinarith only [mul_le_mul_of_nonneg_right hεc hν,mul_le_mul_of_nonneg_left hν₃ hc.le]
  have hra : ν ≤ r/4 := by
    rwa [div_mul_eq_mul_div,div_le_iff₀ hr,one_mul,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<4)] at hνr
  have hva : ν ≤ a := by
    rwa [← div_eq_inv_mul,div_le_one ha] at hνa
  exact ⟨mul_pos hc hη₀,⟨mul_nonneg hc.le hη₀.le,hσν.trans hva⟩,
    (mul_le_mul_of_nonneg_left hηc hc.le).trans_eq (pow_two _).symm,
    hην.trans hra,hην.trans (by linarith)⟩

end GPFilament.StageSlow
