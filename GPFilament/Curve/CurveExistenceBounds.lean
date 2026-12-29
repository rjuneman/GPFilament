/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceBackground
import all GPFilament.Curve.FinitePartIdentities
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Uniform background bounds on the compact time interval -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

variable {L T : ℝ} [Fact (0 < L)]

theorem periodic_representative {E : Type*} {f : ℝ → E} (h : Periodic f L) (s : ℝ) :
    ∃ r ∈ Ico 0 L, f s = f r := by
  let r := AddCircle.equivIco L 0 (s : AddCircle L)
  have he : (r.val : AddCircle L) = (s : AddCircle L) := AddCircle.coe_equivIco
  exact ⟨r.val,by simpa only [zero_add] using r.property,(congrArg h.lift he).symm⟩

theorem periodic_sup_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ → E}
    (hf : ContinuousOn (uncurry f) (timeSlab T)) (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) :
    ∃ B, ∀ t ∈ Icc 0 T, ∀ s, ‖f s t‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.mono (show Icc 0 L ×ˢ Icc 0 T ⊆ timeSlab T from fun p hp' ↦ ⟨mem_univ _,hp'.2⟩))
  refine ⟨B,fun t ht s ↦ ?_⟩
  obtain ⟨r,hr,he⟩ := periodic_representative (hp t ht) s
  rw [he]
  exact hB (r,t) ⟨Ico_subset_Icc_self hr,ht⟩

omit [Fact (0 < L)] in
theorem dividedDiff_continuous {γ : ℝ → ℝ → ℝ³} (hT : 0 < T)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (timeSlab T)) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ ‖dividedDiff (γ · p.1.2) p.1.1 p.2‖)
      (timeSlab T ×ˢ univ) := by
  let S : Set ((ℝ × ℝ) × ℝ) := timeSlab T ×ˢ univ
  let F (p : (ℝ × ℝ) × ℝ) (r : ℝ) := deriv (γ · p.1.2) (p.1.1 + r*p.2)
  have hc : Convex ℝ S := (convex_univ.prod (convex_Icc _ _)).prod convex_univ
  have hd : UniqueDiffOn ℝ S := (UniqueDiffOn.prod uniqueDiffOn_univ
    (uniqueDiffOn_Icc hT)).prod uniqueDiffOn_univ
  have hm : MapsTo (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ (p.1.1.1+p.2*p.1.2,p.1.1.2))
      ((S ∩ univ) ×ˢ Icc 0 1) (timeSlab T) := fun p hp ↦ ⟨mem_univ _,hp.1.1.1.2⟩
  have hf : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ univ) ×ˢ Icc 0 1) :=
    (contDiffOn_deriv hT hγ).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
        (p.1.1.1+p.2*p.1.2,p.1.1.2))).contDiffOn hm
  have H := PhaseKernel.interval_integral_contDiffOn hc isOpen_univ
    (show UniqueDiffOn ℝ (S ∩ univ) by rwa [inter_univ]) zero_lt_one hf
  simpa only [inter_univ,dividedDiff,F,uncurry] using H.continuousOn.norm

omit [Fact (0 < L)] in
theorem dividedDiff_periodic {f : ℝ → ℝ³} (hp : Periodic f L) (u : ℝ) :
    Periodic (fun x ↦ dividedDiff f x u) L := by
  intro x
  unfold dividedDiff
  apply intervalIntegral.integral_congr
  intro r _
  have H : x+L+r*u = x+r*u+L := by ring
  change deriv f (x+L+r*u) = deriv f (x+r*u)
  rw [H]
  exact (show Periodic (deriv f) L by
    simpa only [iteratedDeriv_one] using periodic_iterated hp 1) _

omit [Fact (0 < L)] in
theorem compact_positive_lower_bound {E : Type*} [TopologicalSpace E] {K : Set E} {F : E → ℝ}
    (hc : IsCompact K) (hn : K.Nonempty) (hF : ContinuousOn F K) (hp : ∀ x ∈ K, 0 < F x) :
    ∃ m > 0, ∀ x ∈ K, m ≤ F x := by
  obtain ⟨p,hp',hmin⟩ := hc.exists_isMinOn hn hF
  exact ⟨F p,hp p hp',fun x hx ↦ hmin hx⟩

theorem uniform_chord {γ : ℝ → ℝ → ℝ³} (hγ : IsAdmissibleFlow L T γ) :
    ∃ m > 0, ∀ t ∈ Icc 0 T, ∀ s h, h ∈ Icc (-(L/2)) (L/2) →
      m ≤ ‖dividedDiff (γ · t) s h‖ := by
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc 0 L ×ˢ Icc 0 T) ×ˢ Icc (-(L/2)) (L/2)
  let F (p : (ℝ × ℝ) × ℝ) := ‖dividedDiff (γ · p.1.2) p.1.1 p.2‖
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hKS : K ⊆ timeSlab T ×ˢ (univ : Set ℝ) := fun p hp ↦ ⟨⟨mem_univ _,hp.1.2⟩,mem_univ _⟩
  have hne : K.Nonempty := by
    refine ⟨((0,0),0),⟨⟨⟨le_rfl,hγ.length_pos.le⟩,⟨le_rfl,hγ.time_pos.le⟩⟩,?_⟩⟩
    exact ⟨by linarith [hγ.length_pos],by linarith [hγ.length_pos]⟩
  have hp (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K) : 0 < F p := norm_pos_iff.mpr
    (Field.diff_ne_zero hγ.length_pos hγ.embedded hp.1.2 p.1.1 (abs_le.mpr hp.2))
  obtain ⟨m,hm,hmin⟩ := compact_positive_lower_bound hK hne
    ((dividedDiff_continuous hγ.time_pos hγ.embedded.smooth).mono hKS) hp
  refine ⟨m,hm,fun t ht s u hu ↦ ?_⟩
  obtain ⟨r,hr,he⟩ := periodic_representative (dividedDiff_periodic (hγ.embedded.periodic t ht) u) s
  have H := hmin ((r,t),u) ⟨⟨Ico_subset_Icc_self hr,ht⟩,hu⟩
  change m ≤ F ((s,t),u)
  have he' : F ((s,t),u) = F ((r,t),u) := congrArg norm he
  exact H.trans_eq he'.symm

/-- The background and its rates, with the same bound for all admissible parameters. -/
theorem exists_background {γ : ℝ → ℝ → ℝ³} (hγ : IsAdmissibleFlow L T γ) (c₀ : ℝ) :
    ∃ R > 0, ∃ (𝔞 : ℝ) (b : ℝ → Background),
      (∀ t, (b t).c = (γ · t)) ∧
      (∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) ∧
      (∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) := by
  obtain ⟨e₁,e₂,𝔞,he,h𝔞⟩ := adapted_frame hγ
  obtain ⟨m,hm,hch⟩ := uniform_chord hγ
  let rate (f : ℝ → ℝ → ℝ³) (s t : ℝ) := derivWithin (f s) (Icc 0 T) t
  let b (t : ℝ) : Background := ⟨(γ · t),(e₁ · t),(e₂ · t),((rate γ) · t),((rate e₁) · t),((rate e₂) · t)⟩
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) : (b t).IsSmooth L 𝔞 := by
    refine ⟨⟨⟨zero_lt_one,contDiff_slice hγ.embedded.smooth ht,contDiff_slice he.smooth.1 ht,
      contDiff_slice he.smooth.2 ht,hγ.unit_speed t ht,he.orthonormal t ht,?_⟩,hγ.embedded.periodic t ht,
      (he.periodic t ht).1,(he.periodic t ht).2,h𝔞 t ht⟩,?_ ,?_ ,?_⟩
    · simpa only [b,hγ.unit_speed t ht,inv_one,one_smul] using he.cross_eq t ht
    · exact timeSlice_derivative_smooth hγ.time_pos hγ.embedded.smooth hγ.embedded.periodic ht
    · exact timeSlice_derivative_smooth hγ.time_pos he.smooth.1 (fun t ht ↦ (he.periodic t ht).1) ht
    · exact timeSlice_derivative_smooth hγ.time_pos he.smooth.2 (fun t ht ↦ (he.periodic t ht).2) ht
  have hC (i : Fin 6) : ContDiffOn ℝ ∞
      (uncurry fun s t ↦ CurveMap.backgroundComponents b s t i) (timeSlab T) := by
    fin_cases i
    · change ContDiffOn ℝ ∞ (uncurry fun s t ↦ deriv (γ · t) s) _
      exact contDiffOn_deriv hγ.time_pos hγ.embedded.smooth
    · exact he.smooth.1
    · exact he.smooth.2
    · exact contDiffOn_derivWithin hγ.time_pos hγ.embedded.smooth
    · exact contDiffOn_derivWithin hγ.time_pos he.smooth.1
    · exact contDiffOn_derivWithin hγ.time_pos he.smooth.2
  have hCp (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 6) :
      Periodic (fun s ↦ CurveMap.backgroundComponents b s t i) L := by
    have hb := hB t ht
    fin_cases i
    · change Periodic (deriv (γ · t)) L
      simpa only [iteratedDeriv_one] using periodic_iterated (hγ.embedded.periodic t ht) 1
    · exact hb.loop.periodic_fst
    · exact hb.loop.periodic_snd
    · exact hb.c'.periodic
    · exact hb.e₁'.periodic
    · exact hb.e₂'.periodic
  have hf (i : Fin 11) (k : Fin 6) := periodic_sup_bound
    (contDiffOn_spaceJet hγ.time_pos (hC k) i.val).continuousOn
    (fun t ht ↦ periodic_iterated (hCp t ht k) i.val)
  choose A hA using hf
  let B : ℝ := ∑ i : Fin 11, ∑ k : Fin 6, |A i k|
  have hAB i k : A i k ≤ B :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun k ↦ |A i k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ k : Fin 6, |A i k|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  let R := 1 + (B+|c₀|+1+m⁻¹)
  have hR : 0 < R := by dsimp [R,B]; positivity
  have hmR : R⁻¹ < m := by
    rw [inv_lt_comm₀ hR hm]
    dsimp [R]
    have hB₀ : 0 ≤ B := by dsimp [B]; positivity
    linarith only [hB₀,abs_nonneg c₀]
  refine ⟨R,hR,𝔞,b,fun _ ↦ rfl,fun t ht s ↦ hγ.binormal t ht s,?_⟩
  intro δ hδ 𝔠 h𝔠
  refine ⟨hγ.embedded.smooth.prodMk (he.smooth.1.prodMk he.smooth.2),fun t ht ↦ ⟨hB t ht,?_⟩,?_⟩
  · refine ⟨fun s ↦ ?_,fun s h hh ↦ hmR.trans_le (hch t ht s h hh)⟩
    change ‖((backgroundJet (b t) δ 𝔠 s).1,δ,𝔠)‖ < R
    rw [Prod.norm_def, max_lt_iff,Prod.norm_def,max_lt_iff]
    refine ⟨?_,?_ ,?_⟩
    · rw [pi_norm_lt_iff hR]
      intro i
      rw [pi_norm_lt_iff hR]
      intro k
      have hh := (hA i k t ht s).trans (hAB i k)
      have H : (backgroundJet (b t) δ 𝔠 s).1 i k =
          iteratedDeriv i.val (fun x ↦ CurveMap.backgroundComponents b x t k) s := by
        fin_cases k <;> rfl
      rw [H]
      exact hh.trans_lt (by dsimp only [R]; linarith [abs_nonneg c₀,inv_pos.mpr hm])
    · rw [Real.norm_eq_abs,abs_of_nonneg hδ.1]
      have hB₀ : 0 ≤ B := by dsimp [B]; positivity
      exact hδ.2.trans_lt (by dsimp [R]; linarith [abs_nonneg c₀,inv_pos.mpr hm])
    · have hB₀ : 0 ≤ B := by dsimp [B]; positivity
      exact h𝔠.trans_lt (by dsimp [R]; linarith [le_abs_self c₀,inv_pos.mpr hm])
  · intro s t ht
    have H (f : ℝ → ℝ → ℝ³) (hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T)) :
        HasDerivWithinAt (f s) (rate f s t) (Icc 0 T) t :=
      (((hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨mem_univ _,hx⟩)) t ht).differentiableWithinAt
        (by simp)).hasDerivWithinAt
    exact (H γ hγ.embedded.smooth).prodMk ((H e₁ he.smooth.1).prodMk (H e₂ he.smooth.2))

end GPFilament.CurveExistence

end
