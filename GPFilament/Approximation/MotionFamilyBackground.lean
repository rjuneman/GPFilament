/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyInput

/-! # Uniform background derivatives and local bounds for smooth families -/

@[expose] public noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology NNReal

namespace GPFilament.MotionFamily

open PhaseKernel CurveMap MotionTaylor

variable {L T μ : ℝ} [Fact (0 < L)] {hT : 0 < T}
variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set P}

omit [Fact (0 < L)] in
theorem periodic_jointJet {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {f : ℝ × Q → F} (hu : UniqueDiffOn ℝ U)
    (hs : ContDiffOn ℝ ∞ f (Domain U)) (hp : PeriodicFamily L U f) (j : ℕ) :
    PeriodicFamily L U (iteratedFDerivWithin ℝ j f (Domain U)) := by
  induction j with
  | zero =>
    intro v hv s
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,hp v hv s]
  | succ j ih =>
    have Hs : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ j f (Domain U)) (Domain U) :=
      fun x hx ↦ (hs x hx).iteratedFDerivWithin_right (uniqueDiffOn_univ.prod hu) (by simp) hx
    have H := fderiv_periodic hu Hs ih
    intro v hv s
    simp only [iteratedFDerivWithin_succ_eq_comp_left,Function.comp_apply,H v hv s]

omit [NormedSpace ℝ F] in
theorem period_extend {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {f : ℝ × Q → F} (hc : ContinuousOn f (Domain U)) (hp : PeriodicFamily L U f)
    {B : ℝ} (h : ∀ s ∈ Icc 0 L, ∀ v ∈ U, ‖f (s,v)‖ ≤ B) :
    ∀ x ∈ Domain U, ‖f x‖ ≤ B := by
  rintro ⟨s,v⟩ hx
  obtain ⟨s',hs',he⟩ := AddCircle.eq_coe_Ico (s : AddCircle L)
  have hc' : Continuous (fun t ↦ f (t,v)) :=
    hc.comp_continuous (continuous_id.prodMk continuous_const) (fun t ↦ ⟨mem_univ _,hx.2⟩)
  have he' : f (s',v) = f (s,v) := by
    rw [← toCircle_apply hc' (hp v hx.2) s',he,toCircle_apply hc' (hp v hx.2)]
  rw [← he']
  exact h s' (Ico_subset_Icc_self hs') v hx.2

theorem bounded_path {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hT : 0 < T) (y : pathSpace L T E) (n : ℕ) :
    ∃ B ≥ 0, JetBound n (slab T 1) (uncurry (y : ℝ → ℝ → E)) B := by
  let f : X → E := uncurry (y : ℝ → ℝ → E)
  let V := Icc 0 T
  have hs : ContDiffOn ℝ ∞ f (Domain V) := pathSpace.smooth y
  have hu := uniqueDiffOn_Icc hT
  have hv : UniqueDiffOn ℝ (Domain V) := uniqueDiffOn_univ.prod hu
  have hc (j : ℕ) : ContinuousOn (iteratedFDerivWithin ℝ j f (Domain V)) (Domain V) :=
    hs.continuousOn_iteratedFDerivWithin (by simp) hv
  have hC : IsCompact (Icc 0 L ×ˢ V) := isCompact_Icc.prod isCompact_Icc
  have h (i : Fin (n+1)) : ∃ B ≥ 0, ∀ x ∈ Icc 0 L ×ˢ V, ‖iteratedFDerivWithin ℝ i f (Domain V) x‖ ≤ B := by
    obtain ⟨B,hB⟩ := hC.bddAbove_image ((hc i).norm.mono (prod_mono_left (subset_univ _)))
    exact ⟨max 0 B,le_max_left _ _,fun x hx ↦ (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hbound using h
  let C := ∑ i : Fin (n+1), B i
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hB i
  have hfd : JetBound n (Domain V) f C := by
    refine ⟨hC₀,hs,?_⟩
    intro j hj x hx
    let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    exact (period_extend (hc j) (periodic_jointJet hu hs (fun t _ ↦ pathSpace.periodic y t) j)
      (fun s hs t ht ↦ hbound i (s,t) ⟨hs,ht⟩) x hx).trans
        (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))
  exact ⟨C,hC₀,by simpa only [slab,Domain,V,f,one_mul] using hfd⟩

theorem background_uniform (S : Setup (L := L) hT) (n : ℕ) :
    ∃ B ≥ 0, ∀ {δ 𝔠 μ : ℝ}, δ ∈ Icc (0:ℝ) 1 → |𝔠| ≤ S.c₀ → 1 ≤ μ →
      ∀ {K : Set P}, UniqueDiffOn ℝ K →
      JetBound n (familyDomain T μ K) (fun x ↦ backgroundJet (S.b (x.2.1/μ)) δ 𝔠 x.1) B := by
  obtain ⟨B,hB,hBg⟩ := bounded_path hT (backgroundPath0 hT S.baseBackground) n
  let A := (snd ℝ StateJet BackgroundJet).comp inputModel.symm.toContinuousLinearMap
  let C := ‖A‖*B+max 1 S.c₀
  refine ⟨C,by positivity,?_⟩
  intro δ 𝔠 μ hδ h𝔠 hμ K hu
  let R : (ℝ × (ℝ × P)) →L[ℝ] X :=
    (fst ℝ ℝ (ℝ × P)).prod (fst ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P))
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change max ‖x.1‖ ‖x.2.1‖ ≤ 1*max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
    rw [one_mul]
    exact max_le_max le_rfl (le_max_left _ _)
  have hU := family_unique (K := K) hT zero_lt_one hu
  have hmap : MapsTo R (familyDomain T 1 K) (slab T 1) := fun _ hx ↦ ⟨mem_univ _,hx.2.1⟩
  have H := (hBg.affine R.toContinuousAffineMap (slab_unique hT zero_lt_one) hU hmap hR).clm A hU
  let E : BackgroundJet := (0,δ,𝔠)
  have hE : ‖E‖ ≤ max 1 S.c₀ := by
    change max ‖(0 : Fin 11 → Fin 6 → EuclideanSpace ℝ (Fin 3))‖ (max |δ| |𝔠|) ≤ _
    rw [norm_zero,abs_of_nonneg hδ.1]
    exact max_le (by positivity) (max_le_max hδ.2 h𝔠)
  have h₀ : JetBound n (familyDomain T 1 K) (uncurry fun s v ↦ backgroundJet (S.b v.1) δ 𝔠 s) C := by
    refine ((H.add ((JetBound.const E).mono hE) hU).congr ?_)
    intro x hx
    have ht : x.2.1 ∈ Icc 0 T := by simpa only [one_mul] using hx.2.1
    have H := backgroundPath_decode hT S.baseBackground δ 𝔠 x.1 x.2.1 ht
    have hp : (parameterPath (L := L) (T := T) δ 𝔠 : ℝ → ℝ → Input) x.1 x.2.1 = inputModel (0,E) :=
      ite_eq_left ht
    rw [Submodule.coe_add,Pi.add_apply,Pi.add_apply,hp,map_add,ContinuousLinearEquiv.symm_apply_apply] at H
    exact (congrArg Prod.snd H).symm
  exact slow_family_jet hT hμ hu h₀

/-- Only finitely many of the joint derivatives are needed at any one order.
The compact period and time interval supply a common neighbourhood in the parameter. -/
theorem local_family_bound (hT : 0 < T) (hμ : 0 < μ)
    (hu : UniqueDiffOn ℝ K) {f : ℝ × (ℝ × P) → F}
    (hs : ContDiffOn ℝ ∞ f (familyDomain T μ K))
    (hper : PeriodicFamily L (Icc 0 (μ*T) ×ˢ K) f)
    (n : ℕ) {q : P} (hq : q ∈ K) :
    ∃ r > 0, ∃ B ≥ 0, JetBound n (familyDomain T μ (K ∩ Metric.ball q r)) f B := by
  let V := period L T μ
  have hV : IsCompact V := isCompact_Icc.prod isCompact_Icc
  have hv := family_unique hT hμ hu
  let G (j : ℕ) (x : P × X) := iteratedFDerivWithin ℝ j f (familyDomain T μ K) (familyOrder P x)
  have hGc (j : ℕ) : ContinuousOn (G j) (K ×ˢ V) :=
    (hs.continuousOn_iteratedFDerivWithin (m := j) (by simp) hv).comp
      (familyOrder P).continuous.continuousOn (fun x hx ↦ ⟨mem_univ _,hx.2.2,hx.1⟩)
  have h (j : Fin (n+1)) :
      ∃ B ≥ 0, (∀ᶠ p in 𝓝[K] q, ∀ a ∈ V, ‖G j (p,a)‖ ≤ B) := by
    have H : ContinuousOn (fun a ↦ G j (q,a)) V :=
      (hGc j).comp (continuous_const.prodMk continuous_id).continuousOn (fun a ha ↦ ⟨hq,ha⟩)
    obtain ⟨M,hM⟩ := hV.bddAbove_image H.norm
    refine ⟨max M 0+1,by positivity,?_⟩
    filter_upwards [eventually_uniform_sub_on_compact hV (hGc j) hq (by norm_num : (0:ℝ) < 1)] with p hp
    intro a ha
    have H₀ := (hM ⟨a,ha,rfl⟩).trans (le_max_left M 0)
    exact (norm_le_norm_sub_add (G j (p,a)) (G j (q,a))).trans
      ((add_le_add (hp a ha).le H₀).trans_eq (add_comm _ _))
  choose B hB hBnd using h
  have H : ∀ᶠ p in 𝓝[K] q, ∀ j : Fin (n+1), ∀ a ∈ V, ‖G j (p,a)‖ ≤ B j :=
    Filter.eventually_all.mpr hBnd
  obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  let C := ∑ j : Fin (n+1), B j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hB j
  have hl : UniqueDiffOn ℝ (K ∩ Metric.ball q r) := hu.inter Metric.isOpen_ball
  have hinc : familyDomain T μ (K ∩ Metric.ball q r) ⊆ familyDomain T μ K :=
    prod_mono_right (prod_mono_right inter_subset_left)
  refine ⟨r,hr,C,hC,⟨hC,hs.mono hinc,?_⟩⟩
  intro j hj x hx
  rw [iteratedFDerivWithin_subset hinc (family_unique hT hμ hl) hv (hs.of_le (by simp)) hx]
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hD := hs.continuousOn_iteratedFDerivWithin (m := j) (by simp) hv
  have Hp := periodic_jointJet ((uniqueDiffOn_Icc (mul_pos hμ hT)).prod hu) hs hper j
  exact period_extend (hD.mono hinc) (fun v hv s ↦ Hp v ⟨hv.1,hv.2.1⟩ s) (fun s h_s v hv ↦ by
    let a : X := (s,v.1)
    have hbound := hsub ⟨hrN hv.2.2,hv.2.1⟩ i a ⟨h_s,hv.1⟩
    exact hbound.trans (Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ _))) x hx

end GPFilament.MotionFamily

end
