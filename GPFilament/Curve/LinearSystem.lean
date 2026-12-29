/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearEnergy
import GLSolvability.Preliminaries.Analysis.ODE.Linear
import Mathlib.Topology.Order.ProjIcc

/-! # Galerkin construction of the linear evolution -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

namespace CurveSystem

variable {𝒮 : CurveSystem F} {T Λ K B : ℝ} {c κ : ℤ → ℝ} {h : ℝ → ℤ → F}

set_option maxHeartbeats 400000 in
private theorem exists_galerkin (ht : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hh : ∀ n, ContinuousOn (h · n) (Icc 0 T)) (S : Finset ℤ) (V₀ : ℤ → F) :
    ∃ V, 𝒮.IsGalerkin Λ T S h V ∧ V 0 = restrict S V₀ := by
  classical
  let I := {n // n ∈ S}
  let E := I → F
  let J (u : E) (n : ℤ) := if hn : n ∈ S then u ⟨n,hn⟩ else 0
  let G (t : ℝ) (n k : I) : F →L[ℂ] F := ((2 * Real.pi * Complex.I * (k : ℤ)) • 𝒮.A t (n-k)) +
      (Λ⁻¹ * Real.log (freqWeight k)) • 𝒮.M t (n-k) + 𝒮.Q t (n-k) k
  let W (t : ℝ) : E →L[ℂ] E := ∑ n : I, (ContinuousLinearMap.single ℂ (fun _ : I ↦ F) n).comp
      ((𝒮.P t n).comp (ContinuousLinearMap.proj n) + ∑ k : I, (G t n k).comp (ContinuousLinearMap.proj k))
  have hG (n k : I) : ContinuousOn (fun u ↦ G u n k) (Icc 0 T) := by
    let j : ℤ := n.val - k.val
    let a : ℂ := 2 * Real.pi * Complex.I * (k.val : ℂ)
    let b : ℝ := Λ⁻¹ * Real.log (freqWeight k.val)
    have hA := (H.continuous_A j).const_smul a
    have hM := (H.continuous_M j).const_smul b
    exact (hA.add hM).add (H.continuous_Q j k.val)
  have hW : ContinuousOn W (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun n _ ↦ ContinuousOn.clm_comp continuousOn_const ?_
    exact ((H.continuous_P n).clm_comp continuousOn_const).add
      (continuousOn_finsetSum _ fun k _ ↦ (hG n k).clm_comp continuousOn_const)
  let L (t : ℝ) := (W (projIcc 0 T ht.le t)).restrictScalars ℝ
  let f (t : ℝ) : E := fun n ↦ h (projIcc 0 T ht.le t) n
  have hc : Continuous L := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hW).comp continuous_projIcc)
  have hf : Continuous f := continuous_pi fun n ↦ (continuousOn_iff_continuous_domRestrict.1 (hh n)).comp continuous_projIcc
  obtain ⟨u, hu₀, hu⟩ := exists_hasDerivAt_linearODE isOpen_univ ordConnected_univ
    hc.continuousOn hf.continuousOn (t₀ := 0) (mem_univ _) (fun n ↦ V₀ n)
  refine ⟨fun t ↦ J (u t), ⟨fun _ _ n hn ↦ dite_eq_right hn, ?_⟩, ?_⟩
  · intro t ht' n
    by_cases hn : n ∈ S
    · have hdu := (ContinuousLinearMap.proj (R := ℝ) (⟨n,hn⟩ : I)).hasFDerivAt.comp_hasDerivAt t
        (hu t (mem_univ _))
      have happ : W t (u t) ⟨n, hn⟩ = 𝒮.apply Λ t (J (u t)) n := by
        rw [apply_finite S (fun k hk ↦ dite_eq_right hk), ← Finset.sum_coe_sort]
        have hsum (A : I → F) (i : I) : (∑ j, Pi.single j (A j)) i = A i := by rw [Finset.sum_apply, Fintype.sum_pi_single]
        simp only [W, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, hsum]
        simp [G, hn, ContinuousLinearMap.proj, entry]
        rw [← Finset.univ_eq_attach]
        rfl
      have hdu' : HasDerivWithinAt (fun x ↦ u x ⟨n,hn⟩)
          (W (projIcc 0 T ht.le t) (u t) ⟨n,hn⟩ + h (projIcc 0 T ht.le t) n) (Icc 0 T) t :=
        hdu.hasDerivWithinAt
      rw [projIcc_of_mem ht.le ht'] at hdu'
      simp only [restrict, ite_eq_left hn, J, dite_eq_left hn]
      exact hdu'.congr_deriv (congrArg (· + h t n) happ)
    · simpa [J, restrict, hn] using (hasDerivWithinAt_const t (Icc 0 T) (0 : F))
  · funext n
    simp [J, hu₀, restrict]

omit [CompleteSpace F] in
private theorem apply_decay (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ {u : ℤ → F} {R : ℝ}, 0 ≤ R → decay (p+3) u R →
      (∀ n, Summable fun k ↦ ‖𝒮.entry Λ t (n-k) k (u k)‖) ∧ decay p (𝒮.apply Λ t u) (C*R) := by
  obtain ⟨d,hd⟩ := H.order
  let C := |d| + 3 * (2 : ℝ)^p * mass c p
  by_cases hI : Icc (0 : ℝ) T = ∅
  · exact ⟨0, le_rfl, by simp [hI]⟩
  obtain ⟨t₀,ht₀⟩ := Set.ne_empty_iff_nonempty.mp hI
  have hmass : 0 ≤ mass c p := tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (H.nonneg_c ht₀ j)
  refine ⟨C, by dsimp [C]; positivity, fun t ht u R hR hu ↦ ?_⟩
  let f (n k : ℤ) := 𝒮.entry Λ t (n-k) k (u k)
  let a (j : ℤ) := freqWeight j ^ p * c j
  have ha : Summable a := H.summable_c ht p
  have hW (n k : ℤ) : freqWeight n ^ p * ‖f n k‖ ≤ ((3 * (2 : ℝ)^p)*R)*a (n-k) := by
    have hprod : freqWeight n ≤ 2 * freqWeight (n-k) * freqWeight k := by
      have h := freqWeight_add_le (n-k) k
      rw [sub_add_cancel] at h
      have h₁ := one_le_freqWeight (n-k)
      have h₂ := one_le_freqWeight k
      have hh := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
      exact h.trans (by nlinarith)
    have hpos (j : ℤ) : 0 < freqWeight j := freqWeight_pos j
    have hn (j : ℤ) : 0 ≤ freqWeight j ^ p := Real.rpow_nonneg (freqWeight_pos j).le _
    calc
      _ ≤ (2 * freqWeight (n-k) * freqWeight k)^p * ((3*c (n-k))*(freqWeight k*‖u k‖)) :=
        mul_le_mul (Real.rpow_le_rpow (freqWeight_pos n).le hprod hp) (H.norm_entry_le ht hΛ _ _ _) (norm_nonneg _) (by
          exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpos _).le) (hpos k).le) _)
      _ = ((3 * (2 : ℝ)^p)*a (n-k))*(freqWeight k ^ (p+1)*‖u k‖) := by
        rw [Real.mul_rpow (mul_nonneg (by norm_num) (hpos _).le) (freqWeight_pos k).le, Real.mul_rpow (by norm_num)
          (freqWeight_pos (n-k)).le, Real.rpow_add (freqWeight_pos k), Real.rpow_one]
        dsimp [a]
        ring
      _ ≤ _ := by
        have hka : 0 ≤ a (n-k) := mul_nonneg (hn _) (H.nonneg_c ht _)
        rw [mul_right_comm (3 * (2 : ℝ)^p) R (a (n-k))]
        exact mul_le_mul_of_nonneg_left (decay_mono hu (show p+1 ≤ p+3 by linarith) k) (by positivity)
  have hs (n : ℤ) : Summable fun k ↦ ((3*(2:ℝ)^p)*R)*a (n-k) := ((Equiv.subLeft n).summable_iff.mpr ha).mul_left _
  have hf (n : ℤ) : Summable fun k ↦ ‖f n k‖ := by
    refine (((hs n).of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _)
      (norm_nonneg _)) (hW n)).mul_left (freqWeight n ^ p)⁻¹).congr ?_
    intro k
    rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (freqWeight_pos n) p).ne', one_mul]
  refine ⟨hf, fun n ↦ ?_⟩
  have hP : freqWeight n ^ p * ‖𝒮.P t n (u n)‖ ≤ |d| *R := calc
    _ ≤ freqWeight n ^ p * ((|d| * freqWeight n ^ 3) * ‖u n‖) := by
      refine mul_le_mul_of_nonneg_left (((𝒮.P t n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_trans (hd t ht n) (mul_le_mul_of_nonneg_right
          (le_abs_self d) (by have := freqWeight_pos n; positivity))) (norm_nonneg _)))
        (Real.rpow_nonneg (freqWeight_pos n).le _)
    _ = |d| * (freqWeight n ^ (p+3)*‖u n‖) := by rw [Real.rpow_add (freqWeight_pos n), Real.rpow_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu n) (abs_nonneg _)
  have hconv : freqWeight n ^ p * ‖∑' k, f n k‖ ≤ ((3*(2:ℝ)^p)*R)*mass c p := by
    have ht' := (hf n).mul_left (freqWeight n ^ p)
    have h' := (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hf n))
      (Real.rpow_nonneg (freqWeight_pos n).le p)).trans
        (((hf n).tsum_mul_left (freqWeight n ^ p)).ge.trans (ht'.tsum_le_tsum (hW n) (hs n)))
    calc
      _ ≤ ∑' k, ((3*(2:ℝ)^p)*R)*a (n-k) := h'
      _ = _ := by exact ((Equiv.subLeft n).tsum_eq (fun j ↦ ((3*(2:ℝ)^p)*R)*a j)).trans (ha.tsum_mul_left _)
  change freqWeight n ^ p * ‖𝒮.P t n (u n) + ∑' k, f n k‖ ≤ C*R
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (freqWeight_pos n).le _)).trans ?_
  rw [mul_add]
  exact (add_le_add hP hconv).trans_eq (by dsimp [C]; ring)

private theorem apply_sub_rapid (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {u v : ℤ → F} (hu : IsRapid u) (hv : IsRapid v) :
    𝒮.apply Λ t (u-v) = 𝒮.apply Λ t u - 𝒮.apply Λ t v := by
  obtain ⟨_,_,hh⟩ := apply_decay H hΛ (p := 0) le_rfl
  have hU := (hh t ht (u := u) (seqNorm_nonneg 3 u) (by rw [zero_add]; exact (hu.square 3).pointwise)).1
  have hV := (hh t ht (u := v) (seqNorm_nonneg 3 v) (by rw [zero_add]; exact (hv.square 3).pointwise)).1
  funext n
  unfold apply
  change _ + (∑' k, 𝒮.entry Λ t (n-k) k (u k-v k)) = _ + (∑' k, 𝒮.entry Λ t (n-k) k (u k)) - (_ + (∑' k, 𝒮.entry Λ t (n-k) k (v k)))
  simp only [entry_sub, (hU n).of_norm.tsum_sub (hV n).of_norm, Pi.sub_apply, map_sub]
  abel

private def defect (𝒮 : CurveSystem F) (Λ : ℝ) (N : ℕ) (h U : ℝ → ℤ → F) (t : ℝ) : ℤ → F := let f := 𝒮.apply Λ t (U t) + h t
  restrict (modes N) f - f

private theorem difference_galerkin (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) {U V e f : ℝ → ℤ → F} {S S' : Finset ℤ}
    (hu : ∀ t ∈ Icc 0 T, ∀ n ∉ S, U t n = 0) (hv : ∀ t ∈ Icc 0 T, ∀ n ∉ S', V t n = 0)
    (hu' : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (U · n)
      (𝒮.apply Λ t (U t) n + h t n + e t n) (Icc 0 T) t)
    (hv' : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (V · n)
      (𝒮.apply Λ t (V t) n + h t n + f t n) (Icc 0 T) t) :
    𝒮.IsGalerkin Λ T (S ∪ S') (e-f) (U-V) := by
  refine ⟨fun t ht n hn ↦ ?_, fun t ht n ↦ ?_⟩
  · have hh : n ∉ S ∧ n ∉ S' := by simpa using hn
    simp [hu t ht n hh.1, hv t ht n hh.2]
  · have hd := (hu' t ht n).sub (hv' t ht n)
    by_cases hn : n ∈ S ∪ S'
    · apply hd.congr_deriv
      rw [restrict, ite_eq_left hn, Pi.sub_apply, apply_sub_rapid H hΛ ht
        (IsRapid.of_finite S (hu t ht)) (IsRapid.of_finite S' (hv t ht))]
      simp only [Pi.sub_apply]
      abel
    · have hzero (u : ℝ) (ht' : u ∈ Icc 0 T) : (U-V) u n = 0 := by
        have hh : n ∉ S ∧ n ∉ S' := by simpa using hn
        simp [hu u ht' n hh.1, hv u ht' n hh.2]
      simp only [restrict, ite_eq_right hn]
      exact (hasDerivWithinAt_const t (Icc 0 T) (0 : F)).congr_of_mem (fun _ hx ↦ hzero _ hx) ht

omit [CompleteSpace F] in
private theorem defect_equation {N : ℕ} {U : ℝ → ℤ → F} (H : 𝒮.IsGalerkin Λ T (modes N) h U) (t : ℝ) (ht : t ∈ Icc 0 T) (n : ℤ) :
    HasDerivWithinAt (U · n) (𝒮.apply Λ t (U t) n + h t n + 𝒮.defect Λ N h U t n) (Icc 0 T) t := by
  apply (H.2 t ht n).congr_deriv
  simp only [defect, Pi.sub_apply, Pi.add_apply]
  abel

omit [CompleteSpace F] in
private theorem defect_decay (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) {U : ℕ → ℝ → ℤ → F}
    (hu : ∀ s ≥ 0, ∃ R ≥ 0, ∀ N t, t ∈ Icc 0 T → decay s (U N t) R)
    (hh : ∀ s ≥ 0, ∃ R ≥ 0, ∀ t ∈ Icc 0 T, decay s (h t) R) (s : ℝ) (hs : 0 ≤ s) :
    ∃ R ≥ 0, ∀ N t, t ∈ Icc 0 T → decay s (𝒮.defect Λ N h (U N) t) (R * rate N) := by
  obtain ⟨C,hC,hOp⟩ := apply_decay H hΛ (show 0 ≤ s+1 by linarith)
  obtain ⟨R,hR,hU⟩ := hu (s+1+3) (by linarith)
  obtain ⟨D,hD,hD'⟩ := hh (s+1) (by linarith)
  refine ⟨C*R+D, by positivity, fun N t ht n ↦ ?_⟩
  have hw (n : ℤ) : 0 ≤ freqWeight n ^ (s+1) := Real.rpow_nonneg (freqWeight_pos n).le _
  have hsum : decay (s+1) (𝒮.apply Λ t (U N t)+h t) (C*R+D) := fun n ↦ (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw n)).trans (by
      rw [mul_add]
      exact add_le_add ((hOp t ht hR (hU N t ht)).2 n) (hD' t ht n))
  simpa only [defect, restrict, restrictModes, Pi.sub_apply, norm_sub_rev, rate, div_eq_mul_inv]
    using decay_tail hsum (by positivity) N n

omit [CompleteSpace F] in
private theorem galerkin_compare (hT : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) (hKT : (K+1)*T ≤ Λ)
    {W e : ℝ → ℤ → F} {S : Finset ℤ} (hW : 𝒮.IsGalerkin Λ T S e W) {D : ℕ → ℝ}
    (hD : ∀ k, 0 ≤ D k)
    (hD₀ : ∀ k : ℕ, decay ((k : ℝ)+2) (W 0) (D k))
    (hDe : ∀ k : ℕ, ∀ t ∈ Icc 0 T, decay ((k : ℝ)+2) (e t) (D k))
    (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) :
    seqNorm m (W t) ≤ tameConst T B m *
      (decayConst * D (m+1) + mass c ((m : ℝ)+1) * (decayConst * D 2)) :=
  galerkin_tame hT H hΛ hKT hW (fun k ↦ (decay_norm (hD₀ k) (hD k)).2)
    (fun k t ht ↦ decay_norm (hDe k t ht) (hD k)) m hm t ht

private theorem approximate_cauchy (hT : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) (hKT : (K+1)*T ≤ Λ)
    {U : ℕ → ℝ → ℤ → F} {V₀ : ℤ → F} (h₀ : IsRapid V₀)
    (hU : ∀ N, 𝒮.IsGalerkin Λ T (modes N) h (U N) ∧ U N 0 = restrict (modes N) V₀)
    (he : ∀ s ≥ 0, ∃ R ≥ 0, ∀ N t, t ∈ Icc 0 T → decay s (𝒮.defect Λ N h (U N) t) (R * rate N))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ 0, ∀ N M t, t ∈ Icc 0 T → decay m (U N t-U M t) (C*(rate N+rate M)) := by
  choose R hR hE using fun k : ℕ ↦ he ((k : ℝ)+2) (by positivity)
  let D (k : ℕ) := seqNorm ((k : ℝ)+3) V₀ + R k
  let C := tameConst T B m * (decayConst * D (m+1) + mass c ((m : ℝ)+1) * (decayConst * D 2))
  have hmass : 0 ≤ mass c ((m : ℝ)+1) := tsum_nonneg fun j ↦ mul_nonneg
    (Real.rpow_nonneg (freqWeight_pos j).le _) (H.nonneg_c (t := 0) ⟨le_rfl, hT.le⟩ j)
  have hD (k : ℕ) : 0 ≤ D k := add_nonneg (seqNorm_nonneg _ _) (hR k)
  refine ⟨C, by
    exact mul_nonneg (by dsimp [tameConst,lowConst,energyConst]; positivity)
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hD (m+1)))
        (mul_nonneg hmass (mul_nonneg (Real.sqrt_nonneg _) (hD 2)))),
    fun N M' t ht n ↦ ?_⟩
  let d (k : ℕ) := D k * (rate N+rate M')
  have hzero (k : ℕ) : decay ((k : ℝ)+2) ((U N-U M') 0) (d k) := by
    have HN := decay_tail (show decay (((k : ℝ)+2)+1) V₀ (seqNorm ((k : ℝ)+3) V₀) by
      rw [show (k : ℝ)+2+1 = (k : ℝ)+3 by ring]; exact (h₀.square _).pointwise)
      (seqNorm_nonneg ((k : ℝ)+3) V₀) N (s := (k : ℝ)+2)
    have HM := decay_tail (show decay (((k : ℝ)+2)+1) V₀ (seqNorm ((k : ℝ)+3) V₀) by
      rw [show (k : ℝ)+2+1 = (k : ℝ)+3 by ring]; exact (h₀.square _).pointwise)
      (seqNorm_nonneg ((k : ℝ)+3) V₀) M' (s := (k : ℝ)+2)
    have heq : (U N-U M') 0 = (V₀ - restrictModes (modes M') V₀) - (V₀ - restrictModes (modes N) V₀) := by
      change U N 0 - U M' 0 = _
      rw [(hU N).2, (hU M').2]
      change restrictModes (modes N) V₀ - restrictModes (modes M') V₀ = _
      abel
    rw [heq]
    intro n
    have hh := decay_sub HM HN n
    simp only [div_eq_mul_inv] at hh
    refine hh.trans ?_
    calc
      _ = seqNorm ((k : ℝ)+3) V₀ * (rate N + rate M') := by unfold rate; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hR k))
        (add_nonneg (rate_nonneg N) (rate_nonneg M'))
  have hf (k : ℕ) (u : ℝ) (hu : u ∈ Icc 0 T) :
      decay ((k : ℝ)+2) ((𝒮.defect Λ N h (U N)-𝒮.defect Λ M' h (U M')) u) (d k) := by
    intro n
    refine (decay_sub (hE k N u hu) (hE k M' u hu) n).trans ?_
    dsimp [d,D]
    nlinarith [mul_nonneg (seqNorm_nonneg ((k : ℝ)+3) V₀) (add_nonneg (rate_nonneg N) (rate_nonneg M'))]
  have hg := difference_galerkin H hΛ (hU N).1.1 (hU M').1.1
    (fun t ht n ↦ defect_equation (hU N).1 t ht n) (fun t ht n ↦ defect_equation (hU M').1 t ht n)
  have hh := galerkin_compare hT H hΛ hKT hg (fun k ↦ by
    dsimp [d,D]; exact mul_nonneg (add_nonneg (seqNorm_nonneg _ _) (hR _))
      (add_nonneg (rate_nonneg _) (rate_nonneg _))) hzero hf m hm t ht
  exact ((SeqSquare.of_finite _ (hg.1 t ht) (s := (m : ℝ))).pointwise n).trans
    (hh.trans_eq (by dsimp [d,C]; ring))

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem pass_bound {U : ℕ → ℤ → F} {V : ℤ → F} {s C : ℝ} (hC : 0 ≤ C) (hu : ∀ N, SeqSquare s (U N) ∧ seqNorm s (U N) ≤ C)
    (hV : ∀ n, Tendsto (U · n) atTop (𝓝 (V n))) : SeqSquare s V ∧ seqNorm s V ≤ C := by
  have H (S : Finset ℤ) : ∑ n ∈ S, (freqWeight n ^ s * ‖V n‖)^2 ≤ C^2 := by
    refine le_of_tendsto' (tendsto_finsetSum _ (fun n _ ↦ ((hV n).norm.const_mul _).pow 2)) fun N ↦ ?_
    exact ((hu N).1.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans (by
      rw [← (hu N).1.norm_sq]
      exact pow_le_pow_left₀ (seqNorm_nonneg _ _) (hu N).2 _)
  exact ⟨SeqSquare.of_finset_bound H, seqNorm_le_of_finset_bound hC H⟩

private theorem limit_equation (hT : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ)
    (hh : ∀ n, ContinuousOn (h · n) (Icc 0 T)) {U : ℕ → ℝ → ℤ → F} {V : ℝ → ℤ → F}
    (hu : ∀ N, 𝒮.IsGalerkin Λ T (modes N) h (U N)) (hr : ∀ t ∈ Icc 0 T, IsRapid (V t))
    (hlim : ∀ t ∈ Icc 0 T, ∀ n, Tendsto (fun N ↦ U N t n) atTop (𝓝 (V t n)))
    (hclose : ∀ s ≥ 0, ∃ C ≥ 0, ∀ N t, t ∈ Icc 0 T → decay s (U N t - V t) (C*rate N)) :
    ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (V · n)
      (𝒮.apply Λ t (V t) n + h t n) (Icc 0 T) t := by
  intro t ht n
  let f (u : ℝ) := 𝒮.apply Λ u (V u) n + h u n
  let g (N : ℕ) (u : ℝ) := restrict (modes N) (fun k ↦ 𝒮.apply Λ u (U N u) k + h u k) n
  have hg (N : ℕ) : ContinuousOn (g N) (Icc 0 T) := by
    have hc (k : ℤ) : ContinuousOn (fun u ↦ U N u k) (Icc 0 T) := fun u hu' ↦ ((hu N).2 u hu' k).continuousWithinAt
    by_cases hn : n ∈ modes N
    · have hker (k : ℤ) : ContinuousOn (fun u ↦ 𝒮.entry Λ u (n-k) k (U N u k)) (Icc 0 T) := by
        have hA := (H.continuous_A (n-k)).clm_apply ((hc k).const_smul (2 * Real.pi * Complex.I * k : ℂ))
        have hM := ((H.continuous_M (n-k)).clm_apply (hc k)).const_smul (Λ⁻¹ * Real.log (freqWeight k))
        have hQ := (H.continuous_Q (n-k) k).clm_apply (hc k)
        exact (hA.add hM).add hQ
      refine (((H.continuous_P n).clm_apply (hc n)).add
        (continuousOn_finsetSum (modes N) fun k _ ↦ hker k)).add (hh n) |>.congr ?_
      intro u hu'
      simp only [g, restrict, ite_eq_left hn, apply_finite _ ((hu N).1 u hu'), Pi.add_apply]
    · simpa [g, restrict, hn] using (continuousOn_const (c := (0 : F)))
  obtain ⟨C,hC,hCd⟩ := hclose 3 (by norm_num)
  obtain ⟨L,hL,hL'⟩ := apply_decay H hΛ (p := 0) le_rfl
  have hnear : ∀ᶠ N in atTop, ∀ u ∈ Icc 0 T, ‖g N u-f u‖ ≤ (L*C)*rate N := by
    filter_upwards [eventually_mem_modes n] with N hn u hu'
    have H' : decay (0+3) (U N u-V u) (C*rate N) := by rw [zero_add]; exact hCd N u hu'
    have h' := (hL' u hu' (mul_nonneg hC (rate_nonneg N)) H').2 n
    rw [apply_sub_rapid H hΛ hu' (IsRapid.of_finite _ ((hu N).1 u hu')) (hr u hu')] at h'
    simpa [g,f,restrict,hn,add_sub_add_right_eq_sub,mul_assoc] using h'
  have hgf : TendstoUniformlyOn g f atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hnear, ((tendsto_rate.const_mul (L*C)).eventually_lt_const (by simpa using hε))]
      with N hN hε' u hu'
    rw [dist_comm, dist_eq_norm]
    exact (hN u hu').trans_lt hε'
  have hf := hgf.continuousOn (Eventually.of_forall hg).frequently
  have heq (u : ℝ) (hu' : u ∈ Icc 0 T) : V u n = V 0 n + ∫ x in (0:ℝ)..u, f x := by
    have hS : Icc (0:ℝ) u ⊆ Icc 0 T := Icc_subset_Icc_right hu'.2
    have hint : IntervalIntegrable f volume 0 u := (hf.mono hS).intervalIntegrable_of_Icc hu'.1
    have hgi (N : ℕ) : IntervalIntegrable (g N) volume 0 u := ((hg N).mono hS).intervalIntegrable_of_Icc hu'.1
    have hEq (N : ℕ) : U N u n - U N 0 n = ∫ x in (0:ℝ)..u, g N x := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu'.1
        (fun x hx ↦ ((hu N).2 x (hS hx) n).continuousWithinAt.mono hS) ?_ (hgi N)
      intro x hx
      refine ((hu N).2 x (hS ⟨hx.1.le,hx.2.le⟩) n).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi x), (eventually_lt_nhds hx.2).filter_mono (nhdsWithin_le_nhds (s := Ioi x))] with y hy hy'
      exact hS ⟨hx.1.le.trans hy.le, hy'.le⟩
    have hTi : Tendsto (fun N ↦ ∫ x in (0:ℝ)..u, g N x) atTop (𝓝 (∫ x in (0:ℝ)..u, f x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [dist_eq_norm]
      refine squeeze_zero' (g := fun N ↦ (L*C)*rate N*|u - 0|) (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [hnear] with N hN
        rw [← intervalIntegral.integral_sub (hgi N) hint]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hN x
          (hS (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hu'.1] using hx)))
      · simpa using (tendsto_rate.const_mul (L*C)).mul_const |u - 0|
    have hTi' := (hlim u hu' n).sub (hlim 0 ⟨le_rfl,hT.le⟩ n)
    have Hlim : V u n - V 0 n = ∫ x in (0:ℝ)..u, f x := tendsto_nhds_unique hTi' (hTi.congr (fun N ↦ (hEq N).symm))
    exact eq_add_of_sub_eq' Hlim
  let F' (u : ℝ) := f (projIcc 0 T hT.le u)
  have hFc : Continuous F' := (continuousOn_iff_continuous_domRestrict.1 hf).comp continuous_projIcc
  have hFe : EqOn F' f (Icc 0 T) := fun u hu' ↦ by simp [F', projIcc_of_mem hT.le hu']
  have hDt := intervalIntegral.integral_hasDerivAt_right
    (hFc.intervalIntegrable 0 t) hFc.stronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  have hDt' := ((hDt.const_add (V 0 n)).hasDerivWithinAt (s := Icc 0 T)).congr_deriv (hFe ht)
  refine hDt'.congr_of_mem (fun u hu' ↦ ?_) ht
  rw [heq u hu']
  exact congrArg (V 0 n + ·) (intervalIntegral.integral_congr fun x hx ↦
    (hFe (Icc_subset_Icc_right hu'.2 (by simpa [uIcc_of_le hu'.1] using hx))).symm)

private theorem uniqueness_at_limit (hT : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) (hKT : (K+1)*T ≤ Λ)
    {U : ℕ → ℝ → ℤ → F} {V₀ : ℤ → F} {V V' : ℝ → ℤ → F}
    (hu : ∀ N, 𝒮.IsGalerkin Λ T (modes N) h (U N) ∧ U N 0 = restrict (modes N) V₀)
    (hV : 𝒮.IsSolution Λ T h V₀ V')
    (hlim : ∀ t ∈ Icc 0 T, ∀ n, Tendsto (fun N ↦ U N t n) atTop (𝓝 (V t n))) :
    ∀ t ∈ Icc 0 T, V' t = V t := by
  let W (N : ℕ) (u : ℝ) := restrict (modes N) (V' u) - U N u
  let E (N : ℕ) (u : ℝ) := 𝒮.apply Λ u (V' u - restrict (modes N) (V' u))
  have hg (N : ℕ) : 𝒮.IsGalerkin Λ T (modes N) (E N) (W N) := by
    refine ⟨fun u hu' n hn ↦ by simp [W, restrict, hn, (hu N).1.1 u hu' n hn], fun u hu' n ↦ ?_⟩
    by_cases hn : n ∈ modes N
    · have h' := (hV.equation u hu' n).sub ((hu N).1.2 u hu' n)
      refine (h'.congr_deriv ?_).congr_of_mem (fun v hv ↦ by simp [W, restrict, hn]) hu'
      have hR := ((hV.bounded 0).choose_spec u hu').2
      have hP : IsRapid (restrict (modes N) (V' u)) := IsRapid.of_finite (modes N) (fun k hk ↦ by simp [restrict,hk])
      simp only [restrict, ite_eq_left hn] at h' ⊢
      change _ = 𝒮.apply Λ u (W N u) n + E N u n
      rw [show W N u = restrict (modes N) (V' u) - U N u from rfl, apply_sub_rapid H hΛ hu' hP
        (IsRapid.of_finite _ ((hu N).1.1 u hu')), show E N u = 𝒮.apply Λ u (V' u - restrict (modes N) (V' u)) from rfl,
        apply_sub_rapid H hΛ hu' hR hP]
      simp only [Pi.sub_apply]
      abel
    · simp only [restrict, ite_eq_right hn]
      exact (hasDerivWithinAt_const u (Icc 0 T) (0 : F)).congr_of_mem
        (fun v hv ↦ by simp [W, restrict, hn, (hu N).1.1 v hv n hn]) hu'
  have hW₀ (N : ℕ) : W N 0 = 0 := by simp [W, hV.initial, (hu N).2]
  have hE (k : ℕ) : ∃ C ≥ 0, ∀ N u, u ∈ Icc 0 T → decay ((k : ℝ)+2) (E N u) (C*rate N) := by
    let s : ℝ := k+2
    obtain ⟨L,hL,hL'⟩ := apply_decay H hΛ (show 0 ≤ s by dsimp [s]; positivity)
    obtain ⟨R,hR⟩ := hV.bounded (s+3+1)
    have hR₀ := (seqNorm_nonneg _ _).trans (hR 0 ⟨le_rfl,hT.le⟩).1
    refine ⟨L*R, by positivity, fun N u hu' ↦ ?_⟩
    have H' := decay_tail (s := s+3) (fun n ↦ (((hR u hu').2.square _).pointwise n).trans
      (hR u hu').1) hR₀ N
    simpa only [E, rate, div_eq_mul_inv, mul_assoc, s, show restrictModes (modes N) (V' u) = restrict (modes N) (V' u) from rfl] using
      (hL' u hu' (div_nonneg hR₀ (by positivity)) H').2
  choose D hD hDE using hE
  intro t ht
  funext n
  have hh (N : ℕ) : ‖W N t n‖ ≤ (tameConst T B 1 *
      (decayConst * D 2 + mass c 2 * (decayConst * D 2))) * rate N := by
    have hv := galerkin_compare hT H hΛ hKT (hg N) (D := fun k ↦ D k * rate N)
      (fun k ↦ mul_nonneg (hD k) (rate_nonneg N)) (fun k n ↦ by simp [hW₀,mul_nonneg,hD,rate_nonneg])
      (fun k u hu' ↦ hDE k N u hu') 1 le_rfl t ht
    have hw := (SeqSquare.of_finite _ ((hg N).1 t ht) (s := (1 : ℝ))).pointwise n
    have hw' := le_mul_of_one_le_left (norm_nonneg (W N t n)) (one_le_freqWeight n)
    rw [← Real.rpow_one (freqWeight n)] at hw'
    push_cast at hv
    norm_num only [one_add_one_eq_two] at hv
    exact (hw'.trans hw |>.trans hv).trans_eq (by ring)
  have heq : (fun N ↦ W N t n) =ᶠ[atTop] (fun N ↦ V' t n - U N t n) := by
    filter_upwards [eventually_mem_modes n] with N hn
    simp [W,restrict,hn]
  have hconv := ((tendsto_const_nhds.sub (hlim t ht n)).congr' heq.symm).norm
  have hz : ‖V' t n - V t n‖ ≤ 0 := le_of_tendsto_of_tendsto' hconv
    (by simpa using tendsto_rate.const_mul (tameConst T B 1 *
      (decayConst * D 2 + mass c 2 * (decayConst * D 2)))) hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

end CurveSystem

open CurveSystem in
/-- The linear Fourier system has a unique solution with a loss of one spatial derivative. -/
theorem linear_curve_energy {T K B : ℝ} (hT : 0 < T) :
    ∃ C : ℕ → ℝ, ∀ {Λ : ℝ} {𝒮 : CurveSystem F} {c κ : ℤ → ℝ} {h : ℝ → ℤ → F}
      {V₀ : ℤ → F} {D : ℕ → ℝ},
      2 ≤ Λ → (K + 1) * T ≤ Λ → 𝒮.IsAdmissible T K B c κ → IsRapid V₀ →
      (∀ t ∈ Icc 0 T, IsRapid (h t)) → (∀ n, ContinuousOn (h · n) (Icc 0 T)) →
      (∀ m : ℕ, seqNorm m V₀ ≤ D m ∧ ∀ t ∈ Icc 0 T, seqNorm m (h t) ≤ D m) →
      ∃ V, 𝒮.IsSolution Λ T h V₀ V ∧ (∀ V', 𝒮.IsSolution Λ T h V₀ V' → ∀ t ∈ Icc 0 T, V' t = V t) ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Icc 0 T,
          seqNorm m (V t) ≤ C m * (D (m + 1) + (∑' j, freqWeight j ^ ((m : ℝ) + 1) * c j) * D 2) := by
  classical
  refine ⟨tameConst T B, ?_⟩
  intro Λ 𝒮 c κ h V₀ D hΛ hKT H h₀ hf hc hD
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hd₀ (m : ℕ) : 0 ≤ D m := (seqNorm_nonneg _ _).trans (hD m).1
  choose U hU hU₀ using fun N ↦ exists_galerkin (Λ := Λ) hT H hc (modes N) V₀
  let d (m : ℕ) := tameConst T B m * (D (m+1) + mass c ((m : ℝ)+1) * D 2)
  have hd (m : ℕ) : 0 ≤ d m := by
    have hm : 0 ≤ mass c ((m : ℝ)+1) := tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (H.nonneg_c hzero j)
    exact mul_nonneg (by dsimp [tameConst,lowConst,energyConst]; positivity)
      (add_nonneg (hd₀ _) (mul_nonneg hm (hd₀ 2)))
  have hA (m : ℕ) (hm : 1 ≤ m) (N t) (ht : t ∈ Icc 0 T) : seqNorm m (U N t) ≤ d m := galerkin_tame hT H hΛ hKT (hU N) (fun k ↦ (hU₀ N).symm ▸
      ((restrictModes_norm_le ((h₀.square k)) (modes N)).trans (hD k).1))
      (fun k u hu ↦ ⟨(hf u hu).square k, (hD k).2 u hu⟩) m hm t ht
  have hUdec (s : ℝ) (_hs : 0 ≤ s) : ∃ R ≥ 0, ∀ N t, t ∈ Icc 0 T → decay s (U N t) R := by
    obtain ⟨m,hm⟩ := exists_nat_ge s
    let k := max 1 m
    refine ⟨d k,hd k,fun N t ht ↦ decay_mono (fun n ↦ ((SeqSquare.of_finite _ ((hU N).1 t ht) (s := (k : ℝ))).pointwise n).trans
        (hA k (le_max_left _ _) N t ht)) (hm.trans (by exact_mod_cast le_max_right 1 m))⟩
  have hfdec (s : ℝ) (_hs : 0 ≤ s) : ∃ R ≥ 0, ∀ t ∈ Icc 0 T, decay s (h t) R := by
    obtain ⟨m,hm⟩ := exists_nat_ge s
    exact ⟨D m,hd₀ m,fun t ht ↦ decay_mono (fun n ↦ (((hf t ht).square m).pointwise n).trans
      ((hD m).2 t ht)) hm⟩
  have hdiff (s : ℝ) (_hs : 0 ≤ s) :
      ∃ C ≥ 0, ∀ N M t, t ∈ Icc 0 T → decay s (U N t-U M t) (C*(rate N+rate M)) := by
    obtain ⟨m,hm⟩ := exists_nat_ge s
    obtain ⟨C,hC,h'⟩ := approximate_cauchy hT H hΛ hKT h₀ (fun N ↦ ⟨hU N,hU₀ N⟩)
      (defect_decay H hΛ hUdec hfdec) (max 1 m) (le_max_left _ _)
    exact ⟨C,hC,fun N M t ht ↦ decay_mono (h' N M t ht) (hm.trans (by exact_mod_cast le_max_right 1 m))⟩
  -- The weighted Cauchy estimates allow the equation and every spatial bound to pass to the limit.
  obtain ⟨V,hlim,hclose⟩ := subseq_limit hdiff
  have hVm (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) :
      SeqSquare m (V t) ∧ seqNorm m (V t) ≤ d m :=
    pass_bound (hd m) (fun N ↦ ⟨SeqSquare.of_finite _ ((hU N).1 t ht), hA m hm N t ht⟩) (hlim t ht)
  have hVB (s : ℝ) : ∃ R, ∀ t ∈ Icc 0 T, SeqSquare s (V t) ∧ seqNorm s (V t) ≤ R := by
    obtain ⟨m,hm⟩ := exists_nat_ge s
    let k := max 1 m
    have hsk : s ≤ (k : ℝ) := hm.trans (by exact_mod_cast le_max_right 1 m)
    exact ⟨d k, fun t ht ↦ ⟨((hVm k (le_max_left _ _) t ht).1).mono hsk,
      (((hVm k (le_max_left _ _) t ht).1).norm_mono hsk).trans (hVm k (le_max_left _ _) t ht).2⟩⟩
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (V t) := isRapid_of_square fun s ↦ ((hVB s).choose_spec t ht).1
  refine ⟨V, ⟨fun s ↦ ⟨(hVB s).choose,fun t ht ↦ ⟨((hVB s).choose_spec t ht).2,hr t ht⟩⟩,
    ?_, limit_equation hT H hΛ hc hU hr hlim hclose⟩, ?_, fun m hm t ht ↦ (hVm m hm t ht).2⟩
  · funext n
    exact tendsto_nhds_unique (hlim 0 hzero n) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_mem_modes n] with N hn
      simp [hU₀ N,CurveSystem.restrict,hn]))
  · exact fun V' hV' ↦ uniqueness_at_limit hT H hΛ hKT (fun N ↦ ⟨hU N,hU₀ N⟩) hV' hlim

end GPFilament

end
