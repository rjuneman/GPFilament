/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusMixed

/-! # Reconstructing the joint jet from mixed derivatives -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff BigOperators

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SymbolCalculus

open PhaseKernel

theorem iterated_eval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Set V} {g : V → E}
    (hT : UniqueDiffOn ℝ T) {x : V} (hx : x ∈ T) (hg : ContDiffOn ℝ ∞ g T)
    (n : ℕ) (u : Fin (n+1) → V) :
    iteratedFDerivWithin ℝ (n+1) g T x u =
      iteratedFDerivWithin ℝ n (fun z ↦ fderivWithin ℝ g T z (u (Fin.last n))) T x (Fin.init u) := by
  let L : (V →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (u (Fin.last n))
  have hd := hg.fderivWithin hT (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have he := L.iteratedFDerivWithin_comp_left
    (hd x hx) hT hx (by simp : (n : ℕ∞ω) ≤ ∞)
  have he' := congrArg (fun A : V [×n]→L[ℝ] E ↦ A (Fin.init u)) he
  rw [iteratedFDerivWithin_succ_apply_right hT hx]
  exact he'.symm

theorem normalOp_iterated_apply {D : Set ℝ²} {g : ℝ² → E} (hD : IsOpen D)
    (hg : ContDiffOn ℝ ∞ g D) {y : ℝ²} (hy : y ∈ D)
    {k : ℕ} (b : Fin k → ℝ²) (u : ℝ²) :
    iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ g z u) y b =
      iteratedFDeriv ℝ (k+1) g y (Fin.snoc b u) := by
  have he := iterated_eval (E := E) hD.uniqueDiffOn hy hg k (Fin.snoc b u)
  rw [iteratedFDerivWithin_of_isOpen _ hD hy,Fin.init_snoc,Fin.snoc_last] at he
  rw [← iteratedFDerivWithin_of_isOpen _ hD hy]
  exact (he.trans (congrArg (fun A : ℝ² [×k]→L[ℝ] E ↦ A b)
    ((show EqOn (fun z ↦ fderivWithin ℝ g D z u) (fun z ↦ fderiv ℝ g z u) D from
      fun z hz ↦ congrArg (fun L : ℝ² →L[ℝ] E ↦ L u) (fderivWithin_of_isOpen hD hz)).iteratedFDerivWithin k hy))).symm

theorem mixed_eval {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D))
    {v : Q} (hv : v ∈ K) {y : ℝ²} (hy : y ∈ D) {j k : ℕ}
    (a : Fin j → Q) (b : Fin k → ℝ²) :
    iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (f z) y b) K v a =
      iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (f z) y) K v a b := by
  let L : (ℝ² [×k]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ b
  have h := (partial_iterated_smooth hK hD hy hf k) v hv
  exact congrArg (fun A : Q [×j]→L[ℝ] E ↦ A a)
    (L.iteratedFDerivWithin_comp_left h hK hv (by simp : (j:ℕ∞ω) ≤ ∞))

theorem paramOp_iterated_apply {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D))
    {v : Q} (hv : v ∈ K) {y : ℝ²} (hy : y ∈ D) {k : ℕ}
    (a : Q) (b : Fin k → ℝ²) :
    iteratedFDeriv ℝ k (paramOp K a f v) y b =
      fderivWithin ℝ (fun z ↦ iteratedFDeriv ℝ k (f z) y b) K v a := by
  induction k generalizing f with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    rfl
  | succ k ih =>
    let u := b (Fin.last k)
    have hf' := smooth_paramOp hK hD hf a
    have hg := smooth_normalOp hK hD hf u
    have he := normalOp_iterated_apply hD (smooth_section_left hf' hv) hy (Fin.init b) u
    rw [Fin.snoc_init_self] at he
    rw [← he,← iteratedFDerivWithin_of_isOpen _ hD hy]
    have hEq : EqOn (normalOp u (paramOp K a f) v) (paramOp K a (normalOp u f) v) D :=
      fun z hz ↦ normal_param_comm hK hD hf hv hz a u
    change iteratedFDerivWithin ℝ k (normalOp u (paramOp K a f) v) D y (Fin.init b) = _
    rw [hEq.iteratedFDerivWithin k hy,iteratedFDerivWithin_of_isOpen _ hD hy]
    rw [ih hg (Fin.init b)]
    have he' : EqOn (fun z ↦ iteratedFDeriv ℝ k (normalOp u f z) y (Fin.init b))
        (fun z ↦ iteratedFDeriv ℝ (k+1) (f z) y b) K := fun z hz ↦ by
      have h := normalOp_iterated_apply hD (smooth_section_left hf hz) hy (Fin.init b) u
      rwa [Fin.snoc_init_self] at h
    rw [fderivWithin_congr he' (he' hv)]

theorem joint_jet_bound {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D))
    {v : Q} (hv : v ∈ K) {y : ℝ²} (hy : y ∈ D) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j k, j+k ≤ n → ∀ (a : Fin j → Q) (b : Fin k → ℝ²),
      ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (f z) y b) K v a‖ ≤
        B * (∏ i, ‖a i‖) * ∏ i, ‖b i‖) :
    ‖iteratedFDerivWithin ℝ n (uncurry f) (K ×ˢ D) (v,y)‖ ≤ (2:ℝ)^n * B := by
  induction n generalizing f B with
  | zero =>
    have H := hb 0 0 (by simp) Fin.elim0 Fin.elim0
    simpa only [uncurry_apply_pair,norm_iteratedFDerivWithin_zero,pow_zero,one_mul,iteratedFDerivWithin_zero_apply,
      iteratedFDeriv_zero_apply,Fin.prod_univ_zero,mul_one] using H
  | succ n ih =>
    let T := K ×ˢ D
    have hT := hK.prod hD.uniqueDiffOn
    have hx : (v,y) ∈ T := ⟨hv,hy⟩
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
    let a := (u (Fin.last n)).1
    let b := (u (Fin.last n)).2
    let w := u (Fin.last n)
    let fP := paramOp K a f
    let fN := normalOp b f
    have hP := smooth_paramOp hK hD hf a
    have hN := smooth_normalOp hK hD hf b
    have he : EqOn (fun z ↦ fderivWithin ℝ (uncurry f) T z w)
        (uncurry fP + uncurry fN) T := by
      intro z hz
      have ep := param_deriv_eq hK hD hf hz.1 hz.2
      have en := normal_deriv_eq hK hD hf hz.1 hz.2
      change _ = (fderivWithin ℝ (f · z.2) K z.1) a + (fderiv ℝ (f z.1) z.2) b
      rw [ep,en]
      let d := fderivWithin ℝ (uncurry f) T z
      change d w = d (a,0) + d (0,b)
      rw [← map_add]
      congr 1
      ext <;> simp [a,b,w]
    have hPB : ‖iteratedFDerivWithin ℝ n (uncurry fP) T (v,y)‖ ≤ (2:ℝ)^n*(B*‖a‖) := by
      refine ih hP (mul_nonneg hB (norm_nonneg _)) fun j k hjk as bs ↦ ?_
      have hEq : EqOn (fun z ↦ iteratedFDeriv ℝ k (fP z) y bs)
          (fun z ↦ fderivWithin ℝ (fun t ↦ iteratedFDeriv ℝ k (f t) y bs) K z a) K :=
        fun z hz ↦ paramOp_iterated_apply hK hD hf hz hy a bs
      rw [hEq.iteratedFDerivWithin j hv]
      let g (t : Q) := iteratedFDeriv ℝ k (f t) y bs
      let L : (ℝ² [×k]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ bs
      have hg : ContDiffOn ℝ ∞ g K :=
        L.contDiff.comp_contDiffOn (partial_iterated_smooth hK hD hy hf k)
      have HH := iterated_eval hK hv hg j (Fin.snoc as a)
      rw [Fin.init_snoc,Fin.snoc_last] at HH
      have HH' := hb (j+1) k (by omega) (Fin.snoc as a) bs
      rw [Fin.prod_univ_castSucc,Fin.snoc_last] at HH'
      simp only [Fin.snoc_castSucc] at HH'
      exact HH.symm ▸ (HH'.trans_eq (by ring))
    have hNB : ‖iteratedFDerivWithin ℝ n (uncurry fN) T (v,y)‖ ≤ (2:ℝ)^n*(B*‖b‖) := by
      refine ih hN (mul_nonneg hB (norm_nonneg _)) fun j k hjk as bs ↦ ?_
      have hEq : EqOn (fun z ↦ iteratedFDeriv ℝ k (fN z) y bs)
          (fun z ↦ iteratedFDeriv ℝ (k+1) (f z) y (Fin.snoc bs b)) K :=
        fun z hz ↦ normalOp_iterated_apply hD (smooth_section_left hf hz) hy bs b
      rw [hEq.iteratedFDerivWithin j hv]
      have HH := hb j (k+1) (by omega) as (Fin.snoc bs b)
      rw [Fin.prod_univ_castSucc,Fin.snoc_last] at HH
      simp only [Fin.snoc_castSucc] at HH
      exact HH.trans_eq (by ring)
    rw [iterated_eval hT hx hf n u,he.iteratedFDerivWithin n hx,
      iteratedFDerivWithin_add_apply ((hP (v,y) hx).of_le (by simp : (n:ℕ∞ω) ≤ ∞))
        ((hN (v,y) hx).of_le (by simp : (n:ℕ∞ω) ≤ ∞)) hT hx]
    have hp : ‖a‖ ≤ ‖w‖ := norm_fst_le w
    have hq : ‖b‖ ≤ ‖w‖ := norm_snd_le w
    rw [Fin.prod_univ_castSucc,add_apply]
    change ‖_ + _‖ ≤ (2:ℝ)^(n+1)*B*((∏ i, ‖Fin.init u i‖)*‖w‖)
    calc
      _ ≤ ((2:ℝ)^n*(B*‖a‖))*(∏ i, ‖Fin.init u i‖) +
          ((2:ℝ)^n*(B*‖b‖))*(∏ i, ‖Fin.init u i‖) :=
        (norm_add_le _ _).trans (add_le_add
          (ContinuousMultilinearMap.le_of_opNorm_le hPB _) (ContinuousMultilinearMap.le_of_opNorm_le hNB _))
      _ ≤ ((2:ℝ)^n*(B*‖w‖))*(∏ i, ‖Fin.init u i‖) +
          ((2:ℝ)^n*(B*‖w‖))*(∏ i, ‖Fin.init u i‖) := by gcongr
      _ = _ := by rw [pow_succ]; ring

end SymbolCalculus

open SymbolCalculus PhaseKernel

/-- Reconstruct the rescaled joint jet from pointwise bounds on mixed derivatives. -/
theorem symbol_of_mixed_bounds {m : ℕ} {p B : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D))
    (hb : ∀ j k, j+k ≤ m → ∀ v ∈ K, ∀ y ∈ D,
      ‖iteratedFDerivWithin ℝ j (fun v ↦ iteratedFDeriv ℝ k (f v) y) K v‖ ≤
        B * (1+‖y‖) ^ (p-k)) : IsSymbol m ((2:ℝ)^m*B) p K D f := by
  have hTwo : 1 ≤ (2:ℝ) := by norm_num
  refine ⟨hf,fun v hv y hy n hn ↦ ?_⟩
  let A := dilateAt (scale y) y
  let V := A ⁻¹' D
  let g (v : Q) (z : ℝ²) := f v (A z)
  have hV : IsOpen V := hD.preimage A.continuous
  have hx := center_mem hv hy
  have hg := smooth_rescale hf y
  have hB : 0 ≤ B * scale y ^ p := by
    have H := hb 0 0 (Nat.zero_le m) v hv y hy
    simpa only [scale,Nat.cast_zero,sub_zero] using (norm_nonneg _).trans H
  have hm (j k : ℕ) (hj : j+k ≤ n) :
      ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (g z) 0) K v‖ ≤ B * scale y ^ p := by
    let F (z : Q) := iteratedFDeriv ℝ k (f z) y
    have he : EqOn (fun z ↦ iteratedFDeriv ℝ k (g z) 0) (scale y ^ k • F) K := fun z hz ↦
      iterated_dilateAt hD hy k ((smooth_section_left hf hz).of_le (by simp : (k : ℕ∞ω) ≤ ∞)) (scale y)
    have hFs : ContDiffOn ℝ ∞ F K := partial_iterated_smooth hK hD hy hf k
    rw [he.iteratedFDerivWithin j hv,
      iteratedFDerivWithin_const_smul_apply ((hFs v hv).of_le (by simp : (j:ℕ∞ω) ≤ ∞)) hK hv,
      norm_smul,Real.norm_of_nonneg (pow_nonneg (scale_pos y).le _)]
    refine (mul_le_mul_of_nonneg_left (hb j k (hj.trans hn) v hv y hy) (pow_nonneg (scale_pos y).le _)).trans_eq ?_
    change scale y ^ k * (B * scale y ^ (p - (k:ℝ))) = _
    rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add (scale_pos y)]
    congr 2
    ring
  have H := joint_jet_bound hK hV (f := g) hg hv hx.2 n hB
    (fun j k hj a b ↦ by
      rw [mixed_eval hK hV (f := g) hg hv hx.2 a b]
      exact ContinuousMultilinearMap.le_of_opNorm_le
        (ContinuousMultilinearMap.le_of_opNorm_le (hm j k hj) a) b)
  change _ ≤ (2:ℝ)^m * B * scale y ^ p
  exact H.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hTwo hn) hB).trans_eq (by ring))

/-- A symbol is controlled by its mixed derivatives, and controls them. -/
theorem isSymbol_iff_jets (m : ℕ) (p : ℝ) : ∃ C ≥ 1, ∀ {B : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E}, UniqueDiffOn ℝ K → IsOpen D →
    ContDiffOn ℝ ∞ (Function.uncurry f) (K ×ˢ D) →
    ((∀ j k, j + k ≤ m → ∀ v ∈ K, ∀ y ∈ D,
        ‖iteratedFDerivWithin ℝ j (fun v ↦ iteratedFDeriv ℝ k (f v) y) K v‖ ≤
          B * (1 + ‖y‖) ^ (p - k)) → IsSymbol m (C * B) p K D f) ∧
    (IsSymbol m B p K D f → ∀ j k, j + k ≤ m → ∀ v ∈ K, ∀ y ∈ D,
      ‖iteratedFDerivWithin ℝ j (fun v ↦ iteratedFDeriv ℝ k (f v) y) K v‖ ≤
        C * B * (1 + ‖y‖) ^ (p - k)) := by
  have hTwo : 1 ≤ (2:ℝ) := by norm_num
  have hC : 1 ≤ (2:ℝ)^m := one_le_pow₀ hTwo
  refine ⟨(2:ℝ)^m,hC,fun {B K D f} hK hD hf ↦ ⟨?_,?_⟩⟩
  · exact symbol_of_mixed_bounds hK hD hf
  · intro h j k hj v hv y hy
    have H := mixed_bound hK hD h hj hv hy
    have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (bound_nonneg h hv hy) (Real.rpow_pos_of_pos (scale_pos y) _)
    exact H.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hB hC) (Real.rpow_nonneg (scale_pos y).le _))

/-- Symbols for functions of the normal variable alone. -/
theorem IsSymbol.of_jets {m : ℕ} (p : ℝ) : ∃ C : ℝ, ∀ {B : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : ℝ² → E}, UniqueDiffOn ℝ K → IsOpen D → ContDiffOn ℝ ∞ f D →
    (∀ k ≤ m, ∀ y ∈ D, ‖iteratedFDeriv ℝ k f y‖ ≤ B * (1 + ‖y‖) ^ (p - k)) →
    IsSymbol m (C * B) p K D (fun _ y ↦ f y) := by
  obtain ⟨C,_,hC⟩ := isSymbol_iff_jets (Q := Q) (E := E) m p
  refine ⟨C,fun {B K D f} hK hD hf hb ↦ ?_⟩
  have hs : ContDiffOn ℝ ∞ (uncurry (fun (_ : Q) y ↦ f y)) (K ×ˢ D) :=
    hf.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  apply (hC hK hD hs).1
  intro j k hj v hv y hy
  cases j with
  | zero => simpa only [norm_iteratedFDerivWithin_zero] using hb k (by omega) y hy
  | succ j =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _) ,Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans (hb k (by omega) y hy)

end GPFilament
