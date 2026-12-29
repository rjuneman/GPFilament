/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearSystem
import Mathlib.Analysis.Calculus.Deriv.Mul
import GPFilament.Curve.TimeScaledBasic
import GPFilament.Curve.TimeScaledInterpolation

@[expose] public noncomputable section

open Set GPFilament.TimeScaled
open scoped InnerProductSpace

namespace GPFilament.CurveSystem

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Pull a system back under the increasing affine map from the fixed energy interval. -/
def stretch (S : CurveSystem F) (a t₀ : ℝ) : CurveSystem F where
  P t n := a • S.P (t₀ + a*t) n
  A t j := a • S.A (t₀ + a*t) j
  M t j := a • S.M (t₀ + a*t) j
  Q t j k := a • S.Q (t₀ + a*t) j k

omit [CompleteSpace F] in
theorem stretch_apply (S : CurveSystem F) (a t₀ Λ t : ℝ) (V : ℤ → F) (n : ℤ) :
    (S.stretch a t₀).apply Λ t V n = a • S.apply Λ (t₀+a*t) V n := by
  unfold stretch apply
  simp only [smul_apply, smul_add, ← tsum_const_smul'']
  congr 1
  apply tsum_congr
  intro k
  module

omit [CompleteSpace F] in
theorem IsAdmissible.stretch {S : CurveSystem F} {T K B a t₀ D : ℝ} {c κ : ℤ → ℝ}
    (hS : S.IsAdmissible T K B c κ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (ht₀ : 0 ≤ t₀)
    (hend : t₀ + a*D ≤ T) :
    (S.stretch a t₀).IsAdmissible D K B c κ := by
  have hm : MapsTo (fun t ↦ t₀+a*t) (Icc 0 D) (Icc 0 T) := by
    intro t ht
    exact ⟨add_nonneg ht₀ (mul_nonneg ha ht.1),
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 ha) t₀).trans hend⟩
  have hc : Continuous (fun t ↦ t₀+a*t) := by fun_prop
  have hb (v : F →L[ℂ] F) : ‖a • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha₁
  refine ⟨fun n ↦ ((hS.continuous_P n).comp hc.continuousOn hm).const_smul a,
    fun j ↦ ((hS.continuous_A j).comp hc.continuousOn hm).const_smul a,
    fun j ↦ ((hS.continuous_M j).comp hc.continuousOn hm).const_smul a,
    fun j k ↦ ((hS.continuous_Q j k).comp hc.continuousOn hm).const_smul a,
    ?_, ?_, ?_, fun t ht j ↦ (hb _).trans (hS.bound_A _ (hm ht) j),
    fun t ht j ↦ (hb _).trans (hS.bound_M _ (hm ht) j),
    fun t ht j k ↦ (hb _).trans (hS.bound_Q _ (hm ht) j k), hS.le_c, hS.rapid, hS.sum_κ, hS.sum_c⟩
  · intro t ht n x y
    change ⟪(a • S.P (t₀+a*t) n) x, y⟫_ℂ = -⟪x, (a • S.P (t₀+a*t) n) y⟫_ℂ
    simp only [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right, hS.skew _ (hm ht), smul_neg]
  · obtain ⟨p,hp⟩ := hS.order
    exact ⟨p, fun t ht n ↦ (hb _).trans (hp _ (hm ht) n)⟩
  · intro t ht j x y
    change ⟪(a • S.A (t₀+a*t) j) x, y⟫_ℂ = ⟪x, (a • S.A (t₀+a*t) (-j)) y⟫_ℂ
    simp only [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right, hS.hermitian _ (hm ht)]

omit [CompleteSpace F] in
theorem seqNorm_real_smul (q a : ℝ) (v : ℤ → F) : seqNorm q (a • v) = |a| * seqNorm q v := by
  unfold seqNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  simp_rw [show ∀ x y : ℝ, (x * (|a| * y))^2 = a^2 * (x*y)^2 by
    intro x y; rw [mul_pow, mul_pow, sq_abs]; ring]
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

omit [CompleteSpace F] in
theorem rapid_real_smul (a : ℝ) {v : ℤ → F} (h : IsRapid v) : IsRapid (a • v) := by
  intro q
  exact ((h q).mul_left |a|).congr fun n ↦ by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ring

/-- The order-one estimate on a translated and stretched interval with zero initial data. -/
theorem short_interval_energy {S : CurveSystem F} {T K B Λ D : ℝ} {c κ : ℤ → ℝ}
    (hD : 0 < D) (hΛ : 2 ≤ Λ) (hKD : (K+1)*D ≤ Λ) (hS : S.IsAdmissible T K B c κ) :
    ∃ C ≥ 0, ∀ {V H : ℝ → ℤ → F},
      (∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (V t) ≤ R ∧ IsRapid (V t)) →
      (∀ s : ℕ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (H t) ≤ R ∧ IsRapid (H t)) →
      (∀ n, ContinuousOn (H · n) (Icc 0 T)) →
      (∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (V · n) (S.apply Λ t (V t) n + H t n) (Icc 0 T) t) →
      ∀ {t₀ τ d : ℝ}, 0 ≤ t₀ → 0 < τ → τ ≤ D → t₀+τ ≤ T → V t₀ = 0 →
        (∀ t ∈ Icc t₀ (t₀+τ), seqNorm 2 (H t) ≤ d) →
        ∀ t ∈ Icc t₀ (t₀+τ), seqNorm 1 (V t) ≤ C * (τ/D) * d := by
  obtain ⟨E, hE⟩ := linear_curve_energy (F := F) (K := K) (B := B) hD
  let M := ∑' j, freqWeight j ^ ((1 : ℝ) + 1) * c j
  refine ⟨|E 1| * (1+|M|), by positivity, ?_⟩
  intro V H hb hH hh he t₀ τ d ht₀ hτ hτD hend hzero hd
  let a := τ/D
  have ha : 0 < a := div_pos hτ hD
  have ha₁ : a ≤ 1 := (div_le_one hD).mpr hτD
  have haD : a*D = τ := div_mul_cancel₀ _ hD.ne'
  let u := fun t : ℝ ↦ t₀+a*t
  have hu : MapsTo u (Icc 0 D) (Icc t₀ (t₀+τ)) := by
    intro t ht
    exact ⟨le_add_of_nonneg_right (mul_nonneg ha.le ht.1),
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 ha.le) t₀).trans (by rw [haD])⟩
  have huT : MapsTo u (Icc 0 D) (Icc 0 T) := fun t ht ↦
    ⟨ht₀.trans (hu ht).1, (hu ht).2.trans hend⟩
  have hd₀ := (seqNorm_nonneg 2 (H t₀)).trans (hd t₀ ⟨le_rfl, le_add_of_nonneg_right hτ.le⟩)
  let W := V ∘ u
  let J := fun t ↦ a • H (u t)
  let S' := S.stretch a t₀
  have hS' : S'.IsAdmissible D K B c κ := hS.stretch ha.le ha₁ ht₀ (by rwa [haD])
  have hw : S'.IsSolution Λ D J 0 W := by
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · obtain ⟨R,hR⟩ := hb s
      exact ⟨R, fun t ht ↦ hR _ (huT ht)⟩
    · simpa [W,u] using hzero
    · intro t ht n
      have hh₀ : HasDerivAt u a t := by
        simpa [u] using ((hasDerivAt_id t).const_mul a).const_add t₀
      have h := (he _ (huT ht) n).scomp t hh₀.hasDerivWithinAt huT
      simpa only [W,J,S',stretch_apply,smul_add,Pi.smul_apply,Function.comp_def] using h
  have hR (s : ℕ) : ∃ R ≥ 0, ∀ t ∈ Icc 0 D, seqNorm s (J t) ≤ R := by
    obtain ⟨R,hR⟩ := hH s
    refine ⟨a * |R|, by positivity, fun t ht ↦ ?_⟩
    rw [show J t = a • H (u t) from rfl, seqNorm_real_smul, abs_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (((hR _ (huT ht)).1).trans (le_abs_self _)) ha.le
  let bound (s : ℕ) := if s = 2 then a*d else (hR s).choose
  have hbound (s : ℕ) : seqNorm s (0 : ℤ → F) ≤ bound s ∧ ∀ t ∈ Icc 0 D, seqNorm s (J t) ≤ bound s := by
    by_cases hs : s = 2
    · subst s
      simp only [bound, ite_eq_left rfl, seqNorm_zero]
      refine ⟨mul_nonneg ha.le hd₀, fun t ht ↦ ?_⟩
      rw [show J t = a • H (u t) from rfl, seqNorm_real_smul, abs_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hd _ (hu ht)) ha.le
    · simpa [bound, hs, seqNorm_zero] using (hR s).choose_spec
  obtain ⟨Z, _, huniq, hz⟩ := hE hΛ hKD hS' (rapid_zero : IsRapid (0 : ℤ → F))
    (fun t ht ↦ rapid_real_smul a ((hH 0).choose_spec _ (huT ht)).2)
    (fun n ↦ ((hh n).comp (by fun_prop : Continuous u).continuousOn huT).const_smul a) hbound
  intro t ht
  let r := (t-t₀)/a
  have hr : r ∈ Icc 0 D := ⟨div_nonneg (sub_nonneg.mpr ht.1) ha.le,
    (div_le_iff₀ ha).mpr (by rw [mul_comm,haD]; linarith [ht.2])⟩
  have hur : u r = t := by dsimp [u,r]; field_simp; ring
  have h := hz 1 le_rfl r hr
  rw [← huniq W hw r hr] at h
  simp only [W, Function.comp_apply, hur, Nat.cast_one, bound, Nat.reduceAdd, ite_eq_left rfl] at h
  change seqNorm 1 (V t) ≤ |E 1| * (1+|M|) * a * d
  apply h.trans
  rw [show a*d + M*(a*d) = (1+M)*(a*d) by ring]
  calc
    _ ≤ |E 1 * ((1+M)*(a*d))| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ha.le hd₀)]
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans_eq (by norm_num)) (mul_nonneg ha.le hd₀))
        (abs_nonneg _)

/-- A forcing bounded by the order-one norm of the solution preserves zero initial data. -/
theorem eq_zero_of_forcing_le {S : CurveSystem F} {T K B Λ D A : ℝ} {c κ : ℤ → ℝ}
    (hD : 0 < D) (hΛ : 2 ≤ Λ) (hKD : (K+1)*D ≤ Λ) (hS : S.IsAdmissible T K B c κ)
    {V H : ℝ → ℤ → F}
    (hb : ∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (V t) ≤ R ∧ IsRapid (V t))
    (hH : ∀ s : ℕ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (H t) ≤ R ∧ IsRapid (H t))
    (hh : ∀ n, ContinuousOn (H · n) (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (V · n)
      (S.apply Λ t (V t) n + H t n) (Icc 0 T) t)
    (hA : 0 ≤ A) (hf : ∀ t ∈ Icc 0 T, seqNorm 2 (H t) ≤ A * seqNorm 1 (V t))
    (hz : V 0 = 0) : ∀ t ∈ Icc 0 T, V t = 0 := by
  obtain ⟨C, hC, hshort⟩ := short_interval_energy hD hΛ hKD hS
  let d := D / (C*A + 1)
  have hp : 0 < C*A + 1 := by positivity
  have hd : 0 < d := div_pos hD hp
  have hdD : d ≤ D := div_le_self hD.le (by linarith [mul_nonneg hC hA])
  have step {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (hτd : τ ≤ d) (hend : t₀+τ ≤ T)
      (hzero : V t₀ = 0) : V (t₀+τ) = 0 := by
    let J := Icc t₀ (t₀+τ)
    have hJ : J ⊆ Icc 0 T := fun _ h ↦ ⟨ht₀.trans h.1, h.2.trans hend⟩
    let E := (fun t ↦ seqNorm 1 (V t)) '' J
    have hE : E.Nonempty := ⟨_, t₀, ⟨le_rfl, le_add_of_nonneg_right hτ.le⟩, rfl⟩
    obtain ⟨R,hR⟩ := hb 1
    have hB : BddAbove E := by
      refine ⟨R, ?_⟩
      intro v hv
      obtain ⟨t,ht,heq⟩ := hv
      exact heq ▸ (hR t (hJ ht)).1
    have hnorm (t : ℝ) (ht : t ∈ J) : seqNorm 1 (V t) ≤ sSup E :=
      le_csSup hB ⟨t,ht,rfl⟩
    have hsup : sSup E ≤ C * (τ/D) * (A * sSup E) := by
      apply csSup_le hE
      intro v hv
      obtain ⟨t,ht,heq⟩ := hv
      exact heq ▸ hshort hb hH hh he ht₀ hτ (hτd.trans hdD) hend hzero
        (fun s hs ↦ (hf s (hJ hs)).trans (mul_le_mul_of_nonneg_left (hnorm s hs) hA)) t ht
    have hq : C * (τ/D) * A < 1 := by
      have hm := mul_le_mul_of_nonneg_left hτd (mul_nonneg hC hA)
      have hd' : d * (C*A + 1) = D := div_mul_cancel₀ _ hp.ne'
      have hlt : C*A*τ < D := by nlinarith
      calc
        C * (τ/D) * A = (C*A*τ)/D := by ring
        _ < 1 := (div_lt_one hD).mpr hlt
    have hsup₀ : sSup E ≤ 0 := by
      by_contra! hpos
      have hlt := mul_lt_mul_of_pos_right hq hpos
      rw [one_mul] at hlt
      exact (not_lt_of_ge hsup) (by nlinarith)
    have ht : t₀+τ ∈ J := ⟨le_add_of_nonneg_right hτ.le, le_rfl⟩
    ext n
    have hn := ((hR _ (hJ ht)).2.square 1).pointwise n
    have hfpos : 0 < freqWeight n ^ (1 : ℝ) := Real.rpow_pos_of_pos (freqWeight_pos n) _
    have := (hn.trans ((hnorm _ ht).trans hsup₀))
    simpa using norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this hfpos)
  intro t ht
  have hmin (n : ℕ) : V (min t (n*d)) = 0 := by
    induction n with
    | zero => simpa [ht.1] using hz
    | succ n ih =>
      let x : ℝ := min t (n*d)
      let y : ℝ := min t ((n+1 : ℕ)*d)
      have hn : (n : ℝ)*d ≤ ((n : ℝ)+1)*d := by linarith
      have hxy : x ≤ y := by simpa [x,y,Nat.cast_succ] using min_le_min_left t hn
      rcases hxy.eq_or_lt with heq | hlt
      · change V y = 0
        rw [← heq]
        exact ih
      have hx : 0 ≤ x := le_min ht.1 (by positivity)
      have hy : y ≤ T := (min_le_left _ _).trans ht.2
      have hxd : y-x ≤ d := by
        rcases min_choice t ((n : ℝ)*d) with h | h
        · have : x = t := h
          linarith [show y ≤ t from min_le_left _ _]
        · have : x = (n : ℝ)*d := h
          have h' : y ≤ ((n : ℝ)+1)*d := by
            simp [y,Nat.cast_succ]
          linarith
      have hey : x + (y-x) = y := by ring
      have hend : x + (y-x) ≤ T := by rw [hey]; exact hy
      simpa only [hey] using step hx (sub_pos.mpr hlt) hxd hend ih
  obtain ⟨n,hn⟩ := exists_nat_ge (t / d)
  simpa only [min_eq_left ((div_le_iff₀ hd).mp hn)] using hmin n

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- A quadratic bound at order `k` loses no low-order power when the order
`2*k-1` norm is uniformly bounded. -/
theorem quadratic_seqNorm_le {v : ℤ → F} (hv : IsRapid v) (k : ℝ) {B : ℝ}
    (hB : seqNorm (2*k-1) v ≤ B) :
    seqNorm k v ^ 2 ≤ B * seqNorm 1 v := by
  have h := seqNorm_interpolate hv (a := 1) (b := 2*k-1) (θ := 1/2) (by norm_num)
  rw [show (1-(1:ℝ)/2)*1+(1/2)*(2*k-1) = k by ring,
    show (1:ℝ)-1/2 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc
    _ ≤ (√(seqNorm 1 v) * √(seqNorm (2*k-1) v)) ^ 2 :=
      pow_le_pow_left₀ (seqNorm_nonneg _ _) h _
    _ = seqNorm 1 v * seqNorm (2*k-1) v := by
      rw [mul_pow, Real.sq_sqrt (seqNorm_nonneg _ _), Real.sq_sqrt (seqNorm_nonneg _ _)]
    _ ≤ _ := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hB (seqNorm_nonneg _ _)

/-- Uniqueness for a rapid difference with zero initial data and quadratic forcing
controlled at a fixed order. The high norm bound may depend on the difference. -/
theorem eq_zero_of_quadratic_forcing {S : CurveSystem F} {T K B Λ k A : ℝ} {c κ : ℤ → ℝ}
    (hΛ : 2 ≤ Λ) (hS : S.IsAdmissible T K B c κ) {V H : ℝ → ℤ → F}
    (hb : ∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (V t) ≤ R ∧ IsRapid (V t))
    (hH : ∀ s : ℕ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (H t) ≤ R ∧ IsRapid (H t))
    (hh : ∀ n, ContinuousOn (H · n) (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (V · n)
      (S.apply Λ t (V t) n + H t n) (Icc 0 T) t)
    (hA : 0 ≤ A) (hf : ∀ t ∈ Icc 0 T, seqNorm 2 (H t) ≤ A * seqNorm k (V t) ^ 2)
    (hz : V 0 = 0) : ∀ t ∈ Icc 0 T, V t = 0 := by
  let D := Λ / (|K+1| + 1)
  have hp : 0 < |K+1| + 1 := by positivity
  have hD : 0 < D := div_pos (by linarith) hp
  have hKD : (K+1)*D ≤ Λ := calc
    _ ≤ (|K+1| + 1)*D :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) hD.le
    _ = Λ := mul_div_cancel₀ _ (ne_of_gt hp)
  obtain ⟨R,hR⟩ := hb (2*k-1)
  apply eq_zero_of_forcing_le hD hΛ hKD hS hb hH hh he
    (mul_nonneg hA (abs_nonneg R)) _ hz
  intro t ht
  calc
    _ ≤ A * seqNorm k (V t) ^ 2 := hf t ht
    _ ≤ A * (|R| * seqNorm 1 (V t)) := mul_le_mul_of_nonneg_left
      (quadratic_seqNorm_le (hR t ht).2 k ((hR t ht).1.trans (le_abs_self R))) hA
    _ = _ := (mul_assoc _ _ _).symm

end GPFilament.CurveSystem
