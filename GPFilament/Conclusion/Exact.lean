/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ExactBounds
public import GPFilament.Conclusion.PhysicalEnergy

@[expose] public noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Real Topology

namespace GPFilament

open ExactBounds Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- F4 and F5: near the terminal approximation there is an exact solution with finite energy and the same initial value. The difference has `k` derivatives in space
of any prescribed order in `ε`, if the orders of the construction are large. -/
theorem exact_solution {T Λ : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ) (k : ℕ) (A : ℝ) : ∃ (N₀ : ℕ) (M₀ : ℝ), ∀ N ≥ N₀, ∀ M ≥ M₀, ∀ {L B ε₀ : ℝ} {P : ℕ} {γ₀ : ℝ → ℝ → ℝ³}
    {w : ℝ → ℝ} {D : ℝ → TerminalStage}, 0 < ε₀ → IsConstruction L T γ₀ w N M B P ε₀ D → HasStageLinearBound T Λ B ε₀ D →
      ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁, ∃ η : ℝ³ → ℝ → ℂ, IsSlabSobolev T η ∧ (∀ x, η x 0 = 0) ∧ IsFiniteEnergySolution ε T ((D ε).U + η) ∧
        ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η · t) x‖ ≤ ε ^ A := by
  let m := max 4 (k+2)
  let q := 4 + Λ*T
  let a := 1 + 3*((m-1 : ℕ):ℝ) + (q+1)*(m:ℝ)
  let b := |A| + k + a + 2
  have hm : 4 ≤ m := le_max_left _ _
  have hmk : k+2 ≤ m := le_max_right _ _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨D,hD,hCoeff⟩ := coefficient_bounds m
  obtain ⟨J,hHigher⟩ := higher_linear (m := m) (by omega)
  obtain ⟨C,hBall⟩ := nonlinear_ball hm
  obtain ⟨S,hS,hSup⟩ := spatial_jet_sup
  refine ⟨m,a+b+4,?_⟩
  intro N hN M hM L B ε₀ P γ₀ w F hε₀ hF hLin
  obtain ⟨δ,hδ,hlog⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (small_log B P)
  let K₀ := 1 + |B| + |D| + |J| + |C| + S
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  let ε₁ := min ε₀ (min δ (min (1/2) K₀⁻¹))
  have hε₁ : 0 < ε₁ := lt_min hε₀ (lt_min hδ (lt_min (by norm_num) (inv_pos.mpr hK₀)))
  have hε₁' : ε₁ ≤ ε₀ := min_le_left _ _
  refine ⟨ε₁,⟨hε₁,hε₁'⟩,?_⟩
  intro ε hε
  have hpos : 0 < ε := hε.1
  have hhalf : ε ≤ 1/2 := hε.2.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hεle : ε ≤ 1 := hhalf.trans (by norm_num)
  have heK : ε ≤ K₀⁻¹ := hε.2.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hKK : K₀ ≤ ε⁻¹ := (le_inv_comm₀ hK₀ hpos).mpr heK
  have hεK : K₀*ε ≤ 1 := by rw [← one_div] at hKK; exact (le_div_iff₀ hpos).mp hKK
  have hBε : B ≤ ε⁻¹ := by
    apply le_trans _ hKK
    dsimp [K₀]
    linarith [le_abs_self B,abs_nonneg D,abs_nonneg J,abs_nonneg C]
  have hDε : D ≤ ε⁻¹ := by
    apply le_trans _ hKK
    dsimp [K₀]
    linarith [abs_nonneg B,le_abs_self D,abs_nonneg J,abs_nonneg C]
  have hJε : J ≤ ε⁻¹ := by
    apply le_trans _ hKK
    dsimp [K₀]
    linarith [abs_nonneg B,abs_nonneg D,le_abs_self J,abs_nonneg C]
  have hCε : max C 0 * ε ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ hpos.le).trans hεK
    dsimp [K₀]; exact max_le (by linarith [abs_nonneg B,abs_nonneg D,abs_nonneg J,le_abs_self C]) hK₀.le
  have hSK : S ≤ K₀ := by
    dsimp [K₀]
    linarith [abs_nonneg B,abs_nonneg D,abs_nonneg J,abs_nonneg C]
  have hSε : S*ε ≤ 1 := (mul_le_mul_of_nonneg_right hSK hpos.le).trans hεK
  have hε₀' : ε ∈ Ioo 0 ε₀ := ⟨hpos,hε.2.trans_le hε₁'⟩
  let U := (F ε).U
  let V (x : ℝ³) (t : ℝ) := U (ε • x) t
  let c := ε^2*|Real.log ε|
  let G := B*|Real.log ε|^P
  let K := max 1 G
  let K' := ε^(-3:ℝ)
  let L' := ε^(-(q+1))
  let AM := ε^(-a)
  let r := ε^(a+b+1)
  let ρ := ε^b
  have hc : 0 < c := mul_pos (sq_pos_of_pos hpos)
    (abs_pos.mpr (Real.log_neg hpos (hhalf.trans_lt (by norm_num))).ne)
  have hGε : G ≤ ε⁻¹ := hlog ⟨hpos,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hK : 1 ≤ K := le_max_left _ _
  have hKε : K ≤ ε⁻¹ := max_le (one_le_inv₀ hpos |>.mpr hεle) hGε
  have hK' : 1 ≤ K' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hεle (by norm_num)
  have hL' : 1 ≤ L' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hεle (by dsimp [q]; linarith)
  have hAM : 1 ≤ AM := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hεle (neg_nonpos.mpr ha)
  have hρ : ρ ≤ 1 := Real.rpow_le_one hpos.le hεle hb
  have hStage := hF.stage ε hε₀'
  have hV : IsSlabBounded T V := (slab_scale hpos hT).2 hStage.bounded
  have hVK (j : ℕ) (hj : j ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ³) :
      ‖iteratedFDeriv ℝ j (V · t) x‖ ≤ K :=
    (scaled_field_bound hpos hStage.bounded.1 hStage.field_le j (hj.trans hN) t ht x).trans
      (le_max_right _ _)
  obtain ⟨hA,hB,hAB⟩ := hCoeff hT hV hK hVK
  have hDk : D*K^2 ≤ K' := by
    calc
      _ ≤ ε⁻¹*(ε⁻¹)^2 := mul_le_mul hDε (pow_le_pow_left₀ (zero_le_one.trans hK) hKε 2)
        (sq_nonneg _) (by positivity)
      _ = _ := by
        dsimp [K']
        rw [Real.rpow_neg hpos.le,Real.rpow_ofNat]
        field_simp
  let ca (x : ℝ³) (t : ℝ) : ℂ := 1 - 2*‖V x t‖^2
  let cb (x : ℝ³) (t : ℝ) : ℂ := -V x t^2
  have h1 : HasLinearBound c T ca cb 1 L' := linear_bound_mono hT (hLin ε hε₀') (by
    calc
      _ ≤ ε⁻¹*ε^(-q) := mul_le_mul_of_nonneg_right hBε (by positivity)
      _ = L' := by dsimp [L']; rw [← Real.rpow_neg_one,← Real.rpow_add hpos]; congr 1; ring)
  have hmLin : HasLinearBound c T ca cb m (J*K'^(m-1)*L'^m) :=
    hHigher hc hT hA hB hK' (fun j hj t ht x ↦
      ⟨((hAB j hj t ht x).1.trans hDk),((hAB j hj t ht x).2.trans hDk)⟩) hL' h1
  have hrpow (z : ℝ) (n : ℕ) : (ε^z)^n = ε^(z*n) := by
    rw [Real.rpow_mul hpos.le,Real.rpow_natCast]
  have hmLin' : HasLinearBound c T ca cb m AM := linear_bound_mono hT hmLin (by
    calc
      _ ≤ ε⁻¹*K'^(m-1)*L'^m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJε (by positivity)) (by positivity)
      _ = AM := by
        dsimp [K',L',AM,a]
        rw [← Real.rpow_neg_one,hrpow,hrpow,← Real.rpow_add hpos,← Real.rpow_add hpos]
        congr 1
        ring)
  have hscale := scaled_residual hpos hεle hT hStage.bounded.1
  have hresEq : EqOn (uncurry (rescaledResidual c T V))
      (uncurry (fun x t ↦ gpResidual ε T U (ε • x) t)) (univ ×ˢ Icc 0 T) :=
    fun p hp ↦ hscale.1 p.1 p.2 hp.2
  have hres : IsSlabSobolev T (rescaledResidual c T V) := by
    have H := (slab_scale hpos hT).1 hStage.residual
    refine ⟨H.1.congr hresEq,fun j ↦ ?_⟩
    obtain ⟨D,hD⟩ := H.2 j
    refine ⟨D,fun t ht ↦ ?_⟩
    have he (x : ℝ³) : slabJet T j (rescaledResidual c T V) x t =
        slabJet T j (fun x t ↦ gpResidual ε T U (ε • x) t) x t :=
      hresEq.iteratedFDerivWithin j ⟨mem_univ _,ht⟩
    simpa only [he] using hD t ht
  have hresB (t : ℝ) (ht : t ∈ Icc 0 T) : hNorm m (rescaledResidual c T V · t) ≤ r := by
    calc
      _ ≤ ε^(-(3/2):ℝ)*hNorm m (gpResidual ε T U · t) :=
        hscale.2 m t ht (slice_sobolev hT hStage.residual ht)
      _ ≤ ε^(-(3/2):ℝ)*(G*ε^M) := mul_le_mul_of_nonneg_left
        ((norm_mono hN _).trans (hStage.residual_le t ht)) (by positivity)
      _ ≤ ε^(-(3/2):ℝ)*(ε⁻¹*ε^M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hGε (by positivity)) (by positivity)
      _ ≤ r := by
        rw [← Real.rpow_neg_one,← Real.rpow_add hpos,← Real.rpow_add hpos]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hεle (by linarith only [hM])
  have hrad : 2*AM*r ≤ ρ := by
    dsimp [AM,r,ρ]
    rw [mul_assoc,← Real.rpow_add hpos,show -a+(a+b+1)=b+1 by ring,
      Real.rpow_add hpos,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hpos.le b)]
  have hsmall : C*K*AM*ρ ≤ 1 := by
    calc
      _ ≤ max C 0 * ε⁻¹*AM*ρ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) hKε (zero_le_one.trans hK) (le_max_right _ _))
        (by positivity)) (by positivity)
      _ ≤ max C 0 * ε := by
        rw [mul_assoc,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        dsimp [AM,ρ]
        rw [← Real.rpow_neg_one,← Real.rpow_add hpos,← Real.rpow_add hpos]
        refine (Real.rpow_le_rpow_of_exponent_ge hpos hεle ?_).trans_eq (Real.rpow_one ε)
        dsimp [b]
        linarith [abs_nonneg A,Nat.cast_nonneg (α := ℝ) k]
      _ ≤ 1 := hCε
  obtain ⟨Φ,hΦ,hΦ₀,hΦb,hΦe⟩ :=
    hBall hc hT hV hK hVK hres hresB hAM hmLin' hρ hrad hsmall
  let η (x : ℝ³) (t : ℝ) := Φ (ε⁻¹ • x) t
  have hη : IsSlabSobolev T η := (slab_scale (inv_pos.mpr hpos) hT).1 hΦ
  have hu : ContDiffOn ℝ ∞ (uncurry (U+η)) (univ ×ˢ Icc 0 T) := hStage.bounded.1.add hη.1
  have hηscale : (fun x t ↦ (U+η) (ε • x) t) = V+Φ := by
    funext x t
    change U (ε • x) t + Φ (ε⁻¹ • (ε • x)) t = U (ε • x) t + Φ x t
    rw [smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  refine ⟨η,hη,fun x ↦ hΦ₀ (ε⁻¹ • x),⟨hu,?_,?_⟩,?_⟩
  · intro t ht x
    apply (gpResidual_eq_zero_iff hpos.ne' T (U+η) x t).mp
    have H := (scaled_residual hpos hεle hT hu).1 (ε⁻¹ • x) t ht
    rw [hηscale,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul] at H
    exact H.symm.trans (hΦe _ t ht)
  · intro t ht
    exact finite_energy (slice_smooth hStage.bounded.1 ht) (fun x ↦ by
      simpa only [norm_iteratedFDeriv_zero,pow_zero,div_one] using hStage.field_le 0 (Nat.zero_le _) t ht x)
      (hStage.finite_energy t ht) (slice_sobolev hT hη ht)
  · intro j hj t ht x
    rw [scaled_correction_bound (inv_pos.mpr hpos) (slice_sobolev hT hΦ ht).1]
    calc
      _ ≤ ε⁻¹^j*(S*ρ) := mul_le_mul_of_nonneg_left
        ((hSup (slice_sobolev hT hΦ ht) j m (by omega) _).trans
          (mul_le_mul_of_nonneg_left (hΦb t ht) hS)) (by positivity)
      _ = S*ε^(b-(j:ℝ)) := by
        dsimp [ρ]
        rw [← Real.rpow_neg_one,hrpow]
        calc
          _ = S*(ε^((-1:ℝ)*j)*ε^b) := by ring
          _ = _ := by rw [← Real.rpow_add hpos]; congr 2; ring
      _ ≤ S*ε^(A+1) := by
        apply mul_le_mul_of_nonneg_left _ hS
        apply Real.rpow_le_rpow_of_exponent_ge hpos hεle
        dsimp [b]
        linarith [le_abs_self A,show (j:ℝ) ≤ k by exact_mod_cast hj]
      _ ≤ ε^A := by
        calc
          _ = (S*ε)*ε^A := by rw [Real.rpow_add hpos,Real.rpow_one]; ring
          _ ≤ _ := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hSε (Real.rpow_nonneg hpos.le A)


end GPFilament
