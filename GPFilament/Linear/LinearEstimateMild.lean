/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughForcing
public import GPFilament.Linear.LinearEstimate
import GPFilament.Conclusion.ExactBounds
import GPFilament.Conclusion.Scaling
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Linear.LinearEstimate

/-! # The linear estimate about the approximations for general forcings

Theorem 4 of the paper: about the constructed approximations, the linear equation with zero initial value has a unique mild
solution for every essentially bounded forcing with values in `H¹`, with a bound whose constants do not depend on the orders of
the approximation. The energy inequality for smooth solutions (`forced_energy`) is integrated in time, and `rough_forcing_sup`
passes to general forcings.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff BesselPotentialSpace Real

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The estimate of Theorem 4 about the rescaled approximation, for every forcing `F` in `L^∞(0, T; H¹)` that is bounded by `S`: the equation
`i c Φ_t + ΔΦ + (1 - 2|V|²) Φ - V² Φ̄ = F` with `Φ(0) = 0`, `c = ε² |log ε|` and `V(X, t) = U(ε X, t)`, has a unique mild solution that is
continuous in `H¹`. This is meant for `T > 0` and `ε₀ ≤ 1`, so that `c > 0`. -/
def HasStageMildBound (T Λ C ε₀ : ℝ) (D : ℝ → TerminalStage) : Prop :=
  ∀ ε ∈ Ioo 0 ε₀, ∀ (F : ℝ → H^{1}(ℝ³)) (S : ℝ), AEStronglyMeasurable F (volume.restrict (Icc 0 T)) →
    (∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F t‖ ≤ S) →
      ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧
        IsMildSolution (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) F Φ ∧
        (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ C * ε ^ (-(4 + Λ * T)) * S) ∧
        ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) →
          IsMildSolution (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) F Ψ →
            EqOn Ψ Φ (Icc 0 T)

/-- An energy inequality with a forcing term `√Q f`, integrated in time. -/
private theorem sqrt_energy_integral {T K A : ℝ} (hA : 0 ≤ A) {Q Q' f : ℝ → ℝ} (hQ : ContinuousOn Q (Icc 0 T)) (hQ₀ : Q 0 = 0)
    (hQ' : ∀ t ∈ Ioo 0 T, HasDerivAt Q (Q' t) t) (hQn : ∀ t ∈ Icc 0 T, 0 ≤ Q t) (hK : 0 ≤ K)
    (hf : ContinuousOn f (Icc 0 T)) (hfn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hQb : ∀ t ∈ Ioo 0 T, Q' t ≤ 2 * K * Q t + 2 * A * √(Q t) * f t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(Q t) ≤ A * ∫ s in 0..t, Real.exp (K * (t - s)) * f s := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let e (s : ℝ) := Real.exp (-K * s)
  have hEc : Continuous e := by fun_prop
  have hg : ContinuousOn (fun s ↦ e s * f s) (Icc 0 T) := hEc.continuousOn.mul hf
  let I (s : ℝ) := ∫ r in 0..s, e r * f r
  have hIc : ContinuousOn I (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T) (f := fun s ↦ e s * f s)
      (by rw [uIcc_of_le hT]; exact hg.integrableOn_Icc)
    rwa [uIcc_of_le hT] at h
  have hI (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt I (e s * f s) s := by
    have hn : Icc 0 T ∈ nhds s := Icc_mem_nhds hs.1 hs.2
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hg.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
    · exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s |>.filter_mono (by rw [nhdsWithin_eq_nhds.2 hn])
    · exact hg.continuousAt hn
  have hreg (δ : ℝ) (hδ : 0 < δ) : e t * √(Q t) ≤ A * I t + δ := by
    let y (s : ℝ) := √(Q s + δ ^ 2)
    let J (s : ℝ) := e s * y s - A * I s
    have hpos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < Q s + δ ^ 2 := add_pos_of_nonneg_of_pos (hQn s hs) (sq_pos_of_pos hδ)
    have hJ (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt J (e s * ((-K) * y s + Q' s / (2 * y s)) - A * (e s * f s)) s := by
      have he : HasDerivAt e (e s * (-K)) s := by
        simpa only [e, id_eq, mul_one] using ((hasDerivAt_id s).const_mul (-K)).exp
      have hy : HasDerivAt y (Q' s / (2 * y s)) s := ((hQ' s hs).add_const (δ ^ 2)).sqrt (hpos s (Ioo_subset_Icc_self hs)).ne'
      convert (he.mul hy).sub ((hI s hs).const_mul A) using 1
      ring
    have hJc : ContinuousOn J (Icc 0 T) :=
      (hEc.continuousOn.mul (Real.continuous_sqrt.comp_continuousOn (hQ.add continuousOn_const))).sub (continuousOn_const.mul hIc)
    have hanti : AntitoneOn J (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hJc
      · intro s hs
        rw [interior_Icc] at hs
        exact (hJ s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hJ s hs).deriv]
        have hs' := Ioo_subset_Icc_self hs
        have hysq : y s ^ 2 = Q s + δ ^ 2 := Real.sq_sqrt (hpos s hs').le
        have hsy : 0 < y s := Real.sqrt_pos.2 (hpos s hs')
        have hroot : √(Q s) ≤ y s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
        have hfs := hfn s hs'
        have hd : Q' s / (2 * y s) ≤ K * y s + A * f s := by
          apply (div_le_iff₀ (by positivity : 0 < 2 * y s)).2
          calc
            _ ≤ 2 * K * Q s + 2 * A * √(Q s) * f s := hQb s hs
            _ ≤ 2 * K * y s ^ 2 + 2 * A * y s * f s := by
              gcongr
              rw [hysq]
              exact le_add_of_nonneg_right (sq_nonneg δ)
            _ = _ := by ring
        have h := mul_le_mul_of_nonneg_left (show (-K) * y s + Q' s / (2 * y s) ≤ A * f s by linarith) (Real.exp_nonneg (-K * s))
        change e s * _ ≤ e s * _ at h
        linarith
    have hj := hanti (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
    have hJ₀ : J 0 = δ := by simp [J, e, y, I, hQ₀, Real.sqrt_sq hδ.le]
    rw [hJ₀] at hj
    change e t * y t - A * I t ≤ δ at hj
    have hh : √(Q t) ≤ y t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    exact (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)).trans (by linarith)
  have hlim : e t * √(Q t) ≤ A * I t := le_of_forall_pos_le_add hreg
  have hE : Real.exp (K * t) * e t = 1 := by rw [← Real.exp_add]; simp
  have hInt : Real.exp (K * t) * I t = ∫ s in 0..t, Real.exp (K * (t - s)) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with s
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc
    √(Q t) = Real.exp (K * t) * (e t * √(Q t)) := by rw [← mul_assoc, hE, one_mul]
    _ ≤ Real.exp (K * t) * (A * I t) := mul_le_mul_of_nonneg_left hlim (Real.exp_nonneg _)
    _ = _ := by rw [← hInt]; ring

/-- The estimate for general forcings at one `ε`, from the energy inequality for smooth solutions. -/
private theorem mild_of_energy {T Λ C ε : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hε : 0 < ε) (hε₁ : ε < Real.exp (-1)) {a b : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b)
    (h : ∀ {F Φ : ℝ³ → ℝ → ℂ}, IsSlabSobolev T F → IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) → IsSchrodingerSolution (ε ^ 2 * |Real.log ε|) T a b F Φ →
      ∃ Q Q' : ℝ → ℝ, ContinuousOn Q (Icc 0 T) ∧ Q 0 = 0 ∧ (∀ t ∈ Ioo 0 T, HasDerivAt Q (Q' t) t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ Q t ∧ (ε ^ 2 * |Real.log ε|) ^ 2 * hNorm 1 (Φ · t) ^ 2 ≤ C * Q t) ∧
        ∀ t ∈ Ioo 0 T, Q' t ≤ 2 * Λ * |Real.log ε| * Q t + C * (ε ^ 2 * |Real.log ε|)⁻¹ * √(Q t) * hNorm 1 (F · t))
    {F : ℝ → H^{1}(ℝ³)} {S : ℝ} (hF : AEStronglyMeasurable F (volume.restrict (Icc 0 T))) (hS : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F t‖ ≤ S) :
    ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧ IsMildSolution (ε ^ 2 * |Real.log ε|) T a b F Φ ∧
      (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ π * √C * C * T * ε ^ (-(4 + Λ * T)) * S) ∧
      ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) → IsMildSolution (ε ^ 2 * |Real.log ε|) T a b F Ψ → EqOn Ψ Φ (Icc 0 T) := by
  let c := ε ^ 2 * |Real.log ε|
  let K := Λ * |Real.log ε|
  have hlog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε).2 hε₁
  have habs : |Real.log ε| = -Real.log ε := abs_of_neg (by linarith)
  have hcε : ε ^ 2 ≤ c := le_mul_of_one_le_right (sq_nonneg _) (by rw [habs]; linarith)
  have hc : 0 < c := (sq_pos_of_pos hε).trans_le hcε
  have hK : 0 ≤ K := mul_nonneg hΛ (abs_nonneg _)
  have hS₀ : 0 ≤ S := by
    have hne : (ae ((volume : Measure ℝ).restrict (Icc 0 T))).NeBot := by
      refine ae_neBot.mpr fun hh ↦ ?_
      have : volume (Icc 0 T) = 0 := Measure.restrict_eq_zero.mp hh
      simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at this
      exact this.not_gt hT
    obtain ⟨s, hs⟩ := hS.exists
    exact (norm_nonneg (F s)).trans hs
  have hint : ∀ {F Φ : ℝ³ → ℝ → ℂ}, IsSlabSobolev T F → IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) → IsSchrodingerSolution c T a b F Φ →
      ∀ t ∈ Icc 0 T, hNorm 1 (Φ · t) ≤ √C * C / 2 * c⁻¹ ^ 2 * ∫ s in 0..t, Real.exp (K * (t - s)) * hNorm 1 (F · s) := by
    intro F Φ hF hΦ hΦ₀ hsol t ht
    obtain ⟨Q, Q', hQ, hQ₀, hQ', hQn, hQb⟩ := h hF hΦ hΦ₀ hsol
    have hroot := sqrt_energy_integral (A := C * c⁻¹ / 2) (K := K) (f := fun s ↦ hNorm 1 (F · s)) (by positivity) hQ hQ₀ hQ'
      (fun s hs ↦ (hQn s hs).1) hK (Schrodinger.hNorm_continuous hT hF 1) (fun s _ ↦ Sobolev.hNorm_nonneg 1 (F · s))
      (fun s hs ↦ (hQb s hs).trans_eq (by dsimp only [K, c]; ring)) ht
    have hnorm : c * hNorm 1 (Φ · t) ≤ √C * √(Q t) := by
      apply (sq_le_sq₀ (mul_nonneg hc.le (Sobolev.hNorm_nonneg 1 (Φ · t))) (by positivity)).mp
      calc
        _ = c ^ 2 * hNorm 1 (Φ · t) ^ 2 := by ring
        _ ≤ C * Q t := (hQn t ht).2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (hQn t ht).1]
    calc
      hNorm 1 (Φ · t) ≤ √C * √(Q t) * c⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hnorm)
      _ ≤ √C * (C * c⁻¹ / 2 * ∫ s in 0..t, Real.exp (K * (t - s)) * hNorm 1 (F · s)) * c⁻¹ := by gcongr
      _ = _ := by ring
  obtain ⟨Φ, hΦ, hsol, hbound, huniq⟩ := rough_forcing_sup hc hT (by positivity) hK ha hb hint hF hS
  refine ⟨Φ, hΦ, hsol, fun t ht ↦ (hbound t ht).trans ?_, huniq⟩
  have hcinv : c⁻¹ ^ 2 ≤ ε ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg hε.le, show ε ^ (4 : ℝ) = (ε ^ 2) ^ 2 by rw [← pow_mul]; norm_cast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (sq_pos_of_pos hε) hcε) 2
  have he : Real.exp (K * T) = ε ^ (-(Λ * T)) := by
    rw [Real.rpow_def_of_pos hε]
    congr 1
    dsimp only [K]
    rw [habs]
    ring
  calc
    _ = π * √C * C * T * (c⁻¹ ^ 2 * Real.exp (K * T)) * S := by ring
    _ ≤ π * √C * C * T * (ε ^ (-(4 : ℝ)) * Real.exp (K * T)) * S := by gcongr
    _ = _ := by rw [he, neg_add, Real.rpow_add hε]

/-- L18 (Theorem 4 of the paper): there are approximations of every order about which the linear equation with zero initial
value has a unique mild solution for every forcing in `L^∞(0, T; H¹)`. The rate `Λ` and the constant `C` depend neither on the orders `N`, `M` nor
on `ε`; the threshold `ε₀` may depend on the orders. -/
theorem linear_estimate_mild {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ Λ > 0, ∃ C > 0, ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < r ∧ 0 < ε₀ ∧ ε₀ ≤ Real.exp (-1) ∧
      IsConstruction L T γ₀ w N M B P ε₀ D ∧ HasStageMildBound T Λ C ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P := by
  have hT := hγ₀.time_pos
  obtain ⟨δ, hδ, K, P, d₁, hd₁, hApprox⟩ := arbitrary_approximation hγ₀ hw hr
  obtain ⟨d₀, hd₀, hE⟩ := forced_energy hw K P
  have hd : 0 < min d₀ d₁ := lt_min hd₀ hd₁
  obtain ⟨g, _, C, hC, e, he, hE⟩ := hE _ ⟨hd, min_le_left _ _⟩
  refine ⟨C / 2, by positivity, π * √C * C * T, by positivity, fun N M ↦ ?_⟩
  obtain ⟨B, e₁, p, D, γ₁, a, he₁, hCon, hApprox⟩ := hApprox _ ⟨hd, min_le_right _ _⟩ N M
  let ε₀ := min e₁ (min e (Real.exp (-1)))
  have h₁ : ε₀ ≤ e₁ := min_le_left _ _
  refine ⟨δ, B, ε₀, p, D, γ₁, a, hδ.1, hδ.2, lt_min he₁ (lt_min he (Real.exp_pos _)), (min_le_right _ _).trans (min_le_right _ _), weaken_construction hCon h₁ le_rfl, ?_,
    fun ε hε ↦ (hApprox ε ⟨hε.1, hε.2.trans_le h₁⟩).1⟩
  intro ε hε F S hF hS
  have hεe : ε ∈ Ioo 0 e₁ := ⟨hε.1, hε.2.trans_le h₁⟩
  obtain ⟨-, G, μ, hGT, hGε, hGd, hV, hG⟩ := hApprox ε hεe
  have hc : G.c = ε ^ 2 * |Real.log ε| := by rw [FilamentData.c, hGε]
  have hbdd : IsSlabBounded T (fun X t ↦ (D ε).U (ε • X) t) := (slab_scale hε.1 hT).2 (hCon.stage ε hεe).bounded
  obtain ⟨A, _, hA⟩ := Rough.symbol_bound hbdd
  obtain ⟨_, _, hCoeff⟩ := ExactBounds.coefficient_bounds 0
  obtain ⟨ha, hb, -⟩ := hCoeff hT hbdd (le_max_right A 1) fun j hj t ht x ↦ by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [norm_iteratedFDeriv_zero]
    exact (hA x t ht).trans (le_max_left _ _)
  refine mild_of_energy hT (by positivity) hC.le hε.1 (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ha hb ?_ hF hS
  intro F Φ hF hΦ hΦ₀ hEq
  have hEqG : IsSchrodingerSolution G.c G.T (fun x t ↦ 1 - 2 * ‖G.V x t‖ ^ 2) (fun x t ↦ -G.V x t ^ 2) F Φ := by
    intro x t ht
    dsimp only
    rw [hGT, hc, hV x t (hGT ▸ ht)]
    exact hEq x t (hGT ▸ ht)
  obtain ⟨hzero, htime⟩ := hE (B := G) (μ := μ) (fun t ht ↦ hG t (hGT ▸ ht)) hGd
    (hGε.symm ▸ hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (hGT.symm ▸ hF) (hGT.symm ▸ hΦ) hEqG
  let Q (t : ℝ) := G.fullEnergy t g (Φ · t)
  have htime' (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ Q t ∧ (ε ^ 2 * |Real.log ε|) ^ 2 * hNorm 1 (Φ · t) ^ 2 ≤ C * Q t ∧
      ∃ v, HasDerivWithinAt Q v (Icc 0 T) t ∧ v ≤ C * (|Real.log ε| * Q t + (ε ^ 2 * |Real.log ε|)⁻¹ * √(Q t) * hNorm 1 (F · t)) := by
    simpa only [hGT, hGε, hc, Q] using htime t (hGT.symm ▸ ht)
  choose! Q' hQ' hbound using fun t ht ↦ (htime' t ht).2.2
  refine ⟨Q, Q', fun t ht ↦ (hQ' t ht).continuousWithinAt, hzero hΦ₀,
    fun t ht ↦ (hQ' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    fun t ht ↦ ⟨(htime' t ht).1, (htime' t ht).2.1⟩, fun t ht ↦ (hbound t (Ioo_subset_Icc_self ht)).trans_eq (by ring)⟩

end GPFilament
