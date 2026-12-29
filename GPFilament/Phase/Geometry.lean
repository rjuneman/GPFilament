/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Kernel
import Mathlib.Analysis.Calculus.MeanValue

/-! # Distance from a point of the normal chart to the curve -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restricting to the spatial variable preserves the derivative bounds. -/
theorem slice_bound {N : ℕ} {M : ℕ → ℝ} {K : Set P} {g : ℝ → P → E}
    (hK : UniqueDiffOn ℝ K) (hg : IsBoundedFamily N M K g)
    {v : P} (hv : v ∈ K) {n : ℕ} (hn : n ≤ N) (s : ℝ) :
    ‖iteratedDeriv n (g · v) s‖ ≤ M n := by
  let i : ℝ →ᴬ[ℝ] ℝ × P :=
    { toFun := fun x ↦ (x,v)
      linear := LinearMap.inl ℝ ℝ P
      map_vadd' := fun x y ↦ by simp
      cont := continuous_id.prodMk continuous_const }
  let S : Set (ℝ × P) := univ ×ˢ K
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hpre : (i ⁻¹' S) = univ := by ext x; simp [i,S,hv]
  have ht := (hg.smooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).ftaylorSeriesWithin hs
  have hel := ht.comp_continuousAffineMap i
  rw [hpre] at hel
  have he := hel.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl uniqueDiffOn_univ (mem_univ s)
  rw [iteratedFDerivWithin_univ] at he
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change ‖iteratedFDeriv ℝ n (uncurry g ∘ i) s (fun _ ↦ 1)‖ ≤ _
  rw [← he]
  change ‖iteratedFDerivWithin ℝ n (uncurry g) S (s,v) (fun _ ↦ (1,0))‖ ≤ _
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ n (uncurry g) S (s,v)‖ *
        ∏ _j : Fin n, ‖((1,0) : ℝ × P)‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ M n := by
      simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one,
        Finset.prod_const_one, mul_one] using hg.bound n hn (s,v) ⟨mem_univ _,hv⟩

private theorem taylor_sub_bound {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) {B : ℝ}
    (hB : 0 ≤ B) (hd : ∀ s, ‖deriv (deriv c) s‖ ≤ B) (s h : ℝ) :
    ‖(c (s+h)-c s) - h • deriv c s‖ ≤ B * |h|^2 := by
  let f (t : ℝ) := deriv c (s+t*h)
  have hf : Continuous f := (Field.smooth_deriv hc).continuous.comp (by fun_prop)
  have he : dividedDiff c s h - deriv c s = ∫ t in (0 : ℝ)..1, (f t - deriv c s) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
    simp [dividedDiff,f]
  have hb : ‖dividedDiff c s h - deriv c s‖ ≤ B * |h| := by
    rw [he]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ f t - deriv c s) (a := 0) (b := 1) (C := B * |h|)
    rw [sub_zero,abs_one,mul_one] at H
    apply H
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)
    have hc' := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv c) (s := univ) (fun _ _ ↦ (Field.smooth_deriv hc).differentiable (by simp) _)
      (fun x _ ↦ hd x) convex_univ (mem_univ s) (mem_univ (s+t*h))
    have hx : |s + t * h - s| = t * |h| := by rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht'.1]
    rw [Real.norm_eq_abs,hx] at hc'
    exact hc'.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht'.2) hB)
  rw [← dividedDiff_eq hc, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |h| * (B * |h|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

/-- The chord--arc constant is no larger than the speed. -/
theorem chord_speed_lower {L m : ℝ} (hL : 0 < L)
    {N : ℕ} {M : ℕ → ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hγ : IsTubeFamily L N M m K lam γ e₁ e₂) {v : P} (hv : v ∈ K) (s : ℝ) :
    m ≤ lam v := by
  let c : ℝ → ℝ³ := (γ · v)
  have hf := hγ.framed v hv
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (f := c) (s := univ)
    (fun x _ ↦ hf.smooth.differentiable (by simp) x)
    (fun x _ ↦ (hf.speed x).le) convex_univ (mem_univ s) (mem_univ (s+L/2))
  rw [Real.norm_eq_abs, show s + L / 2 - s = L / 2 by ring, abs_of_nonneg (half_pos hL).le] at H
  have he := hγ.chord v hv s (L/2) (by rw [abs_of_nonneg (half_pos hL).le])
  have he' : m * (L/2) ≤ lam v * (L/2) := le_trans (by simpa only [abs_of_nonneg (half_pos hL).le] using he) H
  exact (mul_le_mul_iff_left₀ (half_pos hL)).mp he'

/-- Uniform two-scale separation of the tube point from the integration point. -/
theorem tube_distance {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ∀ {N : ℕ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      2 ≤ N → UniqueDiffOn ℝ K → IsTubeFamily L N M m K lam γ e₁ e₂ →
      ∀ s, ∀ v ∈ K, ∀ z : ℝ², ‖z‖ < ρ → ∀ h : ℝ, |h| ≤ L/2 →
        (‖z‖ + m * |h|) / 4 ≤ ‖tubePoint (γ · v) (e₁ · v) (e₂ · v) s z - γ (s+h) v‖ := by
  let B := |M 2|
  let h₀ := m / (4 * (1+B))
  have hB : 0 ≤ B := abs_nonneg _
  have hh₀ : 0 < h₀ := div_pos hm (by positivity)
  refine ⟨m * h₀ / 2, by positivity, ?_⟩
  intro N K lam γ e₁ e₂ hN hK hγ s v hv z hz h hh
  let c : ℝ → ℝ³ := (γ · v)
  let a := z 0 • e₁ s v + z 1 • e₂ s v
  let d := c (s+h) - c s
  have hf := hγ.framed v hv
  have hs : m ≤ lam v := chord_speed_lower hL hγ hv s
  have ha : ‖a‖ = ‖z‖ := hf.normal_norm s z
  have hsub : tubePoint (γ · v) (e₁ · v) (e₂ · v) s z - γ (s+h) v = a - d := by
    dsimp [tubePoint,a,d,c]
    abel
  rw [hsub]
  by_cases hh' : |h| ≤ h₀
  · have hc (x : ℝ) : ‖deriv (deriv c) x‖ ≤ B := by
      have hb := slice_bound hK hγ.curve hv hN x
      rw [iteratedDeriv_succ' (n := 1),iteratedDeriv_one] at hb
      exact hb.trans (le_abs_self _)
    have hd := taylor_sub_bound hf.smooth hB hc s h
    change ‖d - h • deriv c s‖ ≤ B * |h|^2 at hd
    have hi : ⟪a, h • deriv c s⟫_ℝ = 0 := by
      rw [← hf.tangentB s, real_inner_smul_right, real_inner_smul_right]
      rw [(hf.normal_coeffs s z).1, mul_zero, mul_zero]
    have hm' : ‖a - h • deriv c s‖ ^ 2 = ‖z‖ ^ 2 + (|h| * lam v) ^ 2 := by
      rw [norm_sub_sq_real,hi,ha,norm_smul,Real.norm_eq_abs,hf.speed]
      ring
    have h₁ : ‖z‖ ≤ ‖a - h • deriv c s‖ := by
      nlinarith [norm_nonneg (a - h • deriv c s), sq_nonneg (|h| * lam v)]
    have h₂ : m * |h| ≤ ‖a - h • deriv c s‖ := by
      calc
        _ ≤ |h| * lam v := by rw [mul_comm m]; gcongr
        _ ≤ _ := by nlinarith [norm_nonneg (a - h • deriv c s),
          mul_nonneg (abs_nonneg h) hf.pos.le, sq_nonneg ‖z‖]
    have h₃ : B * |h|^2 ≤ m * |h| / 4 := by
      have h₄ := (le_div_iff₀ (by positivity : 0 < 4*(1+B))).mp hh'
      have h₅ : B * |h| ≤ m / 4 := by nlinarith [abs_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_right h₅ (abs_nonneg h)]
    have htri := norm_add_le (a-d) (d - h • deriv c s)
    rw [show (a-d) + (d - h • deriv c s) = a - h • deriv c s by abel] at htri
    linarith only [h₁,h₂,h₃,htri,hd,norm_nonneg z]
  · have hsmall : ‖z‖ ≤ m * |h| / 2 := by
      apply hz.le.trans
      gcongr
      exact le_of_not_ge hh'
    have htri := norm_add_le a (-(a-d))
    rw [show a + -(a-d) = d by abel,norm_neg,ha] at htri
    have hd : m * |h| ≤ ‖d‖ := hγ.chord v hv s h hh
    linarith [mul_nonneg hm.le (abs_nonneg h)]

theorem tube_avoids_curve {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {c e₁ e₂ : ℝ → ℝ³} (hp : Periodic c L) (s : ℝ) (z : ℝ²)
    (hz : 0 < ‖z‖) (hsep : ∀ h : ℝ, |h| ≤ L/2 →
      (‖z‖ + m * |h|) / 4 ≤ ‖tubePoint c e₁ e₂ s z - c (s+h)‖) :
    ∀ σ, tubePoint c e₁ e₂ s z ≠ c σ := by
  intro σ
  let h := toIcoMod hL (-(L/2)) (σ-s)
  have hh' : h ∈ Ico (-(L/2)) (-(L/2)+L) := toIcoMod_mem_Ico hL (-(L/2)) (σ-s)
  have hh : |h| ≤ L/2 := abs_le.mpr ⟨hh'.1, by linarith [hh'.2]⟩
  have he : σ = (s+h) + toIcoDiv hL (-(L/2)) (σ-s) • L := by
    rw [add_assoc, toIcoMod_add_toIcoDiv_zsmul]
    ring
  rw [he,hp.zsmul]
  intro heq
  have H := hsep h hh
  rw [heq,sub_self,norm_zero] at H
  nlinarith [mul_nonneg hm.le (abs_nonneg h)]

theorem offset_weight_pos {m r h : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (hp : 0 < r+|h|) :
    0 < (r+m*|h|)/4 := by
  apply div_pos _ (by norm_num)
  rcases hr.eq_or_lt with hr₀ | hr'
  · have hh : 0 < |h| := by linarith
    exact add_pos_of_nonneg_of_pos hr (mul_pos hm hh)
  · exact add_pos_of_pos_of_nonneg hr' (mul_nonneg hm.le (abs_nonneg h))


end GPFilament.PhaseKernel

end
