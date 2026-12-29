/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.RadialModeStep

/-! # The coupled radial derivative induction -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

/-- Radial derivatives with a budget of four angular derivatives per radial derivative. -/
def HasRadialAngularBounds (m N : ℕ) (A s : ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ j ≤ m, ∀ k, k + 4 * j ≤ N → ∀ r, 1 ≤ r → |iteratedDeriv j (u k) r| ≤ A * radialLogWeight (s - j) r

private theorem HasRadialAngularBounds.of_le {m n N : ℕ} {A s : ℝ} {u : ℕ → ℝ → ℝ}
    (h : HasRadialAngularBounds m N A s u) (hn : n ≤ m) : HasRadialAngularBounds n N A s u :=
  fun j hj => h j (hj.trans hn)

theorem HasRadialAngularBounds.mono_factor {m N : ℕ} {A B s : ℝ} {u : ℕ → ℝ → ℝ}
    (h : HasRadialAngularBounds m N A s u) (hAB : A ≤ B) : HasRadialAngularBounds m N B s u :=
  fun j hj k hk r hr => (h j hj k hk r hr).trans
    (mul_le_mul_of_nonneg_right hAB (radialLogWeight_nonneg _ (zero_le_one.trans hr)))

theorem HasRadialAngularBounds.mono_exponent {m N : ℕ} {A s t : ℝ} {u : ℕ → ℝ → ℝ}
    (h : HasRadialAngularBounds m N A s u) (hA : 0 ≤ A) (hst : s ≤ t) : HasRadialAngularBounds m N A t u :=
  fun j hj k hk r hr => (h j hj k hk r hr).trans
    (mul_le_mul_of_nonneg_left (radialLogWeight_mono hr (sub_le_sub_right hst _)) hA)

/-- Source for a radial equation, including the angular Laplacian and the phase-amplitude coupling. -/
def angularForcing (f u v : ℝ → ℝ) (τ : ℝ) : ℝ → ℝ :=
  f + (fun r : ℝ => r ^ (-2 : ℝ)) * (-u + τ • v)

private theorem exists_angularForcing_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {f u v : ℝ → ℝ} {A s τ : ℝ}, 0 ≤ A → |τ| = 2 →
      ContDiffOn ℝ ∞ f (Ioi 0) → ContDiffOn ℝ ∞ u (Ioi 0) → ContDiffOn ℝ ∞ v (Ioi 0) →
      ∀ j ≤ n, ∀ r, 1 ≤ r → |iteratedDeriv j f r| ≤ A * radialLogWeight (s - 2 - j) r →
        (∀ i ≤ j, |iteratedDeriv i u r| ≤ A * radialLogWeight (s - i) r) →
        (∀ i ≤ j, |iteratedDeriv i v r| ≤ A * radialLogWeight (s - i) r) →
        |iteratedDeriv j (angularForcing f u v τ) r| ≤ C * A * radialLogWeight (s - 2 - j) r := by
  obtain ⟨B, hB, hweight⟩ := exists_rpow_radialOrder n (-2)
  let C := 1 + (1 + (2 : ℝ) ^ n) * B * 3
  refine ⟨C, le_add_of_nonneg_right (by positivity), fun {f u v A s τ} hA hτ hf hu hv j hj r hr hf' hu' hv' => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have hnb := Ioi_mem_nhds hr₀
  have hc : ContDiffAt ℝ j (fun r : ℝ => r ^ (-2 : ℝ)) r := Real.contDiffAt_rpow_const_of_ne hr₀.ne'
  have hu₀ : ContDiffAt ℝ j u r := (hu.contDiffAt hnb).of_le (by simp)
  have hv₀ : ContDiffAt ℝ j v r := (hv.contDiffAt hnb).of_le (by simp)
  have hv₁ : ContDiffAt ℝ j (τ • v) r := hv₀.const_smul τ
  have hprod := abs_radial_log_product_le (g := -u + τ • v) hr (show 0 ≤ 3 * A by positivity) hB hc (hu₀.neg.add hv₁)
    (fun i hi => hweight i (hi.trans hj) r hr) (t := s) (fun i hi => ?_)
  · unfold angularForcing
    rw [iteratedDeriv_add (f := f) (g := (fun r : ℝ => r ^ (-2 : ℝ)) * (-u + τ • v))
      ((hf.contDiffAt hnb).of_le (by simp)) (hc.mul (hu₀.neg.add hv₁))]
    have he : -2 + s - j = s - 2 - j := by ring
    rw [he] at hprod
    have hC : (1 + (2 : ℝ) ^ j) * B * (3 * A) ≤ (1 + (2 : ℝ) ^ n) * B * (3 * A) := by
      gcongr
      norm_num
    exact ((abs_add_le ..).trans (add_le_add hf' (hprod.trans (mul_le_mul_of_nonneg_right hC
      (radialLogWeight_nonneg _ hr₀.le))))).trans_eq (by unfold C; ring)
  · rw [iteratedDeriv_add (f := -u) (g := τ • v) (hu₀.neg.of_le (by exact_mod_cast hi)) (hv₁.of_le (by exact_mod_cast hi)),
      iteratedDeriv_neg]
    rw [show (τ • v) = (fun r => τ * v r) from rfl, iteratedDeriv_const_mul_field]
    have hc' : |τ * iteratedDeriv i v r| ≤ 2 * (A * radialLogWeight (s - i) r) := by
      rw [abs_mul, hτ]
      exact mul_le_mul_of_nonneg_left (hv' i hi) (by norm_num)
    exact ((abs_add_le ..).trans (add_le_add (by simpa only [abs_neg] using hu' i hi) hc')).trans_eq (by ring)

/-- Coupled radial derivatives preserve the phase and amplitude orders. -/
theorem exists_coupled_radial_angular_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (p b : ℝ) (hbp : p - 2 ≤ b) (hpb : b ≤ p) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} {u v f g : ℕ → ℝ → ℝ} {A : ℝ}, 0 ≤ A →
      (∀ k, ContDiffOn ℝ ∞ (u k) (Ioi 0)) → (∀ k, ContDiffOn ℝ ∞ (v k) (Ioi 0)) →
      (∀ k, ContDiffOn ℝ ∞ (f k) (Ioi 0)) → (∀ k, ContDiffOn ℝ ∞ (g k) (Ioi 0)) →
      (∀ k r, 0 < r → deriv (deriv (u k)) r + radialDrift w r * deriv (u k) r =
        angularForcing (f k) (u (k + 2)) (v (k + 1)) 2 r) →
      (∀ k r, 0 < r → radialMassive w (v k) r = angularForcing (g k) (v (k + 2)) (u (k + 1)) (-2) r) →
      HasRadialAngularBounds 0 N A p u → HasRadialAngularBounds 0 N A b v →
      HasRadialAngularBounds m N A (p - 2) f → HasRadialAngularBounds m N A b g →
      HasRadialAngularBounds m N (C * A) p u ∧ HasRadialAngularBounds m N (C * A) b v := by
  induction m with
  | zero => exact ⟨1, le_rfl, fun {_ _ _ _ _ _} _ _ _ _ _ _ _ hu hv _ _ => by simpa only [one_mul] using And.intro hu hv⟩
  | succ n ih =>
    obtain ⟨D, hD, hrec⟩ := ih
    obtain ⟨B, hB, hF⟩ := exists_angularForcing_bound (n + 1)
    obtain ⟨P, hP, hphase⟩ := exists_radial_phase_log_step hw p n
    obtain ⟨Q, hQ, hcrude⟩ := exists_radial_massive_log_crude_step hw b n
    obtain ⟨M, hM, hmassive⟩ := exists_radial_massive_log_step hw b n
    let E := B * D
    let F := max (P * E) (Q * E)
    let G := B * F
    let C := M * G
    have hDE : D ≤ E := le_mul_of_one_le_left (zero_le_one.trans hD) hB
    have hEF : E ≤ F := (le_mul_of_one_le_left (zero_le_one.trans (hD.trans hDE)) hP).trans (le_max_left ..)
    have hFG : F ≤ G := le_mul_of_one_le_left (zero_le_one.trans (hD.trans (hDE.trans hEF))) hB
    have hGC : G ≤ C := le_mul_of_one_le_left (zero_le_one.trans (hD.trans (hDE.trans (hEF.trans hFG)))) hM
    have hDC := hDE.trans (hEF.trans (hFG.trans hGC))
    refine ⟨C, hD.trans hDC, fun {N u v f g A} hA hu hv hf hg he₁ he₂ hbase₁ hbase₂ hsrc₁ hsrc₂ => ?_⟩
    obtain ⟨hu₀, hv₀⟩ := hrec hA hu hv hf hg he₁ he₂ hbase₁ hbase₂
      (hsrc₁.of_le (Nat.le_succ _)) (hsrc₂.of_le (Nat.le_succ _))
    have hDA : 0 ≤ D * A := by positivity
    have hAD : A ≤ D * A := le_mul_of_one_le_left hA hD
    have hlo {t s : ℝ} (hst : t ≤ s) {x r : ℝ} (hr : 1 ≤ r) (hx : x ≤ D * A * radialLogWeight t r) :
        x ≤ D * A * radialLogWeight s r := hx.trans (mul_le_mul_of_nonneg_left (radialLogWeight_mono hr hst) hDA)
    have hres₁ k (hk : k + 4 * n + 2 ≤ N) r (hr : 1 ≤ r) :
        |iteratedDeriv n (angularForcing (f k) (u (k + 2)) (v (k + 1)) 2) r| ≤ E * A * radialLogWeight (p - 2 - n) r := by
      have h := hF hDA (show |(2 : ℝ)| = 2 by norm_num) (hf k) (hu (k + 2)) (hv (k + 1)) n (Nat.le_succ _) r hr
        (hsrc₁.mono_factor hAD n (Nat.le_succ _) k (by omega) r hr)
        (fun i hi => hu₀ i hi (k + 2) (by omega) r hr)
        (fun i hi => hlo (sub_le_sub_right hpb _) hr (hv₀ i hi (k + 1) (by omega) r hr))
      exact h.trans_eq (by unfold E; ring)
    have hres₂ k (hk : k + 4 * n + 2 ≤ N) r (hr : 1 ≤ r) :
        |iteratedDeriv n (angularForcing (g k) (v (k + 2)) (u (k + 1)) (-2)) r| ≤ E * A * radialLogWeight (b - n) r := by
      have h := hF hDA (show |(-2 : ℝ)| = 2 by norm_num) (hg k) (hv (k + 2)) (hu (k + 1)) n (Nat.le_succ _) r hr
        (s := b + 2) (by simpa only [add_sub_cancel_right] using hsrc₂.mono_factor hAD n (Nat.le_succ _) k (by omega) r hr)
        (fun i hi => hlo (by linarith) hr (hv₀ i hi (k + 2) (by omega) r hr))
        (fun i hi => hlo (by linarith) hr (hu₀ i hi (k + 1) (by omega) r hr))
      rw [add_sub_cancel_right] at h
      exact h.trans_eq (by unfold E; ring)
    have hEA : 0 ≤ E * A := mul_nonneg (zero_le_one.trans (hD.trans hDE)) hA
    have hphase' k (hk : k + 4 * n + 2 ≤ N) r (hr : 1 ≤ r) :
        |iteratedDeriv (n + 1) (u k) r| ≤ F * A * radialLogWeight (p - (n + 1 : ℕ)) r := by
      exact (hphase hEA (hu k) (he₁ k) (fun i hi t ht => hu₀.mono_factor (mul_le_mul_of_nonneg_right hDE hA)
        i hi k (by omega) t ht) (hres₁ k hk) r hr).trans ((show _ = (P * E) * A * _ by ring).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hA)
            (radialLogWeight_nonneg _ (zero_le_one.trans hr))))
    have hcrude' k (hk : k + 4 * n + 2 ≤ N) r (hr : 1 ≤ r) :
        |iteratedDeriv (n + 1) (v k) r| ≤ F * A * radialLogWeight (b - n) r := by
      exact (hcrude hEA (hv k) (he₂ k) (fun i hi t ht => hv₀.mono_factor (mul_le_mul_of_nonneg_right hDE hA)
        i hi k (by omega) t ht) (hres₂ k hk) r hr).trans ((show _ = (Q * E) * A * _ by ring).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
            (radialLogWeight_nonneg _ (zero_le_one.trans hr))))
    have hFA : 0 ≤ F * A := mul_nonneg (zero_le_one.trans (hD.trans (hDE.trans hEF))) hA
    have hAF : A ≤ F * A := le_mul_of_one_le_left hA (hD.trans (hDE.trans hEF))
    have hDF : D * A ≤ F * A := mul_le_mul_of_nonneg_right (hDE.trans hEF) hA
    have hres₃ k (hk : k + 4 * (n + 1) ≤ N) r (hr : 1 ≤ r) :
        |iteratedDeriv (n + 1) (angularForcing (g k) (v (k + 2)) (u (k + 1)) (-2)) r| ≤ G * A * radialLogWeight (b - (n + 1 : ℕ)) r := by
      have h₁ i (hi : i ≤ n + 1) : |iteratedDeriv i (v (k + 2)) r| ≤ F * A * radialLogWeight (b + 2 - i) r := by
        by_cases hin : i ≤ n
        · exact (hv₀.mono_factor hDF i hin (k + 2) (by omega) r hr).trans
            (mul_le_mul_of_nonneg_left (radialLogWeight_mono hr (by linarith)) hFA)
        · have : i = n + 1 := by omega
          subst i
          exact (hcrude' (k + 2) (by omega) r hr).trans
            (mul_le_mul_of_nonneg_left (radialLogWeight_mono hr (by push_cast; linarith)) hFA)
      have h₂ i (hi : i ≤ n + 1) : |iteratedDeriv i (u (k + 1)) r| ≤ F * A * radialLogWeight (b + 2 - i) r := by
        by_cases hin : i ≤ n
        · exact (hu₀.mono_factor hDF i hin (k + 1) (by omega) r hr).trans
            (mul_le_mul_of_nonneg_left (radialLogWeight_mono hr (by linarith)) hFA)
        · have : i = n + 1 := by omega
          subst i
          exact (hphase' (k + 1) (by omega) r hr).trans
            (mul_le_mul_of_nonneg_left (radialLogWeight_mono hr (by linarith)) hFA)
      have h := hF hFA (show |(-2 : ℝ)| = 2 by norm_num) (hg k) (hv (k + 2)) (hu (k + 1)) (n + 1) le_rfl r hr
        (s := b + 2) (by simpa only [add_sub_cancel_right] using hsrc₂.mono_factor hAF (n + 1) le_rfl k hk r hr) h₁ h₂
      rw [add_sub_cancel_right] at h
      exact h.trans_eq (by unfold G; ring)
    have hmass' k (hk : k + 4 * (n + 1) ≤ N) r (hr : 1 ≤ r) :
        |iteratedDeriv (n + 1) (v k) r| ≤ C * A * radialLogWeight (b - (n + 1 : ℕ)) r := by
      have hGA := mul_nonneg (zero_le_one.trans (hD.trans (hDE.trans (hEF.trans hFG)))) hA
      have hDG := mul_le_mul_of_nonneg_right (hDE.trans (hEF.trans hFG)) hA
      have h := hmassive hGA (hv k) (he₂ k) (fun i hi t ht => hv₀.mono_factor hDG i hi k (by omega) t ht)
        (fun t ht => (hcrude' k (by omega) t ht).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hFG hA) (radialLogWeight_nonneg _ (zero_le_one.trans ht))))
        (hres₃ k hk) r hr
      exact h.trans_eq (by unfold C; ring)
    constructor <;> intro i hi k hk r hr
    · by_cases hin : i ≤ n
      · exact hu₀.mono_factor (mul_le_mul_of_nonneg_right hDC hA) i hin k hk r hr
      · have : i = n + 1 := by omega
        subst i
        exact (hphase' k (by omega) r hr).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hFG.trans hGC) hA) (radialLogWeight_nonneg _ (zero_le_one.trans hr)))
    · by_cases hin : i ≤ n
      · exact hv₀.mono_factor (mul_le_mul_of_nonneg_right hDC hA) i hin k hk r hr
      · have : i = n + 1 := by omega
        subst i
        exact hmass' k hk r hr

end GPFilament
