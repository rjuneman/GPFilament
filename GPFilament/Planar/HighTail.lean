/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Source
import GPFilament.Planar.HighModeComparison
import GPFilament.Planar.GreenWeights

/-! # Uniform estimates for the high angular modes -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

open HighMode

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem inner_weight (s : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    r ≤ (2 : ℝ) ^ |s - 1| * weight s r := by
  have h := rpow_max_one_le_add_one (s - 1) hr.le
  rw [max_eq_right hr₁, Real.one_rpow] at h
  unfold weight
  nlinarith [mul_le_mul_of_nonneg_left h hr.le]

private theorem outer_weight (s : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    r ^ s ≤ (2 : ℝ) ^ |s - 1| * weight s r := by
  have hr₀ := zero_lt_one.trans_le hr
  have h := rpow_max_one_le_add_one (s - 1) hr₀.le
  rw [max_eq_left hr] at h
  calc
    r ^ s = r * r ^ (s - 1) := by
      conv_lhs => rw [← sub_add_cancel s 1, Real.rpow_add_one hr₀.ne']
      ring
    _ ≤ _ := by unfold weight; nlinarith [mul_le_mul_of_nonneg_left h hr₀.le]

private def sourceFactor (ω p q : ℝ) : ℝ :=
  max 1 ω⁻¹ * max ((2 : ℝ) ^ |p - 1|) ((2 : ℝ) ^ |q - 1|)

private theorem source_rows {p q A ω : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f)
    (hω : 0 < ω) (hA : 0 ≤ A) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * |f r 0| ≤ sourceFactor ω p q * A * weight p r ∧
    r ^ 2 * |f r 1| ≤ sourceFactor ω p q * A * ((1 + ω * r ^ 2) * weight q r) := by
  let M := max 1 ω⁻¹
  let D := max ((2 : ℝ) ^ |p - 1|) ((2 : ℝ) ^ |q - 1|)
  have hM : 1 ≤ M := le_max_left _ _
  have hD₀ : 0 ≤ D := (Real.rpow_nonneg (by norm_num) _).trans (le_max_left _ _)
  have hc : D ≤ sourceFactor ω p q := le_mul_of_one_le_left hD₀ hM
  have hp : (2 : ℝ) ^ |p - 1| ≤ D := le_max_left _ _
  have hq : (2 : ℝ) ^ |q - 1| ≤ D := le_max_right _ _
  have hU := (weight_bounds p).pos r hr
  have hW := (weight_bounds q).pos r hr
  have hden : 0 ≤ ω * r ^ 2 := by positivity
  rcases le_total r 1 with h | h
  · have hb i : r ^ 2 * |f r i| ≤ A * r := by
      have hh := mul_le_mul_of_nonneg_left
        ((EuclideanSpace.abs_apply_le_norm (f r) i).trans (hf.inner r ⟨hr, h⟩)) (sq_nonneg r)
      exact hh.trans_eq (by field_simp [hr.ne'])
    refine ⟨(hb 0).trans ?_, (hb 1).trans ?_⟩
    · have h' := (inner_weight p hr h).trans (mul_le_mul_of_nonneg_right (hp.trans hc) hU.le)
      nlinarith [mul_le_mul_of_nonneg_left h' hA]
    · have h' := (inner_weight q hr h).trans (mul_le_mul_of_nonneg_right (hq.trans hc) hW.le)
      have hd : 1 ≤ 1 + ω * r ^ 2 := le_add_of_nonneg_right hden
      have hW' := le_mul_of_one_le_left hW.le hd
      have hC : 0 ≤ sourceFactor ω p q := hD₀.trans hc
      calc
        _ ≤ A * (sourceFactor ω p q * weight q r) := mul_le_mul_of_nonneg_left h' hA
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hW' (mul_nonneg hC hA)
          linarith
  · obtain ⟨hf₀, hf₁⟩ := hf.outer r h
    have hep : r ^ 2 * r ^ (p - 2) = r ^ p := by
      calc
        r ^ 2 * r ^ (p - 2) = r ^ ((2 : ℝ) + (p - 2)) := by
          rw [Real.rpow_add hr, Real.rpow_two]
        _ = _ := by ring_nf
    have h₀ := mul_le_mul_of_nonneg_left hf₀ (sq_nonneg r)
    have h₁ := mul_le_mul_of_nonneg_left hf₁ (sq_nonneg r)
    have hp' := (outer_weight p h).trans (mul_le_mul_of_nonneg_right (hp.trans hc) hU.le)
    have hq' := (outer_weight q h).trans (mul_le_mul_of_nonneg_right hq hW.le)
    have hm : r ^ 2 ≤ M * (1 + ω * r ^ 2) := by
      have hinv : ω⁻¹ ≤ M := le_max_right _ _
      calc
        _ = ω⁻¹ * (ω * r ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul]
        _ ≤ M * (ω * r ^ 2) := mul_le_mul_of_nonneg_right hinv hden
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hM)
    refine ⟨?_, ?_⟩
    · have he := congrArg (fun x => A * x) hep
      nlinarith [mul_le_mul_of_nonneg_left hp' hA]
    · calc
        _ ≤ r ^ 2 * (A * r ^ q) := h₁
        _ ≤ r ^ 2 * (A * (D * weight q r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' hA) (sq_nonneg r)
        _ ≤ (M * (1 + ω * r ^ 2)) * (A * (D * weight q r)) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by change _ = (M * D) * A * _; ring

private theorem damping_weight_le {ω k : ℝ} (hω : 0 < ω) (hk : 1 ≤ k)
    (p : ℝ) {r : ℝ} (hr : 0 < r) :
    (damping (ω / k) * weight p) r ≤ 2 * max 1 ω⁻¹ * (k * weight (p - 2) r) := by
  let M := max 1 ω⁻¹
  let D := 1 + (ω / k) * r ^ 2
  have hM : 1 ≤ M := le_max_left _ _
  have hkpos := zero_lt_one.trans_le hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hωM : 1 ≤ M * ω := by
    calc
      1 = ω⁻¹ * ω := (inv_mul_cancel₀ hω.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hω.le
  have hm : 1 + r ^ 2 ≤ M * k * D := by
    have he : M * k * D = M * k + (M * ω) * r ^ 2 := by
      unfold D
      field_simp [hkpos.ne']
    rw [he]
    exact add_le_add (one_le_mul_of_one_le_of_one_le hM hk)
      (le_mul_of_one_le_left (sq_nonneg _) hωM)
  have hpoly : (1 + r) ^ 2 ≤ (2 * M * k) * D := by nlinarith [sq_nonneg (r - 1)]
  have he : weight p r = weight (p - 2) r * (1 + r) ^ 2 := by
    unfold weight
    have h : p - 1 = (p - 2 - 1) + 2 := by ring
    rw [h, Real.rpow_add (by positivity : 0 < 1 + r), Real.rpow_two]
    ring
  change D⁻¹ * weight p r ≤ _
  rw [he]
  have hd := (div_le_iff₀ hD).mpr hpoly
  rw [div_eq_mul_inv] at hd
  have h := mul_le_mul_of_nonneg_right hd ((weight_bounds (p - 2)).pos r hr).le
  nlinarith

private theorem endpoint_bounds {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {f u u' : ℝ → ℝ²}
    (hu : IsRegularMode w k σ f u u') {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ a b, 0 < a ∧ a < r ∧ r < b ∧
      ‖u a‖ ≤ η * endWeight a ∧ ‖u b‖ ≤ η * endWeight b := by
  obtain ⟨M, hM⟩ := hu.origin.bound
  obtain ⟨B, hB⟩ := hu.infinity.bound
  have ha : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < r ∧ ‖u s‖ ≤ η * endWeight s := by
    have hd : 0 < min r (η / (|M| + 1)) := by positivity
    filter_upwards [hM, Ioo_mem_nhdsGT hd] with s hms hs
    have hs₀ : 0 < s := hs.1
    have hsmall := (le_div_iff₀ (show 0 < |M| + 1 by positivity)).mp
      (hs.2.le.trans (min_le_right _ _))
    have hMul : M * s ≤ η :=
      (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
        hs₀.le).trans (by linarith)
    rw [norm_inv, Real.norm_of_nonneg hs₀.le] at hms
    refine ⟨hs₀, hs.2.trans_le (min_le_left _ _), hms.trans ?_⟩
    have h' : M * s⁻¹ ≤ η * (s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hs₀ (sq_pos_of_pos hs₀)]
      nlinarith [mul_le_mul_of_nonneg_right hMul hs₀.le]
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    unfold endWeight
    norm_num
    positivity
  have hb : ∀ᶠ s in atTop, r < s ∧ ‖u s‖ ≤ η * endWeight s := by
    filter_upwards [hB, eventually_gt_atTop (max r (max 1 (B / η)))] with s hbs hs
    have hrs := (le_max_left r _).trans_lt hs
    have hs₀ := hr.trans hrs
    have hs₁ : 1 ≤ s := (le_max_left 1 _).trans ((le_max_right r _).trans hs.le)
    have hBη : B / η ≤ s := (le_max_right 1 _).trans ((le_max_right r _).trans hs.le)
    rw [Real.norm_of_nonneg hs₀.le] at hbs
    refine ⟨hrs, hbs.trans ?_⟩
    have hs₂ : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs₁ (by decide)
    have he : s ^ 4 ≤ endWeight s := by
      unfold endWeight
      norm_num
      exact sq_nonneg s
    calc
      _ ≤ (s * η) * s := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hBη) hs₀.le
      _ = η * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs₂.trans he) hη.le
  obtain ⟨a, ha₀, har, haV⟩ := ha.exists
  obtain ⟨b, hrb, hbV⟩ := hb.exists
  exact ⟨a, b, ha₀, har, hrb, haV, hbV⟩

private theorem compare_to_barrier {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ}
    (hk : 8 ≤ (k : ℝ)) {p q σ A : ℝ} (hσ : σ ^ 2 = 1) {f u u' : ℝ → ℝ²}
    (hf : IsModeSource p q A f) (hu : IsRegularMode w k σ f u u')
    (hmain : ∀ s > 0,
      row w k (barrier (w 1 ^ 2 / k) p q) 0 s ≤ -(k : ℝ) ^ 2 / 2 * weight p s ∧
      row w k (barrier (w 1 ^ 2 / k) p q) 1 s ≤ -(1 + w 1 ^ 2 * s ^ 2) * weight q s ∧
      ∀ i, row w k (fun _ => endWeight) i s ≤ 0)
    (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    |u r i| ≤ sourceFactor (w 1 ^ 2) p q * A * barrier (w 1 ^ 2 / k) p q i r := by
  let ω := w 1 ^ 2
  let C := sourceFactor ω p q
  let P := barrier (ω / (k : ℝ)) p q
  let z : Fin 2 → ℝ → ℝ := fun j s => sign σ j * u s j
  have hω : 0 < ω := sq_pos_of_pos (hw.pos zero_lt_one)
  have hA : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  have hC : 0 ≤ C := by unfold C sourceFactor; positivity
  have ha : 0 ≤ ω / (k : ℝ) := div_nonneg hω.le (by linarith)
  have hP := barrier_smooth ha p q
  have hz j : Smooth (z j) := ContDiffOn.const_smul (sign σ j) (component_smooth hw hf hu j)
  have hscale : 1 ≤ (k : ℝ) ^ 2 / 2 := by nlinarith
  have hVmain j s (hs : 0 < s) : (C * A) * row w k P j s ≤ -(s ^ 2 * |f s j|) := by
    obtain ⟨h₀, h₁, _⟩ := hmain s hs
    obtain ⟨hF₀, hF₁⟩ := source_rows hf hω hA hs
    fin_cases j
    · have h := mul_le_mul_of_nonneg_left h₀ (mul_nonneg hC hA)
      have hscale' := mul_le_mul_of_nonneg_right hscale ((weight_bounds p).pos s hs).le
      have h' := mul_le_mul_of_nonneg_left hscale' (mul_nonneg hC hA)
      change s ^ 2 * |f s 0| ≤ C * A * weight p s at hF₀
      change C * A * row w k P 0 s ≤ -(s ^ 2 * |f s 0|)
      change row w k P 0 s ≤ -(k : ℝ) ^ 2 / 2 * weight p s at h₀
      change C * A * row w k P 0 s ≤ _ at h
      linarith
    · have h := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC hA)
      change s ^ 2 * |f s 1| ≤ C * A * ((1 + ω * s ^ 2) * weight q s) at hF₁
      change C * A * row w k P 1 s ≤ -(s ^ 2 * |f s 1|)
      change C * A * row w k P 1 s ≤ C * A * (-(1 + ω * s ^ 2) * weight q s) at h
      linarith
  have hcomp (η : ℝ) (hη : 0 < η) : |u r i| ≤ C * A * P i r + η * endWeight r := by
    let V : Fin 2 → ℝ → ℝ := (fun j s => (C * A) * P j s) + (fun _ s => η * endWeight s)
    have hV₁ j : Smooth (fun s => (C * A) * P j s) := ContDiffOn.const_smul (C * A) (hP j)
    have hV₂ : Smooth (fun s => η * endWeight s) := ContDiffOn.const_smul η endWeight_smooth
    have hV j : Smooth (V j) := ContDiffOn.add (hV₁ j) hV₂
    have hVL j s (hs : 0 < s) : row w k V j s ≤ -(s ^ 2 * |f s j|) := by
      dsimp only [V]
      rw [row_add hV₁ (fun _ => hV₂) j hs, row_const_mul (C * A) hP j hs,
        row_const_mul η (fun _ => endWeight_smooth) j hs]
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hη.le ((hmain s hs).2.2 j))).trans (hVmain j s hs)
    obtain ⟨a, b, ha₀, har, hrb, haV, hbV⟩ := endpoint_bounds hu hr hη
    have hbound (t : ℝ) (ht : |t| = 1) (j : Fin 2) (s : ℝ) (hs : 0 < s)
        (hsV : ‖u s‖ ≤ η * endWeight s) : t * z j s ≤ V j s := by
      have hval : |t * z j s| = |u s j| := by
        change |t * (sign σ j * u s j)| = _
        rw [abs_mul, ht, abs_mul, abs_sign hσ, one_mul, one_mul]
      calc
        _ ≤ |t * z j s| := le_abs_self _
        _ ≤ ‖u s‖ := hval ▸ EuclideanSpace.abs_apply_le_norm (u s) j
        _ ≤ η * endWeight s := hsV
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC hA) ((barrier_pos ha p q j hs).le))
    have hcmp (t : ℝ) (ht : |t| = 1) : t * z i r ≤ V i r := by
      refine compare (w := w) (u := fun j s => t * z j s) (by linarith : 2 < (k : ℝ))
        (fun j => ContDiffOn.const_smul t (hz j)) hV ha₀ ?_
        (fun j => hbound t ht j a ha₀ haV) (fun j => hbound t ht j b (hr.trans hrb) hbV)
        i ⟨har.le, hrb.le⟩
      intro j s hs
      have hs₀ := ha₀.trans hs.1
      rw [row_const_mul t hz j hs₀, show z = (fun j s => sign σ j * u s j) from rfl,
        row_of_solution hw hf hu hσ j hs₀]
      refine (hVL j s hs₀).trans ?_
      have he : |t * (s ^ 2 * (sign σ j * f s j))| = s ^ 2 * |f s j| := by
        rw [abs_mul, ht, abs_mul, abs_of_nonneg (sq_nonneg s), abs_mul, abs_sign hσ, one_mul, one_mul]
      exact he ▸ neg_abs_le _
    have h : |z i r| ≤ V i r := abs_le.mpr ⟨neg_le.mp (by simpa using hcmp (-1) (by norm_num)),
      by simpa using hcmp 1 (by norm_num)⟩
    simpa [z, V, abs_mul, abs_sign hσ, Pi.add_apply] using h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η := ε / (endWeight r + 1)
  have hE := (endWeight_pos hr).le
  have hη : 0 < η := by unfold η; positivity
  have hle : η * endWeight r ≤ ε := by
    unfold η
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact (hcomp η hη).trans (add_le_add_right hle _)

/-- M4: for all large angular modes the estimate holds with one constant, with one factor of the mode number in the amplitude. -/
theorem uniform_high_tail {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hq : q ≤ p) :
    ∃ (K : ℕ) (C : ℝ), ∀ k : ℕ, K ≤ k → ∀ σ : ℝ, σ ^ 2 = 1 →
      ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f → IsRegularMode w k σ f u u' →
      ∀ r, 0 < r → |u r 0| ≤ C * A * (r * (1 + r) ^ (p - 1)) ∧
        |u r 1| ≤ C * A * (k * (r * (1 + r) ^ (p - 3)) + r * (1 + r) ^ (q - 1)) := by
  obtain ⟨K, hK⟩ := exists_barrier_rows hw hq
  let ω := w 1 ^ 2
  let C := sourceFactor ω p q
  let D := 2 * max 1 ω⁻¹
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_left (1 : ℝ) ω⁻¹]
  have hω : 0 < ω := sq_pos_of_pos (hw.pos zero_lt_one)
  have hC : 0 ≤ C := by unfold C sourceFactor; positivity
  refine ⟨K, D * C, fun k hk σ hσ f u u' A hf hu r hr => ?_⟩
  obtain ⟨hk₈, hrows⟩ := hK k hk
  have hk₁ : 1 ≤ (k : ℝ) := by linarith
  have hA : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  have h₀ := compare_to_barrier hw hk₈ hσ hf hu hrows 0 hr
  have h₁ := compare_to_barrier hw hk₈ hσ hf hu hrows 1 hr
  change |u r 0| ≤ C * A * weight p r at h₀
  change |u r 1| ≤ C * A * ((damping (ω / (k : ℝ)) * weight p) r + weight q r) at h₁
  refine ⟨h₀.trans ?_, h₁.trans ?_⟩
  · change C * A * weight p r ≤ D * C * A * weight p r
    have := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hC hA) ((weight_bounds p).pos r hr).le) hD
    linarith
  · have hd := damping_weight_le hω hk₁ p hr
    change (damping (ω / (k : ℝ)) * weight p) r ≤ D * (k * weight (p - 2) r) at hd
    have h := add_le_add hd (le_mul_of_one_le_left ((weight_bounds q).pos r hr).le hD)
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hC hA)).trans_eq ?_
    simp only [weight, show p - 2 - 1 = p - 3 by ring]
    ring

end GPFilament
