/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile
import GLSolvability.Proof.Profile.Monotone

/-! # The translation field in radial coordinates -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.QuadraticGround

/-- The first radial coefficient of the translation field. -/
def radial (w : ℝ → ℝ) (r : ℝ) : ℝ := w r / r

theorem radial_pos {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    0 < radial w r := div_pos (hw.pos hr) hr

theorem profileDeriv_pos {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    0 < deriv w r := hw.toGL.deriv_pos hr

theorem radial_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiffOn ℝ ∞ (radial w) (Ioi 0) :=
  hw.contDiffOn_infty.div contDiffOn_id fun _ hr => (mem_Ioi.mp hr).ne'

theorem profileDeriv_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiffOn ℝ ∞ (deriv w) (Ioi 0) := hw.contDiffOn_infty.deriv_of_isOpen isOpen_Ioi (by simp)

private theorem hasDerivAt_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radial w) ((deriv w r - radial w r) / r) r := by
  have hd := ((hw.contDiffOn.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by decide)).hasDerivAt
  refine (hd.fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
  unfold radial
  field_simp [hr.ne']

/-- The two equations for the positive mode-one ground state. -/
theorem equations {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    let a := radial w
    let b := deriv w
    (r * deriv (deriv a) r + deriv a r = (2 / r - r * (1 - w r ^ 2)) * a r - 2 / r * b r) ∧
    (r * deriv (deriv b) r + deriv b r =
      (2 / r - r * (1 - w r ^ 2) + 2 * r * w r ^ 2) * b r - 2 / r * a r) := by
  dsimp only
  have ha := hasDerivAt_radial hw hr
  have hb :=
    (((profileDeriv_smooth hw).contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have he : deriv (radial w) =ᶠ[𝓝 r] fun s => (deriv w s - radial w s) / s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (hasDerivAt_radial hw hs).deriv
  have ha₂ := ((hb.fun_sub ha).fun_div (hasDerivAt_id' r) hr.ne').deriv
  have hb₁ := hw.toGL.deriv_deriv_eq hr
  have hb₂ := hw.toGL.solvesProfileODE.deriv_deriv_deriv isOpen_Ioi subset_rfl (show r ∈ Ioi 0 from hr)
  constructor
  · rw [he.deriv_eq, ha₂, ha.deriv, hb₁]
    unfold radial
    field_simp [hr.ne']
    ring
  · rw [hb₂, hb₁]
    unfold radial
    field_simp [hr.ne']
    ring

private theorem contDiffAt_extension {f g : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffAt ℝ ∞ g 0) (he : EqOn f g (Ioo 0 d))
    {r : ℝ} (hr : 0 ≤ r) : ContDiffAt ℝ ∞ (fun s => if 0 < s then f s else g s) r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hd] with s hs
    by_cases hs₀ : 0 < s
    · simp [hs₀, he ⟨hs₀, hs⟩]
    · simp [hs₀]
  · refine (hf.contDiffAt (Ioi_mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact ite_eq_left (mem_Ioi.mp hs)

/-- Both ground state entries have positive smooth extensions through zero, from the origin expansion. -/
theorem exists_extensions {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ a b : ℝ → ℝ, EqOn a (radial w) (Ioi 0) ∧ EqOn b (deriv w) (Ioi 0) ∧
      ∀ r ∈ Ici 0, ContDiffAt ℝ ∞ a r ∧ ContDiffAt ℝ ∞ b r ∧ 0 < a r ∧ 0 < b r := by
  obtain ⟨c, hc, -, δ, hδ, g, hg, hg₀, -, -, hwg⟩ := hw.toGL.exists_origin_expansion
  let G := fun r : ℝ => g (r ^ 2)
  let W := fun r : ℝ => r * G r
  let a := fun r => if 0 < r then radial w r else G r
  let b := fun r => if 0 < r then deriv w r else deriv W r
  have hG₀ : G 0 = c := by simp [G, hg₀]
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hG : ContDiffOn ℝ ∞ G (Ioo (-Real.sqrt δ) (Real.sqrt δ)) := by
    refine hg.comp (contDiffOn_id.pow 2) fun r hr => ?_
    have hlt : |r| < Real.sqrt δ := abs_lt.mpr ⟨hr.1, hr.2⟩
    have hr₂ : r ^ 2 < δ := by
      have h := (Real.lt_sqrt (abs_nonneg r)).mp hlt
      simpa only [sq_abs] using h
    exact ⟨by linarith [sq_nonneg r], hr₂⟩
  have hW : ContDiffOn ℝ ∞ W (Ioo (-Real.sqrt δ) (Real.sqrt δ)) := contDiffOn_id.mul hG
  have hnb := Ioo_mem_nhds (neg_neg_of_pos hsq) hsq
  have hB : ContDiffAt ℝ ∞ (deriv W) 0 :=
    (hW.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt hnb
  have hB₀ : deriv W 0 = c := by
    have h := ((hasDerivAt_id' (0 : ℝ)).fun_mul
      ((hG.contDiffAt hnb).differentiableAt (by simp)).hasDerivAt).deriv
    simpa [W, hG₀] using h
  have hrep : EqOn w W (Ioo 0 (Real.sqrt δ)) :=
    fun r hr => hwg r (Ioo_subset_Ico_self hr)
  have he₁ : EqOn (radial w) G (Ioo 0 (Real.sqrt δ)) := by
    intro r hr
    simp only [radial, hrep hr, W]
    field_simp [hr.1.ne']
  have he₂ : EqOn (deriv w) (deriv W) (Ioo 0 (Real.sqrt δ)) := by
    intro r hr
    exact (hrep.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2)).deriv_eq
  refine ⟨a, b, fun _ hr => ite_eq_left (mem_Ioi.mp hr), fun _ hr => ite_eq_left (mem_Ioi.mp hr), fun r hr => ?_⟩
  refine ⟨contDiffAt_extension hsq (radial_smooth hw) (hG.contDiffAt hnb) he₁ hr,
    contDiffAt_extension hsq (profileDeriv_smooth hw) hB he₂ hr, ?_⟩
  rcases (mem_Ici.mp hr).eq_or_lt with h | h
  · subst r
    simp [a, b, hG₀, hB₀, hc]
  · simp [a, b, h, radial_pos hw h, profileDeriv_pos hw h]

end GPFilament.QuadraticGround
