/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyUniform

/-! # Smooth compositions of bounded slab families -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.FarSourceFamily

open FarSource (Field Weighted Bounded)

/-- Uniform slab bounds for the parameter jets of a smooth scalar composition on a unit-bounded family. -/
theorem composition_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (m q : ℕ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C ≥ 0, ∀ {V : Set P} {T : ℝ} {f : P → Field}, IsOpen V → 0 < T →
      JetBound V T q (Bounded T m 1) f →
      JetBound V T q (Bounded T m C) (fun p x t ↦ g (f p x t)) := by
  induction q generalizing g with
  | zero =>
    let ι := Σ T : ℝ, Σ f : Field, PLift (0 < T ∧ Bounded T m 1 f)
    obtain ⟨C,hC,h⟩ := FarSource.uniform_comp (ι := ι) (T := fun i ↦ i.1) (f := fun i ↦ i.2.1)
      (fun i ↦ i.2.2.down.1) (d := fun _ ↦ 1) (fun i ↦ i.2.2.down.2) (fun _ ↦ le_rfl) hg
    refine ⟨C,hC,?_⟩
    intro V T f hV hT hf
    refine ⟨hg.comp_contDiffOn hf.1,?_⟩
    intro j hj p hp v hv
    have he : j = 0 := by omega
    subst j
    have hb := hf.2 0 le_rfl p hp v hv
    have hz (F : P → Field) : paramJet V F 0 v p = F p := by
      funext x t
      simp only [paramJet,iteratedFDerivWithin_zero_apply]
    rw [hz] at hb ⊢
    simpa only [Pi.one_apply,mul_one] using h ⟨_,_,⟨hT,hb⟩⟩
  | succ q ih =>
    obtain ⟨C,hC,h⟩ := ih hg
    obtain ⟨D,hD,hd⟩ := ih (hg.deriv' (n := ∞))
    let J := (2:ℝ)^q*((2:ℝ)^m*D*1)
    let A := max C J
    refine ⟨A,hC.trans (le_max_left _ _),?_⟩
    intro V T f hV hT hf
    refine ⟨hg.comp_contDiffOn hf.1,?_⟩
    intro j hj p hp v hv
    have hF := h hV hT (hf.restrict (Nat.le_succ q))
    by_cases hj' : j ≤ q
    · exact (hF.2 j hj' p hp v hv).mono le_rfl (le_max_left _ _) (fun _ ↦ zero_le_one)
    · have he : j = q+1 := by omega
      subst j
      have ha := hd hV hT (hf.restrict (Nat.le_succ q))
      have hb := hf.pdir hV hT (hv (Fin.last q)) (fun h e ↦ h.congr e)
      have hh := weighted_product hV hT (w := 1) (z := 1) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hD zero_le_one ha hb
      have h' : JetBound V T q (Bounded T m J) ((fun p x t ↦ deriv g (f p x t)) * pdir V f (v (Fin.last q))) := by
        simpa only [J,one_mul] using hh
      have h'' := h'.congr (fun h e ↦ h.congr e)
        (fun a ha x t ht ↦ pdir_comp hV hf.1 (fun y ↦ (hg.differentiable (by simp) y).hasDerivAt)
          ha (v (Fin.last q)) x ht)
      have hv' : ∀ i, ‖Fin.init v i‖ ≤ 1 := fun i ↦ hv i.castSucc
      exact ((h''.2 q le_rfl p hp (Fin.init v) hv').congr
        (fun x _ ht ↦ jet_pdir (f := fun p x t ↦ g (f p x t)) hV (hg.comp_contDiffOn hf.1) hp q v x ht)).mono
        le_rfl (le_max_right _ _) (fun _ ↦ zero_le_one)

theorem uniform_comp {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Domain ι P]
    {T : ι → ℝ} (hT : ∀ i, 0 < T i) {m : ℕ} {f : ι → P → Field}
    {d : ι → ℝ} (hf : ∀ i, JetBound (dom i) (T i) (ord ι P) (Bounded (T i) m (d i)) (f i))
    (hd : ∀ i, d i ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : UB T m 1 (fun i p x t ↦ g (f i p x t)) := by
  obtain ⟨C,hC,h⟩ := composition_bound (P := P) m (ord ι P) hg
  exact ⟨C,hC,fun i ↦ by
    simpa only [Pi.one_apply,mul_one] using h (Domain.isOpen i) (hT i)
      ((hf i).mono fun _ hb ↦ hb.mono le_rfl (hd i) (fun _ ↦ zero_le_one))⟩

end GPFilament.FarSourceFamily

end
