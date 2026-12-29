/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramJets
import GPFilament.Phase.Derivatives

/-! # The relation between tube jets and differentiated sections -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Sections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℝ → ℝ² → ℝ → E} {T : ℝ} {D : Set ℝ²}

def gramJetValue (F : ℝ → ℝ² → ℝ → E) (i : ℕ) (u : Fin i → ℝ²)
    (s : ℝ) (y : ℝ²) (t : ℝ) : E :=
  iteratedFDeriv ℝ i (fun z ↦ F s z t) y u

@[simp] theorem gramJetValue_zero (u : Fin 0 → ℝ²) (s : ℝ) (y : ℝ²) (t : ℝ) :
    gramJetValue F 0 u s y t = F s y t := by simp [gramJetValue]

@[simp] theorem gramJetValue_one (u : ℝ²) (s : ℝ) (y : ℝ²) (t : ℝ) :
    gramJetValue F 1 (fun _ ↦ u) s y t = fderiv ℝ (fun z ↦ F s z t) y u := by
  simp [gramJetValue, iteratedFDeriv_one_apply]

theorem gram_multilinear_smooth (hT : 0 < T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ i (fun z ↦ F p.1 z p.2) y)
      (univ ×ˢ Icc 0 T) := by
  let A (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.2),p.1.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  have hm : MapsTo A ((univ ×ˢ Icc 0 T) ×ˢ D) ((univ ×ˢ D) ×ˢ Icc 0 T) :=
    fun p hp ↦ ⟨⟨mem_univ _,hp.2⟩,hp.1.2⟩
  exact PhaseKernel.partial_iterated_smooth (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    hD hy (hF.comp hA.contDiffOn hm) i

theorem gram_hasDeriv_jet_s (hT : 0 < T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (i : ℕ) (u : Fin i → ℝ²) :
    HasDerivAt (fun a ↦ gramJetValue F i u a y t) (tubeJet T F i 1 0 s y t u) s := by
  let g (a : ℝ) := iteratedFDeriv ℝ i (fun z ↦ F a z t) y
  let L : (ℝ² [×i]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ u
  have hgOn : ContDiffOn ℝ ∞ g univ :=
    (gram_multilinear_smooth hT hD hy hF i).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun a _ ↦ ⟨mem_univ a, ht⟩)
  have hg := (contDiffOn_univ.mp hgOn).differentiable (by simp) s
  simpa only [tubeJet, iteratedDerivWithin_zero, iteratedDeriv_one, Function.comp_def, L, ContinuousMultilinearMap.apply_apply, gramJetValue] using
    (L.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt :
      HasDerivAt (fun a ↦ gramJetValue F i u a y t) (L (deriv g s)) s)

theorem gram_hasDeriv_jet_t (hT : 0 < T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (i : ℕ) (u : Fin i → ℝ²) :
    HasDerivWithinAt (fun a ↦ gramJetValue F i u s y a) (tubeJet T F i 0 1 s y t u) (Icc 0 T) t := by
  let g (a : ℝ) := iteratedFDeriv ℝ i (fun z ↦ F s z a) y
  let L : (ℝ² [×i]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ u
  have hgOn : ContDiffOn ℝ ∞ g (Icc 0 T) :=
    (gram_multilinear_smooth hT hD hy hF i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ ha ↦ ⟨mem_univ s,ha⟩)
  have hg := hgOn.differentiableOn (by simp) t ht
  simpa only [tubeJet, iteratedDerivWithin_one, iteratedDeriv_zero, Function.comp_def, L, ContinuousMultilinearMap.apply_apply, gramJetValue] using
    (L.hasFDerivAt.comp_hasDerivWithinAt t hg.hasDerivWithinAt :
      HasDerivWithinAt (fun a ↦ gramJetValue F i u s y a) (L (derivWithin g (Icc 0 T) t))
        (Icc 0 T) t)

theorem gram_jet_eval_le {i : ℕ} (u : Fin i → ℝ²) (hu : ∀ j, ‖u j‖ ≤ 1) (k q : ℕ)
    (s : ℝ) (y : ℝ²) (t : ℝ) :
    ‖tubeJet T F i k q s y t u‖ ≤ ‖tubeJet T F i k q s y t‖ := by
  refine ((tubeJet T F i k q s y t).le_opNorm u).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hu j))

end Sections

/-- The parameter varied in a first derivative of the Gram matrix. -/
inductive GramParameter
  | along
  | time

namespace GramParameter

/-- Fix the other parameter when differentiating along the filament or in time. -/
def sectionFn {E : Type*} (p : GramParameter) (F : ℝ → ℝ → E) (s t : ℝ) : ℝ → E :=
  match p with
  | .along => fun u ↦ F u t
  | .time => fun u ↦ F s u

/-- The parameter domain for differentiation. -/
def domain (p : GramParameter) (T : ℝ) : Set ℝ :=
  match p with
  | .along => univ
  | .time => Icc 0 T

/-- The parameter value of the section at the given point. -/
def point (p : GramParameter) (s t : ℝ) : ℝ :=
  match p with
  | .along => s
  | .time => t

theorem mem_domain (p : GramParameter) {T s t : ℝ} (ht : t ∈ Icc 0 T) :
    p.point s t ∈ p.domain T := by
  cases p
  · exact mem_univ _
  · exact ht

theorem uniqueDiff_domain (p : GramParameter) {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (p.domain T) := by
  cases p
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc hT

theorem convex_domain (p : GramParameter) (T : ℝ) : Convex ℝ (p.domain T) := by
  cases p
  · exact convex_univ
  · exact convex_Icc _ _

@[simp] theorem section_point {E : Type*} (p : GramParameter) (F : ℝ → ℝ → E) (s t : ℝ) :
    p.sectionFn F s t (p.point s t) = F s t := by cases p <;> rfl

theorem hasDeriv_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : GramParameter) {F : ℝ → ℝ² → ℝ → E} {T : ℝ} {D : Set ℝ²}
    (hT : 0 < T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (hF : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ²) × ℝ ↦ F a.1.1 a.1.2 a.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (i : ℕ) (u : Fin i → ℝ²) :
    ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ gramJetValue F i u a y b) s t)
      c (p.domain T) (p.point s t) ∧
      ‖c‖ ≤ max ‖tubeJet T F i 1 0 s y t u‖ ‖tubeJet T F i 0 1 s y t u‖ := by
  cases p
  · exact ⟨_, (gram_hasDeriv_jet_s hT hD hy hF ht s i u).hasDerivWithinAt, le_max_left _ _⟩
  · exact ⟨_, gram_hasDeriv_jet_t hT hD hy hF ht s i u, le_max_right _ _⟩

/-- Recover any unit normal component of a tube jet and its derivative along a section. -/
theorem normal_hasDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : GramParameter) {F : ℝ → ℝ² → ℝ → E} {T : ℝ} {D : Set ℝ²}
    (hT : 0 < T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (hF : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ²) × ℝ ↦ F a.1.1 a.1.2 a.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (u : ℝ²) (hu : ‖u‖ ≤ 1) {M : ℝ}
    (hM : ∀ k ≤ 1, ∀ q ≤ 1, ‖tubeJet T F 1 k q s y t‖ ≤ M) :
    ‖fderiv ℝ (fun z ↦ F s z t) y u‖ ≤ M ∧
      ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ fderiv ℝ (fun z ↦ F a z b) y u) s t)
        c (p.domain T) (p.point s t) ∧ ‖c‖ ≤ M := by
  have he (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) :
      ‖tubeJet T F 1 k q s y t (fun _ ↦ u)‖ ≤ M :=
    (gram_jet_eval_le (fun _ ↦ u) (fun _ ↦ hu) k q s y t).trans (hM k hk q hq)
  constructor
  · simpa only [tubeJet, iteratedDerivWithin_zero, iteratedDeriv_zero, iteratedFDeriv_one_apply]
      using he 0 0 (by decide) (by decide)
  · obtain ⟨c,hc,hcM⟩ := p.hasDeriv_jet hT hD hy hF ht s 1 (fun _ ↦ u)
    exact ⟨c, by simpa only [gramJetValue_one] using hc,
      hcM.trans (max_le (he 1 0 (by decide) (by decide)) (he 0 1 (by decide) (by decide)))⟩

/-- A zeroth normal jet is the value of the field and has the section derivatives of the field. -/
theorem value_hasDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : GramParameter) {F : ℝ → ℝ² → ℝ → E} {T : ℝ} {D : Set ℝ²}
    (hT : 0 < T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (hF : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ²) × ℝ ↦ F a.1.1 a.1.2 a.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) {M : ℝ}
    (hM : ∀ k ≤ 1, ∀ q ≤ 1, ‖tubeJet T F 0 k q s y t‖ ≤ M) :
    ‖F s y t‖ ≤ M ∧
      ∃ c, HasDerivWithinAt (p.sectionFn (fun a b ↦ F a y b) s t)
        c (p.domain T) (p.point s t) ∧ ‖c‖ ≤ M := by
  let u : Fin 0 → ℝ² := Fin.elim0
  have he (k q : ℕ) (hk : k ≤ 1) (hq : q ≤ 1) : ‖tubeJet T F 0 k q s y t u‖ ≤ M :=
    (gram_jet_eval_le u (fun j ↦ j.elim0) k q s y t).trans (hM k hk q hq)
  constructor
  · simpa only [tubeJet, iteratedDerivWithin_zero, iteratedDeriv_zero, iteratedFDeriv_zero_apply]
      using he 0 0 (by decide) (by decide)
  · obtain ⟨c,hc,hcM⟩ := p.hasDeriv_jet hT hD hy hF ht s 0 u
    exact ⟨c, by simpa only [gramJetValue_zero] using hc,
      hcM.trans (max_le (he 1 0 (by decide) (by decide)) (he 0 1 (by decide) (by decide)))⟩


end GramParameter


end GPFilament.LiftSize

end
