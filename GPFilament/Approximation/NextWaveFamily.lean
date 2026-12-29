/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.NextWaveFamilyTransfer

/-! # The next outer wave for a smooth family of sources -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GPFilament

open NextWaveFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

section ScalarJets

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {p : P}
  {j : ℕ} (v : Fin j → P) (hV : UniqueDiffOn ℝ V) (hp : p ∈ V)

include hV hp

private theorem scalarJet_add {g h : P → ℝ} (hg : ContDiffOn ℝ ∞ g V) (hh : ContDiffOn ℝ ∞ h V) :
    iteratedFDerivWithin ℝ j (fun q ↦ g q + h q) V p v =
      iteratedFDerivWithin ℝ j g V p v + iteratedFDerivWithin ℝ j h V p v := by
  change iteratedFDerivWithin ℝ j (g+h) V p v = _
  rw [iteratedFDerivWithin_add_apply ((hg p hp).of_le (by simp)) ((hh p hp).of_le (by simp)) hV hp]
  rfl

private theorem scalarJet_const_mul {g : P → ℝ} (hg : ContDiffOn ℝ ∞ g V) (c : ℝ) :
    iteratedFDerivWithin ℝ j (fun q ↦ c * g q) V p v = c * iteratedFDerivWithin ℝ j g V p v := by
  change iteratedFDerivWithin ℝ j (c • g) V p v = _
  rw [iteratedFDerivWithin_const_smul_apply ((hg p hp).of_le (by simp)) hV hp]
  rfl

private theorem scalarJet_mul_const {g : P → ℝ} (hg : ContDiffOn ℝ ∞ g V) (c : ℝ) :
    iteratedFDerivWithin ℝ j (fun q ↦ g q * c) V p v = iteratedFDerivWithin ℝ j g V p v * c := by
  simpa only [mul_comm _ c] using scalarJet_const_mul v hV hp hg c

private theorem scalarJet_sum {ι : Type*} (I : Finset ι) {g : ι → P → ℝ}
    (hg : ∀ i ∈ I, ContDiffOn ℝ ∞ (g i) V) :
    iteratedFDerivWithin ℝ j (fun q ↦ ∑ i ∈ I, g i q) V p v =
      ∑ i ∈ I, iteratedFDerivWithin ℝ j (g i) V p v := by
  rw [iteratedFDerivWithin_fun_sum_apply hV hp (fun i hi ↦ ((hg i hi) p hp).of_le (by simp))]
  exact sum_apply _ _ _

end ScalarJets

section Sources

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set P} {T : ℝ} {χ F F₁ F₂ H H' : P → ℝ³ → ℝ → ℝ} {c : Fin 3 → P → ℝ → ℝ}

private theorem coefficientFamily_smooth (hc : ∀ i, ContDiffOn ℝ ∞ (uncurry (c i)) (V ×ˢ Icc 0 T))
    (i : Fin 3) : IsSmoothSlabFamily V T (fun p (_ : ℝ³) t ↦ c i p t) :=
  (hc i).comp (f := fun z : P × ℝ³ × ℝ ↦ (z.1,z.2.2)) (by fun_prop) (fun _ hz ↦ ⟨hz.1,hz.2.2⟩)

private theorem coefficientJet_smooth (hV : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hc : ∀ i, ContDiffOn ℝ ∞ (uncurry (c i)) (V ×ˢ Icc 0 T))
    (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun t ↦ iteratedFDerivWithin ℝ j (fun q ↦ c i q t) V p v) (Icc 0 T) := by
  have h := ((coefficientFamily_smooth hc i).paramJet hV hT j v).slice hp
  exact h.comp (f := fun t : ℝ ↦ ((0 : ℝ³),t))
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)

private theorem split_parameter (hV : IsOpen V) (hχ : IsSmoothSlabFamily V T χ)
    (h₁ : IsSmoothSlabFamily V T F₁) (h₂ : IsSmoothSlabFamily V T F₂)
    (hc : ∀ i, ContDiffOn ℝ ∞ (uncurry (c i)) (V ×ˢ Icc 0 T)) (d : Fin 3 → ℝ³ → ℝ)
    (hs : ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, χ p x t ≠ 1 →
      F p x t = F₁ p x t + (∑ i, c i p t * d i x) + F₂ p x t ∧ H p x t = H' p x t)
    (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (hχp : χ p x t ≠ 1) :
    paramJet V F j v p x t = paramJet V F₁ j v p x t +
        (∑ i, iteratedFDerivWithin ℝ j (fun q ↦ c i q t) V p v * d i x) + paramJet V F₂ j v p x t ∧
      paramJet V H j v p x t = paramJet V H' j v p x t := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hχc := (hχ.parameter x ht p hp).continuousWithinAt
  have hχevent := hχc.eventually (eventually_ne_nhds hχp)
  let g (q : P) := F₁ q x t + (∑ i, c i q t * d i x) + F₂ q x t
  have he : (fun q ↦ F q x t) =ᶠ[𝓝[V] p] g := by
    filter_upwards [self_mem_nhdsWithin,hχevent] with q hq hχq
    exact (hs q hq x t ht hχq).1
  have hh : (fun q ↦ H q x t) =ᶠ[𝓝[V] p] fun q ↦ H' q x t := by
    filter_upwards [self_mem_nhdsWithin,hχevent] with q hq hχq
    exact (hs q hq x t ht hχq).2
  have hc' (i : Fin 3) : ContDiffOn ℝ ∞ (fun q ↦ c i q t) V :=
    (coefficientFamily_smooth hc i).parameter x ht
  have hsum : ContDiffOn ℝ ∞ (fun q ↦ ∑ i, c i q t*d i x) V :=
    ContDiffOn.sum fun i _ ↦ (hc' i).mul contDiffOn_const
  unfold paramJet
  constructor
  · rw [he.iteratedFDerivWithin_eq (hs p hp x t ht hχp).1 j]
    unfold g
    rw [scalarJet_add v hu hp ((h₁.parameter x ht).add hsum) (h₂.parameter x ht),
      scalarJet_add v hu hp (h₁.parameter x ht) hsum,
      scalarJet_sum v hu hp Finset.univ (fun i _ ↦ (hc' i).mul contDiffOn_const)]
    simp only [scalarJet_mul_const v hu hp (hc' _)]
  · rw [hh.iteratedFDerivWithin_eq (hs p hp x t ht hχp).2 j]

private theorem amplitude_parameter {a : P → ℝ³ → ℝ → ℝ} (ha : IsSmoothSlabFamily V T a)
    (hH : IsSmoothSlabFamily V T H) (hV : IsOpen V) (hT : 0 < T) (c : ℝ)
    (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (fun p x t ↦ (H p x t + c * slabRate T (a p) x t) / 2) j v p x t =
      (paramJet V H j v p x t + c * slabRate T (paramJet V a j v p) x t) / 2 := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hrate := (ha.slabRate hu hT).parameter x ht
  have hh := hH.parameter x ht
  have hs : ContDiffOn ℝ ∞ (fun q ↦ H q x t+c*slabRate T (a q) x t) V :=
    hh.add (contDiffOn_const.mul hrate)
  rw [show (fun p x t ↦ (H p x t + c * slabRate T (a p) x t) / 2) =
    (fun p x t ↦ (H p x t + c * slabRate T (a p) x t) * (2:ℝ)⁻¹) from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ div_eq_mul_inv _ _]
  unfold paramJet
  rw [scalarJet_mul_const v hu hp hs,scalarJet_add v hu hp hh (contDiffOn_const.mul hrate),
    scalarJet_const_mul v hu hp hrate, ← div_eq_mul_inv]
  change (paramJet V H j v p x t+c*paramJet V (fun p ↦ slabRate T (a p)) j v p x t)/2 = _
  rw [paramJet_slabRate ha hV hT j v hp x ht]
  rfl

end Sources

/-- A11, the wave (W3–W8 and Lemma 6.4 with a parameter): `next_wave` for a family of sources. The cutoff `χ` may move with the parameter. The derivatives of the source in the parameter have the bounds that
`next_wave` asks of one source; then the derivatives of the wave have the bounds that it gives, with constants that depend neither on the family nor on the order `q`. -/
theorem next_wave_family {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (ϱ : ℝ) (m : ℕ) : ∃ (m' n : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {q : ℕ} {ε T G A h h' : ℝ} {χ F F₁ F₂ H H' : P → ℝ³ → ℝ → ℝ} {c : Fin 3 → P → ℝ → ℝ}, IsOpen V → Convex ℝ V →
      0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G → 0 ≤ A → 0 ≤ h → 0 ≤ h' →
      (∀ f ∈ ({χ, F, F₁, F₂, H, H'} : Set (P → ℝ³ → ℝ → ℝ)), IsSmoothSlabFamily V T f) → (∀ i, ContDiffOn ℝ ∞ (uncurry (c i)) (V ×ˢ Icc 0 T)) →
      (∀ p ∈ V, HasSlabBound T m' G (χ p) ∧ ∀ x, ∀ t ∈ Icc 0 T, (x, t) ∈ tsupport (uncurry (χ p)) → ‖x‖ ≤ ϱ) →
      (∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) → ∀ k ≤ m', ∀ x, ∀ t ∈ Icc 0 T, (x, t) ∈ tsupport (uncurry (χ p)) →
        ‖iteratedFDerivWithin ℝ k (uncurry (paramJet V F j v p)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * A ∧ ‖iteratedFDerivWithin ℝ k (uncurry (paramJet V H j v p)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ h ∧
        ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T (paramJet V H j v p))) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ h') →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, χ p x t ≠ 1 → F p x t = F₁ p x t + (∑ i, c i p t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single i 1)) + F₂ p x t ∧ H p x t = H' p x t) →
      OnJets V q F₁ (HasCubicDecay T m' (ε * A)) → OnJets V q F₂ (HasSobolevBound T m' (ε ^ 2 * A)) →
      (∀ i, ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) → ∀ k ≤ m', ∀ t ∈ Icc 0 T, |iteratedDerivWithin k (fun t ↦ iteratedFDerivWithin ℝ j (fun q ↦ c i q t) V p v) (Icc 0 T) t| ≤ ε * A) →
      OnJets V q H' (fun f ↦ HasSlabBound T m' h f ∧ HasSobolevBound T m' h f ∧ HasSlabBound T m' h' (slabRate T f) ∧ HasSobolevBound T m' h' (slabRate T f)) →
        let a : P → ℝ³ → ℝ → ℝ := fun p ↦ kirchhoff (F p)
        let b : P → ℝ³ → ℝ → ℝ := fun p x t ↦ (H p x t + √2 * ε * slabRate T (a p) x t) / 2
        IsSmoothSlabFamily V T a ∧ IsSmoothSlabFamily V T b ∧
          IsOuterWaveFamily V q ε T m (C * G ^ n * (√ε * A)) (C * G ^ n * (h + ε * (√ε * A))) (C * G ^ n * (h' + ε * (√ε * A))) F H a b := by
  obtain ⟨m',n,C,hWave⟩ := next_wave hη hs ϱ m
  refine ⟨m',n,C,?_⟩
  intro P _ _ V q ε T G A h h' χ F F₁ F₂ H H' c hV hVc hε hε₁ hT hG hεG hlog hA hh hh' hsm hc hχ hnear hsplit hF₁ hF₂ hcoeff hH' a b
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hχsm := hsm χ (by simp)
  have hFsm := hsm F (by simp)
  have hF₁sm := hsm F₁ (by simp)
  have hF₂sm := hsm F₂ (by simp)
  have hHsm := hsm H (by simp)
  have hH'sm := hsm H' (by simp)
  have ha : IsSmoothSlabFamily V T a := (kirchhoff_family hVc hu hT hFsm).1
  have hb : IsSmoothSlabFamily V T b :=
    (hHsm.add (contDiffOn_const.mul (ha.slabRate hu hT))).div_const 2
  refine ⟨ha,hb,?_⟩
  intro j hj p hp v hv
  let Fj := paramJet V F j v p
  let F₁j := paramJet V F₁ j v p
  let F₂j := paramJet V F₂ j v p
  let Hj := paramJet V H j v p
  let H'j := paramJet V H' j v p
  let cj (i : Fin 3) (t : ℝ) := iteratedFDerivWithin ℝ j (fun q ↦ c i q t) V p v
  have hSmooth (f : P → ℝ³ → ℝ → ℝ) (hf : IsSmoothSlabFamily V T f) :
      ContDiffOn ℝ ∞ (uncurry (paramJet V f j v p)) (slab T) := (hf.paramJet hu hT j v).slice hp
  have hsm' (f : ℝ³ → ℝ → ℝ) (hf : f ∈ ({χ p,Fj,F₁j,F₂j,Hj,H'j} : Set (ℝ³ → ℝ → ℝ))) :
      ContDiffOn ℝ ∞ (uncurry f) (slab T) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hχsm.slice hp
    · exact hSmooth F hFsm
    · exact hSmooth F₁ hF₁sm
    · exact hSmooth F₂ hF₂sm
    · exact hSmooth H hHsm
    · exact hSmooth H' hH'sm
  have hsplit' := split_parameter hV hχsm hF₁sm hF₂sm hc
    (fun i x ↦ fderiv ℝ (newtonPotential η) x (EuclideanSpace.single i 1)) hsplit j v hp
  obtain ⟨hbs,hbs',hbr,hbr'⟩ := hH' j hj p hp v hv
  obtain ⟨has,hbas,hinit,hw,hvalue,hgradient,hra,hra',hba,hba',hbra,hbra'⟩ :=
    hWave (χ := χ p) (F := Fj) (F₁ := F₁j) (F₂ := F₂j) (H := Hj) (H' := H'j) (c := cj)
      hε hε₁ hT hG hεG hlog hA hh hh' hsm' (coefficientJet_smooth hu hT hc j v hp)
      (hχ p hp).1 (hχ p hp).2 (hnear j hj p hp v hv) hsplit'
      (hF₁ j hj p hp v hv) (fun i ↦ hcoeff i j hj p hp v hv) (hF₂ j hj p hp v hv) hbs hbs' hbr hbr'
  let aj := kirchhoff Fj
  let bj (x : ℝ³) (t : ℝ) := (Hj x t + √2*ε*slabRate T aj x t)/2
  have hwj : IsOuterWave ε T m (C * G ^ n * (√ε * A)) (C * G ^ n * (h + ε * (√ε * A)))
      (C * G ^ n * (h' + ε * (√ε * A))) Fj Hj aj bj :=
    ⟨⟨has,hbas⟩,hinit,hw,fun _ _ _ ↦ rfl,hvalue,hgradient,⟨hra,hra'⟩,⟨hba,hba'⟩,⟨hbra,hbra'⟩⟩
  have hae (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : aj x t = paramJet V a j v p x t :=
    (kirchhoff_paramJet hVc hu hT hFsm j v hp x ht).symm
  refine outerWave_congr hT hwj hae ?_
  intro x t ht
  have he := amplitude_parameter ha hHsm hV hT (√2*ε) j v hp x ht
  change paramJet V b j v p x t = _ at he
  rw [he,← rate_congr hae x t ht]

end GPFilament

end
