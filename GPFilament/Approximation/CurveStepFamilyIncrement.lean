/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyRates
public import GPFilament.Approximation.MotionFamily
public import GPFilament.Approximation.CurveStepLinear
import GPFilament.Approximation.DefectIncrementBounds

/-! # The linear curve increment, with different forcings for each member -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_increment_slow {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ d > 0, ∃ l : ℕ → ℕ, ∀ N B : ℕ → ℝ, (∀ k, 0 ≤ B k) →
      ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ {V : Set P} {δ c μ A : ℝ} {n : ℕ} {u f : ℝ → ℝ × P → State},
        0 < δ → δ ≤ d → |c| ≤ c₀ → 1 ≤ μ → 0 ≤ A → Convex ℝ V → UniqueDiffOn ℝ V →
        (∀ h ∈ ({u,f} : Set (ℝ → ℝ × P → State)), ∀ v ∈ Icc 0 T ×ˢ V,
          Periodic (h · v) L ∧ ∀ s, (h s v).2 = (h 0 v).2) →
        (∀ p ∈ V, IsBoundedFamily 60 (fun _ ↦ r) (Icc 0 T) fun s t ↦ u s (t,p)) →
        (∀ k ≤ n, IsBoundedFamily (l k) N (Icc 0 T ×ˢ V) u) →
        (∀ k ≤ n, IsBoundedFamily (l k) (fun _ ↦ B k*A) (Icc 0 (μ*T) ×ˢ V)
          (fun s q ↦ f s (q.1/μ,q.2))) →
        ∃ g : ℝ → ℝ × P → State,
          ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ (Icc 0 T ×ˢ V)) ∧
          (∀ v ∈ Icc 0 T ×ˢ V, Periodic (g · v) L ∧ ∀ s, (g s v).2 = (g 0 v).2) ∧
          (∀ s, ∀ p ∈ V, g s (0,p) = 0) ∧
          (∀ v ∈ Icc 0 T ×ˢ V, ∀ s, derivWithin (fun t ↦ g s (t,v.2)) (Icc 0 T) v.1 =
            fderiv ℝ 𝔾 (chartJet L δ c (b v.1) (u · v))
              (directionJet L (g · v)) (s : AddCircle L) + f s v) ∧
          ∀ k ≤ n,
            IsBoundedFamily k (fun _ ↦ C k*A) (Icc 0 (μ*T) ×ˢ V) (fun s q ↦ g s (q.1/μ,q.2)) ∧
            IsBoundedFamily k (fun _ ↦ C k*A) (Icc 0 (μ*T) ×ˢ V)
              (fun s q ↦ derivWithin (fun t ↦ g s (t,q.2)) (Icc 0 T) (q.1/μ)) := by
  obtain ⟨r₁,hr₁,d₁,hd₁,hSolve⟩ := curve_increment (P := P) hT h𝔾 hb
  obtain ⟨r₂,hr₂,d₂,hd₂,hUnique⟩ := increment_unique hT h𝔾 hb hc₀
  choose l hSolve using hSolve
  let r := min r₁ r₂
  let d := min d₁ d₂
  refine ⟨r,lt_min hr₁ hr₂,d,lt_min hd₁ hd₂,l,?_⟩
  intro N B hB
  choose C hC using fun k ↦ hSolve k (orderBound N (l k))
  let C₁ (k : ℕ) := max (C k) 0 * B k
  refine ⟨C₁,fun k ↦ mul_nonneg (le_max_right _ _) (hB k),?_⟩
  intro V δ c μ A n u f hδ hd hc hμ hA hv hV hPer hLow hu hf
  have hr : 0 ≤ r := (lt_min hr₁ hr₂).le
  have hsmall (p : P) (hp : p ∈ V) :
      IsBoundedFamily 60 (fun _ ↦ r₁) (Icc 0 T) (fun s t ↦ u s (t,p)) :=
    finite_family_mono (hLow p hp) le_rfl (fun _ _ ↦ min_le_left _ _)
  have get (k : ℕ) (hk : k ≤ n) :=
    hC k hδ (hd.trans (min_le_left _ _)) hc hμ (mul_nonneg (hB k) hA) hv hV hPer hsmall
      (finite_family_mono (hu k hk) le_rfl fun j hj ↦ le_orderBound N hj) (hf k hk)
  obtain ⟨g,hg,hgP,hg₀,hgEq,_,_⟩ := get n le_rfl
  have hF : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)) := by
    have H := (hf n le_rfl).smooth.comp
      ((contDiff_fst.prodMk ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffOn :
        ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × P) ↦ (x.1,μ*x.2.1,x.2.2))
          (univ ×ˢ (Icc 0 T ×ˢ V)))
      (fun x hx ↦ ⟨hx.1,mul_mem (zero_lt_one.trans_le hμ) rfl hx.2.1,hx.2.2⟩)
    exact H.congr (fun x _ ↦ by
      change f x.1 x.2 = f x.1 (μ*x.2.1/μ,x.2.2)
      rw [mul_div_cancel_left₀ _ (zero_lt_one.trans_le hμ).ne',Prod.eta])
  let smoothSlice (h : ℝ → ℝ × P → State)
      (hs : ContDiffOn ℝ ∞ (uncurry h) (univ ×ˢ (Icc 0 T ×ˢ V)))
      {p : P} (hp : p ∈ V) : ContDiffOn ℝ ∞ (uncurry fun s t ↦ h s (t,p)) (Slab T) :=
    hs.comp ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn :
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ (x.1,x.2,p)) (Slab T))
      (fun x hx ↦ ⟨hx.1,hx.2,hp⟩)
  refine ⟨g,hg,hgP,hg₀,hgEq,?_⟩
  intro k hk
  obtain ⟨g',hg',hgP',hg₀',hgEq',hVal',hRate'⟩ := get k hk
  have same (p : P) (hp : p ∈ V) :
      EqOn (uncurry fun s t ↦ g s (t,p)) (uncurry fun s t ↦ g' s (t,p)) (Slab T) := by
    have hUs : JetBound 60 (Slab T) (uncurry fun s t ↦ u s (t,p)) r₂ :=
      (jet_of_family hr (hLow p hp)).mono (min_le_right _ _)
    have hUpr : PeriodicState L T (fun s t ↦ u s (t,p)) := fun t ht ↦ hPer u (by simp) _ ⟨ht,hp⟩
    have hFs : SmoothState L T (fun s t ↦ f s (t,p)) :=
      ⟨smoothSlice f hF hp,fun t ht ↦ hPer f (by simp) _ ⟨ht,hp⟩⟩
    have hG : LinearIncrement L T δ c 𝔾 b (fun s t ↦ u s (t,p)) (fun s t ↦ f s (t,p))
        (fun s t ↦ g s (t,p)) :=
      ⟨⟨smoothSlice g hg hp,fun t ht ↦ hgP _ ⟨ht,hp⟩⟩,fun s ↦ hg₀ s p hp,
        fun t ht s ↦ hgEq (t,p) ⟨ht,hp⟩ s⟩
    have hG' : LinearIncrement L T δ c 𝔾 b (fun s t ↦ u s (t,p)) (fun s t ↦ f s (t,p))
        (fun s t ↦ g' s (t,p)) :=
      ⟨⟨smoothSlice g' hg' hp,fun t ht ↦ hgP' _ ⟨ht,hp⟩⟩,fun s ↦ hg₀' s p hp,
        fun t ht s ↦ hgEq' (t,p) ⟨ht,hp⟩ s⟩
    exact hUnique hδ (hd.trans (min_le_right _ _)) hc hUs hUpr hFs hG hG'
  have hscale : C k*(B k*A) ≤ C₁ k*A := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB k)) hA
  refine ⟨family_congr (finite_family_mono hVal' le_rfl (fun _ _ ↦ hscale)) ?_,
    family_congr (finite_family_mono hRate' le_rfl (fun _ _ ↦ hscale)) ?_⟩
  · intro x hx
    exact same x.2.2 hx.2.2 (x := (x.1,x.2.1/μ)) ⟨mem_univ _,div_mem (zero_lt_one.trans_le hμ) rfl hx.2.1⟩
  · intro x hx
    have hEq : EqOn (fun t ↦ g x.1 (t,x.2.2)) (fun t ↦ g' x.1 (t,x.2.2)) (Icc 0 T) :=
      fun t ht ↦ same x.2.2 hx.2.2 (x := (x.1,t)) ⟨mem_univ _,ht⟩
    exact derivWithin_congr hEq (hEq (div_mem (zero_lt_one.trans_le hμ) rfl hx.2.1))

end GPFilament.CurveStep
