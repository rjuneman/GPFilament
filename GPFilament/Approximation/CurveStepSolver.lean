/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepLinear
import GPFilament.Approximation.MotionFamily

/-! # Applying the linear increment theorem to one fast-time forcing -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel

theorem solve_fast_increment {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ d > 0, ∀ n : ℕ, ∃ l : ℕ, ∀ N ≥ 0, ∃ C ≥ 0,
      ∀ {T' c δ 𝔠 B : ℝ} {u F : ℝ → ℝ → State},
      0 < c → c ≤ 1 → c*T' = T → 0 < δ → δ ≤ d → |𝔠| ≤ c₀ →
      JetBound 60 (Slab T) (uncurry u) r → JetBound l (Slab T) (uncurry u) N →
      PeriodicState L T u → JetBound l (Slab T') (uncurry F) B → PeriodicState L T' F →
      ∃ g : ℝ → ℝ → State,
        LinearIncrement L T δ 𝔠 𝔾 b u (fun s t ↦ F s (t/c)) g ∧
        JetBound n (Slab T') (uncurry fun s t ↦ g s (c*t)) (C*B) ∧
        JetBound n (Slab T') (uncurry fun s t ↦ derivWithin (g s) (Icc 0 T) (c*t)) (C*B) := by
  obtain ⟨r,hr,d,hd,H⟩ := curve_increment (P := Unit) hT h𝔾 hb
  refine ⟨r,hr,d,hd,?_⟩
  intro n
  obtain ⟨l,H⟩ := H n
  refine ⟨l,?_⟩
  intro N hN
  obtain ⟨C,H⟩ := H N
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro T' c δ 𝔠 B u F hc hc₁ he hδ hd' h𝔠 hu huN hp hF hFp
  let μ := c⁻¹
  have hμ : 1 ≤ μ := (one_le_inv₀ hc).mpr hc₁
  have hμT : μ*T = T' := by rw [← he]; dsimp [μ]; field_simp
  have hμc (t : ℝ) : t/μ = c*t := by dsimp [μ]; field_simp
  let K : Set Unit := univ
  let V := Icc (0:ℝ) T ×ˢ K
  let V' := Icc (0:ℝ) T' ×ˢ K
  have hT' := positive hc hT he
  have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hV' : UniqueDiffOn ℝ V' := (uniqueDiffOn_Icc hT').prod uniqueDiffOn_univ
  let uD (s : ℝ) (v : ℝ × Unit) := u s v.1
  let fD (s : ℝ) (v : ℝ × Unit) := F s (v.1/c)
  have huD : IsBoundedFamily l (fun _ ↦ N) V uD :=
    family_comp (fst ℝ ℝ Unit) (ContinuousLinearMap.norm_fst_le ..) (fun _ hx ↦ hx.1)
      (uniqueDiffOn_Icc hT) hV hN (family_of_jet huN)
  have hfD : IsBoundedFamily l (fun _ ↦ B) (Icc 0 (μ*T) ×ˢ K)
      (fun s v ↦ fD s (v.1/μ,v.2)) := by
    rw [hμT,show (fun s (v : ℝ × Unit) ↦ fD s (v.1/μ,v.2)) = (fun s v ↦ F s v.1) by
      funext s v; simp only [fD,hμc,mul_div_cancel_left₀ _ hc.ne']]
    exact family_comp (fst ℝ ℝ Unit) (ContinuousLinearMap.norm_fst_le ..) (fun _ hx ↦ hx.1)
      (uniqueDiffOn_Icc hT') hV' hF.nonneg (family_of_jet hF)
  have hpD : ∀ f ∈ ({uD,fD} : Set (ℝ → ℝ × Unit → State)), ∀ v ∈ V,
      Periodic (f · v) L ∧ ∀ s, (f s v).2 = (f 0 v).2 := by
    intro f hf v hv
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = uD ∨ f = fD)
      with rfl | rfl
    · exact hp _ hv.1
    · exact hFp _ (div_mem hc he hv.1)
  obtain ⟨G,hGs,hGP,hG₀,hGE,hGF,hGR⟩ := H hδ hd' h𝔠 hμ hF.nonneg
    (convex_univ : Convex ℝ K) uniqueDiffOn_univ hpD (fun _ _ ↦ family_of_jet hu) huD hfD
  let g (s t : ℝ) := G s (t,())
  have hgs : ContDiffOn ℝ ∞ (uncurry g) (Slab T) :=
    hGs.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hx ↦ ⟨hx.1,hx.2,mem_univ _⟩)
  have pull {v : ℝ → ℝ × Unit → State}
      (hv : IsBoundedFamily n (fun _ ↦ C*B) (Icc 0 (μ*T) ×ˢ K) v) :
      JetBound n (Slab T') (uncurry fun s t ↦ v s (t,())) (max C 0*B) := by
    rw [hμT] at hv
    have hcB : 0 ≤ max C 0*B := mul_nonneg (le_max_right _ _) hF.nonneg
    exact jet_of_family (f := fun s t ↦ v s (t,())) hcB
      (family_comp (K := V') (V := Icc 0 T') (inl ℝ ℝ Unit) (ContinuousLinearMap.norm_inl_le_one ..)
        (fun _ hx ↦ ⟨hx,mem_univ _⟩) hV' (uniqueDiffOn_Icc hT') hcB
        ⟨hv.smooth,fun i hi x hx ↦ (hv.bound i hi x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hF.nonneg)⟩)
  refine ⟨g,⟨⟨hgs,fun t ht ↦ hGP (t,()) ⟨ht,mem_univ _⟩⟩,
    fun s ↦ hG₀ s () (mem_univ _),fun t ht s ↦ hGE (t,()) ⟨ht,mem_univ _⟩ s⟩,?_,?_⟩
  · simpa only [g,hμc] using (pull hGF)
  · simpa only [g,hμc] using (pull hGR)

end GPFilament.CurveStep
