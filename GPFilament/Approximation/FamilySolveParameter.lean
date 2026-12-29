/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilySolveData

/-! # Rescaling a data family along a real parameter -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve

open PhaseKernel ModulationTime

variable {E Q P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem jet_isometry {V : Set P} {W : Set Q} {f : Q → E} {n : ℕ} {B : ℝ}
    (A : P →ₗᵢ[ℝ] Q) (hV : UniqueDiffOn ℝ V) (hW : UniqueDiffOn ℝ W)
    (hA : MapsTo A V W) (hf : JetBound n W f B) : JetBound n V (f ∘ A) B :=
  hf.affine A.toContinuousLinearMap.toContinuousAffineMap hW hV hA
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖A x‖ ≤ 1 * ‖x‖
      rw [A.norm_map,one_mul])

theorem familyBound_reassoc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {V : Set P} {W : Set Q} {f : ℝ → (X × P) × Q → E} {n : ℕ} {B : ℝ}
    (hK : UniqueDiffOn ℝ K) (hV : UniqueDiffOn ℝ V) (hW : UniqueDiffOn ℝ W) (hB : 0 ≤ B)
    (hf : IsBoundedFamily n (fun _ ↦ B) ((K ×ˢ V) ×ˢ W) f) :
    IsBoundedFamily n (fun _ ↦ B) (K ×ˢ (V ×ˢ W)) (fun s q ↦ f s ((q.1,q.2.1),q.2.2)) := by
  let A := (LinearIsometryEquiv.prodAssoc ℝ X P Q).symm.toLinearIsometry
  let D : (ℝ × (X × P × Q)) →L[ℝ] (ℝ × ((X × P) × Q)) :=
    (fst ℝ _ _).prod (A.toContinuousLinearMap.comp (snd ℝ _ _))
  have hD : ‖D‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change max ‖x.1‖ ‖A x.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
    rw [A.norm_map,one_mul]
  have h := (familyBound_jet hf hB).affine D.toContinuousAffineMap
    (uniqueDiffOn_univ.prod ((hK.prod hV).prod hW)) (uniqueDiffOn_univ.prod (hK.prod (hV.prod hW)))
    (fun x hx ↦ ⟨hx.1,⟨hx.2.1,hx.2.2.1⟩,hx.2.2.2⟩) hD
  exact ⟨h.smooth,h.bound⟩

theorem familyBound_adjoin {V : Set Q} {f : ℝ → Q → E} {n : ℕ} {B : ℝ}
    (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B)
    (hf : IsBoundedFamily n (fun _ ↦ B) V f) :
    IsBoundedFamily n (fun _ ↦ B) (V ×ˢ scaleInterval) (fun s q ↦ f s q.1) := by
  have hW : UniqueDiffOn ℝ scaleInterval := scaleInterval_open.uniqueDiffOn
  have h := jet_isometry (LinearIsometryEquiv.prodAssoc ℝ ℝ Q ℝ).symm.toLinearIsometry
    (uniqueDiffOn_univ.prod (hV.prod hW)) ((uniqueDiffOn_univ.prod hV).prod hW)
    (fun _ hx ↦ ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)
    (jet_extend_general (uniqueDiffOn_univ.prod hV) hW (familyBound_jet hf hB))
  exact ⟨h.smooth,h.bound⟩

theorem familyBound_scale {V : Set Q} {f : ℝ → Q → E} {n : ℕ} {B : ℝ}
    (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B) (a : ℝ)
    (hf : IsBoundedFamily n (fun _ ↦ B) V f) :
    IsBoundedFamily n (fun _ ↦ 2 * (2:ℝ)^n * (|a| * B)) (V ×ˢ scaleInterval)
      (fun s q ↦ (q.2 * a) • f s q.1) := by
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ V) := uniqueDiffOn_univ.prod hV
  have hW : UniqueDiffOn ℝ scaleInterval := scaleInterval_open.uniqueDiffOn
  have h := jet_isometry (LinearIsometryEquiv.prodAssoc ℝ ℝ Q ℝ).symm.toLinearIsometry
    (uniqueDiffOn_univ.prod (hV.prod hW)) (hU.prod hW)
    (fun _ hx ↦ ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)
    (jet_scale hU (jet_smul_const a hU (familyBound_jet hf hB)))
  have he := h.congr (g := uncurry fun (s : ℝ) (q : Q × ℝ) ↦ (q.2 * a) • f s q.1)
    (fun x _ ↦ by change (x.2.2 * a) • f x.1 x.2.1 = x.2.2 • a • f x.1 x.2.1; rw [mul_smul])
  exact ⟨he.smooth,he.bound⟩

theorem slabFamily_adjoin {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E} {n : ℕ} {B : ℝ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B)
    (hf : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) f) :
    IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ (V ×ˢ scaleInterval))
      (fun s q ↦ f s (q.1,q.2.1)) :=
  familyBound_reassoc (uniqueDiffOn_Icc hT) hV scaleInterval_open.uniqueDiffOn hB
    (familyBound_adjoin ((uniqueDiffOn_Icc hT).prod hV) hB hf)

theorem slabFamily_scale {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E} {n : ℕ} {B : ℝ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B) (a : ℝ)
    (hf : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) f) :
    IsBoundedFamily n (fun _ ↦ 2 * (2:ℝ)^n * (|a| * B)) (Icc 0 T ×ˢ (V ×ˢ scaleInterval))
      (fun s q ↦ (q.2.2 * a) • f s (q.1,q.2.1)) :=
  familyBound_reassoc (uniqueDiffOn_Icc hT) hV scaleInterval_open.uniqueDiffOn
    (by positivity) (familyBound_scale ((uniqueDiffOn_Icc hT).prod hV) hB a hf)

theorem slabFamily_slice_difference {T : ℝ} {V : Set P} {f : ℝ → ℝ × (P × ℝ) → E}
    {n : ℕ} {B a : ℝ} (hT : 0 < T) (hV : IsOpen V) (hv : Convex ℝ V)
    (hB : 0 ≤ B) (ha : a ∈ Icc (0 : ℝ) 1)
    (hf : IsBoundedFamily (n+1) (fun _ ↦ B) (Icc 0 T ×ˢ (V ×ˢ scaleInterval)) f) :
    IsBoundedFamily n (fun _ ↦ B*a) (Icc 0 T ×ˢ V)
      (fun s q ↦ f s (q.1,(q.2,a)) - f s (q.1,(q.2,0))) := by
  let K := (univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ V)
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn)
  let A₁ := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × P) ℝ
  let A₂ := LinearIsometryEquiv.prodAssoc ℝ ℝ P ℝ
  let D : ((ℝ × (ℝ × P)) × ℝ) →L[ℝ] (ℝ × (ℝ × (P × ℝ))) :=
    (fst ℝ _ _).prod (A₂.toContinuousLinearEquiv.toContinuousLinearMap.comp (snd ℝ _ _)) ∘SL
      A₁.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ‖D‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change max ‖(A₁ x).1‖ ‖A₂ (A₁ x).2‖ ≤ 1 * ‖x‖
    rw [A₂.norm_map,one_mul]
    exact (A₁.norm_map x).le
  have hW : UniqueDiffOn ℝ scaleInterval := scaleInterval_open.uniqueDiffOn
  have h := (familyBound_jet hf hB).affine D.toContinuousAffineMap
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod (hV.uniqueDiffOn.prod hW)))
    (hK.prod hW) (fun x hx ↦ ⟨hx.1.1,hx.1.2.1,hx.1.2.2,hx.2⟩) hD
  have h' := jet_slice_difference hK (convex_univ.prod ((convex_Icc 0 T).prod hv)) ha h
  exact ⟨h'.smooth,h'.bound⟩

theorem slabFamily_point {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E}
    {n : ℕ} {B : ℝ} (hT : 0 < T) (hV : UniqueDiffOn ℝ V)
    (hB : 0 ≤ B) (hf : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) f)
    {p : P} (hp : p ∈ V) : JetBound n (Slab T) (uncurry fun s t ↦ f s (t,p)) B := by
  let A := (LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ P).toLinearIsometry
  have H := jet_isometry A ((unique hT).prod hV)
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV))
    (fun x hx ↦ ⟨hx.1.1,hx.1.2,hx.2⟩) (familyBound_jet hf hB)
  refine H.affine (freezeRight p) ((unique hT).prod hV) (unique hT)
    (fun x hx ↦ ⟨hx,hp⟩) ?_
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x, (0 : P))‖ ≤ 1 * ‖x‖
  simp

end GPFilament.SeedCurve
