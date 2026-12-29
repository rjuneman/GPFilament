/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
import GPFilament.Approximation.ChartMotionRates
import GPFilament.Approximation.FamilySolveParameter
import GPFilament.Approximation.MotionFamilyJets
import GPFilament.Approximation.ModulationTime

/-! # Dilation of the parameter of a family of initial graphs -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament

open PhaseKernel ModulationTime SeedCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem isOpen_parameter_dilation {V : Set P} (hV : IsOpen V) (paramScale : ℝ) :
    IsOpen {p : P | paramScale • p ∈ V} :=
  hV.preimage (continuous_const_smul paramScale)

theorem convex_parameter_dilation {V : Set P} (hV : Convex ℝ V) (paramScale : ℝ) :
    Convex ℝ {p : P | paramScale • p ∈ V} :=
  hV.smul_preimage paramScale

theorem nonempty_parameter_dilation {V : Set P} (hV : V.Nonempty) {paramScale : ℝ} (hScale : paramScale ≠ 0) :
    ({p : P | paramScale • p ∈ V} : Set P).Nonempty := by
  obtain ⟨p,hp⟩ := hV
  refine ⟨paramScale⁻¹ • p,?_⟩
  change paramScale • (paramScale⁻¹ • p) ∈ V
  rwa [smul_smul,mul_inv_cancel₀ hScale,one_smul]

private theorem boundedFamily_comp_contraction {V V' : Set Q} {n : ℕ} {M : ℕ → ℝ}
    {f : ℝ → Q → E} (A : Q →L[ℝ] Q) (hA : ∀ p, ‖A p‖ ≤ ‖p‖)
    (hV : UniqueDiffOn ℝ V) (hV' : UniqueDiffOn ℝ V') (hm : MapsTo A V V')
    (hf : IsBoundedFamily n M V' f) :
    IsBoundedFamily n M V (fun s p ↦ f s (A p)) := by
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap A
  let D' := D.toContinuousAffineMap
  have hD : ‖D'.contLinear‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change max ‖x.1‖ ‖A x.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
    rw [one_mul]
    exact max_le_max le_rfl (hA x.2)
  have hmap : MapsTo D' (univ ×ˢ V) (univ ×ˢ V') := fun _ hx ↦ ⟨mem_univ _,hm hx.2⟩
  refine ⟨hf.smooth.comp D'.contDiff.contDiffOn hmap,?_⟩
  intro j hj x hx
  change ‖iteratedFDerivWithin ℝ j (uncurry f ∘ D') (univ ×ˢ V) x‖ ≤ M j
  have H := affine_iterated_bound (n := j) D' (uniqueDiffOn_univ.prod hV')
    (uniqueDiffOn_univ.prod hV) hmap hx (hf.smooth.of_le (by simp))
  exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hD)).trans
    (hf.bound j hj _ (hmap hx)))

theorem IsBoundedFamily.parameter_dilation {V : Set P} {n : ℕ} {M : ℕ → ℝ}
    {f : ℝ → P → E} {paramScale : ℝ} (hf : IsBoundedFamily n M V f) (hV : IsOpen V)
    (hScale : paramScale ∈ Icc (0 : ℝ) 1) :
    IsBoundedFamily n M {p : P | paramScale • p ∈ V} (fun s p ↦ f s (paramScale • p)) := by
  let A := paramScale • ContinuousLinearMap.id ℝ P
  have hA (p : P) : ‖A p‖ ≤ ‖p‖ := by
    change ‖paramScale • p‖ ≤ ‖p‖
    rw [norm_smul,Real.norm_of_nonneg hScale.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hScale.2
  exact boundedFamily_comp_contraction A hA (isOpen_parameter_dilation hV paramScale).uniqueDiffOn
    hV.uniqueDiffOn (fun _ hp ↦ hp) hf

theorem IsBoundedFamily.slab_parameter_dilation {V : Set P} {T : ℝ} {n : ℕ} {M : ℕ → ℝ}
    {f : ℝ → ℝ × P → E} {paramScale : ℝ} (hf : IsBoundedFamily n M (Icc 0 T ×ˢ V) f)
    (hV : IsOpen V) (hT : 0 < T) (hScale : paramScale ∈ Icc (0 : ℝ) 1) :
    IsBoundedFamily n M (Icc 0 T ×ˢ {p : P | paramScale • p ∈ V}) (fun s p ↦ f s (p.1,paramScale • p.2)) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).prodMap (paramScale • ContinuousLinearMap.id ℝ P)
  have hA (p : ℝ × P) : ‖A p‖ ≤ ‖p‖ := by
    change max ‖p.1‖ ‖paramScale • p.2‖ ≤ max ‖p.1‖ ‖p.2‖
    rw [norm_smul,Real.norm_of_nonneg hScale.1]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hScale.2)
  exact boundedFamily_comp_contraction A hA
    ((uniqueDiffOn_Icc hT).prod (isOpen_parameter_dilation hV paramScale).uniqueDiffOn)
    ((uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn) (fun _ hp ↦ ⟨hp.1,hp.2⟩) hf

theorem fderivWithin_parameter_dilation {V : Set P} {f : P → E} {paramScale : ℝ} {p : P}
    (hV : IsOpen V) (hp : paramScale • p ∈ V) (hf : DifferentiableWithinAt ℝ f V (paramScale • p)) (e : P) :
    fderivWithin ℝ (fun q ↦ f (paramScale • q)) {q : P | paramScale • q ∈ V} p e =
      paramScale • fderivWithin ℝ f V (paramScale • p) e := by
  let A := paramScale • ContinuousLinearMap.id ℝ P
  have hm : MapsTo A {q : P | paramScale • q ∈ V} V := fun _ hq ↦ hq
  have h := hf.hasFDerivWithinAt.comp p A.hasFDerivAt.hasFDerivWithinAt hm
  calc
    _ = (fderivWithin ℝ f V (paramScale • p) ∘SL A) e :=
      congrArg (fun D : P →L[ℝ] E ↦ D e)
        (h.fderivWithin ((isOpen_parameter_dilation hV paramScale).uniqueDiffOn p hp))
    _ = _ := by
      change fderivWithin ℝ f V (paramScale • p) (paramScale • e) = _
      rw [map_smul]

private theorem slab_parameter_direction {T : ℝ} {V : Set P} {f : ℝ → ℝ × P → E}
    (hT : 0 < T) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)))
    {s t : ℝ} {p : P} (ht : t ∈ Icc 0 T) (hp : p ∈ V) (e : P) :
    fderivWithin ℝ (uncurry f) (univ ×ˢ (Icc 0 T ×ˢ V)) (s,t,p) (0,0,e) =
      fderivWithin ℝ (fun q ↦ f s (t,q)) V p e := by
  let K := Icc 0 T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn
  have hSlice : ContDiffOn ℝ ∞ (f s) K :=
    hf.comp (freezeLeft (J := ℝ × P) s).contDiff.contDiffOn
      (fun _ hx ↦ ⟨mem_univ _,hx⟩)
  let A : P →ᴬ[ℝ] ℝ × P := freezeLeft t
  have hd := ((hSlice (t,p) ⟨ht,hp⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp := hd.comp p A.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo A V K from fun _ hx ↦ ⟨ht,hx⟩)
  calc
    _ = fderivWithin ℝ (f s) K (t,p) (0,e) :=
      ChartMotion.parameterRate_slice hK hf (0,e) ⟨mem_univ _,ht,hp⟩
    _ = _ := (congrArg (fun D : P →L[ℝ] E ↦ D e)
      (hcomp.fderivWithin (hV.uniqueDiffOn p hp))).symm

/-- Dilation improves the parameter-variation bound obtained from a joint bound on the gap
from a parameter-independent state. -/
theorem slowVariation_parameter_dilation_of_gap {V : Set P} {T B paramScale : ℝ} {m : ℕ}
    {u : ℝ → ℝ × P → ℝ² × ℝ} {v : ℝ → ℝ → ℝ² × ℝ}
    (hT : 0 < T) (hV : IsOpen V) (hB : 0 ≤ B) (hScale : paramScale ∈ Icc (0 : ℝ) 1)
    (hu : IsBoundedFamily (m+1) (fun _ ↦ B) (Icc 0 T ×ˢ V) (u - fun s q ↦ v s q.1)) :
    HasSlowVariation {p : P | paramScale • p ∈ V} T m (paramScale * B) (fun s q ↦ u s (q.1,paramScale • q.2)) := by
  intro e he
  let V' : Set P := {p : P | paramScale • p ∈ V}
  let K := Icc 0 T ×ˢ V
  let f : ℝ → ℝ × P → ℝ² × ℝ := u - fun s q ↦ v s q.1
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn
  have hK' : UniqueDiffOn ℝ (Icc 0 T ×ˢ V') :=
    (uniqueDiffOn_Icc hT).prod (isOpen_parameter_dilation hV paramScale).uniqueDiffOn
  let d (s : ℝ) (q : ℝ × P) :=
    fderivWithin ℝ (uncurry f) (univ ×ˢ K) (s,q) (0,0,e)
  have hd : IsBoundedFamily m (fun _ ↦ B) K d :=
    family_of_jet (MotionFamily.JetBound.directional (familyBound_jet hu hB)
      (uniqueDiffOn_univ.prod hK) (e := (0,0,e)) (by simpa [Prod.norm_def] using he))
  have hd' := hd.slab_parameter_dilation hV hT hScale
  have hs := jet_smul_const paramScale (uniqueDiffOn_univ.prod hK') (familyBound_jet hd' hB)
  rw [abs_of_nonneg hScale.1] at hs
  refine family_of_jet (hs.congr fun x hx ↦ ?_)
  rcases x with ⟨s,t,p⟩
  have ht : t ∈ Icc 0 T := hx.2.1
  have hp : paramScale • p ∈ V := hx.2.2
  have hSlice : ContDiffOn ℝ ∞ (fun q ↦ f s (t,q)) V :=
    hu.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun q hq ↦ ⟨mem_univ _,ht,hq⟩)
  have hf := (hSlice (paramScale • p) hp).differentiableWithinAt (by simp)
  have hD := hf.hasFDerivWithinAt.add (hasFDerivWithinAt_const (v s t) (paramScale • p) V)
  have hEq : (fun q : P ↦ f s (t,q)) + (fun _ ↦ v s t) =
      fun q ↦ u s (t,q) := funext fun _ ↦ sub_add_cancel _ _
  rw [hEq] at hD
  change fderivWithin ℝ (fun q ↦ u s (t,paramScale • q)) V' p e =
    paramScale • fderivWithin ℝ (uncurry f) (univ ×ˢ K) (s,t,paramScale • p) (0,0,e)
  rw [fderivWithin_parameter_dilation hV hp hD.differentiableWithinAt e,
    hD.fderivWithin (hV.uniqueDiffOn _ hp), add_zero, slab_parameter_direction hT hV hu.smooth ht hp]

theorem IsSmallInitialGraph.parameter_dilation {V : Set P} {L a σ paramScale : ℝ} {n : ℕ}
    {Mg : ℕ → ℝ} {g : ℝ → P → ℝ² × ℝ} (hg : IsSmallInitialGraph L n a σ Mg V g)
    (hV : IsOpen V) (hScale : paramScale ∈ Icc (0 : ℝ) 1) :
    IsSmallInitialGraph L n a σ Mg {p : P | paramScale • p ∈ V} (fun s p ↦ g s (paramScale • p)) :=
  ⟨fun p hp ↦ hg.shape (paramScale • p) hp, hg.small.parameter_dilation hV hScale,
    fun j ↦ (hg.bound j).parameter_dilation hV hScale⟩

theorem initial_chart_parameter_dilation {V : Set P} {L ρ₁ σ paramScale : ℝ} {b : Background}
    {h : ℝ → P → ℝ³} {g : ℝ → P → ℝ² × ℝ} {gₜ : ℝ → P → ℝ} {lam : P → ℝ}
    (hChart : ∀ p ∈ V, b.IsChart L ρ₁ (fun s ↦ (g s p).1) (g 0 p).2 (gₜ · p) (lam p) ∧
      IsReparametrisation L (fun s ↦ b.c s + σ • h s p) (b.graph (fun s ↦ (g s p).1) (gₜ · p))) :
    ∀ p ∈ {q : P | paramScale • q ∈ V},
      b.IsChart L ρ₁ (fun s ↦ (g s (paramScale • p)).1) (g 0 (paramScale • p)).2 (gₜ · (paramScale • p)) (lam (paramScale • p)) ∧
      IsReparametrisation L (fun s ↦ b.c s + σ • h s (paramScale • p))
        (b.graph (fun s ↦ (g s (paramScale • p)).1) (gₜ · (paramScale • p))) :=
  fun p hp ↦ hChart (paramScale • p) hp

end GPFilament

end
