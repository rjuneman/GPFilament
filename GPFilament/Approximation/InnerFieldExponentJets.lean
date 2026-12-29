/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSymbol
public import GPFilament.Approximation.UpdateBounds

/-! # Derivatives of an exponent with an unbounded axis value -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.InnerField

open SymbolCalculus PhaseKernel WaveResidual ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {R ε G A C : ℝ} {n : ℕ}

theorem axis_derivative_bound {b : ℝ × P → ℂ}
    (hK : UniqueDiffOn ℝ K) (h : ContDiffOn ℝ ∞ b (univ ×ˢ K))
    (hC : 0 ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ n+1 → ∀ v ∈ univ ×ˢ K,
      ‖iteratedFDerivWithin ℝ i b (univ ×ˢ K) v‖ ≤ C) :
    JetBound n (univ ×ˢ K) (fderivWithin ℝ b (univ ×ˢ K)) C := by
  let S : Set (ℝ × P) := univ ×ˢ K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  refine ⟨hC,h.fderivWithin hS (by simp),?_⟩
  intro i hi v hv
  rw [norm_iteratedFDerivWithin_fderivWithin hS hv]
  exact hB (i+1) (by omega) (by omega) v hv

theorem axis_complex_bound {b : ℝ × P → ℝ}
    (hK : UniqueDiffOn ℝ K) (h : ContDiffOn ℝ ∞ b (univ ×ˢ K))
    (hB : ∀ i, 1 ≤ i → i ≤ n+1 → ∀ v ∈ univ ×ˢ K,
      ‖iteratedFDerivWithin ℝ i b (univ ×ˢ K) v‖ ≤ C) :
    JetBound n (univ ×ˢ K)
      (fderivWithin ℝ (fun v ↦ Complex.I * (b v : ℂ)) (univ ×ˢ K))
      (‖Complex.ofRealCLM‖*max 0 C) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hL : ‖L‖ = ‖Complex.ofRealCLM‖ := by simp [L,norm_smul]
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have H := L.contDiff.comp_contDiffOn h
  refine axis_derivative_bound hK H (mul_nonneg (norm_nonneg _) (le_max_left _ _)) ?_
  intro i hi hi' v hv
  change ‖iteratedFDerivWithin ℝ i (L ∘ b) S v‖ ≤ _
  refine (L.norm_iteratedFDerivWithin_comp_left (h v hv) hS hv (by simp)).trans ?_
  rw [hL]
  exact mul_le_mul_of_nonneg_left ((hB i hi hi' v hv).trans (le_max_right _ _)) (norm_nonneg _)

private theorem paramDirectional {f : (ℝ × P) → ℂ} {v : ℝ × P} (hv : v ∈ univ ×ˢ K)
    (hf : DifferentiableWithinAt ℝ f (univ ×ˢ K) v) (hK : UniqueDiffOn ℝ K) (u : P) :
    fderivWithin ℝ (fun q ↦ f (v.1,q)) K v.2 u =
      fderivWithin ℝ f (univ ×ˢ K) v (0,u) := by
  let g : P → ℝ × P := fun q ↦ (v.1,q)
  let L := ContinuousLinearMap.inr ℝ ℝ P
  have hg : HasFDerivAt g L v.2 := (L.hasFDerivAt.const_add (v.1,0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun q ↦ by change (v.1,q) = (v.1,0)+(0,q); simp))
  have hh : MapsTo g K (univ ×ˢ K) := fun q hq ↦ ⟨mem_univ _,hq⟩
  have H := (hf.hasFDerivWithinAt.comp v.2 hg.hasFDerivWithinAt hh).fderivWithin (hK v.2 hv.2)
  exact congrArg (fun F : P →L[ℝ] ℂ ↦ F u) H

private theorem alongDirectional {f : (ℝ × P) → ℂ} {v : ℝ × P}
    (hf : DifferentiableWithinAt ℝ f (univ ×ˢ K) v) (hv : v ∈ univ ×ˢ K) :
    deriv (fun s ↦ f (s,v.2)) v.1 =
      fderivWithin ℝ f (univ ×ˢ K) v (1,0) := by
  let g : ℝ → ℝ × P := fun s ↦ (s,v.2)
  let L := ContinuousLinearMap.inl ℝ ℝ P
  have hg : HasFDerivAt g L v.1 := (L.hasFDerivAt.add_const (0,v.2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s ↦ by change (s,v.2) = (s,0)+(0,v.2); simp))
  have hh : MapsTo g univ (univ ×ˢ K) := fun s _ ↦ ⟨mem_univ _,hv.2⟩
  have H := (hf.hasFDerivWithinAt.comp v.1 hg.hasFDerivWithinAt hh).hasFDerivAt univ_mem
  change fderiv ℝ (f ∘ g) v.1 1 = _
  rw [H.fderiv]
  rfl

theorem exponent_derivative_symbols {b : ℝ × P → ℂ}
    {κ g : ℝ × P → ℝ² → ℂ} (hK : UniqueDiffOn ℝ K) (hR : 0 < R)
    (hε : 0 < ε) (hεR : ε*(1+R) ≤ 2) (hG : 1 ≤ G) (hA : 0 ≤ A)
    (hb : ContDiffOn ℝ ∞ b (univ ×ˢ K))
    (hB : JetBound n (univ ×ˢ K) (fderivWithin ℝ b (univ ×ˢ K)) C)
    (hg : IsSymbol (n+1) (ε*A*G) 1 (univ ×ˢ K) (ball 0 R) g)
    (he : ∀ v ∈ univ ×ˢ K, ∀ y ∈ ball 0 R, κ v y = b v + g v y) :
    (∀ j, IsSymbol n (ε*(2*A+C)*G) 0 (univ ×ˢ K) (ball 0 R) (normalDeriv j κ)) ∧
    IsSymbol n ((2*A+C)*G) 0 (univ ×ˢ K) (ball 0 R) (alongDeriv κ) ∧
    ∀ u, ‖u‖ ≤ 1 → IsSymbol n ((2*A+C)*G) 0 (univ ×ˢ K) (ball 0 R) (paramDeriv K u κ) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let D := ball (0:ℝ²) R
  let f (v : ℝ × P) (y : ℝ²) := b v + g v y
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hD : IsOpen D := isOpen_ball
  have hκ : Smooth K D κ := by
    have hb' : ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ b z.1) (S ×ˢ D) :=
      hb.comp contDiff_fst.contDiffOn (fun z hz ↦ hz.1)
    refine (hb'.add hg.smooth).congr ?_
    exact fun z hz ↦ he z.1 hz.1 z.2 hz.2
  have hN := hg.fderiv_normal hS hD
  have hP := ((hg.fderiv_param hS hD).weaken (p' := 0)
    (show 0 ≤ ε*A*G by positivity) hR.le (Subset.rfl : D ⊆ ball 0 R))
  have hP' : IsSymbol n (2*A*G) 0 S D (fun v y ↦ fderivWithin ℝ (g · y) S v) := by
    apply hP.mono le_rfl
    simp only [sub_zero,max_eq_left zero_le_one,Real.rpow_one]
    calc
      _ = (ε*(1+R))*(A*G) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hεR (show 0 ≤ A*G by positivity)).trans_eq (by ring)
  have hAx : IsSymbol n C 0 S D (fun v _ ↦ fderivWithin ℝ b S v) :=
    Envelope.toSymbol ((parameter_envelope hS hD hB).mono (by intro y hy; simp))
  have hJ : IsSymbol n ((2*A+C)*G) 0 S D (fun v y ↦ fderivWithin ℝ (κ · y) S v) := by
    refine symbol_congr ((hAx.add hS hD hP').mono le_rfl ?_) ?_
    · have hC := hB.nonneg
      nlinarith [mul_le_mul_of_nonneg_left hG hC]
    · intro z hz
      have hb₀ := hb.differentiableOn (by simp) z.1 hz.1
      have hg₀ := (hg.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun v hv ↦ show (v,z.2) ∈ S ×ˢ D from ⟨hv,hz.2⟩)).differentiableOn (by simp) z.1 hz.1
      have H : EqOn (κ · z.2) (f · z.2) S := fun v hv ↦ he v hv z.2 hz.2
      change fderivWithin ℝ b S z.1 + fderivWithin ℝ (g · z.2) S z.1 =
        fderivWithin ℝ (κ · z.2) S z.1
      rw [fderivWithin_congr H (H hz.1)]
      exact ((hb₀.hasFDerivWithinAt.add hg₀.hasFDerivWithinAt).fderivWithin (hS z.1 hz.1)).symm
  have eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} (hu : ‖u‖ ≤ 1) :
      ‖ContinuousLinearMap.apply ℝ ℂ u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    change ‖F u‖ ≤ 1*‖F‖
    simpa only [one_mul,mul_one] using (F.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg F))
  have hSec (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ D) :
      DifferentiableWithinAt ℝ (κ · y) S v :=
    (hκ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ show (z,y) ∈ S ×ˢ D from ⟨hz,hy⟩)).differentiableOn (by simp) v hv
  refine ⟨fun j ↦ ?_,?_,fun u hu ↦ ?_⟩
  · let e : ℝ² := EuclideanSpace.single j 1
    have H := SymbolCalculus.linear (ContinuousLinearMap.apply ℝ ℂ e) hS hD hN
    rw [sub_self] at H
    refine symbol_congr (H.mono le_rfl ?_) ?_
    · have hE := eval (u := e) (show ‖e‖ ≤ 1 from (EuclideanSpace.orthonormal_single.1 j).le)
      calc
        _ ≤ ε*A*G := mul_le_of_le_one_left (by positivity) hE
        _ ≤ _ := by
          have hC := hB.nonneg
          gcongr
          linarith
    · intro z hz
      have H : (κ z.1) =ᶠ[𝓝 z.2] fun y ↦ b z.1 + g z.1 y :=
        (show ∀ᶠ y in 𝓝 z.2, y ∈ D from hD.mem_nhds hz.2).mono (he z.1 hz.1)
      change fderiv ℝ (g z.1) z.2 e = fderiv ℝ (κ z.1) z.2 e
      rw [H.fderiv_eq, fderiv_const_add]
  · have H := SymbolCalculus.linear (ContinuousLinearMap.apply ℝ ℂ ((1,0) : ℝ × P)) hS hD hJ
    exact symbol_congr (H.mono le_rfl (mul_le_of_le_one_left (by positivity [hB.nonneg])
      (eval (by simp [Prod.norm_def]))))
      (fun z hz ↦ (alongDirectional (hSec z.1 hz.1 z.2 hz.2) hz.1).symm)
  · have H := SymbolCalculus.linear (ContinuousLinearMap.apply ℝ ℂ ((0,u) : ℝ × P)) hS hD hJ
    exact symbol_congr (H.mono le_rfl (mul_le_of_le_one_left (by positivity [hB.nonneg])
      (eval (by simpa [Prod.norm_def] using hu))))
      (fun z hz ↦ (paramDirectional hz.1 (hSec z.1 hz.1 z.2 hz.2) hK u).symm)

end GPFilament.InnerField
