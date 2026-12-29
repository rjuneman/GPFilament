/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyCoefficient

/-! # Joint regularity of a parameter-dependent curve solution -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

namespace GPFilament.MotionFamily

open PhaseKernel CurveMap MotionTaylor

variable {P X₁ Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L T μ : ℝ} [Fact (0 < L)] {hT : 0 < T} {K : Set P}

namespace FiniteBound

theorem affine {V : Set X₁} {f : P → Y} {n : ℕ} {B : ℝ}
    (h : FiniteBound n K f B) (A : X₁ →ᴬ[ℝ] P) (hK : UniqueDiffOn ℝ K)
    (hV : UniqueDiffOn ℝ V) (hm : MapsTo A V K) (hA : ‖A.contLinear‖ ≤ 1) :
    FiniteBound n V (f ∘ A) B := by
  refine ⟨h.nonneg,h.smooth.comp A.contDiff.contDiffOn hm,?_⟩
  intro i hi x hx
  refine (affine_iterated_bound A hK hV hm hx (h.smooth.of_le (by exact_mod_cast hi))).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans
    (h.bound i hi _ (hm hx))

theorem add {f g : P → Y} {n : ℕ} {A B : ℝ} (hK : UniqueDiffOn ℝ K)
    (hf : FiniteBound n K f A) (hg : FiniteBound n K g B) : FiniteBound n K (fun x ↦ f x+g x) (A+B) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.smooth.add hg.smooth,?_⟩
  intro j hj x hx
  have hj' : (j:ℕ∞ω) ≤ n := by exact_mod_cast hj
  rw [fun_iteratedFDerivWithin_add_apply ((hf.smooth x hx).of_le hj') ((hg.smooth x hx).of_le hj') hK hx]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound j hj x hx) (hg.bound j hj x hx))

theorem congr {f g : P → Y} {n : ℕ} {B : ℝ}
    (h : FiniteBound n K f B) (he : EqOn g f K) : FiniteBound n K g B :=
  ⟨h.nonneg,h.smooth.congr he,fun j hj x hx ↦ by rw [he.iteratedFDerivWithin j hx]; exact h.bound j hj x hx⟩

theorem eval {n : ℕ} {f : P → X₁ →L[ℝ] Y} {g : P → X₁} {A B : ℝ} (hK : UniqueDiffOn ℝ K)
    (hf : FiniteBound n K f A) (hg : FiniteBound n K g B) :
    FiniteBound n K (fun x ↦ f x (g x)) ((2:ℝ)^n*A*B) :=
  (hf.bilinear hK (evalOp X₁ Y) hg).mono (by
    have H := norm_evalOp (X := X₁) (Y := Y)
    rw [← one_mul ((2:ℝ)^n*A*B)]
    have h' : ‖evalOp X₁ Y‖ * (2:ℝ)^n*A*B = ‖evalOp X₁ Y‖*((2:ℝ)^n*A*B) := by ring
    rw [h']
    exact mul_le_mul_of_nonneg_right H (by positivity [hf.nonneg,hg.nonneg]))

end FiniteBound

def jointConstant (n : ℕ) (D E : ℝ) : ℝ :=
  ‖split.toContinuousLinearMap‖*(2:ℝ)^n*(2:ℝ)^(n+2) *
    max ((2:ℝ)^n*E) ((2:ℝ)^n*D*((2:ℝ)^n*E)+1)

theorem joint_finite (hT : 0 < T) (hμ : 0 < μ) (hu : UniqueDiffOn ℝ K)
    (n l : ℕ) {z f : P → graphSpace L T}
    {A S : P → graphSpace L T →ₗ[ℝ] graphSpace L T}
    (hSol : ∀ q ∈ K, IsSolver (differential hT (A q)) (S q))
    (hEq : ∀ q ∈ K, z q = S q (f q))
    {D E B : ℝ} :
    let J := curveScale (L := L) hT hμ
    (∃ T₁ : P → J.E (gainLoss n (n+2)) →L[ℝ] J.E (n+2),
      FiniteBound n K T₁ D ∧ ∀ q ∈ K, J.Extends (A q) (T₁ q)) →
    (∃ T₂ : P → J.E l →L[ℝ] J.E (gainLoss n (n+2)),
      FiniteBound n K T₂ E ∧ ∀ q ∈ K, J.Extends (S q) (T₂ q)) →
    FiniteBound n K (fun q ↦ J.jet l (f q)) B →
    FiniteBound n K (fun q ↦ J.jet (n+2) (f q)) B →
    FiniteBound n (familyDomain T μ K)
      (fun x ↦ split (fastMixed μ 0 0 (z x.2.2) (x.1,x.2.1))) (jointConstant n D E * B) ∧
    FiniteBound n (familyDomain T μ K)
      (fun x ↦ split (fastMixed μ 0 0 (graphRate hT (z x.2.2)) (x.1,x.2.1))) (jointConstant n D E * B) := by
  intro J hA hS hf₀ hf₁
  let k := n+2
  let m := gainLoss n k
  obtain ⟨A₀,hA₀,hAe⟩ := hA
  obtain ⟨S₀,hS₀,hSe⟩ := hS
  have hk : k ≤ m := by dsimp [k,m,gainLoss]; omega
  have hG := hS₀.eval hu hf₀
  let G (q : P) := S₀ q (J.jet l (f q))
  have hGe (q : P) (hq : q ∈ K) : G q = J.jet m (z q) := by
    exact (hSe q hq (f q)).trans (by rw [hEq q hq])
  let g (q : P) := J.lower hk (G q)
  have hg := (hG.clm hu (J.lower hk)).mono (mul_le_of_le_one_left hG.nonneg (J.lower_norm hk))
  have hge (q : P) (hq : q ∈ K) : g q = J.jet k (z q) := by
    change J.lower hk (G q) = _
    rw [hGe q hq]
    exact J.lower_jet hk _
  let d (q : P) := A₀ q (G q)+J.jet k (f q)
  have hd := (hA₀.eval hu hG).add hu hf₁
  have hde (q : P) (hq : q ∈ K) : d q = J.jet k (graphRate hT (z q)) := by
    change A₀ q (G q)+J.jet k (f q) = _
    rw [hGe q hq,hAe q hq (z q),← map_add,hEq q hq,(solver_run (hSol q hq) rfl (f q)).1]
  obtain ⟨E₀,hE₀,hEe⟩ := eval_on_model (L := L) hT hμ n
  let U := familyDomain T μ K
  have hu' := family_unique hT hμ hu
  let a : (ℝ × (ℝ × P)) →L[ℝ] X := snd ℝ P X ∘L unorder P
  let b₀ : (ℝ × (ℝ × P)) →L[ℝ] P := fst ℝ P X ∘L unorder P
  have ha : MapsTo a U (slab T μ) := fun x hx ↦ ⟨mem_univ _,hx.2.1⟩
  have hb : MapsTo b₀ U K := fun x hx ↦ hx.2.2
  have ha' : ‖a‖ ≤ 1 := ((snd ℝ P X).opNorm_comp_le _).trans
    (mul_le_mul (norm_snd_le ℝ P X) (norm_unorder_le (P := P)) (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _))
  have hb' : ‖b₀‖ ≤ 1 := ((fst ℝ P X).opNorm_comp_le _).trans
    (mul_le_mul (norm_fst_le ℝ P X) (norm_unorder_le (P := P)) (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _))
  have hE := hE₀.affine a.toContinuousAffineMap (slab_unique hT hμ) hu' ha ha'
  have hg' := hg.affine b₀.toContinuousAffineMap hu hu' hb hb'
  have hd' := hd.affine b₀.toContinuousAffineMap hu hu' hb hb'
  refine ⟨((hE.eval hu' hg').clm hu' split.toContinuousLinearMap).mono ?_ |>.congr ?_,
    ((hE.eval hu' hd').clm hu' split.toContinuousLinearMap).mono ?_ |>.congr ?_⟩
  · dsimp only [jointConstant]
    let C := ‖split.toContinuousLinearMap‖*(2:ℝ)^n*(2:ℝ)^(n+2)
    calc
      _ = C*((2:ℝ)^n*E)*B := by dsimp only [C]; ring
      _ ≤ C*max ((2:ℝ)^n*E) ((2:ℝ)^n*D*((2:ℝ)^n*E)+1)*B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by dsimp only [C]; positivity))
          hf₀.nonneg
      _ = _ := rfl
  · intro x hx
    change split _ = split (E₀ (x.1,x.2.1) (g x.2.2))
    rw [hge _ hx.2.2]
    exact congrArg split (hEe (x.1,x.2.1) (ha hx) (z x.2.2)).symm
  · dsimp only [jointConstant]
    let C := ‖split.toContinuousLinearMap‖*(2:ℝ)^n*(2:ℝ)^(n+2)
    calc
      _ = C*((2:ℝ)^n*D*((2:ℝ)^n*E)+1)*B := by dsimp only [C]; ring
      _ ≤ C*max ((2:ℝ)^n*E) ((2:ℝ)^n*D*((2:ℝ)^n*E)+1)*B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by dsimp only [C]; positivity))
          hf₀.nonneg
      _ = _ := rfl
  · intro x hx
    change split _ = split (E₀ (x.1,x.2.1) (d x.2.2))
    rw [hde _ hx.2.2]
    exact congrArg split (hEe (x.1,x.2.1) (ha hx) (graphRate hT (z x.2.2))).symm

end GPFilament.MotionFamily

end
