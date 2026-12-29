/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualCoordinates
public import GPFilament.Approximation.TransferSymbolInverse

/-! # Transfer through a normalized tube chart with a family parameter -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageResidualFamily

open PhaseKernel TransferSymbol

/-- A normalized tube chart transfers joint derivatives in the physical point and the family parameter. -/
theorem normalized_transfer {H E F Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NontrivialTopology H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {B D : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {X : H × Q → E} {U : Set H} {K : Set Q}
      {a : H} {v : Q} {f : H × Q → F} {g : E × Q → F} {M : ℝ},
      IsOpen U → Convex ℝ U → Convex ℝ K → UniqueDiffOn ℝ K → a ∈ U → v ∈ K →
      JetBound (N+1) (U ×ˢ K) X B →
      (∀ q ∈ U ×ˢ K, ∃ e : H ≃L[ℝ] E,
        fiberDeriv X U K q = (e : H →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] H)‖ ≤ D) →
      JetBound N (U ×ˢ K) f M → EqOn (g ∘ forward X) f (U ×ˢ K) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k g (univ ×ˢ K) (forward X (a,v))‖ ≤ C*M := by
  obtain ⟨A,hA,hInv⟩ :=
    local_inverse_jet (H := H) (X := E) (P := Q) N (D := D) hB
  refine ⟨(N.factorial:ℝ)*A^N,by positivity,?_⟩
  intro X U K a v f g M hU hUC hKC hK ha hv hX hInvX hf he k hk
  let p := forward X (a,v)
  obtain ⟨W,hW,hp,I,_,hIM,hI,hIX,hi⟩ := hInv hU hUC hKC hK ha hv hX hInvX
  let S := W ∩ (univ : Set E) ×ˢ K
  have hpS : p ∈ S := ⟨hp,mem_univ _,hv⟩
  have hS : UniqueDiffOn ℝ S := by
    rw [show S = ((univ : Set E) ×ˢ K) ∩ W from inter_comm ..]
    exact (uniqueDiffOn_univ.prod hK).inter hW
  have hset : S =ᶠ[𝓝 p] (univ : Set E) ×ˢ K := by
    filter_upwards [hW.mem_nhds hp] with x hx
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hx,h⟩⟩
  have heq : EqOn g (f ∘ I) S := by
    intro x hx
    exact (congrArg g (hIX x hx)).symm.trans (he (hIM hx))
  rw [← iteratedFDerivWithin_congr_set hset, heq.iteratedFDerivWithin k hpS]
  refine (norm_iteratedFDerivWithin_comp_le hf.smooth hI
    (by simp : (k : ℕ∞ω) ≤ ∞) (hU.uniqueDiffOn.prod hK) hS hIM hpS (D := A)
    (fun j hj ↦ hf.bound j (hj.trans hk) _ (hIM hpS))
    (fun j hj hjk ↦ (hi j hj (hjk.trans hk) p hpS).trans ?_)).trans ?_
  · simpa only [pow_one] using pow_le_pow_right₀ hA hj
  · have hfac : (k.factorial:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hk
    calc
      _ = ((k.factorial:ℝ)*A^k)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hfac (pow_le_pow_right₀ hA hk) (by positivity) (by positivity)) hf.nonneg


/-- To transfer positive order jets it suffices to bound the derivative of the forward map.
The bound for its value is obtained by centering and restricting to a neighborhood. -/
theorem transfer_of_derivative {H E F Q : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NontrivialTopology H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (N : ℕ) {B D : ℝ} (_hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {X : H × Q → E} {U : Set H} {K : Set Q}
      {a : H} {v : Q} {f : H × Q → F} {g : E × Q → F} {M : ℝ},
      IsOpen U → Convex ℝ U → Convex ℝ K → UniqueDiffOn ℝ K → a ∈ U → v ∈ K →
      ContDiffOn ℝ ∞ X (U ×ˢ K) →
      JetBound N (U ×ˢ K) (fderivWithin ℝ X (U ×ˢ K)) B →
      (∀ q ∈ U ×ˢ K, ∃ e : H ≃L[ℝ] E,
        fiberDeriv X U K q = (e : H →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] H)‖ ≤ D) →
      JetBound N (U ×ˢ K) f M → ContDiffOn ℝ ∞ g (univ ×ˢ K) → EqOn (g ∘ forward X) f (U ×ˢ K) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k g (univ ×ˢ K) (forward X (a,v))‖ ≤ C*M := by
  obtain ⟨C,hC,h⟩ := normalized_transfer (H := H) (E := E) (F := F) (Q := Q) N
    (D := D) (show 0 ≤ max 1 B from zero_le_one.trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro X U K a v f g M hU hUc hKc hK ha hv hXs hD hInv hf hgSmooth hg k hk
  let S := U ×ˢ K
  let p : H × Q := (a,v)
  have hp : p ∈ S := ⟨ha,hv⟩
  let Y : H × Q → E := fun x ↦ X x - X p
  have hY : ContDiffOn ℝ ∞ Y S := hXs.sub contDiffOn_const
  have hYp : Y p = 0 := sub_self _
  have hYlocal := (hY.continuousOn p hp).tendsto
    (isOpen_ball.mem_nhds (show Y p ∈ ball (0:E) 1 by rw [hYp]; exact mem_ball_self zero_lt_one))
  obtain ⟨r,hr,hLocal⟩ := Metric.mem_nhdsWithin_iff.mp hYlocal
  let U' := U ∩ ball a r
  let K' := K ∩ ball v r
  let S' := U' ×ˢ K'
  have hu'O : IsOpen U' := hU.inter isOpen_ball
  have hk'U : UniqueDiffOn ℝ K' := hK.inter isOpen_ball
  have hsu : UniqueDiffOn ℝ S := hU.uniqueDiffOn.prod hK
  have hs'u : UniqueDiffOn ℝ S' := hu'O.uniqueDiffOn.prod hk'U
  have hsub : S' ⊆ S := prod_mono inter_subset_left inter_subset_left
  have hval {x : H × Q} (hx : x ∈ S') : ‖Y x‖ ≤ 1 := by
    refine (mem_ball_zero_iff.mp (hLocal ⟨?_,hsub hx⟩)).le
    change x ∈ ball (a,v) r
    rw [← ball_prod_same]
    exact ⟨hx.1.2,hx.2.2⟩
  have hYder : EqOn (fderivWithin ℝ Y S') (fderivWithin ℝ X S) S' := by
    intro x hx
    have H := (hXs.differentiableOn (by simp) _ (hsub hx)).hasFDerivWithinAt
    exact ((H.sub_const (X p)).mono hsub).fderivWithin (hs'u x hx)
  have hYjet : JetBound (N+1) S' Y (max 1 B) := by
    refine ⟨zero_le_one.trans (le_max_left _ _),hY.mono hsub,?_⟩
    intro j hj x hx
    obtain rfl | j := j
    · rw [norm_iteratedFDerivWithin_zero]
      exact (hval hx).trans (le_max_left _ _)
    · rw [← norm_iteratedFDerivWithin_fderivWithin hs'u hx,hYder.iteratedFDerivWithin j hx]
      rw [iteratedFDerivWithin_subset hsub hs'u hsu (hD.smooth.of_le (by simp)) hx]
      exact (hD.bound j (by omega) _ (hsub hx)).trans (le_max_right _ _)
  have hInv' (x : H × Q) (hx : x ∈ S') :
      ∃ e : H ≃L[ℝ] E, fiberDeriv Y U' K' x = (e : H →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] H)‖ ≤ D := by
    rw [fiberDeriv,show U' ×ˢ K' = S' from rfl,hYder hx]
    exact hInv x (hsub hx)
  have hf' : JetBound N S' f M := by
    refine ⟨hf.nonneg,hf.smooth.mono hsub,fun j hj x hx ↦ ?_⟩
    rw [iteratedFDerivWithin_subset hsub hs'u hsu (hf.smooth.of_le (by simp)) hx]
    exact hf.bound j hj _ (hsub hx)
  let A : E × Q →ᴬ[ℝ] E × Q :=
    (ContinuousLinearMap.id ℝ (E × Q)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (E × Q) (X p,0)
  have hAl (x : E × Q) : A x = (x.1 + X p,x.2) := by
    change x + (X p,0) = _
    exact Prod.ext rfl (add_zero _)
  let g' := g ∘ A
  have he : EqOn (g' ∘ forward Y) f S' := by
    intro x hx
    change g (A (forward Y x)) = f x
    rw [hAl]
    change g (X x-X p+X p,x.2) = f x
    rw [sub_add_cancel]
    exact hg (hsub hx)
  have ha' : a ∈ U' := ⟨ha,mem_ball_self hr⟩
  have hv' : v ∈ K' := ⟨hv,mem_ball_self hr⟩
  have hh := h hu'O (hUc.inter (convex_ball ..)) (hKc.inter (convex_ball ..)) hk'U ha' hv'
    hYjet hInv' hf' he k hk
  let y := forward Y p
  have hy : y ∈ (univ : Set E) ×ˢ K' := ⟨mem_univ _,hv'⟩
  have hAy : A y = forward X p := by
    rw [hAl]
    change (X p-X p+X p,v) = _
    rw [sub_add_cancel]
    rfl
  have hm : MapsTo A ((univ : Set E) ×ˢ K') (univ ×ˢ K) :=
    fun z hz ↦ ⟨mem_univ _,by rw [hAl]; exact hz.2.1⟩
  have hAffine := affine_iterated (f := g) (n := k) A
    (uniqueDiffOn_univ.prod hK) (uniqueDiffOn_univ.prod hk'U) hm hy (hgSmooth.of_le (by simp))
  change ‖iteratedFDerivWithin ℝ k g' (univ ×ˢ K') y‖ ≤ C*M at hh
  rw [hAffine,hAy] at hh
  have hlin : A.contLinear = ContinuousLinearMap.id ℝ (E × Q) := by
    change ContinuousLinearMap.id ℝ (E × Q) + 0 = _
    rw [add_zero]
  have hid : (iteratedFDerivWithin ℝ k g (univ ×ˢ K) (forward X p)).compContinuousLinearMap
      (fun _ ↦ A.contLinear) = iteratedFDerivWithin ℝ k g (univ ×ˢ K) (forward X p) := by
    rw [hlin]
    ext w
    rfl
  rwa [hid] at hh

/-- Uniform evaluation bounds in unit directions yield an operator-valued jet bound. -/
theorem operator_jet_of_unit {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set X} (hS : UniqueDiffOn ℝ S) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {f : X → E →L[ℝ] F} (hf : ContDiffOn ℝ ∞ f S)
    (h : ∀ v, ‖v‖ ≤ 1 → JetBound n S (fun z ↦ f z v) B) :
    JetBound n S f B := by
  refine ⟨hB,hf,fun k hk x hx ↦ ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro u
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hB (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)))
  intro v hv
  have he := (ContinuousLinearMap.apply ℝ F v).iteratedFDerivWithin_comp_left
    (hf x hx) hS hx (i := k) (by simp)
  have he' : (iteratedFDerivWithin ℝ k (fun y ↦ f y v) S x) u =
      ((iteratedFDerivWithin ℝ k f S x) u) v :=
    congrArg (fun A : X [×k]→L[ℝ] F ↦ A u) he
  rw [← he']
  exact ((iteratedFDerivWithin ℝ k (fun y ↦ f y v) S x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((h v hv.le).bound k hk x hx)
      (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)))

end GPFilament.StageResidualFamily

end
