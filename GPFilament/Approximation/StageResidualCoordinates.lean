/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbolInverse

/-! # Simultaneous scaling of a moving tube chart and the ambient variables -/

@[expose] public noncomputable section

open Set Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageResidual

open PhaseKernel TransferSymbol

variable {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a chart centered at `q₀`, a unit change of normalized time corresponds to a change `ε / c` in fast time. -/
def chartChange (ε c : ℝ) (q₀ : H × ℝ) : H × ℝ →ᴬ[ℝ] H × ℝ :=
  ((ε • fst ℝ H ℝ).prod ((ε/c) • snd ℝ H ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (H × ℝ) q₀

theorem chartChange_apply (ε c : ℝ) (q₀ q : H × ℝ) :
    chartChange ε c q₀ q = (ε • q.1 + q₀.1,(ε/c)*q.2 + q₀.2) := rfl

private theorem chartChange_linear (ε c : ℝ) (q₀ q : H × ℝ) :
    (chartChange ε c q₀).contLinear q = (ε • q.1,(ε/c)*q.2) := by
  change (((ε • fst ℝ H ℝ).prod ((ε/c) • snd ℝ H ℝ)) + 0) q = _
  rw [add_zero]
  rfl

theorem chartChange_norm {ε c : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c) (hεc : ε ≤ 2*c)
    (q₀ : H × ℝ) : ‖(chartChange ε c q₀).contLinear‖ ≤ 2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  rw [chartChange_linear]
  rw [Prod.norm_def, norm_smul, norm_mul, Real.norm_of_nonneg hε.le,
    Real.norm_of_nonneg (div_nonneg hε.le hc.le)]
  exact max_le
    (mul_le_mul (hε₁.trans (by norm_num)) (norm_fst_le x) (norm_nonneg _) (by norm_num))
    (mul_le_mul ((div_le_iff₀ hc).mpr hεc) (norm_snd_le x) (norm_nonneg _) (by norm_num))

/-- The spatial part of the normalized moving chart. Its derivative in normalized time is the physical velocity. -/
def normalizedChart (ε c : ℝ) (q₀ : H × ℝ) (X : H × ℝ → E) (q : H × ℝ) : E :=
  ε⁻¹ • (X (chartChange ε c q₀ q) - X q₀)

def rateColumn : E →L[ℝ] ((H × ℝ) →L[ℝ] E) :=
  (smulRightL ℝ ℝ ℝ (H × ℝ) E) (snd ℝ H ℝ)

def spaceColumns : (H →L[ℝ] E) →L[ℝ] ((H × ℝ) →L[ℝ] E) :=
  (compL ℝ (H × ℝ) H E).flip (fst ℝ H ℝ)

theorem normalizedChart_derivative {ε c : ℝ} (hε : 0 < ε)
    {q₀ q : H × ℝ} {S V : Set (H × ℝ)} (hV : UniqueDiffOn ℝ V)
    (hm : MapsTo (chartChange ε c q₀) V S) (hq : q ∈ V) {X : H × ℝ → E}
    (hX : ContDiffOn ℝ ∞ X S) :
    let a := chartChange ε c q₀ q
    fderivWithin ℝ (normalizedChart ε c q₀ X) V q =
      spaceColumns ((fderivWithin ℝ X S a).comp (inl ℝ H ℝ)) +
        rateColumn (c⁻¹ • fderivWithin ℝ X S a (0,1)) := by
  dsimp only
  let A := chartChange ε c q₀
  let J := fderivWithin ℝ X S (A q)
  have hD := ((hX.differentiableOn (by simp) _ (hm hq)).hasFDerivWithinAt.comp q
    A.hasFDerivAt.hasFDerivWithinAt hm).sub_const (X q₀)
  have he := (hD.const_smul ε⁻¹).fderivWithin (hV q hq)
  rw [show fderivWithin ℝ (normalizedChart ε c q₀ X) V q = ε⁻¹ • J.comp A.contLinear from he]
  apply ContinuousLinearMap.ext
  intro v
  change ε⁻¹ • J (A.contLinear v) =
    J (v.1,0) + v.2 • (c⁻¹ • J (0,1))
  have hv : (ε • v.1,(ε/c)*v.2) = ε • ((v.1,0) + (v.2/c) • ((0,1) : H × ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.smul_snd, Prod.snd_add, zero_add, smul_eq_mul, mul_one]
      ring
  rw [chartChange_linear, hv,map_smul,smul_smul,inv_mul_cancel₀ hε.ne',one_smul,map_add,map_smul,smul_smul]
  rw [div_eq_mul_inv]

/-- Uniform jets of the spatial Jacobian and the physical velocity give uniform positive-order jets of the normalized chart. -/
theorem normalizedChart_jet {N : ℕ} {ε c C D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c) (hεc : ε ≤ 2*c)
    {q₀ : H × ℝ} {S V : Set (H × ℝ)} (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hm : MapsTo (chartChange ε c q₀) V S) {X : H × ℝ → E} (hX : ContDiffOn ℝ ∞ X S)
    (hJ : JetBound N S (fun a ↦ (fderivWithin ℝ X S a).comp (inl ℝ H ℝ)) C)
    (hR : JetBound N S (fun a ↦ c⁻¹ • fderivWithin ℝ X S a (0,1)) D)
    (hValue : ∀ q ∈ V, ‖normalizedChart ε c q₀ X q‖ ≤ 1) :
    JetBound (N+1) V (normalizedChart ε c q₀ X)
      (1 + (‖spaceColumns (H := H) (E := E)‖ * C + ‖rateColumn (H := H) (E := E)‖ * D) * 2^N) := by
  let A := chartChange ε c q₀
  let J := fun a ↦ (fderivWithin ℝ X S a).comp (inl ℝ H ℝ)
  let R := fun a ↦ c⁻¹ • fderivWithin ℝ X S a (0,1)
  let P := fun a ↦ spaceColumns (J a) + rateColumn (R a)
  have hP := (hJ.clm spaceColumns hS).add (hR.clm rateColumn hS) hS
  have hp := hP.nonneg
  have hF : ContDiffOn ℝ ∞ (normalizedChart ε c q₀ X) V :=
    ((hX.comp A.contDiff.contDiffOn hm).sub contDiffOn_const).const_smul ε⁻¹
  refine ⟨add_nonneg zero_le_one (mul_nonneg hp (by positivity)), hF, ?_⟩
  intro k hk q hq
  cases k with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero]
    exact (hValue q hq).trans (le_add_of_nonneg_right (mul_nonneg hp (by positivity)))
  | succ k =>
    have he : EqOn (fderivWithin ℝ (normalizedChart ε c q₀ X) V) (P ∘ A) V :=
      fun x hx ↦ normalizedChart_derivative hε hV hm hx hX
    rw [← norm_iteratedFDerivWithin_fderivWithin hV hq, he.iteratedFDerivWithin k hq]
    refine (affine_iterated_bound A hS hV hm hq
      (hP.smooth.of_le (by simp : (k : ℕ∞ω) ≤ ∞))).trans ?_
    have hK : k ≤ N := by omega
    refine (mul_le_mul (hP.bound k hK (A q) (hm hq)) ?_ (pow_nonneg (norm_nonneg A.contLinear) k) hp).trans
      (le_add_of_nonneg_left (by norm_num))
    exact (pow_le_pow_left₀ (norm_nonneg _) (chartChange_norm hε hε₁ hc hεc q₀) k).trans
      (pow_le_pow_right₀ (by norm_num) hK)

/-- The spatial derivative of the normalized chart is exactly the original spatial derivative. -/
theorem normalizedChart_fiberDeriv {ε c : ℝ} (hε : 0 < ε)
    {q₀ q : H × ℝ} {S : Set (H × ℝ)} {V : Set H} {K : Set ℝ}
    (hV : UniqueDiffOn ℝ (V ×ˢ K))
    (hm : MapsTo (chartChange ε c q₀) (V ×ˢ K) S) (hq : q ∈ V ×ˢ K)
    {X : H × ℝ → E} (hX : ContDiffOn ℝ ∞ X S) :
    fiberDeriv (normalizedChart ε c q₀ X) V K q =
      (fderivWithin ℝ X S (chartChange ε c q₀ q)).comp (inl ℝ H ℝ) := by
  unfold fiberDeriv
  rw [normalizedChart_derivative hε hV hm hq hX]
  apply ContinuousLinearMap.ext
  intro v
  change (fderivWithin ℝ X S (chartChange ε c q₀ q)) (v,0) +
    (0:ℝ) • (c⁻¹ • fderivWithin ℝ X S (chartChange ε c q₀ q) (0,1)) = _
  rw [zero_smul,add_zero]
  rfl

/-- Transfer a normalized tube jet to the normalized ambient slab. The zeroth-order value of the inverse coordinates does not enter the bound. -/
theorem normalized_transfer {H E F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NontrivialTopology H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {B D : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {X : H × ℝ → E} {U : Set H} {K : Set ℝ}
      {a : H} {v : ℝ} {f : H × ℝ → F} {g : E × ℝ → F} {M : ℝ},
      IsOpen U → Convex ℝ U → Convex ℝ K → UniqueDiffOn ℝ K → a ∈ U → v ∈ K →
      JetBound (N+1) (U ×ˢ K) X B →
      (∀ q ∈ U ×ˢ K, ∃ e : H ≃L[ℝ] E,
        fiberDeriv X U K q = (e : H →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] H)‖ ≤ D) →
      JetBound N (U ×ˢ K) f M → EqOn (g ∘ forward X) f (U ×ˢ K) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k g (univ ×ˢ K) (forward X (a,v))‖ ≤ C*M := by
  obtain ⟨A,hA,hInv⟩ :=
    local_inverse_jet (H := H) (X := E) (P := ℝ) N (D := D) hB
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

end GPFilament.StageResidual
