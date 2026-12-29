/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualCoordinates

/-! # Local transfer from rescaled moving coordinates to physical space-time -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageResidual

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {H E F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NontrivialTopology H] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Divide both physical coordinates by the same core scale. -/
def physicalChartChange (ε : ℝ) (p₀ : E × ℝ) : E × ℝ →ᴬ[ℝ] E × ℝ :=
  (ε • ContinuousLinearMap.id ℝ (E × ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (E × ℝ) p₀

omit [FiniteDimensional ℝ E] in
private theorem physicalChartChange_apply (ε : ℝ) (p₀ p : E × ℝ) :
    physicalChartChange ε p₀ p = ε • p + p₀ := rfl

omit [FiniteDimensional ℝ E] in
private theorem physicalChartChange_linear (ε : ℝ) (p₀ : E × ℝ) :
    (physicalChartChange ε p₀).contLinear = ε • ContinuousLinearMap.id ℝ (E × ℝ) := by
  change (ε • ContinuousLinearMap.id ℝ (E × ℝ)) + 0 = _
  rw [add_zero]

/-- A local normalized chart bound transfers all derivatives without paying separately for the movement of the chart and the change to physical time. -/
theorem transfer_local {N : ℕ} {B D : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {ε c T M : ℝ} {a₀ : H} {v₀ : ℝ} {X : H × ℝ → E}
      {U : Set H} {K : Set ℝ} {u : H × ℝ → F} {f : E × ℝ → F},
      0 < ε → 0 < c → 0 < T → v₀ ∈ Icc 0 T →
      IsOpen U → Convex ℝ U → Convex ℝ K → UniqueDiffOn ℝ K → 0 ∈ U → 0 ∈ K →
      K =ᶠ[𝓝 0] Icc (-c*v₀/ε) ((c*T-c*v₀)/ε) →
      let Xₙ := normalizedChart ε c (a₀,v₀) X
      let S := (univ : Set E) ×ˢ Icc 0 (c*T)
      JetBound (N+1) (U ×ˢ K) Xₙ B →
      (∀ q ∈ U ×ˢ K, ∃ e : H ≃L[ℝ] E,
        fiberDeriv Xₙ U K q = (e : H →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] H)‖ ≤ D) →
      JetBound N (U ×ˢ K) u M → ContDiffOn ℝ ∞ f S →
      (∀ q ∈ U ×ˢ K,
        f (X (chartChange ε c (a₀,v₀) q), c*(chartChange ε c (a₀,v₀) q).2) = u q) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k f S (X (a₀,v₀),c*v₀)‖ ≤ C*M / ε^k := by
  obtain ⟨C,hC,hTransfer⟩ :=
    normalized_transfer (H := H) (E := E) (F := F) N (D := D) hB
  refine ⟨C,hC,?_⟩
  intro ε c T M a₀ v₀ X U K u f hε hc hT hv₀ hU hUC hKC hK ha hv hKnear Xₙ S
    hX hInv hu hf he k hk
  let p₀ : E × ℝ := (X (a₀,v₀),c*v₀)
  let A := physicalChartChange ε p₀
  let g := f ∘ A
  have hA0 : A 0 = p₀ := by simp [A,physicalChartChange_apply]
  have hX0 : forward Xₙ ((0:H),(0:ℝ)) = (0:E × ℝ) := by
    simp [forward,Xₙ,normalizedChart,chartChange_apply]
  have heq : EqOn (g ∘ forward Xₙ) u (U ×ˢ K) := by
    intro q hq
    have H := he q hq
    change f (A (forward Xₙ q)) = u q
    rw [← H]
    congr 1
    rw [show A (forward Xₙ q) = ε • forward Xₙ q + p₀ from physicalChartChange_apply ..]
    apply Prod.ext
    · change ε • (ε⁻¹ • (X (chartChange ε c (a₀,v₀) q) - X (a₀,v₀))) + X (a₀,v₀) = _
      rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul,sub_add_cancel]
    · change ε*q.2 + c*v₀ = _
      rw [chartChange_apply]
      dsimp only
      field_simp [hc.ne']
  have h := hTransfer hU hUC hKC hK ha hv hX hInv hu heq k hk
  rw [hX0] at h
  let K' := Icc (-c*v₀/ε) ((c*T-c*v₀)/ε)
  have hK' : UniqueDiffOn ℝ K' := uniqueDiffOn_Icc (by rw [div_lt_div_iff_of_pos_right hε]; nlinarith [mul_pos hc hT])
  have h0 : (0:ℝ) ∈ K' := by
    refine ⟨div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hc.le hv₀.1]) hε.le,?_⟩
    exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hv₀.2 hc.le)) hε.le
  have hnear : (univ : Set E) ×ˢ K =ᶠ[𝓝 (0:E × ℝ)] univ ×ˢ K' := by
    have H := (show Tendsto (Prod.snd : E × ℝ → ℝ) (𝓝 0) (𝓝 0)
      from continuous_snd.continuousAt).eventually hKnear
    filter_upwards [H] with x hx
    simpa only [mem_prod,mem_univ,true_and] using hx
  rw [iteratedFDerivWithin_congr_set hnear] at h
  have hm : MapsTo A ((univ : Set E) ×ˢ K') S := by
    intro p hp
    refine ⟨mem_univ _,?_⟩
    have hlo := (div_le_iff₀ hε).mp hp.2.1
    have hhi := (le_div_iff₀ hε).mp hp.2.2
    change ε*p.2 + c*v₀ ∈ Icc 0 (c*T)
    exact ⟨by linarith,by linarith⟩
  have hAffine := affine_iterated A (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (mul_pos hc hT)))
    (uniqueDiffOn_univ.prod hK') hm (show (0:E × ℝ) ∈ (univ : Set E) ×ˢ K' from ⟨mem_univ _,h0⟩) (hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  change iteratedFDerivWithin ℝ k g (univ ×ˢ K') 0 = _ at hAffine
  rw [hAffine,hA0,physicalChartChange_linear] at h
  have heqJet :
      (iteratedFDerivWithin ℝ k f S p₀).compContinuousLinearMap
        (fun _ ↦ ε • ContinuousLinearMap.id ℝ (E × ℝ)) =
        ε^k • iteratedFDerivWithin ℝ k f S p₀ := by
    apply ContinuousMultilinearMap.ext
    intro z
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDerivWithin ℝ k f S p₀ (fun i ↦ ε • z i) =
      ε^k • iteratedFDerivWithin ℝ k f S p₀ z
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDerivWithin ℝ k f S p₀).map_smul_univ (fun _ ↦ ε) z
  rw [heqJet,norm_smul,Real.norm_of_nonneg (pow_nonneg hε.le _)] at h
  exact (le_div_iff₀ (pow_pos hε k)).mpr (by rwa [mul_comm])

private def profileChange (ε c : ℝ) (q₀ : (ℝ × ℝ²) × ℝ) :
    (ℝ × ℝ²) × ℝ →ᴬ[ℝ] (ℝ × ℝ) × ℝ² :=
  (((ε • (fst ℝ ℝ ℝ²).comp (fst ℝ (ℝ × ℝ²) ℝ)).prod ((ε/c) • snd ℝ (ℝ × ℝ²) ℝ)).prod
      ((snd ℝ ℝ ℝ²).comp (fst ℝ (ℝ × ℝ²) ℝ))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ((ℝ × ℝ²) × ℝ) ((q₀.1.1,q₀.2),ε⁻¹ • q₀.1.2)

private theorem profileChange_apply (ε c : ℝ) (q₀ q : (ℝ × ℝ²) × ℝ) :
    profileChange ε c q₀ q = ((ε*q.1.1+q₀.1.1,(ε/c)*q.2+q₀.2),q.1.2+ε⁻¹ • q₀.1.2) := rfl

private theorem profileChange_norm {ε c : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c) (hεc : ε ≤ 2*c)
    (q₀ : (ℝ × ℝ²) × ℝ) : ‖(profileChange ε c q₀).contLinear‖ ≤ 2 := by
  refine opNorm_le_bound _ (by norm_num) fun q ↦ ?_
  let L := (((ε • (fst ℝ ℝ ℝ²).comp (fst ℝ (ℝ × ℝ²) ℝ)).prod
      ((ε/c) • snd ℝ (ℝ × ℝ²) ℝ)).prod ((snd ℝ ℝ ℝ²).comp (fst ℝ (ℝ × ℝ²) ℝ)))
  change ‖(L+0) q‖ ≤ _
  rw [add_zero]
  change ‖((ε*q.1.1,(ε/c)*q.2),q.1.2)‖ ≤ _
  simp only [Prod.norm_def, norm_mul, Real.norm_of_nonneg hε.le,
    Real.norm_of_nonneg (div_nonneg hε.le hc.le)]
  have he : ε ≤ 2 := by linarith
  have hc' : ε/c ≤ 2 := (div_le_iff₀ hc).mpr hεc
  have hx : ‖q.1.1‖ ≤ max ‖q.1‖ ‖q.2‖ := (norm_fst_le q.1).trans (le_max_left _ _)
  have hy : ‖q.1.2‖ ≤ max ‖q.1‖ ‖q.2‖ := (norm_snd_le q.1).trans (le_max_left _ _)
  rw [← Prod.norm_def, ← Prod.norm_def]
  exact max_le
    (max_le (mul_le_mul he hx (norm_nonneg _) (by norm_num))
      (mul_le_mul hc' (norm_snd_le q) (norm_nonneg _) (by norm_num)))
    (hy.trans (le_mul_of_one_le_left (norm_nonneg q) (by norm_num)))

/-- A profile in core coordinates transfers to the physical field with a loss of one inverse core scale per mixed derivative. -/
theorem tube_transfer (N : ℕ) {B D V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) :
    ∃ C ≥ 0, ∀ {ε c T R M : ℝ} {a₀ : ℝ × ℝ²} {v₀ : ℝ} {X : (ℝ × ℝ²) × ℝ → E}
      {u : (ℝ × ℝ) × ℝ² → F} {f : E × ℝ → F},
      0 < ε → ε ≤ 1 → 0 < c → ε ≤ 2*c → 0 < T →
      v₀ ∈ Icc 0 T → a₀.2 ∈ ball 0 (ε*R) →
      let U := (univ : Set ℝ) ×ˢ ball (0:ℝ²) (ε*R)
      let S := U ×ˢ Icc 0 T
      let S' := (univ : Set E) ×ˢ Icc 0 (c*T)
      ContDiffOn ℝ ∞ X S →
      JetBound N S (fun q ↦ fiberDeriv X U (Icc 0 T) q) B →
      JetBound N S (fun q ↦ c⁻¹ • fderivWithin ℝ X S q (0,1)) V →
      (∀ q ∈ S, ∃ e : (ℝ × ℝ²) ≃L[ℝ] E,
        fiberDeriv X U (Icc 0 T) q = (e : (ℝ × ℝ²) →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] (ℝ × ℝ²))‖ ≤ D) →
      JetBound N (((univ : Set ℝ) ×ˢ Icc 0 T) ×ˢ ball 0 R) u M →
      ContDiffOn ℝ ∞ f S' →
      (∀ q ∈ S, f (X q,c*q.2) = u ((q.1.1,q.2),ε⁻¹ • q.1.2)) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k f S' (X (a₀,v₀),c*v₀)‖ ≤ C*M / ε^k := by
  let B' := 1 + (‖spaceColumns (H := ℝ × ℝ²) (E := E)‖ * B +
    ‖rateColumn (H := ℝ × ℝ²) (E := E)‖ * V) * 2^N
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  obtain ⟨C,hC,hTransfer⟩ :=
    transfer_local (H := ℝ × ℝ²) (E := E) (F := F) (N := N) (D := D) hB'
  refine ⟨C*2^N,by positivity,?_⟩
  intro ε c T R M a₀ v₀ X u f hε hε₁ hc hεc hT hv₀ ha₀ U S S' hX hJ hV' hInv hu hf he k hk
  let K := Icc (-c*v₀/ε) ((c*T-c*v₀)/ε)
  let A := chartChange ε c (a₀,v₀)
  let U' := (fun x : ℝ × ℝ² ↦ ε • x + a₀) ⁻¹' U
  have h0K : (0:ℝ) ∈ K :=
    ⟨div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hc.le hv₀.1]) hε.le,
      div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hv₀.2 hc.le)) hε.le⟩
  have h0U : (0:ℝ × ℝ²) ∈ U' := by
    change ε • (0:ℝ × ℝ²) + a₀ ∈ U
    simpa only [smul_zero,zero_add] using (show a₀ ∈ U from ⟨mem_univ _,ha₀⟩)
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hUc : Convex ℝ U := convex_univ.prod (convex_ball ..)
  have hU'o : IsOpen U' := hU.preimage (by fun_prop)
  have hU'c : Convex ℝ U' := hUc.affine_preimage
    ((ε • ContinuousLinearMap.id ℝ (ℝ × ℝ²)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ²) a₀).toAffineMap
  have hm : MapsTo A (U' ×ˢ K) S := by
    intro q hq
    have qlo := (div_le_iff₀ hε).mp hq.2.1
    have qhi := (le_div_iff₀ hε).mp hq.2.2
    have hτ : (ε/c)*q.2+v₀ ∈ Icc 0 T := by
      constructor
      · apply (le_of_mul_le_mul_left · hc)
        rw [mul_zero,show c*((ε/c)*q.2+v₀) = ε*q.2+c*v₀ by field_simp [hc.ne']]
        nlinarith
      · apply (le_of_mul_le_mul_left · hc)
        rw [show c*((ε/c)*q.2+v₀) = ε*q.2+c*v₀ by field_simp [hc.ne']]
        nlinarith
    exact ⟨hq.1,hτ⟩
  let Y := normalizedChart ε c (a₀,v₀) X
  have hY : ContinuousOn Y (U' ×ˢ K) :=
    ((hX.continuousOn.comp A.continuous.continuousOn hm).sub continuousOn_const).const_smul ε⁻¹
  have hY₀ : Y 0 = 0 := by simp [Y,normalizedChart,chartChange_apply]
  have hYball := (hY (0:((ℝ × ℝ²) × ℝ)) ⟨h0U,h0K⟩).tendsto
    (isOpen_ball.mem_nhds (show Y 0 ∈ ball (0:E) 1 by rw [hY₀]; norm_num))
  obtain ⟨r,hr,hLocal⟩ := Metric.mem_nhdsWithin_iff.mp hYball
  let U₁ := U' ∩ ball 0 r
  let K₁ := K ∩ ball 0 r
  have hKU : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (by rw [div_lt_div_iff_of_pos_right hε]; nlinarith [mul_pos hc hT])
  have hU₁ := hU'o.inter (isOpen_ball (x := (0:ℝ × ℝ²)) (ε := r))
  have hK₁ := hKU.inter (isOpen_ball (x := (0:ℝ)) (ε := r))
  have hU₁K₁ := hU₁.uniqueDiffOn.prod hK₁
  have hsub : U₁ ×ˢ K₁ ⊆ U' ×ˢ K := prod_mono inter_subset_left inter_subset_left
  have hm₁ := hm.mono_left hsub
  have hval (q) (hq : q ∈ U₁ ×ˢ K₁) : ‖Y q‖ ≤ 1 := by
    have hs : q ∈ ball (0:((ℝ × ℝ²) × ℝ)) r ∩ (U' ×ˢ K) := by
      refine ⟨?_,hsub hq⟩
      change q ∈ ball ((0:ℝ × ℝ²),(0:ℝ)) r
      rw [← ball_prod_same]
      exact ⟨hq.1.2,hq.2.2⟩
    exact (mem_ball_zero_iff.mp (hLocal hs)).le
  have hJet := normalizedChart_jet hε hε₁ hc hεc (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hT))
    hU₁K₁ hm₁ hX hJ hV' hval
  have hInv₁ q (hq : q ∈ U₁ ×ˢ K₁) : ∃ e : (ℝ × ℝ²) ≃L[ℝ] E,
      fiberDeriv Y U₁ K₁ q = (e : (ℝ × ℝ²) →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] (ℝ × ℝ²))‖ ≤ D := by
    unfold Y
    rw [normalizedChart_fiberDeriv hε hU₁K₁ hm₁ hq hX]
    exact hInv (A q) (hm₁ hq)
  let P := profileChange ε c (a₀,v₀)
  have hp_eq (q) :
      P q = (((A q).1.1,(A q).2),ε⁻¹ • (A q).1.2) := by
    rw [profileChange_apply,chartChange_apply]
    have hn : ε⁻¹ • (ε • q.1.2+a₀.2) = q.1.2+ε⁻¹ • a₀.2 := by
      rw [smul_add,smul_smul,inv_mul_cancel₀ hε.ne',one_smul]
    change ((ε*q.1.1+a₀.1,(ε/c)*q.2+v₀),q.1.2+ε⁻¹ • a₀.2) =
      ((ε*q.1.1+a₀.1,(ε/c)*q.2+v₀),ε⁻¹ • (ε • q.1.2+a₀.2))
    rw [hn]
  have hPm : MapsTo P (U₁ ×ˢ K₁) (((univ : Set ℝ) ×ˢ Icc 0 T) ×ˢ ball 0 R) := by
    intro q hq
    rw [hp_eq]
    refine ⟨⟨mem_univ _,(hm₁ hq).2⟩,?_⟩
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul,div_lt_iff₀ hε]
    simpa only [mul_comm] using mem_ball_zero_iff.mp (hm₁ hq).1.2
  have hPnorm := profileChange_norm hε hε₁ hc hεc (a₀,v₀)
  have hprofile : JetBound N (U₁ ×ˢ K₁) (u ∘ P) (2^N*M) := by
    refine ⟨by positivity [hu.nonneg],hu.smooth.comp P.contDiff.contDiffOn hPm,?_⟩
    intro j hj q hq
    have H := affine_iterated_bound P ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)).prod
      isOpen_ball.uniqueDiffOn) hU₁K₁ hPm hq (hu.smooth.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    exact H.trans ((mul_le_mul (hu.bound j hj _ (hPm hq))
      ((pow_le_pow_left₀ (norm_nonneg _) hPnorm j).trans (pow_le_pow_right₀ (by norm_num) hj))
      (by positivity) hu.nonneg).trans_eq (mul_comm M _))
  have hnear : K₁ =ᶠ[𝓝 (0:ℝ)] K := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : (0:ℝ) ∈ ball 0 r)] with q hq
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hq⟩⟩
  have H := hTransfer hε hc hT hv₀ hU₁ (hU'c.inter (convex_ball ..))
    ((convex_Icc ..).inter (convex_ball ..)) hK₁ ⟨h0U,mem_ball_self hr⟩
    ⟨h0K,mem_ball_self hr⟩ hnear hJet hInv₁ hprofile hf (fun q hq ↦ by
      change _ = u (P q)
      rw [hp_eq]
      exact he (A q) (hm₁ hq)) k hk
  simpa only [mul_assoc] using H

end GPFilament.StageResidual
