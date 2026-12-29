/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbolLocal

/-! # Bounds for the inverse of a family of finite-dimensional charts -/

@[expose] public noncomputable section

open Set Metric Filter Function ContinuousLinearMap
open scoped Topology ContDiff NNReal

namespace GPFilament.TransferSymbol

open PhaseKernel

variable {H X P : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private def fiberPart : ((H × P) →L[ℝ] X) →L[ℝ] (H →L[ℝ] X) :=
  (compL ℝ H (H × P) X).flip (inl ℝ H P)

private def paramPart : ((H × P) →L[ℝ] X) →L[ℝ] ((X × P) →L[ℝ] X) :=
  (compL ℝ (X × P) (H × P) X).flip ((inr ℝ H P).comp (snd ℝ X P))

private def liftPart : ((X × P) →L[ℝ] H) →L[ℝ] ((X × P) →L[ℝ] H × P) :=
  compL ℝ (X × P) H (H × P) (inl ℝ H P)

/-- The inverse derivative has a finite-dimensional inverse in its upper row. -/
private def inverseJac (G : H × P → X) (U : Set H) (K : Set P) (q : H × P) : (X × P) →L[ℝ] H × P :=
  let D := fderivWithin ℝ G (U ×ˢ K) q
  let A := (fiberPart D).inverse
  liftPart (A.comp (fst ℝ X P - paramPart D)) + (inr ℝ H P).comp (snd ℝ X P)

private theorem inverseJac_left (G : H × P → X) (U : Set H) (K : Set P) (q : H × P)
    {b : H ≃L[ℝ] X} (hb : fiberDeriv G U K q = (b : H →L[ℝ] X)) :
    LeftInverse (inverseJac G U K q) ((fderivWithin ℝ G (U ×ˢ K) q).prod (snd ℝ H P)) := by
  intro w
  let D := fderivWithin ℝ G (U ×ˢ K) q
  have he : D w - D (0,w.2) = b w.1 := by
    calc
      _ = D (w - (0,w.2)) := (map_sub _ _ _).symm
      _ = D (w.1,0) := by congr 1; ext <;> simp
      _ = _ := congrFun (congrArg (fun A : H →L[ℝ] X ↦ (A : H → X)) hb) w.1
  have hrw : fiberPart D = (b : H →L[ℝ] X) := hb
  change ((fiberPart D).inverse (D w - D (0,w.2)),(0 : P)) + ((0 : H),w.2) = w
  rw [hrw,inverse_equiv,he]
  change (b.symm (b w.1),(0 : P)) + ((0 : H),w.2) = w
  rw [b.symm_apply_apply]
  ext <;> simp

private theorem compact_invertible [FiniteDimensional ℝ H] [FiniteDimensional ℝ X]
    (B D : ℝ) : ∃ T : Set (H →L[ℝ] X), IsCompact T ∧
      T ⊆ range ((↑) : (H ≃L[ℝ] X) → H →L[ℝ] X) ∧
      ∀ e : H ≃L[ℝ] X, ‖(e : H →L[ℝ] X)‖ ≤ B → ‖(e.symm : X →L[ℝ] H)‖ ≤ D →
        (e : H →L[ℝ] X) ∈ T := by
  let Z : Set ((H →L[ℝ] X) × (X →L[ℝ] H)) :=
    {q | q.2.comp q.1 = ContinuousLinearMap.id ℝ H} ∩
      {q | q.1.comp q.2 = ContinuousLinearMap.id ℝ X}
  have hZ : IsClosed Z := (isClosed_eq (continuous_snd.clm_comp continuous_fst) continuous_const).inter
    (isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const)
  let Q := (closedBall 0 B ×ˢ closedBall 0 D : Set ((H →L[ℝ] X) × (X →L[ℝ] H))) ∩ Z
  have hQ : IsCompact Q := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right hZ
  refine ⟨Prod.fst '' Q,hQ.image continuous_fst,?_ ,?_⟩
  · rintro _ ⟨⟨a,b⟩,hq,rfl⟩
    have h₁ : LeftInverse b a := fun x ↦ DFunLike.congr_fun hq.2.1 x
    have h₂ : RightInverse b a := fun x ↦ DFunLike.congr_fun hq.2.2 x
    exact ⟨{ toLinearEquiv := { a.toLinearMap with invFun := b, left_inv := h₁, right_inv := h₂ }
             continuous_toFun := a.continuous
             continuous_invFun := b.continuous },rfl⟩
  · intro e he he'
    refine ⟨((e : H →L[ℝ] X),(e.symm : X →L[ℝ] H)),⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · simpa only [mem_closedBall,dist_zero_right] using he
    · simpa only [mem_closedBall,dist_zero_right] using he'
    · exact ⟨by ext x; exact e.symm_apply_apply x,by ext x; exact e.apply_symm_apply x⟩

private theorem inverseJac_bound [FiniteDimensional ℝ H] [FiniteDimensional ℝ X]
    (N : ℕ) {B D : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {G : H × P → X} {U : Set H} {K : Set P}, UniqueDiffOn ℝ (U ×ˢ K) →
      JetBound (N+1) (U ×ˢ K) G B →
      (∀ q ∈ U ×ˢ K, ∃ e : H ≃L[ℝ] X,
        fiberDeriv G U K q = (e : H →L[ℝ] X) ∧ ‖(e.symm : X →L[ℝ] H)‖ ≤ D) →
      JetBound N (U ×ˢ K) (inverseJac G U K) C := by
  let A := fiberPart (H := H) (X := X) (P := P)
  let P' := paramPart (H := H) (X := X) (P := P)
  let F' := fst ℝ X P
  let S' := (inr ℝ H P).comp (snd ℝ X P)
  let L' := liftPart (H := H) (X := X) (P := P)
  let Ω := range ((↑) : (H ≃L[ℝ] X) → H →L[ℝ] X)
  have hΩ : IsOpen Ω := ContinuousLinearEquiv.isOpen
  let : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have hi : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (H →L[ℝ] X) → X →L[ℝ] H) Ω := by
    rintro _ ⟨e,rfl⟩
    exact (contDiffAt_map_inverse e).contDiffWithinAt
  obtain ⟨T,hT,hTΩ,hTmem⟩ := compact_invertible (H := H) (X := X) (‖A‖*B) D
  obtain ⟨CI,hCI,hEst⟩ := compose_compact_model (H := H × P) hΩ hT hTΩ hi N (mul_nonneg (norm_nonneg A) hB)
  let B' := ‖F'‖ + ‖-P'‖ * B
  let mulMap := compL ℝ (X × P) X H
  let C := ‖L'‖ * ((2:ℝ)^N * CI * B') + ‖S'‖
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro G U K hu hG hInv
  have hD : JetBound N (U ×ˢ K) (fderivWithin ℝ G (U ×ˢ K)) B := by
    refine ⟨hB,hG.smooth.fderivWithin hu (by simp),?_⟩
    intro j hj q hq
    rw [norm_iteratedFDerivWithin_fderivWithin hu hq]
    exact hG.bound (j+1) (by omega) q hq
  have hA := hD.clm A hu
  have ha : MapsTo (A ∘ fderivWithin ℝ G (U ×ˢ K)) (U ×ˢ K) T := by
    intro q hq
    obtain ⟨e,he,hD⟩ := hInv q hq
    change fiberDeriv G U K q ∈ T
    rw [he]
    refine hTmem e ?_ hD
    rw [← he]
    simpa only [norm_iteratedFDerivWithin_zero,Function.comp_apply,A,fiberPart,fiberDeriv,
      flip_apply,compL_apply] using hA.bound 0 (Nat.zero_le _) q hq
  have hc := hEst hu ha hA
  have hP := (JetBound.const (N := N) (S := U ×ˢ K) F').add (hD.clm (-P') hu) hu
  have hcomp := hc.bilinear mulMap hP hu
  have hcomp' := hcomp.mono (D := (2:ℝ)^N * CI * B') (by
    have H := norm_compL_le ℝ (X × P) X H
    rw [← one_mul ((2:ℝ)^N * CI * B'),← mul_assoc,← mul_assoc]
    gcongr)
  refine ((hcomp'.clm L' hu).add (JetBound.const S') hu).congr ?_
  intro q hq
  simp [inverseJac,A,F',P',L',S',mulMap,Function.comp_def,sub_eq_add_neg]

private theorem jets_of_inverse_derivative (N : ℕ) (B : ℝ) :
    ∃ C ≥ 1, ∀ {S : Set (X × P)} {T : Set (H × P)}
      {I : X × P → H × P} {J : H × P → (X × P) →L[ℝ] H × P},
      UniqueDiffOn ℝ S → UniqueDiffOn ℝ T → MapsTo I S T →
      JetBound N T J B → ContDiffOn ℝ ∞ I S → EqOn (fderivWithin ℝ I S) (J ∘ I) S →
      ∀ j, 1 ≤ j → j ≤ N → ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j I S x‖ ≤ C := by
  induction N with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro S T I J hS hT hI hJ hs he j hj hj' x hx
    omega
  | succ N ih =>
    obtain ⟨C,hC,h⟩ := ih
    let C' := max C (N.factorial * B * C^N)
    refine ⟨C',hC.trans (le_max_left _ _),?_⟩
    intro S T I J hS hT hI hJ hs he j hj hj' x hx
    have hlow i (hi : 1 ≤ i) (hi' : i ≤ N) :=
      h hS hT hI (hJ.of_le_order (Nat.le_succ _)) hs he i hi hi' x hx
    by_cases hjN : j ≤ N
    · exact (hlow j hj hjN).trans (le_max_left _ _)
    have heq : j = N+1 := by omega
    rw [heq,← norm_iteratedFDerivWithin_fderivWithin hS hx,he.iteratedFDerivWithin N hx]
    refine (norm_iteratedFDerivWithin_comp_le hJ.smooth hs (by simp : (N : ℕ∞ω) ≤ ∞)
      hT hS hI hx (fun i hi ↦ hJ.bound i (hi.trans (Nat.le_succ _)) _ (hI hx))
      (fun i hi hi' ↦ (hlow i hi hi').trans ?_)).trans (le_max_right _ _)
    simpa only [pow_one] using pow_le_pow_right₀ hC hi

/-- Positive-order jets of the local inverse are controlled by the forward jets
and a uniform bound for the inverse of the spatial derivative. -/
theorem local_inverse_jet [FiniteDimensional ℝ H] [FiniteDimensional ℝ X] [NontrivialTopology H]
    (N : ℕ) {B D : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 1, ∀ {G : H × P → X} {U : Set H} {K : Set P} {a : H} {v : P},
      IsOpen U → Convex ℝ U → Convex ℝ K → UniqueDiffOn ℝ K → a ∈ U → v ∈ K →
      JetBound (N+1) (U ×ˢ K) G B →
      (∀ q ∈ U ×ˢ K, ∃ e : H ≃L[ℝ] X,
        fiberDeriv G U K q = (e : H →L[ℝ] X) ∧ ‖(e.symm : X →L[ℝ] H)‖ ≤ D) →
      ∃ V : Set (X × P), IsOpen V ∧ forward G (a,v) ∈ V ∧
        ∃ I : X × P → H × P, I (forward G (a,v)) = (a,v) ∧
          MapsTo I (V ∩ univ ×ˢ K) (U ×ˢ K) ∧
          ContDiffOn ℝ ∞ I (V ∩ univ ×ˢ K) ∧
          (∀ x ∈ V ∩ univ ×ˢ K, forward G (I x) = x) ∧
          ∀ j, 1 ≤ j → j ≤ N → ∀ x ∈ V ∩ univ ×ˢ K,
            ‖iteratedFDerivWithin ℝ j I (V ∩ univ ×ˢ K) x‖ ≤ C := by
  obtain ⟨A,_,hJet⟩ := inverseJac_bound (H := H) (X := X) (P := P) N (D := D) hB
  obtain ⟨C,hC,hBound⟩ := jets_of_inverse_derivative (H := H) (X := X) (P := P) N A
  refine ⟨C,hC,?_⟩
  intro G U K a v hU hUC hKC hK ha hv hG hInv
  have hT := hU.uniqueDiffOn.prod hK
  have hLip : LipschitzOnWith ⟨B,hB⟩ G (U ×ˢ K) := by
    apply (hUC.prod hKC).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun q hq ↦ (hG.smooth.differentiableOn (by simp) q hq).hasFDerivWithinAt)
    intro q hq
    have H := hG.bound 1 (by omega) q hq
    apply NNReal.coe_le_coe.mp
    change ‖fderivWithin ℝ G (U ×ˢ K) q‖ ≤ B
    have hh := norm_iteratedFDerivWithin_fderivWithin (f := G) (n := 0) hT hq
    rw [norm_iteratedFDerivWithin_zero] at hh
    exact hh.le.trans H
  obtain ⟨b,hb,_⟩ := hInv (a,v) ⟨ha,hv⟩
  let : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  obtain ⟨V,hV,hVx,I,hIx,hI,hIC,he⟩ := local_rightInverse hU ha hv hG.smooth hK hLip hb
  let S := V ∩ (univ : Set X) ×ˢ K
  have hS : UniqueDiffOn ℝ S := by
    rw [show S = ((univ : Set X) ×ˢ K) ∩ V from inter_comm ..]
    exact (uniqueDiffOn_univ.prod hK).inter hV
  have hJ := hJet hT hG hInv
  have hi (x : X × P) (hx : x ∈ S) :
      HasFDerivWithinAt I (inverseJac G U K (I x)) S x := by
    obtain ⟨e,he',_⟩ := hInv (I x) (hI hx)
    have hforward : HasFDerivWithinAt (forward G)
        ((fderivWithin ℝ G (U ×ˢ K) (I x)).prod (snd ℝ H P)) (U ×ˢ K) (I x) :=
      ((hG.smooth.differentiableOn (by simp) (I x) (hI hx)).hasFDerivWithinAt).prodMk
        (snd ℝ H P).hasFDerivWithinAt
    have H := hforward.of_comp_of_leftInverse ((hIC x hx).tendsto_nhdsWithin hI)
      (hasFDerivWithinAt_id x S) (eventuallyEq_of_mem self_mem_nhdsWithin he)
      (inverseJac_left G U K (I x) he') hx
    simpa only [ContinuousLinearMap.comp_id] using H
  have hder : EqOn (fderivWithin ℝ I S) (inverseJac G U K ∘ I) S :=
    fun x hx ↦ (hi x hx).fderivWithin (hS x hx)
  have hIs : ContDiffOn ℝ ∞ I S := by
    apply contDiffOn_infty.mpr
    intro j
    induction j with
    | zero => exact contDiffOn_zero.mpr hIC
    | succ j ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hS]
      refine ⟨fun x hx ↦ (hi x hx).differentiableWithinAt,by simp,?_⟩
      exact ((hJ.smooth.of_le (by simp)).comp ih hI).congr hder
  exact ⟨V,hV,hVx,I,hIx,hI,hIs,he,hBound hS hT hI hJ hIs hder⟩

end GPFilament.TransferSymbol

end
