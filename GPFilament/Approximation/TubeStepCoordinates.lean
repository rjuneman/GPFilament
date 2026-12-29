/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStep
public import GPFilament.Approximation.CurveStepEndpoint
public import GPFilament.Approximation.TubeComparison

/-! # Transfer of tube data between the interpolation, its endpoints, and real time -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev tubeTimes (T : ℝ) : Set (ℝ × Unit) := Icc 0 T ×ˢ univ

def addUnit : ℝ →L[ℝ] ℝ × Unit := (ContinuousLinearMap.id ℝ ℝ).prod 0

def enter : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × Unit) :=
  (fst ℝ ℝ ℝ).prod (addUnit.comp (snd ℝ ℝ ℝ))

def leave : (ℝ × (ℝ × Unit)) →L[ℝ] ℝ × ℝ :=
  (fst ℝ ℝ (ℝ × Unit)).prod ((fst ℝ ℝ Unit).comp (snd ℝ ℝ (ℝ × Unit)))

theorem enter_apply (v : ℝ × ℝ) : enter v = (v.1,v.2,()) := rfl
theorem leave_apply (v : ℝ × (ℝ × Unit)) : leave v = (v.1,v.2.1) := rfl

theorem norm_enter : ‖enter‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun ⟨s,t⟩ ↦ ?_
  rw [enter_apply]
  simp [Prod.norm_def]

theorem norm_leave : ‖leave‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun ⟨s,t,u⟩ ↦ ?_
  cases u
  rw [leave_apply]
  simp [Prod.norm_def]

theorem enter_maps (T : ℝ) : MapsTo enter (uSet (Icc 0 T)) (uSet (tubeTimes T)) :=
  fun _ h ↦ ⟨h.1,h.2,mem_univ _⟩

theorem leave_maps (T : ℝ) : MapsTo leave (uSet (tubeTimes T)) (uSet (Icc 0 T)) :=
  fun _ h ↦ ⟨h.1,h.2.1⟩

theorem time_unique {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (tubeTimes T) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ

theorem enter_field {T R B a b : ℝ} {w : ℝ → ℝ} {k : ℕ} {f : Family (ℝ × Unit)}
    (hT : 0 < T) (h : IsFieldSymbol w k B a b (uSet (tubeTimes T)) R f) :
    IsFieldSymbol w k B a b (uSet (Icc 0 T)) R (fun v y ↦ f (enter v) y) :=
  pull_field enter.toContinuousAffineMap (show ‖enter.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_enter)
    (enter_maps T) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (uniqueDiffOn_univ.prod (time_unique hT)) h

theorem leave_field {T R B a b : ℝ} {w : ℝ → ℝ} {k : ℕ} {f : Family ℝ}
    (hT : 0 < T) (h : IsFieldSymbol w k B a b (uSet (Icc 0 T)) R f) :
    IsFieldSymbol w k B a b (uSet (tubeTimes T)) R (fun v y ↦ f (leave v) y) :=
  pull_field leave.toContinuousAffineMap (show ‖leave.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_leave)
    (leave_maps T) (uniqueDiffOn_univ.prod (time_unique hT)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) h

theorem pull_family {P Q E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set P} {V : Set Q} {m : ℕ} {M : ℕ → ℝ} {f : ℝ → P → E}
    (A : Q →ᴬ[ℝ] P) (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A V K)
    (hV : UniqueDiffOn ℝ V) (hK : UniqueDiffOn ℝ K) (h : IsBoundedFamily m M K f) :
    IsBoundedFamily m M V (fun s t ↦ f s (A t)) := by
  let F : (ℝ × Q) →ᴬ[ℝ] ℝ × P :=
    { toFun := fun x ↦ (x.1,A x.2)
      linear := ((fst ℝ ℝ Q).prod (A.contLinear.comp (snd ℝ ℝ Q))).toLinearMap
      map_vadd' := fun x y ↦ by
        change (y.1+x.1,A (y.2+x.2)) = (y.1+x.1,A.contLinear y.2+A x.2)
        rw [show A (y.2+x.2) = A.contLinear y.2+A x.2 from A.map_vadd x.2 y.2]
      cont := continuous_fst.prodMk (A.continuous.comp continuous_snd) }
  have hF : ‖F.contLinear‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change max ‖x.1‖ ‖A.contLinear x.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact max_le (norm_fst_le x) ((A.contLinear.le_opNorm x.2).trans
      ((mul_le_of_le_one_left (norm_nonneg x.2) hA).trans (norm_snd_le x)))
  have hMap : MapsTo F (uSet V) (uSet K) := fun _ hx ↦ ⟨hx.1,hm hx.2⟩
  refine ⟨h.smooth.comp F.contDiff.contDiffOn hMap,fun j hj x hx ↦ ?_⟩
  have H := affine_iterated_bound (n := j) F (uniqueDiffOn_univ.prod hK)
    (uniqueDiffOn_univ.prod hV) hMap hx (h.smooth.of_le (by simp))
  exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hF)).trans
    (h.bound j hj _ (hMap hx)))

theorem endpointParam_norm (σ : ℝ) : ‖(endpointParam (P := Unit) σ).contLinear‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun ⟨t,u⟩ ↦ ?_
  cases u
  change ‖(t,(),(0:ℝ))‖ ≤ 1*‖(t,())‖
  simp [Prod.norm_def]

set_option maxHeartbeats 1000000 in
theorem tube_endpoint {L m T A σ : ℝ} {n : ℕ} {M : ℕ → ℝ}
    {lam : CurveStep.Parameter → ℝ} {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    (hT : 0 < T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    (h : IsTubeFamily L n M m (CurveStep.params T A) lam γ e₁ e₂) :
    IsTubeFamily L n M m (tubeTimes T) (lam ∘ endpointParam σ)
      (fun s v ↦ γ s (endpointParam σ v)) (fun s v ↦ e₁ s (endpointParam σ v))
      (fun s v ↦ e₂ s (endpointParam σ v)) := by
  have hm : MapsTo (endpointParam (P := Unit) σ) (tubeTimes T) (CurveStep.params T A) :=
    fun _ hv ↦ ⟨hv.1,hv.2,hσ⟩
  have pull {f : ℝ → CurveStep.Parameter → ℝ³} (hf : IsBoundedFamily n M (CurveStep.params T A) f) :=
    pull_family (P := CurveStep.Parameter) (Q := ℝ × Unit) (f := f)
      (endpointParam (P := Unit) σ) (endpointParam_norm σ) hm (time_unique hT) (CurveStep.params_unique hT hA) hf
  exact ⟨fun _ hv ↦ h.framed _ (hm hv),fun _ hv ↦ h.periodic _ (hm hv),fun _ hv ↦ h.chord _ (hm hv),
    pull h.curve,pull h.fst,pull h.snd⟩

theorem endpoint_velocity {T A σ c : ℝ} {M : ℕ → ℝ} {n : ℕ}
    {f : ℝ → CurveStep.Parameter → ℝ³}
    (hT : 0 < T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (CurveStep.params T A)))
    (h : IsBoundedFamily n M (CurveStep.params T A)
      (fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (CurveStep.params T A) v (1,0))) :
    IsBoundedFamily n M (tubeTimes T)
      (fun s v ↦ c⁻¹ • fderivWithin ℝ (fun p ↦ f s (endpointParam σ p)) (tubeTimes T) v (1,0)) := by
  let E := endpointParam (P := Unit) σ
  have hm : MapsTo E (tubeTimes T) (CurveStep.params T A) := fun _ hv ↦ ⟨hv.1,hv.2,hσ⟩
  have H := pull_family E (endpointParam_norm σ) hm (time_unique hT) (CurveStep.params_unique hT hA) h
  refine CurveStep.family_congr H (fun x hx ↦ ?_)
  have hf' := ((CurveStep.smooth_param_slice hf x.1) _ (hm hx.2)).differentiableWithinAt (by simp)
  have he := (hf'.hasFDerivWithinAt.comp x.2 E.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
    (time_unique hT _ hx.2)
  exact congrArg (fun L : (ℝ × Unit) →L[ℝ] ℝ³ ↦ c⁻¹ • L (1,0)) he

theorem endpoint_velocities {T A σ c : ℝ} {M : ℕ → ℝ} {n N : ℕ}
    {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    (hT : 0 < T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A) (hn : n ≤ N)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (uSet (CurveStep.params T A)))
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (uSet (CurveStep.params T A)))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (uSet (CurveStep.params T A)))
    (h : ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → CurveStep.Parameter → ℝ³)),
      IsBoundedFamily N M (CurveStep.params T A)
        (fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (CurveStep.params T A) v (1,0))) :
    let E := endpointParam (P := Unit) σ
    ∀ F ∈ ({(fun s v ↦ γ s (E v)), (fun s v ↦ e₁ s (E v)), (fun s v ↦ e₂ s (E v))} :
      Set (ℝ → ℝ × Unit → ℝ³)),
      IsBoundedFamily n M (tubeTimes T) fun s v ↦ c⁻¹ • fderivWithin ℝ (F s) (tubeTimes T) v (1,0) := by
  intro E F hF
  rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hF :
    F = (fun s v ↦ γ s (E v)) ∨ F = (fun s v ↦ e₁ s (E v)) ∨ F = (fun s v ↦ e₂ s (E v)))
    with rfl | rfl | rfl
  · exact endpoint_velocity hT hA hσ hγ (InnerField.boundedFamily_order (h γ (by simp)) hn)
  · exact endpoint_velocity hT hA hσ h₁ (InnerField.boundedFamily_order (h e₁ (by simp)) hn)
  · exact endpoint_velocity hT hA hσ h₂ (InnerField.boundedFamily_order (h e₂ (by simp)) hn)

theorem stage_scales {L T r ρ G d : ℝ} {N : ℕ → ℝ} {b : ℝ → Background} {S : StageSetting} {k : ℕ}
    (h : IsStageSetting L T r ρ N b k G S) (hδ : S.δ ≤ d) (hd : d ≤ 1/2)
    (hSmall : S.ε * G ≤ 1/16) :
    IsStageScale G S.ε S.R (Icc 0 S.T) ∧ S.ε*S.R ≤ d ∧ S.R ≤ S.δ/S.ε := by
  have he := h.scale.1
  have hG := h.logs.1
  have hϱ := h.scale.2.2.2.2.1
  have hϱ' := h.scale.2.2.2.2.2
  have hProd : 1 ≤ G*S.ϱ := h.logs.2.2.2.2.2.1
  have hR : S.ε*S.R = 5*S.ϱ/4 := by unfold StageSetting.R; field_simp
  have hδ' := hϱ'.trans (hδ.trans hd)
  have heR : S.ε*S.R ≤ d := by rw [hR]; exact hϱ'.trans hδ
  have h' : 20 ≤ S.R := by
    apply (le_of_mul_le_mul_left _ he)
    rw [hR]
    have hpos : 0 < G := zero_lt_one.trans_le hG
    apply (le_of_mul_le_mul_left _ hpos)
    nlinarith only [hSmall,hProd]
  refine ⟨⟨convex_Icc 0 S.T,uniqueDiffOn_Icc h.scale.2.2.1,hG,he,
    hSmall.trans (by norm_num),h',?_,?_,h.logs.2.2.2.2.1⟩,heR,?_⟩
  · rw [mul_add,mul_one,hR]
    linarith [h.scale.2.1]
  · have H : G*S.ϱ ≤ G*(5*S.ϱ/4) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [mul_assoc,hR]
    exact hProd.trans H
  · exact (le_div_iff₀ he).mpr (by rw [mul_comm,hR]; exact hϱ')

end GPFilament.TubeStep
