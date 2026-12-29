/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepCoordinates
public import GPFilament.Inner.RelativePhaseUnique

/-! # Phase bounds and comparison at the endpoints of the curve family -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def paramAffine (A : Q →ᴬ[ℝ] P) : (ℝ × Q) →ᴬ[ℝ] ℝ × P :=
  { toFun := fun x ↦ (x.1,A x.2)
    linear := ((fst ℝ ℝ Q).prod (A.contLinear.comp (snd ℝ ℝ Q))).toLinearMap
    map_vadd' := fun x y ↦ by
      change (y.1+x.1,A (y.2+x.2)) = (y.1+x.1,A.contLinear y.2+A x.2)
      rw [show A (y.2+x.2) = A.contLinear y.2+A x.2 from A.map_vadd x.2 y.2]
    cont := continuous_fst.prodMk (A.continuous.comp continuous_snd) }

theorem paramAffine_norm (A : Q →ᴬ[ℝ] P) (hA : ‖A.contLinear‖ ≤ 1) :
    ‖(paramAffine A).contLinear‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change max ‖x.1‖ ‖A.contLinear x.2‖ ≤ 1*‖x‖
  rw [one_mul]
  exact max_le (norm_fst_le x) ((A.contLinear.le_opNorm x.2).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (norm_snd_le x)))

theorem phase_affine {K : Set P} {V : Set Q} {L ρ C : ℝ} {k : ℕ}
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (A : Q →ᴬ[ℝ] P) (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A V K)
    (hu : UniqueDiffOn ℝ K) (hv : UniqueDiffOn ℝ V)
    (hp : IsRelativePhase L ρ K γ e₁ e₂ Φ β) (hb : IsPhaseBounded L ρ k C K lam γ e₁ e₂ Φ β) :
    let γ' := fun s v ↦ γ s (A v)
    let e₁' := fun s v ↦ e₁ s (A v)
    let e₂' := fun s v ↦ e₂ s (A v)
    let Φ' := fun s v y ↦ Φ s (A v) y
    let β' := fun s v ↦ β s (A v)
    IsRelativePhase L ρ V γ' e₁' e₂' Φ' β' ∧
      IsPhaseBounded L ρ k C V (lam ∘ A) γ' e₁' e₂' Φ' β' := by
  intro γ' e₁' e₂' Φ' β'
  let H := paramAffine A
  have hMap : MapsTo H (uSet V) (uSet K) := fun _ hx ↦ ⟨hx.1,hm hx.2⟩
  have hNorm := paramAffine_norm A hA
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hu
  have hV : UniqueDiffOn ℝ (uSet V) := uniqueDiffOn_univ.prod hv
  have pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ℝ × P) → E} {D : ℝ}
      (hf : ContDiffOn ℝ ∞ f (uSet K)) (n : ℕ) {x : ℝ × Q} (hx : x ∈ uSet V)
      (hf' : ‖iteratedFDerivWithin ℝ n f (uSet K) (H x)‖ ≤ D) :
      ‖iteratedFDerivWithin ℝ n (f ∘ H) (uSet V) x‖ ≤ D :=
    (affine_iterated_bound H hU hV hMap hx (hf.of_le (by simp))).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hNorm)).trans hf')
  refine ⟨⟨fun v hv ↦ hp.phase _ (hm hv),fun v hv ↦ hp.periodic _ (hm hv),
    hp.smooth_axis.comp H.contDiff.contDiffOn hMap⟩,⟨?_,⟨?_,?_⟩⟩⟩
  · intro j hj hj' p hp'
    exact pull hp.smooth_axis j hp' (hb.axis j hj hj' _ (hMap hp'))
  · exact hb.rest.smooth.comp (H.contDiff.comp contDiff_fst |>.prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hMap hp.1,hp.2⟩)
  · intro j i hji s v hv' z hz hz'
    have hZ : z ∈ {y : ℝ² | 0 < ‖y‖ ∧ ‖y‖ < ρ} := ⟨hz,hz'⟩
    exact pull (partial_iterated_smooth hU
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
      hZ hb.rest.smooth i) j (x := (s,v)) ⟨mem_univ _,hv'⟩
        (hb.rest.bound j i hji s (A v) (hm hv') z hz hz')

theorem phase_congr {K : Set P} {L ρ C : ℝ} {k : ℕ}
    {lam lam' : P → ℝ} {γ e₁ e₂ γ' e₁' e₂' : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (he : ∀ v ∈ K, lam' v = lam v ∧ (γ' · v) = (γ · v) ∧ (e₁' · v) = (e₁ · v) ∧ (e₂' · v) = (e₂ · v))
    (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β) (hB : IsPhaseBounded L ρ k C K lam γ e₁ e₂ Φ β) :
    IsRelativePhase L ρ K γ' e₁' e₂' Φ β ∧ IsPhaseBounded L ρ k C K lam' γ' e₁' e₂' Φ β := by
  refine ⟨(CurveStep.phase_congr_zero he hΦ hB).1,⟨hB.axis,hB.rest.congr ?_⟩⟩
  intro s v hv z _ _
  rcases he v hv with ⟨h₀,h₁,h₂,h₃⟩
  rw [h₀,h₁,h₂,h₃]

set_option maxHeartbeats 1000000 in
theorem background_affine {K : Set P} {V : Set Q} {w : ℝ → ℝ} {n : ℕ} {B ε R : ℝ}
    {κ Ξ : Family P} (A : Q →ᴬ[ℝ] P) (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A V K)
    (hu : UniqueDiffOn ℝ K) (hv : UniqueDiffOn ℝ V)
    (hf : IsSmallBackground w n B ε K R κ Ξ) :
    IsSmallBackground w n B ε V R (fun v y ↦ κ (paramAffine A v) y) (fun v y ↦ Ξ (paramAffine A v) y) := by
  let H := paramAffine A
  have hNorm : ‖H.contLinear‖ ≤ 1 := paramAffine_norm A hA
  have hMap : MapsTo H (uSet V) (uSet K) := fun _ hx ↦ ⟨hx.1,hm hx.2⟩
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hu
  have hV : UniqueDiffOn ℝ (uSet V) := uniqueDiffOn_univ.prod hv
  have pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ℝ × P) → ℝ² → E}
      {C p : ℝ} (h : IsSymbol n C p (uSet K) (ball 0 R) f) :
      IsSymbol n C p (uSet V) (ball 0 R) (fun v y ↦ f (H v) y) :=
    TubeComparison.pull_symbol H hNorm hMap hV hU isOpen_ball h
  have hS : Smooth V (ball 0 R) (fun v y ↦ κ (H v) y) := by
    let Z (z : (ℝ × Q) × ℝ²) := (H z.1,z.2)
    have hZ : ContDiff ℝ ∞ Z := (H.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact hf.smooth.comp hZ.contDiffOn (fun z hz ↦ ⟨hMap hz.1,hz.2⟩)
  refine ⟨hS,pull hf.modulus,fun j ↦ pull (hf.normal j),pull hf.along,?_,
    TubeComparison.pull_field H hNorm hMap hV hU hf.correction⟩
  intro u h'u
  have hAu : ‖A.contLinear u‖ ≤ 1 :=
    (A.contLinear.le_opNorm u).trans ((mul_le_mul hA h'u (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine symbol_congr (pull (hf.param _ hAu)) (fun z hz ↦ ?_)
  let g (p : P) := κ (z.1.1,p) z.2
  have hg : ContDiffOn ℝ ∞ g K :=
    (smooth_section_right (f := κ) hf.smooth hz.2).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,hp⟩)
  have he := ((hg _ (hm hz.1.2)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have HD := (he.comp z.1.2 A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hv _ hz.1.2)
  exact (congrArg (fun L : Q →L[ℝ] ℂ ↦ L u) HD).symm

set_option maxHeartbeats 1000000 in
theorem background_congr {K : Set P} {w : ℝ → ℝ} {n : ℕ} {B ε R : ℝ}
    {κ κ' Ξ Ξ' : Family P} (hR : 5 ≤ R)
    (hκ : EqOn (uncurry κ) (uncurry κ') (uSet K ×ˢ ball 0 R))
    (hΞ : EqOn (uncurry Ξ) (uncurry Ξ') (uSet K ×ˢ ball 0 R))
    (hf : IsSmallBackground w n B ε K R κ Ξ) : IsSmallBackground w n B ε K R κ' Ξ' := by
  have eqF (v : ℝ × P) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ ball 0 R) : Ξ v y = Ξ' v y :=
    hΞ (x := (v,y)) ⟨hv,hy⟩
  have H := TubeComparison.field_congr (w := w) (S := uSet K) (R := R)
    (f := Ξ) (g := Ξ') hf.correction hR eqF
  constructor
  · exact hf.smooth.congr (fun z hz ↦ (hκ hz).symm)
  · exact symbol_congr hf.modulus (fun z hz ↦ congrArg Complex.re (hκ hz))
  · intro j
    exact symbol_congr (hf.normal j) (D_congr isOpen_ball hκ 0 (.normal j))
  · exact symbol_congr hf.along (D_congr isOpen_ball hκ 0 .along)
  · intro u hu
    exact symbol_congr (hf.param u hu) (D_congr isOpen_ball hκ u .time)
  · exact H

end GPFilament.TubeStep
