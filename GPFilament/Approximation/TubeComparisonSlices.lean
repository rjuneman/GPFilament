/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualOperator
public import GPFilament.Approximation.WaveResidualBackground
public import GPFilament.Phase.Derivatives

/-! # Affine restrictions to the slices of a moving tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TubeComparison

open SymbolCalculus PhaseKernel ProfileUpdate ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P Q E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pull_symbol {S : Set P} {S' : Set Q} {D : Set ℝ²} {n : ℕ} {B p : ℝ}
    {f : Q → ℝ² → E} (A : P →ᴬ[ℝ] Q) (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A S S')
    (hS : UniqueDiffOn ℝ S) (hS' : UniqueDiffOn ℝ S') (hD : IsOpen D)
    (hf : IsSymbol n B p S' D f) : IsSymbol n B p S D (fun v y ↦ f (A v) y) := by
  let F : P × ℝ² →ᴬ[ℝ] Q × ℝ² :=
    { toFun := fun x ↦ (A x.1,x.2)
      linear := (A.contLinear.prodMap (ContinuousLinearMap.id ℝ ℝ²)).toLinearMap
      map_vadd' := fun x y ↦ by
        change (A (y.1 + x.1),y.2+x.2) = (A.contLinear y.1 + A x.1,y.2+x.2)
        rw [show A (y.1+x.1) = A.contLinear y.1 + A x.1 from A.map_vadd x.1 y.1]
      cont := (A.continuous.comp continuous_fst).prodMk continuous_snd }
  have hF : ‖F.contLinear‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change max ‖A.contLinear x.1‖ ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact max_le ((A.contLinear.le_opNorm x.1).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (norm_fst_le x))) (norm_snd_le x)
  refine ⟨hf.smooth.comp F.contDiff.contDiffOn (fun x hx ↦ ⟨hm hx.1,hx.2⟩),?_⟩
  intro v hv y hy i hi
  have H := affine_iterated_bound (n := i) F (domain_uniqueDiff hS' hD y)
    (domain_uniqueDiff hS hD y) (fun x hx ↦ ⟨hm hx.1,hx.2⟩) (center_mem hv hy)
    ((smooth_rescale hf.smooth y).of_le (by simp))
  exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hF)).trans
    (symbol_bound hf (hm hv) hy hi))

def annulus (R : ℝ) : Set ℝ² := {y | 1 < ‖y‖ ∧ ‖y‖ < R}

theorem annulus_open (R : ℝ) : IsOpen (annulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem pull_field {w : ℝ → ℝ} {S : Set P} {S' : Set Q} {R B p q : ℝ} {n : ℕ}
    {f : Q → ℝ² → ℂ} (A : P →ᴬ[ℝ] Q) (hA : ‖A.contLinear‖ ≤ 1) (hm : MapsTo A S S')
    (hS : UniqueDiffOn ℝ S) (hS' : UniqueDiffOn ℝ S') (hf : IsFieldSymbol w n B p q S' R f) :
    IsFieldSymbol w n B p q S R (fun v y ↦ f (A v) y) :=
  ⟨pull_symbol A hA hm hS hS' isOpen_ball hf.core,
    pull_symbol A hA hm hS hS' (annulus_open R) hf.phase,
    pull_symbol A hA hm hS hS' (annulus_open R) hf.amplitude⟩

def endpointParam (σ : ℝ) : (ℝ × P) →ᴬ[ℝ] ℝ × (P × ℝ) :=
  { toFun := fun v ↦ (v.1,v.2,σ)
    linear := ((fst ℝ ℝ P).prod ((snd ℝ ℝ P).prod (0 : (ℝ × P) →L[ℝ] ℝ))).toLinearMap
    map_vadd' := fun x y ↦ by simp [Prod.add_def]
    cont := continuous_fst.prodMk (continuous_snd.prodMk continuous_const) }

def endpoint (σ : ℝ) : (ℝ × (ℝ × P)) →ᴬ[ℝ] ℝ × (ℝ × (P × ℝ)) :=
  { toFun := fun v ↦ (v.1,v.2.1,v.2.2,σ)
    linear := ((fst ℝ ℝ (ℝ × P)).prod
      ((endpointParam (P := P) σ).contLinear.comp (snd ℝ ℝ (ℝ × P)))).toLinearMap
    map_vadd' := fun x y ↦ by
      change (y.1+x.1,y.2.1+x.2.1,y.2.2+x.2.2,σ) =
        (y.1,y.2.1,y.2.2,(0:ℝ)) + (x.1,x.2.1,x.2.2,σ)
      simp [Prod.add_def]
    cont := continuous_fst.prodMk ((endpointParam (P := P) σ).continuous.comp continuous_snd) }

theorem endpoint_apply (σ : ℝ) (v : ℝ × (ℝ × P)) :
    endpoint σ v = (v.1,v.2.1,v.2.2,σ) := rfl

theorem endpoint_norm (σ : ℝ) : ‖(endpoint (P := P) σ).contLinear‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(x.1,x.2.1,x.2.2,(0:ℝ))‖ ≤ 1*‖x‖
  simp [Prod.norm_def]

def forget : (ℝ × (ℝ × (P × ℝ))) →L[ℝ] ℝ × (ℝ × P) :=
  (fst ℝ ℝ (ℝ × (P × ℝ))).prod
    (((fst ℝ ℝ (P × ℝ)).prod ((fst ℝ P ℝ).comp (snd ℝ ℝ (P × ℝ)))).comp
      (snd ℝ ℝ (ℝ × (P × ℝ))))

theorem forget_norm : ‖(forget (P := P))‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2.1‖) ≤ 1*max ‖x.1‖ (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖))
  rw [one_mul]
  exact max_le_max le_rfl (max_le_max le_rfl (le_max_left _ _))

theorem endpoint_map {K : Set P} {T A σ : ℝ} (hσ : σ ∈ Icc 0 A) :
    MapsTo (endpoint σ) (univ ×ˢ (Icc 0 T ×ˢ K)) (univ ×ˢ (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))) :=
  fun _ hx ↦ ⟨hx.1,hx.2.1,hx.2.2,hσ⟩

theorem endpoint_smooth {K : Set P} {T A σ : ℝ} {D : Set ℝ²}
    {f : Family (ℝ × (P × ℝ))} (hσ : σ ∈ Icc 0 A)
    (hf : Smooth (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) D f) :
    Smooth (Icc 0 T ×ˢ K) D (fun v y ↦ f (endpoint σ v) y) := by
  let F (z : (ℝ × (ℝ × P)) × ℝ²) := (endpoint σ z.1,z.2)
  have hF : ContDiff ℝ ∞ F := by
    unfold F
    exact (((endpoint (P := P) σ).contDiff (n := ∞)).comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (ℝ × (ℝ × P)) × ℝ² → ℝ × (ℝ × P)))).prodMk
      contDiff_snd
  have hm : MapsTo F ((uSet (Icc 0 T ×ˢ K)) ×ˢ D)
      ((uSet (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))) ×ˢ D) :=
    fun _ hx ↦ ⟨endpoint_map hσ hx.1,hx.2⟩
  exact hf.comp hF.contDiffOn hm

theorem slice_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : Set P} {T A σ ε a R : ℝ}
    {γ e₁ e₂ : ℝ → ℝ × (P × ℝ) → ℝ³}
    {κ Ξ : Family (ℝ × (P × ℝ))} {U : TubeCoefficients (ℝ × (P × ℝ))}
    {V : TubeCoefficients (ℝ × P)}
    (hσ : σ ∈ Icc 0 A)
    (hU : IsCurveOperator ε a R T (K ×ˢ Icc 0 A) γ e₁ e₂ U)
    (hV : IsCurveOperator ε a R T K (fun s v ↦ γ s (endpointParam σ v))
      (fun s v ↦ e₁ s (endpointParam σ v)) (fun s v ↦ e₂ s (endpointParam σ v)) V)
    (hκ : Smooth (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) (ball 0 R) κ)
    (hΞ : Smooth (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) (ball 0 R) Ξ)
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) {y : ℝ²} (hy : y ∈ ball 0 R) :
    stageResidual w V (Icc 0 T ×ˢ K) (fun x z ↦ κ (endpoint σ x) z) (fun x z ↦ Ξ (endpoint σ x) z) v y =
      stageResidual w U (Icc 0 T ×ˢ (K ×ˢ Icc 0 A)) κ Ξ (endpoint σ v) y := by
  let S := Icc 0 T ×ˢ (K ×ˢ Icc 0 A)
  let g (v : ℝ × (ℝ × (P × ℝ))) (y : ℝ²) := Complex.exp (κ v y)*innerFactor w (Ξ v) y
  have hW : Smooth S (ball 0 R) (vortexFamily w) :=
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hg : Smooth S (ball 0 R) g := by
    unfold g innerFactor
    exact hκ.cexp.mul ((hW.add (cutPart_smooth hΞ)).mul (logFamily_smooth hw isOpen_ball hΞ).cexp)
  have he := (hV (fun v y ↦ g (endpoint σ v) y) (endpoint_smooth hσ hg) v.1 v.2.1 hv.2.1 v.2.2 hv.2.2 y hy).symm.trans
    (hU g hg v.1 v.2.1 hv.2.1 (v.2.2,σ) ⟨hv.2.2,hσ⟩ y hy)
  exact congrArg (fun z : ℂ ↦ z / Complex.exp (κ (endpoint σ v) y + logPart w (Ξ (endpoint σ v)) y)) he

end GPFilament.TubeComparison
