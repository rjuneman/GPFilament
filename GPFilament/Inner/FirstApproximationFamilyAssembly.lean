/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationBounds
public import GPFilament.Inner.FirstApproximationFamilyCarrierJets
public import GPFilament.Inner.FirstApproximationFamilyGeometry
public import GPFilament.Inner.FirstApproximationFamilyInner

/-! # Assembly and pointwise identities of the dressed family -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve
open ProfileUpdate FarSource CurveStep TubeComparison FirstApproximationFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)


/-- Evaluation after rescaling gives back the fast field at every fast time. -/
theorem rescale_fast {P : Type} {c : ℝ} (hc : 0 < c) (a : P → Field) :
    (fun p x τ ↦ FarResidual.rescale c (a p) x (c*τ)) = a := by
  funext p x τ
  change a p x ((c*τ)/c) = a p x τ
  rw [mul_comm c τ, mul_div_cancel_right₀ _ hc.ne']

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem rescale_smooth {V : Set P} {T c : ℝ} (hc : 0 < c) {a : P → Field}
    (ha : IsSmoothSlabFamily V (T/c) a) :
    IsSmoothSlabFamily V T (fun p ↦ FarResidual.rescale c (a p)) :=
  ha.comp (show ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.1,z.2.1,z.2.2/c)) _ by fun_prop)
    (fun _ hz ↦ ⟨hz.1,hz.2.1,div_nonneg hz.2.2.1 hc.le,
      div_le_div_of_nonneg_right hz.2.2.2 hc.le⟩)

theorem dressed_smooth {V : Set P} {T : ℝ} {U : P → ℝ³ → ℝ → ℂ} {a b : P → Field}
    (hU : StageResidualFamily.Smooth V T U) (ha : IsSmoothSlabFamily V T a)
    (hb : IsSmoothSlabFamily V T b) :
    StageResidualFamily.Smooth V T (fun p ↦ outerCorrection (U p) (a p) (b p)) :=
  hU.mul (((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ha)).sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hb)).cexp)

theorem dressed_inner {w : ℝ → ℝ} {V : Set P} {ε T R ϱ L : ℝ}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : ProfileUpdate.Family (ℝ × P)}
    {U : P → ℝ³ → ℝ → ℂ} (hU : IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ Ξ U)
    (a b : P → Field) (v : ℝ × (ℝ × P)) (hv : v ∈ uSet (Icc 0 T ×ˢ V))
    (y : ℝ²) (hy : y ∈ ball 0 R) :
    let x := tubeLocation ε γ e₁ e₂ v y
    outerCorrection (U v.2.2) (a v.2.2) (b v.2.2) x v.2.1 =
      Complex.exp (κ v y + (Complex.I * (a v.2.2 x v.2.1 : ℂ) - b v.2.2 x v.2.1)) *
        innerFactor w (Ξ v) y := by
  intro x
  change U v.2.2 x v.2.1 * _ = _
  rw [show U v.2.2 x v.2.1 = _ from hU.inner v hv y hy, Complex.exp_add]
  ring

theorem dressed_outer {w : ℝ → ℝ} {V : Set P} {ε T R ϱ L : ℝ}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : ProfileUpdate.Family (ℝ × P)}
    {U : P → ℝ³ → ℝ → ℂ} (hU : IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ Ξ U)
    (a b : P → Field) (p : P) (hp : p ∈ V) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hx : ∀ s, 2/3*ϱ ≤ ‖x - γ s (t,p)‖) :
    outerCorrection (U p) (a p) (b p) x t =
      loopPhase L (γ · (t,p)) x * Complex.exp (Complex.I * (a p x t : ℂ) - b p x t) := by
  change U p x t * _ = _
  rw [hU.outer p hp x t ht hx]

theorem dressed_centre {w : ℝ → ℝ} (hw : IsVortexProfile w) {V : Set P} {ε T R R₁ ϱ L : ℝ}
    {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ : ProfileUpdate.Family (ℝ × P)}
    {U : P → ℝ³ → ℝ → ℂ} (hR : 0 < R) (hR₁ : 8 ≤ R₁)
    (hU : IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ
      (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) U)
    (a b : P → Field) (p : P) (hp : p ∈ V) (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
    outerCorrection (U p) (a p) (b p) (γ s (t,p)) t = 0 := by
  have h := hU.inner (s,t,p) ⟨mem_univ _,ht,hp⟩ 0 (mem_ball_self hR)
  have hΞ : cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,t,p) 0 = 0 := by
    unfold cutProfile innerCorrection
    rw [(firstCorrection_equation hw hR₁).2.1, mul_zero,mul_zero]
  have hV : GLSolvability.vortex w (0 : ℝ²) = 0 := by simp [GLSolvability.vortex]
  have hzero : U p (γ s (t,p)) t = 0 := by
    simpa [tubeLocation,tubePoint,innerFactor,hΞ,hV] using h
  change U p (γ s (t,p)) t * _ = 0
  rw [hzero,zero_mul]

theorem weighted_slab_jets {V : Set P} {T B : ℝ} {f : P → Field} {j N : ℕ} (hn : j ≤ N)
    (h : OnJets V j f (fun g ↦ Weighted T N B (fun x ↦ (Wave.bracket x)⁻¹) g)) :
    OnJets V j f (HasSlabBound T j B) := by
  intro q hq p hp v hv
  have H := h q hq p hp v hv
  exact ⟨H.2.1,fun k hk x t ht ↦ (H.2.2 k (hk.trans hn) x t ht).trans
    (mul_le_of_le_one_right H.2.1 ((inv_le_one₀ (zero_lt_one.trans_le (Wave.one_le_bracket x))).mpr (Wave.one_le_bracket x)))⟩

theorem slab_jets_mono {V : Set P} {T B B' : ℝ} {f : P → Field} {j m : ℕ}
    (hm : m ≤ j) (hB : B ≤ B') (h : OnJets V j f (HasSlabBound T j B)) :
    OnJets V m f (HasSlabBound T m B') := by
  intro q hq p hp v hv
  have H := h q (hq.trans hm) p hp v hv
  exact ⟨H.1.trans hB, fun i hi x t ht ↦ (H.2 i (hi.trans hm) x t ht).trans hB⟩

end GPFilament.FirstApproximationFamily
