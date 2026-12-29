/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualPhysical
public import GPFilament.Approximation.WaveResidualSplitting
public import GPFilament.Approximation.WaveResidualVortex

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Data (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (w : ℝ → ℝ) (k : ℕ) where
  (K : Set P)
  (ε c T R G A A' C : ℝ)
  (γ e₁ e₂ : ℝ → ℝ × P → ℝ³)
  (κ Ξ : Family (ℝ × P))
  (U : P → ℝ³ → ℝ → ℂ)
  (a H₁ H₂ : P → ℝ³ → ℝ → ℝ)
  (co : TubeCoefficients (ℝ × P))
  hc : 0 < c
  hT : 0 < T
  hK : UniqueDiffOn ℝ K
  hε : ε ≤ 1
  hA : 0 ≤ A
  hA₁ : A ≤ 1
  hA' : 0 ≤ A'
  hA'₁ : A' ≤ 1
  hprev : ε^2*A' ≤ A
  hC : 1 ≤ C
  scale : IsStageScale G ε R (Icc 0 T ×ˢ K)
  op : IsSmallOperator (k+2) G ε (Icc 0 T ×ˢ K) R co
  bg : IsSmallBackground w (k+2) G ε (Icc 0 T ×ˢ K) R κ Ξ
  Usmooth : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (U q)) (univ ×ˢ Icc 0 (c*T))
  Hsmooth : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (H₂ q)) (univ ×ˢ Icc 0 (c*T))
  asmooth : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × P) ↦ a p.2 x (c*p.1))
    (univ ×ˢ (Icc 0 T ×ˢ K))
  aphysical : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (a q)) (univ ×ˢ Icc 0 (c*T))
  Jphysical : ∀ q ∈ K, ContDiffOn ℝ ∞ (uncurry (fastDeriv ε (c*T) (a q))) (univ ×ˢ Icc 0 (c*T))
  factor : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
    materialFamily ε c γ e₁ e₂ U v y = Complex.exp (κ v y)*innerFactor w (Ξ v) y
  ajets : MaterialPhaseJets (k+2) (Icc 0 T ×ˢ K) (ball 0 R) ε A C
    (complexCast (realMaterial ε c γ e₁ e₂ a))
  Jjets : MaterialPhaseJets (k+2) (Icc 0 T ×ˢ K) (ball 0 R) ε A C
    (complexCast (realMaterial ε c γ e₁ e₂ (fun q ↦ fastDeriv ε (c*T) (a q))))
  Hjets : IsSymbol (k+2) (ε^4*A'*G) 2 (uSet (Icc 0 T ×ˢ K)) (ball 0 R)
    (complexCast (realMaterial ε c γ e₁ e₂ H₂))
  Hzero : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y, ‖y‖ < 6 → realMaterial ε c γ e₁ e₂ H₂ v y = 0
  wave : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
    let x := materialPoint ε γ e₁ e₂ v y
    let t := c*v.2.1
    let q := v.2.2;
    -fastDeriv ε (c*T) (fastDeriv ε (c*T) (a q)) x t + (Δ (a q · t)) x =
      fastDeriv ε (c*T) (H₂ q) x t/(√2*ε)+
        ⟪phaseGradient (U q · t) x,gradient (H₂ q · t) x⟫_ℝ-H₁ q x t/ε^2
  transport : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
    TransportAt ε c T γ e₁ e₂ co K (ball 0 R) v y

variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

abbrev Data.S := Icc 0 d.T ×ˢ d.K
abbrev Data.V := ball (0:ℝ²) d.R
abbrev Data.V₀ (_d : Data P w k) := ball (0:ℝ²) 5
abbrev Data.V₁ := {y : ℝ² | 3 < ‖y‖ ∧ ‖y‖ < d.R}
abbrev Data.mu : Family (ℝ × P) := d.κ+logFamily w d.Ξ
def Data.W (_d : Data P w k) : Family (ℝ × P) := vortexFamily w
abbrev Data.h : Family (ℝ × P) := d.W+cutPart d.Ξ
abbrev Data.F (f : P → ℝ³ → ℝ → ℝ) := realMaterial d.ε d.c d.γ d.e₁ d.e₂ f
abbrev Data.f (f : P → ℝ³ → ℝ → ℝ) := complexCast (d.F f)
abbrev Data.J (q : P) := fastDeriv d.ε (d.c*d.T) (d.a q)
abbrev Data.b (q : P) := outerAmplitude d.ε (d.c*d.T) (d.H₂ q) (d.a q)
abbrev Data.jet (f : Family (ℝ × P)) (j : Direction) := D d.S d.co.τ j f
abbrev Data.q (v : ℝ × (ℝ × P)) (y : ℝ²) :=
  ‖materialFamily d.ε d.c d.γ d.e₁ d.e₂ d.U v y‖^2

def Data.input : Input :=
  ⟨ℝ × P,d.S,d.G,d.ε,d.R,0,d.co,d.κ,d.Ξ,0,d.scale,le_rfl⟩

theorem Data.good : Good w (k+2) 0 (-1) d.input :=
  ⟨d.op,d.bg,field_zero_symbol w (okSmall d.input) _,field_zero_symbol w le_rfl _⟩

theorem Data.V₀_sub : d.V₀ ⊆ d.V := core_full d.input
theorem Data.V₁_sub : d.V₁ ⊆ d.V := outer_full d.input
theorem Data.V₁_open : IsOpen d.V₁ := outer_open d.input

theorem Data.hzero : EqOn (uncurry (d.f d.H₂)) (uncurry (0 : Family (ℝ × P))) (uSet d.S ×ˢ d.V₀) :=
  fun z hz ↦ Complex.ofReal_eq_zero.mpr (d.Hzero z.1 hz.1 z.2
    ((mem_ball_zero_iff.mp hz.2).trans (by norm_num)))

theorem Data.hout : EqOn (uncurry d.h) (uncurry d.W) (uSet d.S ×ˢ d.V₁) := by
  intro z hz
  have H := cutPart_outer (V := d.V₁)
    (fun y hy ↦ (by norm_num : (2:ℝ) ≤ 3).trans hy.1.le) d.S d.Ξ hz
  change cutPart d.Ξ z.1 z.2 = 0 at H
  change d.W z.1 z.2+cutPart d.Ξ z.1 z.2 = d.W z.1 z.2
  rw [H,add_zero]

theorem Data.background (hw : IsVortexProfile w) :
    Smooth d.S d.V d.mu ∧ Smooth d.S d.V d.h ∧
    Smooth d.S d.V (materialFamily d.ε d.c d.γ d.e₁ d.e₂ d.U) ∧
    EqOn (uncurry (materialFamily d.ε d.c d.γ d.e₁ d.e₂ d.U))
      (uncurry fun v y ↦ Complex.exp (d.mu v y)*d.h v y) (uSet d.S ×ˢ d.V) :=
  material_background hw d.bg d.factor

theorem Data.b_eq :
    d.f d.b = combine ((√2*d.ε/2 : ℝ) : ℂ) (1/2) (d.f d.J) (d.f d.H₂) :=
  amplitude_material_eq d.ε d.c d.T d.γ d.e₁ d.e₂ d.a d.H₂

theorem Data.q_eq (hw : IsVortexProfile w) {v : ℝ × (ℝ × P)} (hv : v ∈ uSet d.S)
    {y : ℝ²} (hy : y ∈ d.V) : d.q v y = mass w d.input v y :=
  material_mass_eq d.input ((d.background hw).2.2.2 (x := (v,y)) ⟨hv,hy⟩)

theorem leading_gradient_eq {ε c T : ℝ} {w : ℝ → ℝ} {K : Set P}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {a : P → ℝ³ → ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ (uncurry fun x (p : ℝ × P) ↦ a p.2 x (c*p.1))
      (univ ×ˢ (Icc 0 T ×ˢ K)))
    (τ : ℝ × P) {v : ℝ × (ℝ × P)} (hv : v ∈ uSet (Icc 0 T ×ˢ K)) (y : ℝ²) :
    let S := Icc 0 T ×ˢ K
    let W := GLSolvability.vortex w
    let A := complexCast (realMaterial ε c γ e₁ e₂ a)
    Complex.I*pairFlat (fun j ↦ D S τ j (vortexFamily w)) (frozenNormals (fun j ↦ D S τ j A)) v y =
      2*Complex.I*ε*∑ j : Fin 2,
        (⟪gradient (a v.2.2 · (c*v.2.1)) (γ v.1 v.2), ![e₁ v.1 v.2,e₂ v.1 v.2] j⟫_ℝ : ℝ) *
          fderiv ℝ W y (EuclideanSpace.single j 1) := by
  dsimp only [pairFlat,frozenNormals,D]
  have hW (j : Fin 2) : normalDeriv j (vortexFamily w) v y =
      fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1) := rfl
  simp only [leading_normal_jet hs hv,hW,Fin.sum_univ_two,Complex.ofReal_mul]
  ring

theorem log_vortex_normal_eq {w : ℝ → ℝ} (K : Set P) (τ : P) (v : ℝ × P) (y : ℝ²) :
    let F := logJets (vortexFamily w) (fun j ↦ D K τ j (vortexFamily w))
    F .along v y = 0 ∧ ∀ j, F (.normal j) v y = vortexLogDerivative w j y := by
  dsimp only [logJets]
  rw [(vortex_jets_eq (w := w) K τ v y).1,zero_div]
  exact ⟨rfl,fun _ ↦ rfl⟩

end GPFilament.WaveResidual
