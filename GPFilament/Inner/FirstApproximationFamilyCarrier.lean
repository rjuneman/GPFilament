/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCarrier
public import GPFilament.Approximation.CycleFamilySmooth
public import GPFilament.Approximation.TubeField
import GPFilament.Approximation.InnerFieldMatching
public import GPFilament.Phase.SolidAngleCurve

/-! # Gluing the carrier in the joint slow time and parameter domain -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel ProfileUpdate WaveResidual CycleFamily InnerField
open GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def tubeLocation (ε : ℝ) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (v : ℝ × (ℝ × P)) (y : ℝ²) : ℝ³ :=
  tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)

structure IsFamilyCarrier (w : ℝ → ℝ) (V : Set P) (ε T R ϱ L : ℝ)
    (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (κ Ξ : Family (ℝ × P)) (U : P → ℝ³ → ℝ → ℂ) : Prop where
  smooth : SmoothFamily V T U
  inner : ∀ v ∈ uSet (Icc 0 T ×ˢ V), ∀ y ∈ ball 0 R,
    U v.2.2 (tubeLocation ε γ e₁ e₂ v y) v.2.1 = Complex.exp (κ v y)*innerFactor w (Ξ v) y
  outer : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → (∀ s, 2/3*ϱ ≤ ‖x - γ s (t,p)‖) →
    U p x t = loopPhase L (γ · (t,p)) x

theorem IsFamilyCarrier.slice {w : ℝ → ℝ} {V : Set P} {ε T R ϱ L : ℝ}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : Family (ℝ × P)} {U : P → ℝ³ → ℝ → ℂ}
    (h : IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ Ξ U) {p : P} (hp : p ∈ V) :
    FirstApproximation.IsCarrier w L ε T R ϱ (fun s t ↦ γ s (t,p))
      (fun s t ↦ e₁ s (t,p)) (fun s t ↦ e₂ s (t,p))
      (fun v ↦ κ (v.1,v.2,p)) (fun v ↦ Ξ (v.1,v.2,p)) (U p) :=
  ⟨slice_smooth_family h.smooth hp,fun s t ht y hy ↦ h.inner (s,t,p) ⟨mem_univ _,ht,hp⟩ y hy,h.outer p hp⟩

set_option maxHeartbeats 1300000 in
theorem family_carrier_exists {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ}
    (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {V : Set P} {ε T R R₁ ϱ ρ G : ℝ} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ},
      IsOpen V → Convex ℝ V → 0 < T → 0 < ε → 0 < ϱ → 20 ≤ R →
      ε*R = 5*ϱ/4 → ε*R ≤ d → ε*R ≤ ρ →
      let K := Icc 0 T ×ˢ V
      IsTubeFamily L 3 M m₀ K lam γ e₁ e₂ →
      IsRelativePhase L ρ K γ e₁ e₂ Φ β →
      let κ := innerExponent w ε R Φ β
      let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
      IsSmallBackground w 0 G ε K R κ Ξ →
      ∃ U, IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ κ Ξ U := by
  obtain ⟨d,hd,hF⟩ := tube_field (P := ℝ × P) (E := ℂ) hL hm₀ M
  refine ⟨d,hd,?_⟩
  intro V ε T R R₁ ϱ ρ G lam γ e₁ e₂ Φ β ho hv hT hε hϱ hR heR hd' hρ K hTube hPhase κ Ξ hBg
  let u := fun v y ↦ Complex.exp (κ v y)*innerFactor w (Ξ v) y
  let Uout := fun x t ↦ loopPhase L (γ · t) x
  let r := 15/32*R
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hKv : Convex ℝ K := (convex_Icc 0 T).prod hv
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < R := by dsimp [r]; linarith
  have hPhaseS := (solid_angle_phase hL hKv hKu hTube.curve.smooth
    (fun t ht ↦ (hTube.periodic t ht).1)).1
  have hVM : ContDiffOn ℝ ∞ (uncurry Uout) {p | p.2 ∈ K ∧ ∀ s, ε*r < ‖p.1-γ s p.2‖} := by
    refine hPhaseS.mono ?_
    intro p hp
    refine ⟨hp.1,fun s he ↦ ?_⟩
    have hh := hp.2 s
    rw [he,sub_self,norm_zero] at hh
    exact (not_lt_of_ge (mul_nonneg hε.le hr)) hh
  have hPer (s : ℝ) (t : ℝ × P) (ht : t ∈ K) (y : ℝ²) (hy : y ∈ ball 0 R) :
      u (s+L,t) y = u (s,t) y := by
    have H := profiles_periodic (R₁ := R₁) hw hTube hPhase hε hρ s ht hy
    change Complex.exp (κ (s+L,t) y)*innerFactor w (Ξ (s+L,t)) y = _
    simp only [u,innerFactor,logPart,show κ (s+L,t) y = κ (s,t) y from H.1,
      show Ξ (s+L,t) y = Ξ (s,t) y from H.2]
  have hOverlap (s : ℝ) (t : ℝ × P) (ht : t ∈ K) (y : ℝ²) (hy : r < ‖y‖) (hy' : ‖y‖ < R) :
      Uout (tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)) t = u (s,t) y :=
    (profiles_match (R₁ := R₁) (lam := lam) hw hPhase hε hR hρ s ht y hy.le hy').symm
  obtain ⟨U,hU,hU₁,hU₂⟩ := hF (u := u) (V := Uout) hε hr hr' hd' hKv hKu
    hTube (by
      have hW : Smooth K (ball 0 R) (vortexFamily w) :=
        (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
      exact hBg.smooth.cexp.mul ((hW.add (cutPart_smooth (WaveResidual.background_smooth hw hBg))).mul
        (logFamily_smooth hw isOpen_ball (WaveResidual.background_smooth hw hBg)).cexp)) hPer hVM hOverlap
  refine ⟨fun p x t ↦ U x (t,p),?_,fun v hv y hy ↦ hU₁ v.1 v.2 hv.2 y hy,?_⟩
  · exact hU.comp (show ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (z.2.1,z.2.2,z.1))
        (FamilySlab V T) by fun_prop) (fun _ hz ↦ ⟨hz.2.1,hz.2.2,hz.1⟩)
  · intro p hp x t ht hx
    apply hU₂ (t,p) ⟨ht,hp⟩ x
    intro s
    have h : ε*r < 2/3*ϱ := by
      unfold r
      rw [mul_left_comm ε,heR]
      linarith
    exact h.trans_le (hx s)

end GPFilament.FirstApproximationFamily

end
