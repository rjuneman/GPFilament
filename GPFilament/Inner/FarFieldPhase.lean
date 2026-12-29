/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FarFieldKernel
public import GPFilament.Phase.ParametricIntegral

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament

open FarField SolidAngle PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace FarField

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def curveData (γ : ℝ → P → ℝ³) (μ : ℝ) (s : ℝ) (v : P) (y : ℝ³) : Data :=
  (y, μ, γ s v, deriv (γ · v) s)

def integrated (L : ℝ) (γ : ℝ → P → ℝ³) (μ : ℝ) (G : Data → ℝ) (p : P × ℝ³) : ℝ :=
  ∫ s in (0:ℝ)..L, G (curveData γ μ s p.1 p.2)

theorem data_smooth {K : Set P} {γ : ℝ → P → ℝ³}
    (hu : UniqueDiffOn ℝ K) (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (μ : ℝ) {W : Set ℝ³} :
    ContDiffOn ℝ ∞ (fun p : (P × ℝ³) × ℝ ↦ curveData γ μ p.2 p.1.1 p.1.2)
      ((K ×ˢ W) ×ˢ univ) := by
  let A (p : (P × ℝ³) × ℝ) := (p.2,p.1.1)
  have hc : ContDiff ℝ ∞ A := contDiff_snd.prodMk contDiff_fst.fst
  have hm : MapsTo A ((K ×ˢ W) ×ˢ univ) (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h.1.1⟩
  exact contDiff_fst.snd.contDiffOn.prodMk (contDiffOn_const.prodMk
    ((hγ.comp hc.contDiffOn hm).prodMk ((spatial_deriv_smooth hu hγ).comp hc.contDiffOn hm)))

theorem integrated_smooth {L μ : ℝ} (hL : 0 < L) {K : Set P} {γ : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    {W : Set ℝ³} (hW : IsOpen W) {G : Data → ℝ} (hG : ContDiffOn ℝ ∞ G domain)
    (hm : ∀ s v y, v ∈ K → y ∈ W → curveData γ μ s v y ∈ domain) :
    ContDiffOn ℝ ∞ (integrated L γ μ G) (K ×ˢ W) := by
  let S : Set (P × ℝ³) := K ×ˢ univ
  let U : Set (P × ℝ³) := univ ×ˢ W
  have hU : IsOpen U := isOpen_univ.prod hW
  have hSU : S ∩ U = K ×ˢ W := by ext p; simp [S,U]
  rw [← hSU]
  apply interval_integral_contDiffOn (hK.prod convex_univ) hU
    (by rw [hSU]; exact hu.prod hW.uniqueDiffOn) hL
  rw [hSU]
  exact hG.comp ((data_smooth (W := W) hu hγ μ).mono (prod_mono_right (subset_univ _)))
    (fun p hp ↦ hm _ _ _ hp.1.1 hp.1.2)

end FarField

/-- I6: outside a ball that contains the curves the phase is real and smooth, and its derivatives are the two integrals over the curve. -/
theorem farPhase_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ϱ : ℝ} (hL : 0 < L) {K : Set P} {γ : ℝ → P → ℝ³}
    (hconv : Convex ℝ K) (hK : UniqueDiffOn ℝ K) (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) (hp : ∀ v ∈ K, Periodic (γ · v) L)
    (hb : ∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ farPhase L (γ · p.2) p.1) ({x | ϱ < ‖x‖} ×ˢ K) ∧ ∀ v ∈ K, ∀ x, ϱ < ‖x‖ →
      loopPhase L (γ · v) x = Complex.exp (Complex.I * (farPhase L (γ · v) x : ℂ)) ∧
      (∀ h, fderiv ℝ (farPhase L (γ · v)) x h = ⟪loopBiotSavart L (γ · v) x, h⟫_ℝ) ∧
      ∀ w, fderivWithin ℝ (fun v ↦ farPhase L (γ · v) x) K v w = loopPhaseRate L (γ · v) (fun s ↦ fderivWithin ℝ (γ s) K v w) x := by
  let W : Set ℝ³ := {x | ϱ < ‖x‖}
  let S := W ×ˢ K
  let F (p : ℝ³ × P) := farPhase L (γ · p.2) p.1
  have hW : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod hK
  have hfree (p : ℝ³ × P) (hp' : p ∈ S) : IsFreeRay (γ · p.2) p.1 (direction p.1) :=
    direction_free (fun s ↦ (hb p.2 hp'.2 s).trans_lt hp'.1)
  have hmap : S ⊆ curveExterior K γ := fun p hp' ↦
    ⟨hp'.2, fun s H ↦ (not_le_of_gt hp'.1) (H ▸ hb p.2 hp'.2 s)⟩
  have hEq (p : ℝ³ × P) (hp' : p ∈ S) :
      loopPhase L (γ · p.2) p.1 = Complex.exp (Complex.I * (F p : ℂ)) :=
    loopPhase_eq hL (smooth_slice hγ hp'.2) (hp _ hp'.2) (hfree p hp')
  have hFs : ContDiffOn ℝ ∞ F S := by
    have H := integrated_smooth hL hconv hK hγ hW model_smooth (μ := 1)
      (fun s v y hv hy ↦ by
        change ‖(1:ℝ) • γ s v‖ < ‖y‖
        simpa only [one_smul] using (hb v hv s).trans_lt hy)
    refine (H.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p (hp : p ∈ S) ↦ ⟨hp.2,hp.1⟩)).congr ?_
    intro p hp'
    simpa [F,integrated,curveData] using phase_scaled (μ := 1) zero_lt_one L (γ · p.2) p.1
  have hD (p : ℝ³ × P) (hp' : p ∈ S) (w : ℝ³ × P) :
      fderivWithin ℝ F S p w =
        ⟪loopBiotSavart L (γ · p.2) p.1,w.1⟫_ℝ +
          loopPhaseRate L (γ · p.2) (fun s ↦ fderivWithin ℝ (γ s) K p.2 w.2) p.1 := by
    have hFd := ((hFs p hp').differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hE := ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt p hFd).const_mul Complex.I).cexp
    have hE' := hE.congr (fun q hq ↦ hEq q hq) (hEq p hp')
    have H := solid_angle_phase hL hconv hK hγ hp
    have hX := (((H.1 p (hmap hp')).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono hmap
    have H' := DFunLike.congr_fun (hE'.fderivWithin (hS p hp')) w
    rw [hX.fderivWithin (hS p hp'), H.2 p (hmap hp') |>.2 w] at H'
    change Complex.I * _ * loopPhase L (γ · p.2) p.1 =
      Complex.exp (Complex.I * (F p : ℂ)) * (Complex.I * (fderivWithin ℝ F S p w : ℂ)) at H'
    rw [← hEq _ hp'] at H'
    rw [mul_comm (loopPhase L (γ · p.2) p.1)] at H'
    have hne : loopPhase L (γ · p.2) p.1 ≠ 0 := by
      rw [hEq _ hp']
      exact Complex.exp_ne_zero _
    exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hne H')).symm
  refine ⟨hFs,fun v hv x hx ↦ ⟨hEq (x,v) ⟨hx,hv⟩, ?_, ?_⟩⟩
  · intro j
    have H := (((hFs (x,v) ⟨hx,hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt).comp x
      ((hasFDerivAt_prodMk_left x v).hasFDerivWithinAt (s := W))
      (fun _ (hz : _ ∈ W) ↦ show (_,v) ∈ S from ⟨hz,hv⟩)
    have J := DFunLike.congr_fun (H.hasFDerivAt (hW.mem_nhds hx)).fderiv j
    change fderiv ℝ (farPhase L (γ · v)) x j = fderivWithin ℝ F S (x,v) (j,0) at J
    rw [J, hD (x,v) ⟨hx,hv⟩]
    simp [loopPhaseRate]
  · intro j
    have H := (((hFs (x,v) ⟨hx,hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt).comp v
      ((hasFDerivAt_prodMk_right x v).hasFDerivWithinAt (s := K))
      (fun u hu ↦ show (x,u) ∈ S from ⟨hx,hu⟩)
    have J := DFunLike.congr_fun (H.fderivWithin (hK v hv)) j
    change fderivWithin ℝ (fun v ↦ farPhase L (γ · v) x) K v j = fderivWithin ℝ F S (x,v) (0,j) at J
    rw [J, hD (x,v) ⟨hx,hv⟩]
    simp

end GPFilament
