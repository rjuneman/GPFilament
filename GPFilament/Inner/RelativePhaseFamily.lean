/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseSymbol
public import GPFilament.Phase.AxialKernel

/-! # Smoothness and periodicity of the ingredients in the relative phase -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Real ComplexConjugate

namespace GPFilament.RelativePhase

open PhaseKernel NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} {K : Set P}
variable {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}

theorem loopField_family_smooth (hL : 0 < L) (hm : 0 < m)
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂) :
    ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ loopField L (γ · p.2) p.1) (univ ×ˢ K) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let G (p : ℝ × P) (h : ℝ) := axialAverage (γ · p.2) p.1 h
  have ha := half_pos hL
  have hG := axialAverage_smooth hL hm hK hu hf
  have h₁ : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc 0 (L/2)) :=
    hG.mono (fun _ hx ↦ ⟨hx.1,Icc_subset_Icc_left (neg_nonpos.mpr ha.le) hx.2⟩)
  have h₂ : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc (-(L/2)) 0) :=
    hG.mono (fun _ hx ↦ ⟨hx.1,Icc_subset_Icc_right ha.le hx.2⟩)
  have hs : Convex ℝ S := convex_univ.prod hK
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hq {a b : ℝ} (hab : a < b) (h : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc a b)) :
      ContDiffOn ℝ ∞ (fun p ↦ ∫ t in a..b, G p t) S := by
    have H := interval_integral_contDiffOn hs isOpen_univ
      (by simpa only [inter_univ] using hsu) hab (F := G)
      (by simpa only [inter_univ] using h)
    simpa only [inter_univ] using H
  refine ((hq ha h₁).sub (hq (neg_lt_zero.mpr ha) h₂)).congr fun p hp ↦ ?_
  rw [← (spatialRest_axis_integral hL hm hK hu hf p.2 hp.2 p.1).2]
  unfold loopField
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with h hh _
  exact (spatialRest_on_axis (hf.framed p.2 hp.2) p.1 h hh).symm

set_option maxHeartbeats 1500000 in
theorem tubePoint_family_smooth (hf : IsTubeFamily L N M m K lam γ e₁ e₂) {V : Set ℝ²} :
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦
      tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2) ((univ ×ˢ K) ×ˢ V) := by
  have hfst : MapsTo (Prod.fst : (ℝ × P) × ℝ² → ℝ × P) ((univ ×ˢ K) ×ˢ V) (univ ×ˢ K) := fun _ h ↦ h.1
  let U := ((univ : Set ℝ) ×ˢ K) ×ˢ V
  have hcoord (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ p.2 i) U :=
    by
      change ContDiffOn ℝ ∞ ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ) ∘ Prod.snd) U
      exact ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  have he {f : ℝ → P → ℝ³} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) :
      ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ f p.1.1 p.1.2) U :=
    hf.comp contDiff_fst.contDiffOn hfst
  exact ((he hf.curve.smooth).add ((hcoord 0).smul (he hf.fst.smooth))).add
    ((hcoord 1).smul (he hf.snd.smooth))

theorem lam_family_smooth (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂) :
    ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ lam p.2) (univ ×ˢ K) := by
  refine ((spatial_deriv_smooth hu hf.curve.smooth).norm ℝ fun p hp ↦ ?_).congr
    (fun p hp ↦ ((hf.framed p.2 hp.2).speed p.1).symm)
  exact norm_ne_zero_iff.mp (by rw [(hf.framed p.2 hp.2).speed]; exact (hf.framed p.2 hp.2).pos.ne')

theorem phaseJet_family_smooth (hL : 0 < L) (hm : 0 < m) (hK : Convex ℝ K)
    (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂) (ρ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦
      phaseJet L (lam p.1.2) (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2)
      ((univ ×ˢ K) ×ˢ puncturedDisc ρ) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := puncturedDisc ρ
  let T (s : ℝ) (v : P) := deriv (γ · v) s
  let Q (p : ℝ × P) := deriv (T · p.2) p.1
  have hT : ContDiffOn ℝ ∞ (uncurry T) S := spatial_deriv_smooth hu hf.curve.smooth
  have hQ : ContDiffOn ℝ ∞ Q S := spatial_deriv_smooth hu hT
  have hfst : MapsTo (Prod.fst : (ℝ × P) × ℝ² → ℝ × P) (S ×ˢ V) S := fun _ h ↦ h.1
  have hlam := lam_family_smooth hu hf
  have hlpos (p : ℝ × P) (hp : p ∈ S) : 0 < lam p.2 := (hf.framed p.2 hp.2).pos
  have hinv := (hlam.pow 2).inv (fun p hp ↦ pow_ne_zero _ (hlpos p hp).ne')
  have hk : ContDiffOn ℝ ∞ (fun p : ℝ × P ↦
      rotPlane (normalCurvature (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1)) S := by
    let toPlane := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : ℝ × P ↦
        (![ -⟪Q p,e₂ p.1 p.2⟫_ℝ,⟪Q p,e₁ p.1 p.2⟫_ℝ ] : Fin 2 → ℝ) i) S := by
      fin_cases i
      · exact (hQ.inner ℝ hf.snd.smooth).neg
      · exact hQ.inner ℝ hf.fst.smooth
    have H := hinv.smul (toPlane.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcomp))
    refine H.congr fun p _ ↦ ?_
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [normalCurvature,rotPlane,Q,T,toPlane,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hr : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ p.2) (S ×ˢ V) := contDiff_snd.contDiffOn
  have hlog : ContDiffOn ℝ ∞
      (fun p : (ℝ × P) × ℝ² ↦ Real.log (L * lam p.1.2 / ‖p.2‖)) (S ×ˢ V) := by
    have hden := hr.norm ℝ fun p hp ↦ norm_pos_iff.mp hp.2.1
    exact (((contDiffOn_const (c := L)).mul (hlam.comp contDiff_fst.contDiffOn hfst)).div hden
      (fun p hp ↦ hp.2.1.ne')).log
      (fun p hp ↦ (div_pos (mul_pos hL (hlpos p.1 hp.1)) hp.2.1).ne')
  have hnormal : ContDiffOn ℝ ∞
      (fun p : (ℝ × P) × ℝ² ↦ p.2 0 • e₁ p.1.1 p.1.2 + p.2 1 • e₂ p.1.1 p.1.2) (S ×ˢ V) :=
    (((EuclideanSpace.proj (0:Fin 2)).contDiff.comp_contDiffOn hr).smul
      (hf.fst.smooth.comp contDiff_fst.contDiffOn hfst)).add
      (((EuclideanSpace.proj (1:Fin 2)).contDiff.comp_contDiffOn hr).smul
        (hf.snd.smooth.comp contDiff_fst.contDiffOn hfst))
  exact (contDiffOn_const (c := (1/2:ℝ))).mul
    (((hk.comp contDiff_fst.contDiffOn hfst).inner ℝ hr |>.mul hlog).add
      (((loopField_family_smooth hL hm hK hu hf).comp contDiff_fst.contDiffOn hfst).inner ℝ hnormal))

theorem correctedPhase_family_smooth (hL : 0 < L) (hm : 0 < m)
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    {ρ : ℝ} (hsep : ∀ s, ∀ v ∈ K, ∀ z ∈ puncturedDisc ρ, ∀ t,
      tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ t v) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦
      correctedPhase L (lam p.1.2) (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2)
      ((univ ×ˢ K) ×ˢ puncturedDisc ρ) := by
  have hphase := (solid_angle_phase hL hK hu hf.curve.smooth
    (fun v hv ↦ (hf.periodic v hv).1)).1
  have ht := (tubePoint_family_smooth (V := puncturedDisc ρ) hf).prodMk contDiff_fst.snd.contDiffOn
  have hh := hphase.comp ht (fun p hp ↦ ⟨hp.1.2,hsep p.1.1 p.1.2 hp.1.2 p.2 hp.2⟩)
  have hpolar := polarUnit_smooth.comp contDiff_snd.contDiffOn (fun p (h : p ∈ ((univ : Set ℝ) ×ˢ K) ×ˢ puncturedDisc ρ) ↦ h.2.1)
  have he : ContDiff ℝ ∞ unitExp :=
    ((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff).cexp
  exact (hh.mul (Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn hpolar)).mul
    (he.comp_contDiffOn (phaseJet_family_smooth hL hm hK hu hf ρ).neg)

end GPFilament.RelativePhase

end
