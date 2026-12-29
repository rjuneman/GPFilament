/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldPhase
public import GPFilament.Approximation.InnerFieldFrameBounds
public import GPFilament.Approximation.WaveResidualBackground

/-! # Smoothness across the axis cutoffs -/

@[expose] public noncomputable section

open Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.InnerField

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {L m ρ : ℝ} [Fact (0 < L)] {w : ℝ → ℝ} {M : ℕ → ℝ}
variable {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
variable {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}

theorem relative_phase_smooth (hm : 0 < m) (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {n : ℕ} (hTube : IsTubeFamily L (n+4) M m K lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β) {N : ℕ} {C : ℝ}
    (hB : IsPhaseBounded L ρ N C K lam γ e₁ e₂ Φ β) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ Φ p.1.1 p.1.2 p.2)
      ((univ ×ˢ K) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}
  obtain ⟨B,hB₀,h⟩ := frame_bounds (P := P) (L := L) hm n M
  obtain ⟨hk,hb⟩ := h (ε := 1) (G := 1) hK hKu hTube zero_lt_one le_rfl (by simp)
  have hβ : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ β p.1.1 p.1.2) (S ×ˢ V) :=
    hΦ.smooth_axis.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hU : MapsTo (Prod.fst : (ℝ × P) × ℝ² → ℝ × P) (S ×ˢ V) S :=
    fun _ hz ↦ hz.1
  have ha := hk.smooth.comp contDiff_fst.contDiffOn hU
  have hd := hb.smooth.comp contDiff_fst.contDiffOn hU
  have hn : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ ‖p.2‖) (S ×ˢ V) :=
    contDiff_snd.contDiffOn.norm ℝ fun _ hz ↦ norm_ne_zero_iff.mp hz.2.1.ne'
  have hlog := hn.log (fun _ hz ↦ hz.2.1.ne')
  have hj : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ phaseJet L (lam p.1.2)
      (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 p.2) (S ×ˢ V) := by
    refine ((contDiffOn_const (c := (1/2:ℝ))).mul ((hd.inner ℝ contDiff_snd.contDiffOn).sub
      (((rotation.contDiff.comp_contDiffOn ha).inner ℝ contDiff_snd.contDiffOn).mul hlog))).congr ?_
    intro z hz
    exact phaseJet_unscaled z.1 (mul_pos (Fact.out : 0 < L) (hTube.framed z.1.2 hz.1.2).pos).ne'
      (norm_pos_iff.mp hz.2.1)
  exact ((hβ.add hj).add hB.rest.smooth).congr (by intro z hz; ring)

theorem exponent_smooth (hw : IsVortexProfile w) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hρ : ε*R ≤ ρ) (hβ : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ K))
    (hΦ : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ Φ p.1.1 p.1.2 p.2)
      ((univ ×ˢ K) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ})) :
    Smooth K (ball 0 R) (innerExponent w ε R Φ β) := by
  let V := ball (0 : ℝ²) R ∩ ({0}ᶜ : Set ℝ²)
  let U := ball (0 : ℝ²) (min 1 (7/16*R))
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := isOpen_ball.inter isClosed_singleton.isOpen_compl
  have hβ' (A : Set ℝ²) : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ β p.1.1 p.1.2) (uSet K ×ˢ A) :=
    hβ.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hE : Smooth K U (innerExponent w ε R Φ β) := by
    refine ((contDiffOn_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hβ' U))).congr ?_
    intro z hz
    have hu := mem_ball_zero_iff.mp hz.2
    have ha := LeadingProfile.cutoff_zero (hu.le.trans (min_le_left _ _))
    have hb := Matching.cutoff_one (show 0 < R/2 by positivity)
      (hu.le.trans ((min_le_right _ _).trans_eq (by ring)))
    change innerExponent w ε R Φ β z.1 z.2 = _
    simp [innerExponent,ha,hb]
  have hEV : Smooth K V (innerExponent w ε R Φ β) := by
    have hrad : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ ‖p.2‖) (uSet K ×ˢ V) :=
      contDiff_snd.contDiffOn.norm ℝ fun _ hz ↦ mem_compl_singleton_iff.mp hz.2.2
    have hW : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ w ‖p.2‖) (uSet K ×ˢ V) :=
      hw.toGL.contDiffOn_infty.comp hrad (fun _ hz ↦ norm_pos_iff.mpr hz.2.2)
    have hlog := hW.log (fun _ hz ↦ (hw.pos (norm_pos_iff.mpr hz.2.2)).ne')
    have hΦ' : ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ Φ z.1.1 z.1.2 (ε • z.2)) (uSet K ×ˢ V) :=
      hΦ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε)).contDiffOn (fun z hz ↦ by
        refine ⟨hz.1,?_⟩
        change 0 < ‖ε • z.2‖ ∧ ‖ε • z.2‖ < ρ
        rw [norm_smul,Real.norm_of_nonneg hε.le]
        exact ⟨mul_pos hε (norm_pos_iff.mpr hz.2.2),
          (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.2.1) hε).trans_le hρ⟩)
    have hc := (LeadingProfile.cutoff_smooth.comp contDiff_snd).contDiffOn
      (s := uSet K ×ˢ V)
    have hc' := ((Matching.cutoff_smooth (R/2)).comp contDiff_snd).contDiffOn
      (s := uSet K ×ˢ V)
    exact ((contDiffOn_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hβ' V).add (hc.mul (hΦ'.sub (hβ' V)))))).sub
        (Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_const.sub hc').mul hlog))
  apply (WaveResidual.local_union_smooth hU hV hE hEV).mono (prod_mono_right ?_)
  intro y hy
  by_cases h : y = 0
  · exact Or.inl (by simp [U,h,show 0 < min 1 (7/16*R) by positivity])
  · exact Or.inr ⟨hy,h⟩

end GPFilament.InnerField
