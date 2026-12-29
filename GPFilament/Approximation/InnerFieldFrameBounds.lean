/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldFinitePart

/-! # Bounds for the curvature and finite-part drift in normal coordinates -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {L m : ℝ} [Fact (0 < L)]

abbrev FrameData := ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³

def frameDomain : Set FrameData := {p | 0 < ‖p.1‖}

theorem frameDomain_open : IsOpen frameDomain :=
  isOpen_lt continuous_const continuous_fst.norm

def curvatureModel (p : FrameData) : ℝ² :=
  !₂[⟪p.2.1,p.2.2.1⟫_ℝ / ‖p.1‖^2,⟪p.2.1,p.2.2.2.1⟫_ℝ / ‖p.1‖^2]

def driftModel (L : ℝ) (p : FrameData) : ℝ² :=
  Real.log (L*‖p.1‖) • rotPlane (curvatureModel p) +
    !₂[⟪p.2.2.2.2,p.2.2.1⟫_ℝ,⟪p.2.2.2.2,p.2.2.2.1⟫_ℝ]

private theorem pair_plane_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun x ↦ !₂[f x,g x]) D := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp_contDiffOn ?_
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

theorem curvatureModel_smooth : ContDiffOn ℝ ∞ curvatureModel frameDomain := by
  have hn : ContDiffOn ℝ ∞ (fun p : FrameData ↦ ‖p.1‖) frameDomain :=
    contDiff_fst.contDiffOn.norm ℝ fun _ hp ↦ norm_ne_zero_iff.mp hp.ne'
  have h (p : FrameData) (hp : p ∈ frameDomain) : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero _ hp.ne'
  exact pair_plane_smooth
    ((contDiff_snd.fst.inner ℝ contDiff_snd.snd.fst).contDiffOn.div (hn.pow 2) h)
    ((contDiff_snd.fst.inner ℝ contDiff_snd.snd.snd.fst).contDiffOn.div (hn.pow 2) h)

def rotation : ℝ² →L[ℝ] ℝ² :=
  (show ℝ² →ₗ[ℝ] ℝ² from
    {toFun := rotPlane
     map_add' := fun u v ↦ by
       ext j
       fin_cases j <;> simp [rotPlane,add_comm]
     map_smul' := fun c u ↦ by
       ext j
       fin_cases j <;> simp [rotPlane,smul_eq_mul] }).toContinuousLinearMap

omit [Fact (0 < L)] in
theorem driftModel_smooth (hL : 0 < L) :
    ContDiffOn ℝ ∞ (driftModel L) frameDomain := by
  have hn : ContDiffOn ℝ ∞ (fun p : FrameData ↦ ‖p.1‖) frameDomain :=
    contDiff_fst.contDiffOn.norm ℝ fun _ hp ↦ norm_ne_zero_iff.mp hp.ne'
  have hh : ContDiffOn ℝ ∞ (fun p : FrameData ↦ L*‖p.1‖) frameDomain := contDiffOn_const.mul hn
  have hl := hh.log (fun p hp ↦ mul_ne_zero hL.ne' hp.ne')
  exact (hl.smul (rotation.contDiff.comp_contDiffOn curvatureModel_smooth)).add
    (pair_plane_smooth
      (contDiff_snd.snd.snd.snd.inner ℝ contDiff_snd.snd.fst).contDiffOn
      (contDiff_snd.snd.snd.snd.inner ℝ contDiff_snd.snd.snd.fst).contDiffOn)

theorem frame_bounds (hm : 0 < m) (n : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {ε G : ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      0 < ε → 1 ≤ G → |Real.log ε| ≤ G →
      JetBound n (Domain K) (frameCurvature lam γ e₁ e₂) B ∧
        JetBound n (Domain K) (frameDrift L ε lam γ e₁ e₂) (B*G) := by
  have hL : 0 < L := Fact.out
  obtain ⟨A,hA,hAjet⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (n+4) M
  obtain ⟨F,hF,hFjet⟩ := loopFieldFamily_bound (P := P) (L := L) hm n M
  let D := max A F
  have hD : 0 ≤ D := hA.trans (le_max_left _ _)
  let S : Set FrameData := closedBall 0 D ∩ {p | m ≤ ‖p.1‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
  have hSD : S ⊆ frameDomain := fun p hp ↦ hm.trans_le hp.2
  obtain ⟨B,hB,hk⟩ := compose_compact_model (H := ℝ × P) frameDomain_open hS hSD curvatureModel_smooth n hD
  obtain ⟨C,hC,hb⟩ := compose_compact_model (H := ℝ × P) frameDomain_open hS hSD (driftModel_smooth hL) n hD
  let E := B+C+‖rotation‖*B
  have hEB : B ≤ E := by unfold E; nlinarith [mul_nonneg (norm_nonneg rotation) hB]
  refine ⟨E,hB.trans hEB,?_⟩
  intro K lam γ e₁ e₂ ε G hK hKu hTube hε hG hl
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  let u (x : ℝ × P) : FrameData := (deriv (γ · x.2) x.1,deriv (deriv (γ · x.2)) x.1,
    e₁ x.1 x.2,e₂ x.1 x.2,loopField L (γ · x.2) x.1)
  have h₁ := spatial_jetBound (f := γ) (N := n+3) hKu (hAjet hTube.curve)
  have h₂ := spatial_jetBound (f := fun s v ↦ deriv (γ · v) s) (N := n+2) hKu h₁
  have hu : JetBound n (Domain K) u D := by
    have H := (h₁.of_le_order (show n ≤ n+3 by omega)).pair
      ((h₂.of_le_order (show n ≤ n+2 by omega)).pair
        (((hAjet hTube.fst).of_le_order (show n ≤ n+4 by omega)).pair
          (((hAjet hTube.snd).of_le_order (show n ≤ n+4 by omega)).pair (hFjet hK hKu hTube) hZ) hZ) hZ) hZ
    exact H.mono (by dsimp only [D]; simp only [← max_assoc,max_self]; exact le_rfl)
  have hmU : MapsTo u (Domain K) S := by
    intro x hx
    refine ⟨hu.mapsTo_ball hx,?_⟩
    change m ≤ ‖deriv (γ · x.2) x.1‖
    rw [(hTube.framed x.2 hx.2).speed]
    exact chord_speed_lower hL hTube hx.2 x.1
  have hk₀ := (hk hZ hmU hu).congr (g := frameCurvature lam γ e₁ e₂) (by
    intro x hx
    unfold frameCurvature normalCurvature curvatureModel
    dsimp only [u,Function.comp_apply]
    rw [(hTube.framed x.2 hx.2).speed])
  have hb₀ := hb hZ hmU hu
  have hlε : |-(Real.log ε)| ≤ G := by simpa only [abs_neg] using hl
  have hr := hk₀.clm rotation hZ
  let a := -(Real.log ε)
  have ha := hr.smooth.const_smul a
  have hra : JetBound n (Domain K) (fun x ↦ a • rotation (frameCurvature lam γ e₁ e₂ x))
      (‖rotation‖*B*G) := by
    refine ⟨by positivity,ha,?_⟩
    intro i hi x hx
    change ‖iteratedFDerivWithin ℝ i (a • (rotation ∘ frameCurvature lam γ e₁ e₂)) (Domain K) x‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply (hr.smooth x hx |>.of_le (by simp)) hZ hx,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hlε (hr.bound i hi x hx) (norm_nonneg _) (by linarith)).trans_eq (by ring)
  refine ⟨hk₀.mono hEB,?_⟩
  refine ((hb₀.add hra hZ).congr ?_).mono ?_
  · intro x hx
    have hs := (hTube.framed x.2 hx.2).speed x.1
    have hkx : curvatureModel (u x) = frameCurvature lam γ e₁ e₂ x := by
      unfold frameCurvature normalCurvature curvatureModel
      dsimp only [u]
      rw [hs]
    change frameDrift L ε lam γ e₁ e₂ x =
      driftModel L (u x) + a • rotation (frameCurvature lam γ e₁ e₂ x)
    unfold frameDrift driftModel
    rw [hkx,Real.log_div (mul_pos hL (hTube.framed x.2 hx.2).pos).ne' hε.ne',sub_smul]
    change _ = _ + a • rotPlane (frameCurvature lam γ e₁ e₂ x)
    have H : ‖(u x).1‖ = lam x.2 := hs
    rw [H]
    unfold a
    rw [neg_smul]
    dsimp only [u,normalComponents]
    abel
  · unfold E
    have h₁ := le_mul_of_one_le_right hC hG
    have h₂ := mul_nonneg hB (show 0 ≤ G by linarith)
    nlinarith

end GPFilament.InnerField
