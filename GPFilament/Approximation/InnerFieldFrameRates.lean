/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldFrameBounds

/-! # Physical parameter rates of the leading profile coefficients -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open PhaseKernel ChartMotion MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem parameterRate_pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set P} {f : ℝ × P → E} {g : ℝ × P → F}
    (hK : UniqueDiffOn ℝ K) (hf : ContDiffOn ℝ ∞ f (Domain K)) (hg : ContDiffOn ℝ ∞ g (Domain K))
    (e : P) {v : ℝ × P} (hv : v ∈ Domain K) :
    parameterRate K e (fun x ↦ (f x,g x)) v =
      (parameterRate K e f v,parameterRate K e g v) := by
  have H := (((hf v hv).differentiableWithinAt (by simp)).hasFDerivWithinAt.prodMk
    ((hg v hv).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
      ((uniqueDiffOn_univ.prod hK) v hv)
  exact congrArg (fun A : (ℝ × P) →L[ℝ] E × F ↦ A (0,e)) H

theorem frame_rate_bounds {L m : ℝ} [Fact (0 < L)] (hm : 0 < m) (n : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ X X₁ X₂ : ℝ → P → ℝ³} {e : P} {ε G : ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      IsBoundedFamily (n+4) M K X → IsBoundedFamily (n+4) M K X₁ →
      IsBoundedFamily (n+4) M K X₂ →
      EqOn (parameterRate K e (uncurry γ)) (uncurry X) (Domain K) →
      EqOn (parameterRate K e (uncurry e₁)) (uncurry X₁) (Domain K) →
      EqOn (parameterRate K e (uncurry e₂)) (uncurry X₂) (Domain K) →
      0 < ε → 1 ≤ G → |Real.log ε| ≤ G →
      JetBound n (Domain K) (parameterRate K e (frameCurvature lam γ e₁ e₂)) B ∧
        JetBound n (Domain K) (parameterRate K e (frameDrift L ε lam γ e₁ e₂)) (B*G) := by
  have hL : 0 < L := Fact.out
  obtain ⟨A,hA,hJet⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (n+4) M
  obtain ⟨F,hF,hField⟩ := loopFieldFamily_bound (P := P) (L := L) hm n M
  obtain ⟨F',hF',hField'⟩ := loopFieldFamily_rate_bound (P := P) (L := L) hm n M
  let D := max A F
  let D' := max A F'
  let S : Set FrameData := closedBall 0 D ∩ {p | m ≤ ‖p.1‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst.norm)
  have hSD : S ⊆ frameDomain := fun _ hz ↦ hm.trans_le hz.2
  obtain ⟨B,hB,hk⟩ := compose_compact_model (H := ℝ × P) frameDomain_open hS hSD
    (fderiv_smoothOn frameDomain_open curvatureModel_smooth) n (show 0 ≤ D from hA.trans (le_max_left _ _))
  obtain ⟨C,hC,hb⟩ := compose_compact_model (H := ℝ × P) frameDomain_open hS hSD
    (fderiv_smoothOn frameDomain_open (driftModel_smooth hL)) n (show 0 ≤ D from hA.trans (le_max_left _ _))
  let B₀ := (2:ℝ)^n*B*D'
  let C₀ := (2:ℝ)^n*C*D'
  let E := B₀ + C₀ + ‖rotation‖*B₀
  have hB₀ : 0 ≤ B₀ := by unfold B₀ D'; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀ D'; positivity
  have hBE : B₀ ≤ E := by unfold E; nlinarith [mul_nonneg (norm_nonneg rotation) hB₀]
  refine ⟨E,hB₀.trans hBE,?_⟩
  intro K lam γ e₁ e₂ X X₁ X₂ e ε G hK hKu hTube hX hX₁ hX₂ hγeq h₁eq h₂eq hε hG hl
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hKu
  let U (x : ℝ × P) : FrameData := (deriv (γ · x.2) x.1,deriv (deriv (γ · x.2)) x.1,
    e₁ x.1 x.2,e₂ x.1 x.2,loopField L (γ · x.2) x.1)
  let U' (x : ℝ × P) : FrameData := (deriv (X · x.2) x.1,deriv (deriv (X · x.2)) x.1,
    X₁ x.1 x.2,X₂ x.1 x.2,parameterRate K e (fun x ↦ loopField L (γ · x.2) x.1) x)
  have hγ₁ := spatial_jetBound (f := γ) (N := n+3) hKu (hJet hTube.curve)
  have hγ₂ := spatial_jetBound (f := fun s v ↦ deriv (γ · v) s) (N := n+2) hKu hγ₁
  have hX' := spatial_jetBound (f := X) (N := n+3) hKu (hJet hX)
  have hX'' := spatial_jetBound (f := fun s v ↦ deriv (X · v) s) (N := n+2) hKu hX'
  have hu : JetBound n (Domain K) U D := by
    have H := (hγ₁.of_le_order (show n ≤ n+3 by omega)).pair
      ((hγ₂.of_le_order (show n ≤ n+2 by omega)).pair
        (((hJet hTube.fst).of_le_order (show n ≤ n+4 by omega)).pair
          (((hJet hTube.snd).of_le_order (show n ≤ n+4 by omega)).pair (hField hK hKu hTube) hZ) hZ) hZ) hZ
    exact H.mono (by unfold D; simp only [← max_assoc,max_self]; exact le_rfl)
  have hXp : PeriodicFamily L K (uncurry X) := by
    have hp : PeriodicFamily L K (uncurry γ) := fun v hv ↦ (hTube.periodic v hv).1
    have H := parameterRate_periodic hKu hTube.curve.smooth hp e
    intro v hv s
    exact (hγeq ⟨mem_univ _,hv⟩).symm.trans ((H v hv s).trans (hγeq ⟨mem_univ _,hv⟩))
  have hu' : JetBound n (Domain K) U' D' := by
    have H := (hX'.of_le_order (show n ≤ n+3 by omega)).pair
      ((hX''.of_le_order (show n ≤ n+2 by omega)).pair
        (((hJet hX₁).of_le_order (show n ≤ n+4 by omega)).pair
          (((hJet hX₂).of_le_order (show n ≤ n+4 by omega)).pair (hField' hK hKu hTube hX hXp hγeq) hZ) hZ) hZ) hZ
    exact H.mono (by unfold D'; simp only [← max_assoc,max_self]; exact le_rfl)
  have hU (x : ℝ × P) (hx : x ∈ Domain K) : parameterRate K e U x = U' x := by
    have h₁ := spatial_iterate_rate hKu hTube.curve.smooth e 1 hx.2 x.1
    have h₂ := spatial_iterate_rate hKu hTube.curve.smooth e 2 hx.2 x.1
    have H : (fun s ↦ parameterRate K e (uncurry γ) (s,x.2)) = (X · x.2) :=
      funext (fun s ↦ hγeq ⟨mem_univ _,hx.2⟩)
    rw [H] at h₁ h₂
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₁ h₂
    have hs₁ : ContDiffOn ℝ ∞ (fun x : ℝ × P ↦ deriv (γ · x.2) x.1) (Domain K) :=
      by simpa only [iteratedDeriv_succ,iteratedDeriv_zero,uncurry_apply_pair] using
        spatial_iterate_smooth hKu hTube.curve.smooth 1
    have hs₂ : ContDiffOn ℝ ∞ (fun x : ℝ × P ↦ deriv (deriv (γ · x.2)) x.1) (Domain K) :=
      by simpa only [show (2:ℕ) = (0+1)+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero,uncurry_apply_pair] using
        spatial_iterate_smooth hKu hTube.curve.smooth 2
    have hFld := (hField hK hKu hTube).smooth
    change parameterRate K e (fun v ↦ (deriv (γ · v.2) v.1,
      deriv (deriv (γ · v.2)) v.1, uncurry e₁ v, uncurry e₂ v,
      loopField L (γ · v.2) v.1)) x = U' x
    rw [parameterRate_pair hKu hs₁ (hs₂.prodMk (hTube.fst.smooth.prodMk
      (hTube.snd.smooth.prodMk hFld))) e hx,
      parameterRate_pair hKu hs₂ (hTube.fst.smooth.prodMk (hTube.snd.smooth.prodMk hFld)) e hx,
      parameterRate_pair hKu hTube.fst.smooth (hTube.snd.smooth.prodMk hFld) e hx,
      parameterRate_pair hKu hTube.snd.smooth hFld e hx]
    change parameterRate K e (fun y ↦ deriv (γ · y.2) y.1) x = _ at h₁
    change parameterRate K e (fun y ↦ deriv (deriv (γ · y.2)) y.1) x = _ at h₂
    rw [h₁,h₂,h₁eq hx,h₂eq hx]
    rfl
  have hmU : MapsTo U (Domain K) S := by
    intro x hx
    refine ⟨hu.mapsTo_ball hx,?_⟩
    change m ≤ ‖deriv (γ · x.2) x.1‖
    rw [(hTube.framed x.2 hx.2).speed]
    exact chord_speed_lower hL hTube hx.2 x.1
  have hkEq : EqOn (frameCurvature lam γ e₁ e₂) (curvatureModel ∘ U) (Domain K) := by
    intro x hx
    unfold frameCurvature normalCurvature curvatureModel
    dsimp only [U,Function.comp_apply]
    rw [(hTube.framed x.2 hx.2).speed]
  have hk₀ := ((jet_eval (hk hZ hmU hu) hu' hZ).congr
    (g := parameterRate K e (frameCurvature lam γ e₁ e₂)) (by
      intro x hx
      rw [parameterRate_congr hkEq e hx,parameterRate_comp hKu frameDomain_open curvatureModel_smooth hu.smooth
        (fun x hx ↦ hSD (hmU hx)) e hx,hU x hx]
      rfl))
  let v : ℝ := -Real.log ε
  let g (x : ℝ × P) := v • rotation (frameCurvature lam γ e₁ e₂ x)
  have hFrames := (Classical.choose_spec (frame_bounds (P := P) (L := L) hm n M)).2
    hK hKu hTube hε hG hl
  have hg : ContDiffOn ℝ ∞ g (Domain K) :=
    (rotation.contDiff.comp_contDiffOn hFrames.1.smooth).const_smul v
  have hEq : EqOn (frameDrift L ε lam γ e₁ e₂) ((driftModel L ∘ U) + g) (Domain K) := by
    intro x hx
    unfold frameDrift driftModel
    dsimp only [U,Function.comp_apply,Pi.add_apply,normalComponents]
    have he : curvatureModel (U x) = frameCurvature lam γ e₁ e₂ x := (hkEq hx).symm
    rw [(hTube.framed x.2 hx.2).speed,Real.log_div
      (mul_pos hL (hTube.framed x.2 hx.2).pos).ne' hε.ne',sub_smul,he]
    change _ = _ + v • rotPlane (frameCurvature lam γ e₁ e₂ x)
    unfold v
    simp only [neg_smul]
    abel
  have hRateG : EqOn (parameterRate K e g)
      (fun x ↦ v • rotation (parameterRate K e (frameCurvature lam γ e₁ e₂) x)) (Domain K) := by
    intro x hx
    unfold g
    let A : ℝ² →L[ℝ] ℝ² := v • rotation
    change parameterRate K e (A ∘ frameCurvature lam γ e₁ e₂) x = _
    rw [parameterRate_comp hKu isOpen_univ A.contDiff.contDiffOn hFrames.1.smooth (mapsTo_univ _ _) e hx,
      A.fderiv]
    rfl
  have hRate₀ : JetBound n (Domain K)
      (parameterRate K e (driftModel L ∘ U)) C₀ := by
    refine (jet_eval (hb hZ hmU hu) hu' hZ).congr ?_
    intro x hx
    rw [parameterRate_comp hKu frameDomain_open (driftModel_smooth hL) hu.smooth
      (fun x hx ↦ hSD (hmU hx)) e hx,hU x hx]
    rfl
  have hRate₁ := hk₀.clm (v • rotation) hZ
  have hRate₁' : JetBound n (Domain K) (parameterRate K e g) (‖rotation‖*B₀*G) := by
    refine (hRate₁.congr (by intro x hx; exact hRateG hx)).mono ?_
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    calc
      _ = |Real.log ε| *(‖rotation‖*B₀) := by unfold B₀; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hl (show 0 ≤ ‖rotation‖*B₀ by positivity)).trans_eq (by ring)
  refine ⟨hk₀.mono hBE,?_⟩
  refine ((hRate₀.add hRate₁' hZ).congr ?_).mono ?_
  · intro x hx
    rw [parameterRate_congr hEq e hx,
      parameterRate_add hKu ((driftModel_smooth hL).comp hu.smooth (fun x hx ↦ hSD (hmU hx))) hg e hx]
  · unfold E
    nlinarith [mul_le_mul_of_nonneg_left hG hC₀,mul_nonneg hB₀ (show 0 ≤ G by linarith)]

end GPFilament.InnerField
