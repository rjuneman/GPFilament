/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseModel
public import GPFilament.Approximation.FarPhaseExterior

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def phaseModel (L : ℝ) (K : ℝ³ → ℝ³ → ℝ³) (γ g : ℝ → ℝ → ℝ³) (z : ℝ³ × ℝ) : ℝ :=
  (1/2:ℝ) * ∫ σ in (0:ℝ)..1, ∫ s in (0:ℝ)..L,
      ⟪Field.cross (g s z.2) (K z.1 (γ s z.2+σ • g s z.2)),
        tangent γ s z.2+σ • tangent g s z.2⟫_ℝ

theorem phaseModel_bounds {L : ℝ} (hL : 0 < L) {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {T A ε : ℝ} {γ g : ℝ → ℝ → ℝ³} {W : Set ℝ³} {K : ℝ³ → ℝ³ → ℝ³},
      0 < T → 0 ≤ ε → A ≤ 1 → IsOpen W →
      CurveJets n T γ (B-1) (ε*(B-1)) → CurveJets n T g A (ε*A) →
      (∀ s σ, σ ∈ Icc (0:ℝ) 1 →
        DirectionalBounds n (W ×ˢ Icc 0 T) (0,1)
          (fun z ↦ K z.1 (γ s z.2+σ • g s z.2)) (fun _ ↦ B) (fun _ ↦ ε*B)) →
      ContDiffOn ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦
        K w.1.1.1 (γ w.2 w.1.1.2+w.1.2 • g w.2 w.1.1.2))
        (((W ×ˢ Icc 0 T) ×ˢ Icc 0 1) ×ˢ Icc 0 L) →
      DirectionalBounds n (W ×ˢ Icc 0 T) (0,1) (phaseModel L K γ g)
        (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨C,hC,h⟩ := directional_rate (H := ℝ³ × ℝ) (n := n)
  refine ⟨(1/2)*L*C*B^2,by positivity,?_⟩
  intro T A ε γ g W K hT hε hA hW hγ hg hk hks
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  let U := W ×ˢ (univ : Set ℝ)
  have he : S ∩ U = W ×ˢ Icc 0 T := by rw [prod_inter_prod,univ_inter,inter_univ]
  have hu : UniqueDiffOn ℝ (W ×ˢ Icc 0 T) := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  let F (z : ℝ³ × ℝ) (σ s : ℝ) :=
    ⟪Field.cross (g s z.2) (K z.1 (γ s z.2+σ • g s z.2)),
      tangent γ s z.2+σ • tangent g s z.2⟫_ℝ
  have hF : ContDiffOn ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦ F w.1.1 w.1.2 w.2)
      (((W ×ˢ Icc 0 T) ×ˢ Icc 0 1) ×ˢ Icc 0 L) := by
    let V := ((W ×ˢ Icc 0 T) ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 L
    let P (w : ((ℝ³ × ℝ) × ℝ) × ℝ) := (w.2,w.1.1.2)
    have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have hm : MapsTo P V (univ ×ˢ Icc 0 T) := fun _ hz ↦ ⟨mem_univ _,hz.1.1.2⟩
    have hg₀ := hg.position.smooth.comp hP.contDiffOn hm
    have hg₁ := (spatial_deriv_smooth (uniqueDiffOn_Icc hT) hg.position.smooth).comp hP.contDiffOn hm
    have hγ₁ := (spatial_deriv_smooth (uniqueDiffOn_Icc hT) hγ.position.smooth).comp hP.contDiffOn hm
    have hσ : ContDiff ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    exact ((innerSL ℝ (E := ℝ³)).contDiff.comp_contDiffOn
      ((Field.cross.contDiff.comp_contDiffOn hg₀).clm_apply hks)).clm_apply
      (hγ₁.add (hσ.contDiffOn.smul hg₁))
  have hF' : ∀ σ ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 L,
      DirectionalBounds n (W ×ˢ Icc 0 T) (0,1) (fun x ↦ F x σ s)
        (fun _ ↦ C*B^2*A) (fun _ ↦ 3*C*B^2*(ε*A)) := by
    intro σ hσ s _hs
    obtain ⟨_,hv⟩ := shiftedCurve_bounds hT hγ hg hA hε hσ hW s
    apply h hg.position.nonneg hε hB hu (hg.frozen hT hW s).1 (hk s σ hσ)
    convert hv using 2 <;> ring
  have H := DirectionalBounds.doubleIntegral (S := S) (U := U) (convex_univ.prod (convex_Icc 0 T))
    (hW.prod isOpen_univ) (he.symm ▸ hu) zero_lt_one hL (he.symm ▸ hF)
      (fun σ hσ s hs ↦ he.symm ▸ hF' σ hσ s hs)
  have H' := (he ▸ H).smul (1/2:ℝ) hu
  refine H'.mono (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) <;> norm_num <;> ring_nf <;> rfl

theorem phaseModel_tail_bounds {L B : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (n : ℕ)
    {K : TailData → ℝ³} (hK : ContDiffOn ℝ ∞ K tailDomain)
    (hj : ∃ C ≥ 0, ∀ {S : Set (ℝ³ × ℝ)} {f : ℝ³ × ℝ → TailData},
      UniqueDiffOn ℝ S → MapsTo f S (tailBox B) → JetBound n S f (max (5/4) B) →
        JetBound n S (K ∘ f) C ∧ JetBound n S (fderiv ℝ K ∘ f) C) :
    ∃ C ≥ 0, ∀ {T A ε μ : ℝ} {γ g : ℝ → ℝ → ℝ³}, 0 < T → 0 ≤ ε → A ≤ 1 →
      μ ∈ Icc 0 ((4*B)⁻¹) →
      CurveJets n T γ (B-1) (ε*(B-1)) → CurveJets n T g A (ε*A) →
      DirectionalBounds n (scaledAnnulus ×ˢ Icc 0 T) (0,1)
        (phaseModel L (fun x c ↦ K (x,μ,c)) γ g) (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨D,hD,hd⟩ := directional_tail_model (by linarith : 1 ≤ B) hK hj
  let E := max B (D*B)
  have hE : B ≤ E := le_max_left _ _
  obtain ⟨C,hC,h⟩ := phaseModel_bounds hL (n := n) (show 0 ≤ E by linarith)
  refine ⟨C,hC,?_⟩
  intro T A ε μ γ g hT hε hA hμ hγ hg
  have hS := scaledAnnulus_open.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hB' : 0 ≤ B := by linarith
  have hεB : 0 ≤ ε*B := mul_nonneg hε hB'
  have hc s σ (hσ : σ ∈ Icc (0:ℝ) 1) :
      DirectionalBounds n (scaledAnnulus ×ˢ Icc 0 T) (0,1)
        (fun z ↦ γ s z.2+σ • g s z.2) (fun _ ↦ B) (fun _ ↦ ε*B) := by
    have H := (shiftedCurve_bounds hT hγ hg hA hε hσ scaledAnnulus_open s).1
    convert H using 2 <;> ring
  apply h hT hε hA scaledAnnulus_open
    (hγ.mono (by linarith) (mul_le_mul_of_nonneg_left (by linarith) hε)) hg
  · intro s σ hσ
    have H := hd hS hεB hμ (fun _ hp ↦ hp.1) (hc s σ hσ)
    exact H.mono (fun _ _ ↦ (le_mul_of_one_le_right hD (by linarith)).trans (le_max_right _ _))
      (fun _ _ ↦ by
        rw [show D*(ε*B) = ε*(D*B) by ring]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε)
  · let V := ((scaledAnnulus ×ˢ Icc 0 T) ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 L
    let P (w : ((ℝ³ × ℝ) × ℝ) × ℝ) := (w.2,w.1.1.2)
    have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have hm : MapsTo P V (univ ×ˢ Icc 0 T) := fun _ hz ↦ ⟨mem_univ _,hz.1.1.2⟩
    have hσ : ContDiff ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hX : ContDiff ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦ w.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    apply hK.comp
    · exact hX.contDiffOn.prodMk (contDiffOn_const.prodMk
        ((hγ.position.smooth.comp hP.contDiffOn hm).add
          (hσ.contDiffOn.smul (hg.position.smooth.comp hP.contDiffOn hm))))
    · intro w hw
      have hw₀ : (w.1.1 : ℝ³ × ℝ) ∈ scaledAnnulus ×ˢ Icc 0 T := hw.1.1
      exact tailBox_subset (by linarith) ((tailData_bounds hS (by linarith) hεB hμ
        (fun _ hp ↦ hp.1) (hc w.2 w.1.2 hw.1.2)).2 hw₀)

theorem phaseModel_regular_bounds {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T A ε : ℝ} {γ g : ℝ → ℝ → ℝ³}, 0 < T → 0 ≤ ε → A ≤ 1 →
      CurveJets n T γ (B-1) (ε*(B-1)) → CurveJets n T g A (ε*A) →
      DirectionalBounds n (Metric.ball 0 R ×ˢ Icc 0 T) (0,1)
        (phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g)
        (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨D,hD,hd⟩ := uniform_regular_jets (H := ℝ³ × ℝ) hρ (R+B) n (A := R+B) (by linarith)
  let I : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ³)
  let E := max B (max D (‖I‖*(2:ℝ)^n*D*B))
  have hE : B ≤ E := le_max_left _ _
  obtain ⟨C,hC,h⟩ := phaseModel_bounds hL (n := n) (show 0 ≤ E by linarith)
  refine ⟨C,hC,?_⟩
  intro T A ε γ g hT hε hA hγ hg
  let W := Metric.ball (0:ℝ³) R
  let S := W ×ˢ Icc 0 T
  have hW : IsOpen W := Metric.isOpen_ball
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hc s σ (hσ : σ ∈ Icc (0:ℝ) 1) :
      DirectionalBounds n S (0,1)
        (fun z ↦ γ s z.2+σ • g s z.2) (fun _ ↦ B) (fun _ ↦ ε*B) := by
    have H := (shiftedCurve_bounds hT hγ hg hA hε hσ hW s).1
    convert H using 2 <;> ring
  let X := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hX : DirectionalBounds n S (0,1) X (fun _ ↦ R) (fun _ ↦ 0) := by
    have H := DirectionalBounds.linear (n := n) (u := ((0,1):ℝ³ × ℝ)) X hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ).trans hR)
      (fun p hp ↦ (mem_ball_zero_iff.mp hp.1).le)
    simpa [X] using H
  apply h hT hε hA hW (hγ.mono (by linarith)
    (mul_le_mul_of_nonneg_left (by linarith) hε)) hg
  · intro s σ hσ
    have hf : DirectionalBounds n S (0,1) (fun z ↦ z.1-(γ s z.2+σ • g s z.2))
        (fun _ ↦ R+B) (fun _ ↦ ε*B) := by
      have H := hX.add hS ((hc s σ hσ).smul (-1) hS)
      change DirectionalBounds n S (0,1) (fun z ↦ z.1+(-1:ℝ) • (γ s z.2+σ • g s z.2)) _ _ at H
      simpa only [neg_one_smul,sub_eq_add_neg,abs_neg,abs_one,
        one_mul,zero_add] using H
    let J : JetBound n S (fun z ↦ z.1-(γ s z.2+σ • g s z.2)) (R+B) :=
      ⟨by linarith,hf.value.smooth,hf.value.bound⟩
    obtain ⟨hv,he⟩ := hd hS J.mapsTo_ball J
    have H := hf.smoothMap isOpen_univ hS (regularKernel_smooth hρ).contDiffOn
      (fun _ _ ↦ mem_univ _) (Bounds.ofJetBound hv) (Bounds.ofJetBound he)
    exact H.mono (fun _ _ ↦ (le_max_left _ _).trans (le_max_right _ _)) (fun _ _ ↦ by
      change ‖I‖*(2:ℝ)^n*D*(ε*B) ≤ ε*E
      rw [show ‖I‖*(2:ℝ)^n*D*(ε*B) = ε*(‖I‖*(2:ℝ)^n*D*B) by ring]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hε)
  · let V := (S ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 L
    let P (w : ((ℝ³ × ℝ) × ℝ) × ℝ) := (w.2,w.1.1.2)
    have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have hm : MapsTo P V (univ ×ˢ Icc 0 T) := fun _ hz ↦ ⟨mem_univ _,hz.1.1.2⟩
    have hσ : ContDiff ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hX' : ContDiff ℝ ∞ (fun w : ((ℝ³ × ℝ) × ℝ) × ℝ ↦ w.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    exact (regularKernel_smooth hρ).comp_contDiffOn (hX'.contDiffOn.sub
      ((hγ.position.smooth.comp hP.contDiffOn hm).add
        (hσ.contDiffOn.smul (hg.position.smooth.comp hP.contDiffOn hm))))

private theorem deriv_curve_step {c g : ℝ → ℝ³} {s σ : ℝ}
    (hc : DifferentiableAt ℝ c s) (hg : DifferentiableAt ℝ g s) :
    deriv (fun s ↦ c s+σ • g s) s = deriv c s+σ • deriv g s := by
  have H := deriv_fun_add hc (hg.const_smul σ)
  simpa only [Pi.smul_apply,deriv_const_smul σ hg] using H

theorem phaseModel_tail {L μ : ℝ} {γ g : ℝ → ℝ → ℝ³} (z : ℝ³ × ℝ)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseModel L (fun x c ↦ scaledTail (x,μ,c)) γ g z =
      incrementTail L (γ · z.2) (g · z.2) (z.1,μ) := by
  unfold phaseModel incrementTail rateTail tangent
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext σ
  apply congrArg ((1/2:ℝ) * ·)
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [deriv_curve_step (hγ.differentiable (by simp) s) (hg.differentiable (by simp) s)]

theorem phaseModel_regular {L ρ : ℝ} {γ g : ℝ → ℝ → ℝ³} (z : ℝ³ × ℝ)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g z =
      incrementRegular ρ L (γ · z.2) (g · z.2) z.1 := by
  unfold phaseModel incrementRegular rateRegular tangent
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext σ
  apply congrArg ((1/2:ℝ) * ·)
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [deriv_curve_step (hγ.differentiable (by simp) s) (hg.differentiable (by simp) s)]

theorem phase_cutoff_bounds {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T A ε G : ℝ} {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ},
      0 < T → 0 ≤ ε → A ≤ 1 →
      CurveJets n T γ (B-1) (ε*(B-1)) → CurveJets n T g A (ε*A) →
      DirectionalBounds n (Metric.ball 0 R ×ˢ Icc 0 T) (0,1) (uncurry ζ)
        (fun _ ↦ G) (fun _ ↦ ε*G) →
      (∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, ρ ≤ ‖x-(γ s t+σ • g s t)‖) →
      DirectionalBounds n (Metric.ball 0 R ×ˢ Icc 0 T) (0,1)
        (uncurry fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x)
        (fun _ ↦ C*G*A) (fun _ ↦ 4*C*G*(ε*A)) := by
  obtain ⟨C,hC,h⟩ := phaseModel_regular_bounds hL hρ hR hB n
  let I : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let D := ‖I‖*(2:ℝ)^n*C
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro T A ε G γ g ζ hT hε hA hγ hg hζ hsep
  have H := h hT hε hA hγ hg
  have hS := (Metric.isOpen_ball (x := (0:ℝ³)) (ε := R)).uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have he := (cutoff_eq (L := L) hρ hsep).2
  have he' : EqOn (uncurry fun x t ↦ ζ x t * phaseIncrement L (γ · t) (g · t) x)
      (fun z ↦ I (uncurry ζ z) (phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g z))
      (Metric.ball 0 R ×ˢ Icc 0 T) := by
    intro z hz
    have hc₁ : ContDiff ℝ ∞ (γ · z.2) := contDiffOn_univ.mp
      (hγ.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    have hc₂ : ContDiff ℝ ∞ (g · z.2) := contDiffOn_univ.mp
      (hg.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    change _ = ζ z.1 z.2 * phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g z
    rw [phaseModel_regular z hc₁ hc₂]
    exact he ⟨mem_univ _,hz.2⟩
  have H' : DirectionalBounds n (Metric.ball 0 R ×ˢ Icc 0 T) (0,1)
      (fun z ↦ I (uncurry ζ z) (phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g z))
      (fun _ ↦ D*G*A) (fun _ ↦ 4*D*G*(ε*A)) :=
    (hζ.bilinear I hS H).mono (fun _ _ ↦ by dsimp [D]; ring_nf; rfl)
      (fun _ _ ↦ by dsimp [D]; ring_nf; rfl)
  exact ⟨H'.value.congr he',H'.directional.congr (fun z hz ↦
    DFunLike.congr_fun (fderivWithin_congr he' (he' hz)) (0,1))⟩

theorem phaseModel_moment {L : ℝ} (hL : 0 < L)
    {γ g : ℝ → ℝ → ℝ³} (z : ℝ³ × ℝ) (v : ℝ³)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseModel L (fun _ _ ↦ v) γ g z = ⟪moment L (γ · z.2) (g · z.2),v⟫_ℝ := by
  let I : ℝ³ →L[ℝ] ℝ := innerSL ℝ v
  let X (σ s : ℝ) := Field.cross (tangent γ s z.2+σ • tangent g s z.2) (g s z.2)
  have hc : ContDiff ℝ ∞ (uncurry fun σ s ↦ X σ s) := by
    exact (Field.cross.contDiff.comp
      (((hγ.deriv' (n := ∞)).comp contDiff_snd).add
        (contDiff_fst.smul ((hg.deriv' (n := ∞)).comp contDiff_snd)))).clm_apply
      (hg.comp contDiff_snd)
  have hs : ∀ σ, IntervalIntegrable (X σ) volume 0 L := fun σ ↦
    (hc.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hσ : IntervalIntegrable (fun σ ↦ ∫ s in (0:ℝ)..L, X σ s) volume 0 1 := by
    have H := compactInterval_smooth (convex_univ (𝕜 := ℝ) (E := ℝ))
      uniqueDiffOn_univ hL hc.contDiffOn
    exact (contDiffOn_univ.mp H).continuous.intervalIntegrable _ _
  have E : moment L (γ · z.2) (g · z.2) = (1/2:ℝ) • ∫ σ in (0:ℝ)..1, ∫ s in (0:ℝ)..L, X σ s := by
    unfold moment momentRate
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext σ
    apply congrArg ((1/2:ℝ) • ·)
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [deriv_curve_step (hγ.differentiable (by simp) s) (hg.differentiable (by simp) s)]
    rfl
  rw [E,real_inner_smul_left]
  unfold phaseModel
  congr 1
  suffices H : (∫ σ in (0:ℝ)..1, ∫ s in (0:ℝ)..L,
      ⟪Field.cross (g s z.2) v,tangent γ s z.2+σ • tangent g s z.2⟫_ℝ) =
      I (∫ σ in (0:ℝ)..1, ∫ s in (0:ℝ)..L, X σ s) by
    refine H.trans ?_
    rw [show I = innerSL ℝ v from rfl,innerSL_apply_apply]
    exact real_inner_comm _ _
  rw [← I.intervalIntegral_comp_comm hσ]
  apply intervalIntegral.integral_congr
  intro σ _
  dsimp only
  rw [← I.intervalIntegral_comp_comm (hs σ)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [inner_cross_cycle]
  change _ = (innerSL ℝ v) (X σ s)
  rw [innerSL_apply_apply]
  exact real_inner_comm _ _

theorem moment_coordinate_bounds {L B : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T A ε : ℝ} {γ g : ℝ → ℝ → ℝ³}, 0 < T → 0 ≤ ε → A ≤ 1 →
      CurveJets n T γ (B-1) (ε*(B-1)) → CurveJets n T g A (ε*A) →
      ∀ j : Fin 3, DirectionalBounds n (slab T) (0,1)
        (fun z ↦ moment L (γ · z.2) (g · z.2) j) (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨C,hC,h⟩ := phaseModel_bounds hL (n := n) (show 0 ≤ B by linarith)
  refine ⟨C,hC,?_⟩
  intro T A ε γ g hT hε hA hγ hg j
  let v : ℝ³ := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.1 _
  have hu : UniqueDiffOn ℝ (slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have H := h hT hε hA isOpen_univ hγ hg (K := fun _ _ ↦ v)
    (fun _ _ _ ↦ (DirectionalBounds.const v hu).mono (fun _ _ ↦ hv.trans_le (by linarith))
      (fun _ _ ↦ mul_nonneg hε (by linarith))) contDiffOn_const
  have he : EqOn (fun z ↦ moment L (γ · z.2) (g · z.2) j)
      (phaseModel L (fun _ _ ↦ v) γ g) (slab T) := by
    intro z hz
    have hc₁ : ContDiff ℝ ∞ (γ · z.2) := contDiffOn_univ.mp
      (hγ.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    have hc₂ : ContDiff ℝ ∞ (g · z.2) := contDiffOn_univ.mp
      (hg.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    rw [phaseModel_moment hL z v hc₁ hc₂]
    simp [v,EuclideanSpace.inner_single_right]
  refine ⟨H.value.congr he,H.directional.congr (fun z hz ↦ ?_)⟩
  rw [directionWithin,directionWithin,fderivWithin_congr he (he hz)]

theorem phaseModel_shifted {L r : ℝ} (hr : 0 < r)
    {γ g : ℝ → ℝ → ℝ³} (z : ℝ³ × ℝ)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseIncrement L (γ · z.2) (g · z.2) z.1 =
      (r^2)⁻¹ * phaseModel L (fun x c ↦ shiftedKernel (x,r⁻¹,c)) γ g (r⁻¹ • z.1,z.2) := by
  unfold phaseIncrement phaseModel
  rw [← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro σ _
  unfold loopPhaseRate
  change (1/2:ℝ) * (∫ s in (0:ℝ)..L, _) = _
  dsimp only
  rw [mul_assoc,mul_left_comm (r^2)⁻¹ (1/2:ℝ)]
  apply congrArg ((1/2:ℝ) * ·)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change (‖z.1-(γ s z.2+σ • g s z.2)‖^3)⁻¹ *
    ⟪Field.cross (g s z.2) (z.1-(γ s z.2+σ • g s z.2)),
      deriv (fun s ↦ γ s z.2+σ • g s z.2) s⟫_ℝ = _
  rw [deriv_curve_step (hγ.differentiable (by simp) s) (hg.differentiable (by simp) s),
    ← real_inner_smul_left,← map_smul,← inverseSquare]
  change _ = _ * ⟪Field.cross (g s z.2)
    (inverseSquare (r⁻¹ • z.1-r⁻¹ • (γ s z.2+σ • g s z.2))),
    tangent γ s z.2+σ • tangent g s z.2⟫_ℝ
  rw [← smul_sub,inverseSquare_scale (inv_pos.mpr hr),map_smul,real_inner_smul_left,← mul_assoc]
  have H : (r^2)⁻¹ * ((r⁻¹)^2)⁻¹ = 1 := by field_simp [hr.ne']
  rw [H,one_mul]
  rfl

end GPFilament.FarPhase
