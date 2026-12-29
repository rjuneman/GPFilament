/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilyKernel
public import GPFilament.Approximation.FarPhasePhaseBounds

/-! # Phase integral models for families of curves -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def phaseModel (L : ℝ) (K : ℝ³ → ℝ³ → ℝ³) (γ g : ℝ → Q → ℝ³) (z : ℝ³ × Q) : ℝ :=
  (1/2:ℝ) * ∫ σ in (0:ℝ)..1, ∫ s in (0:ℝ)..L,
      ⟪Field.cross (g s z.2) (K z.1 (γ s z.2+σ • g s z.2)),
        tangent γ s z.2+σ • tangent g s z.2⟫_ℝ

theorem phaseModel_bounds {L : ℝ} (hL : 0 < L) {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {u : Q} {A ε : ℝ} {γ g : ℝ → Q → ℝ³} {W : Set ℝ³} {K : ℝ³ → ℝ³ → ℝ³},
      Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → S₀ ⊆ closure (interior S₀) → 0 ≤ ε → A ≤ 1 → IsOpen W →
      CurveJets n S₀ u γ (B-1) (ε*(B-1)) → CurveJets n S₀ u g A (ε*A) →
      (∀ s σ, σ ∈ Icc (0:ℝ) 1 →
        DirectionalBounds n (W ×ˢ S₀) (0,u)
          (fun z ↦ K z.1 (γ s z.2+σ • g s z.2)) (fun _ ↦ B) (fun _ ↦ ε*B)) →
      ContDiffOn ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦
        K w.1.1.1 (γ w.2 w.1.1.2+w.1.2 • g w.2 w.1.1.2))
        (((W ×ˢ S₀) ×ˢ Icc 0 1) ×ˢ Icc 0 L) →
      DirectionalBounds n (W ×ˢ S₀) (0,u) (phaseModel L K γ g)
        (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨C,hC,h⟩ := directional_rate (H := ℝ³ × Q) (n := n)
  refine ⟨(1/2)*L*C*B^2,by positivity,?_⟩
  intro S₀ u A ε γ g W K hKC hKu hI hε hA hW hγ hg hk hks
  let S := (univ : Set ℝ³) ×ˢ S₀
  let U := W ×ˢ (univ : Set Q)
  have he : S ∩ U = W ×ˢ S₀ := by rw [prod_inter_prod,univ_inter,inter_univ]
  have hu : UniqueDiffOn ℝ (W ×ˢ S₀) := hW.uniqueDiffOn.prod hKu
  let F (z : ℝ³ × Q) (σ s : ℝ) :=
    ⟪Field.cross (g s z.2) (K z.1 (γ s z.2+σ • g s z.2)),
      tangent γ s z.2+σ • tangent g s z.2⟫_ℝ
  have hF : ContDiffOn ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦ F w.1.1 w.1.2 w.2)
      (((W ×ˢ S₀) ×ˢ Icc 0 1) ×ˢ Icc 0 L) := by
    let V := ((W ×ˢ S₀) ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 L
    let P (w : ((ℝ³ × Q) × ℝ) × ℝ) := (w.2,w.1.1.2)
    have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have hm : MapsTo P V (univ ×ˢ S₀) := fun _ hz ↦ ⟨mem_univ _,hz.1.1.2⟩
    have hg₀ := hg.position.smooth.comp hP.contDiffOn hm
    have hg₁ := (spatial_deriv_smooth hKu hg.position.smooth).comp hP.contDiffOn hm
    have hγ₁ := (spatial_deriv_smooth hKu hγ.position.smooth).comp hP.contDiffOn hm
    have hσ : ContDiff ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    exact ((innerSL ℝ (E := ℝ³)).contDiff.comp_contDiffOn
      ((Field.cross.contDiff.comp_contDiffOn hg₀).clm_apply hks)).clm_apply
      (hγ₁.add (hσ.contDiffOn.smul hg₁))
  have hF' : ∀ σ ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 L,
      DirectionalBounds n (W ×ˢ S₀) (0,u) (fun x ↦ F x σ s)
        (fun _ ↦ C*B^2*A) (fun _ ↦ 3*C*B^2*(ε*A)) := by
    intro σ hσ s _hs
    obtain ⟨_,hv⟩ := shiftedCurve_bounds hKu hI hγ hg hA hε hσ hW s
    apply h hg.position.nonneg hε hB hu (hg.frozen hKu hI hW s).1 (hk s σ hσ)
    convert hv using 2 <;> ring
  have H := DirectionalBounds.doubleIntegral (S := S) (U := U) (convex_univ.prod (hKC))
    (hW.prod isOpen_univ) (he.symm ▸ hu) zero_lt_one hL (he.symm ▸ hF)
      (fun σ hσ s hs ↦ he.symm ▸ hF' σ hσ s hs)
  have H' := (he ▸ H).smul (1/2:ℝ) hu
  refine H'.mono (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) <;> norm_num <;> ring_nf <;> rfl

theorem phaseModel_tail_bounds {L B : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (n : ℕ)
    {K : TailData → ℝ³} (hK : ContDiffOn ℝ ∞ K tailDomain)
    (hj : ∃ C ≥ 0, ∀ {S : Set (ℝ³ × Q)} {f : ℝ³ × Q → TailData},
      UniqueDiffOn ℝ S → MapsTo f S (tailBox B) → JetBound n S f (max (5/4) B) →
        JetBound n S (K ∘ f) C ∧ JetBound n S (fderiv ℝ K ∘ f) C) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {u : Q} {A ε μ : ℝ} {γ g : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → S₀ ⊆ closure (interior S₀) → 0 ≤ ε → A ≤ 1 →
      μ ∈ Icc 0 ((4*B)⁻¹) →
      CurveJets n S₀ u γ (B-1) (ε*(B-1)) → CurveJets n S₀ u g A (ε*A) →
      DirectionalBounds n (scaledAnnulus ×ˢ S₀) (0,u)
        (phaseModel L (fun x c ↦ K (x,μ,c)) γ g) (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨D,hD,hd⟩ := directional_tail_model (by linarith : 1 ≤ B) hK hj
  let E := max B (D*B)
  have hE : B ≤ E := le_max_left _ _
  obtain ⟨C,hC,h⟩ := phaseModel_bounds (Q := Q) hL (n := n) (show 0 ≤ E by linarith)
  refine ⟨C,hC,?_⟩
  intro S₀ u A ε μ γ g hKC hKu hI hε hA hμ hγ hg
  have hS := scaledAnnulus_open.uniqueDiffOn.prod hKu
  have hB' : 0 ≤ B := by linarith
  have hεB : 0 ≤ ε*B := mul_nonneg hε hB'
  have hc s σ (hσ : σ ∈ Icc (0:ℝ) 1) :
      DirectionalBounds n (scaledAnnulus ×ˢ S₀) (0,u)
        (fun z ↦ γ s z.2+σ • g s z.2) (fun _ ↦ B) (fun _ ↦ ε*B) := by
    have H := (shiftedCurve_bounds hKu hI hγ hg hA hε hσ scaledAnnulus_open s).1
    convert H using 2 <;> ring
  apply h hKC hKu hI hε hA scaledAnnulus_open
    (hγ.mono (by linarith) (mul_le_mul_of_nonneg_left (by linarith) hε)) hg
  · intro s σ hσ
    have H := hd hS hεB hμ (fun _ hp ↦ hp.1) (hc s σ hσ)
    exact H.mono (fun _ _ ↦ (le_mul_of_one_le_right hD (by linarith)).trans (le_max_right _ _))
      (fun _ _ ↦ by
        rw [show D*(ε*B) = ε*(D*B) by ring]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε)
  · let V := ((scaledAnnulus ×ˢ S₀) ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 L
    let P (w : ((ℝ³ × Q) × ℝ) × ℝ) := (w.2,w.1.1.2)
    have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have hm : MapsTo P V (univ ×ˢ S₀) := fun _ hz ↦ ⟨mem_univ _,hz.1.1.2⟩
    have hσ : ContDiff ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hX : ContDiff ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦ w.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    apply hK.comp
    · exact hX.contDiffOn.prodMk (contDiffOn_const.prodMk
        ((hγ.position.smooth.comp hP.contDiffOn hm).add
          (hσ.contDiffOn.smul (hg.position.smooth.comp hP.contDiffOn hm))))
    · intro w hw
      have hw₀ : (w.1.1 : ℝ³ × Q) ∈ scaledAnnulus ×ˢ S₀ := hw.1.1
      exact tailBox_subset (by linarith) ((tailData_bounds hS (by linarith) hεB hμ
        (fun _ hp ↦ hp.1) (hc w.2 w.1.2 hw.1.2)).2 hw₀)

theorem phaseModel_regular_bounds {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {u : Q} {A ε : ℝ} {γ g : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → S₀ ⊆ closure (interior S₀) → 0 ≤ ε → A ≤ 1 →
      CurveJets n S₀ u γ (B-1) (ε*(B-1)) → CurveJets n S₀ u g A (ε*A) →
      DirectionalBounds n (Metric.ball 0 R ×ˢ S₀) (0,u)
        (phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g)
        (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨D,hD,hd⟩ := uniform_regular_jets (H := ℝ³ × Q) hρ (R+B) n (A := R+B) (by linarith)
  let I : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ³)
  let E := max B (max D (‖I‖*(2:ℝ)^n*D*B))
  have hE : B ≤ E := le_max_left _ _
  obtain ⟨C,hC,h⟩ := phaseModel_bounds (Q := Q) hL (n := n) (show 0 ≤ E by linarith)
  refine ⟨C,hC,?_⟩
  intro S₀ u A ε γ g hKC hKu hI hε hA hγ hg
  let W := Metric.ball (0:ℝ³) R
  let S := W ×ˢ S₀
  have hW : IsOpen W := Metric.isOpen_ball
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod hKu
  have hc s σ (hσ : σ ∈ Icc (0:ℝ) 1) :
      DirectionalBounds n S (0,u)
        (fun z ↦ γ s z.2+σ • g s z.2) (fun _ ↦ B) (fun _ ↦ ε*B) := by
    have H := (shiftedCurve_bounds hKu hI hγ hg hA hε hσ hW s).1
    convert H using 2 <;> ring
  let X := ContinuousLinearMap.fst ℝ ℝ³ Q
  have hX : DirectionalBounds n S (0,u) X (fun _ ↦ R) (fun _ ↦ 0) := by
    have H := DirectionalBounds.linear (n := n) (u := ((0,u):ℝ³ × Q)) X hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ Q).trans hR)
      (fun p hp ↦ (mem_ball_zero_iff.mp hp.1).le)
    simpa [X] using H
  apply h hKC hKu hI hε hA hW (hγ.mono (by linarith)
    (mul_le_mul_of_nonneg_left (by linarith) hε)) hg
  · intro s σ hσ
    have hf : DirectionalBounds n S (0,u) (fun z ↦ z.1-(γ s z.2+σ • g s z.2))
        (fun _ ↦ R+B) (fun _ ↦ ε*B) := by
      have H := hX.add hS ((hc s σ hσ).smul (-1) hS)
      change DirectionalBounds n S (0,u) (fun z ↦ z.1+(-1:ℝ) • (γ s z.2+σ • g s z.2)) _ _ at H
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
    let P (w : ((ℝ³ × Q) × ℝ) × ℝ) := (w.2,w.1.1.2)
    have hP : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have hm : MapsTo P V (univ ×ˢ S₀) := fun _ hz ↦ ⟨mem_univ _,hz.1.1.2⟩
    have hσ : ContDiff ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hX' : ContDiff ℝ ∞ (fun w : ((ℝ³ × Q) × ℝ) × ℝ ↦ w.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    exact (regularKernel_smooth hρ).comp_contDiffOn (hX'.contDiffOn.sub
      ((hγ.position.smooth.comp hP.contDiffOn hm).add
        (hσ.contDiffOn.smul (hg.position.smooth.comp hP.contDiffOn hm))))

theorem moment_coordinate_bounds {L B : ℝ} (hL : 0 < L) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {u : Q} {A ε : ℝ} {γ g : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → S₀ ⊆ closure (interior S₀) → 0 ≤ ε → A ≤ 1 →
      CurveJets n S₀ u γ (B-1) (ε*(B-1)) → CurveJets n S₀ u g A (ε*A) →
      ∀ j : Fin 3, DirectionalBounds n ((univ : Set ℝ³) ×ˢ S₀) (0,u)
        (fun z ↦ moment L (γ · z.2) (g · z.2) j) (fun _ ↦ C*A) (fun _ ↦ 3*C*(ε*A)) := by
  obtain ⟨C,hC,h⟩ := phaseModel_bounds (Q := Q) hL (n := n) (show (0:ℝ) ≤ B by linarith)
  refine ⟨C,hC,?_⟩
  intro S₀ u A ε γ g hKC hKu hI hε hA hγ hg j
  let v : ℝ³ := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.1 _
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ S₀) := uniqueDiffOn_univ.prod hKu
  have H := h hKC hKu hI hε hA isOpen_univ hγ hg (K := fun _ _ ↦ v)
    (fun _ _ _ ↦ (DirectionalBounds.const v hu).mono (fun _ _ ↦ hv.trans_le (by linarith))
      (fun _ _ ↦ mul_nonneg hε (by linarith))) contDiffOn_const
  have he : EqOn (fun z ↦ moment L (γ · z.2) (g · z.2) j)
      (phaseModel L (fun _ _ ↦ v) γ g) (univ ×ˢ S₀) := by
    intro z hz
    have hc₁ : ContDiff ℝ ∞ (γ · z.2) := contDiffOn_univ.mp
      (hγ.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    have hc₂ : ContDiff ℝ ∞ (g · z.2) := contDiffOn_univ.mp
      (hg.position.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx,hz.2⟩))
    rw [show phaseModel L (fun _ _ ↦ v) γ g z =
      FarPhase.phaseModel L (fun _ _ ↦ v) (fun s _ ↦ γ s z.2) (fun s _ ↦ g s z.2) (z.1,0) from rfl,
      phaseModel_moment hL (z.1,0) v hc₁ hc₂]
    simp [v,EuclideanSpace.inner_single_right]
  refine ⟨H.value.congr he,H.directional.congr (fun z hz ↦ ?_)⟩
  rw [directionWithin,directionWithin,fderivWithin_congr he (he hz)]


omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem phaseModel_regular_eq {L ρ : ℝ} {γ g : ℝ → Q → ℝ³} (z : ℝ³ × Q)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseModel L (fun x c ↦ regularKernel ρ (x-c)) γ g z =
      incrementRegular ρ L (γ · z.2) (g · z.2) z.1 :=
  phaseModel_regular (z.1,0) (γ := fun s _ ↦ γ s z.2) (g := fun s _ ↦ g s z.2) hγ hg

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem phaseModel_tail_eq {L μ : ℝ} {γ g : ℝ → Q → ℝ³} (z : ℝ³ × Q)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseModel L (fun x c ↦ scaledTail (x,μ,c)) γ g z =
      incrementTail L (γ · z.2) (g · z.2) (z.1,μ) :=
  phaseModel_tail (z.1,0) (γ := fun s _ ↦ γ s z.2) (g := fun s _ ↦ g s z.2) hγ hg

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem phaseModel_shifted_eq {L r : ℝ} (hr : 0 < r) {γ g : ℝ → Q → ℝ³} (z : ℝ³ × Q)
    (hγ : ContDiff ℝ ∞ (γ · z.2)) (hg : ContDiff ℝ ∞ (g · z.2)) :
    phaseIncrement L (γ · z.2) (g · z.2) z.1 =
      (r^2)⁻¹ * phaseModel L (fun x c ↦ shiftedKernel (x,r⁻¹,c)) γ g (r⁻¹ • z.1,z.2) :=
  phaseModel_shifted hr (z.1,0) (γ := fun s _ ↦ γ s z.2) (g := fun s _ ↦ g s z.2) hγ hg

end GPFilament.FarPhaseFamily
