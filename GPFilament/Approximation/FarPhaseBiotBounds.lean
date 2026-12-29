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
open scoped ContDiff

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def biotModel (L : ℝ) (K : ℝ³ → ℝ³ → ℝ³) (γ : ℝ → ℝ → ℝ³)
    (z : ℝ³ × ℝ) : ℝ³ :=
  (1/2:ℝ) • ∫ s in (0:ℝ)..L, Field.cross (tangent γ s z.2) (K z.1 (γ s z.2))

theorem biotModel_bounds {L K₀ B : ℝ} (hL : 0 < L) (n : ℕ)
    {T : ℝ} (hT : 0 < T) {W : Set ℝ³} (hW : IsOpen W)
    {γ : ℝ → ℝ → ℝ³} {K : ℝ³ → ℝ³ → ℝ³}
    (hγ : JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B)
    (hk : ∀ s ∈ Icc 0 L, Bounds n (W ×ˢ Icc 0 T)
      (fun z ↦ K z.1 (γ s z.2)) (fun _ ↦ K₀))
    (hks : ContDiffOn ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦ K w.1.1 (γ w.2 w.1.2))
      ((W ×ˢ Icc 0 T) ×ˢ Icc 0 L)) :
    Bounds n (W ×ˢ Icc 0 T) (biotModel L K γ)
      (fun _ ↦ (1/2)*L*(‖Field.cross‖*(2:ℝ)^n*B*K₀)) := by
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  let U := W ×ˢ (univ : Set ℝ)
  have he : S ∩ U = W ×ˢ Icc 0 T := by rw [prod_inter_prod,univ_inter,inter_univ]
  have hu := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  let F (z : ℝ³ × ℝ) (s : ℝ) := Field.cross (tangent γ s z.2) (K z.1 (γ s z.2))
  have hP : ContDiff ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦ (w.2,w.1.2)) :=
    contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have htan := (spatial_deriv_smooth (uniqueDiffOn_Icc hT) hγ.smooth).comp hP.contDiffOn
    (show MapsTo _ ((W ×ˢ Icc 0 T) ×ˢ Icc 0 L) (univ ×ˢ Icc 0 T) from
      fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩)
  have hF : ContDiffOn ℝ ∞ (uncurry F) ((W ×ˢ Icc 0 T) ×ˢ Icc 0 L) :=
    (Field.cross.contDiff.comp_contDiffOn htan).clm_apply hks
  have H := Bounds.integrate (S := S) (U := U) (convex_univ.prod (convex_Icc 0 T))
    (hW.prod isOpen_univ) (he.symm ▸ hu) hL (he.symm ▸ hF)
      (fun s hs ↦ he.symm ▸ (Bounds.ofJetBound
        (freeze_jet hT (spatial_jetBound (uniqueDiffOn_Icc hT) hγ) W hW s)).bilinear
          Field.cross (hk s hs) hu)
  let A : ℝ³ →L[ℝ] ℝ³ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ³
  have hA : ‖A‖ ≤ 1/2 := by
    change ‖(1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ³‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hV : Bounds n (W ×ˢ Icc 0 T) (biotModel L K γ)
      (fun _ ↦ ‖A‖*((L-0)*(‖Field.cross‖*(2:ℝ)^n*B*K₀))) := by
    exact ((he ▸ H).clm A hu).congr (fun _ _ ↦ rfl)
  apply hV.mono
  intro z hz
  have hK₀ := (norm_nonneg _).trans ((hk 0 ⟨le_rfl,hL.le⟩).bound 0 (Nat.zero_le _) z hz)
  have hB := hγ.nonneg
  rw [sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hL.le) (by positivity)

theorem biotModel_tail_bounds {L B : ℝ} (hL : 0 < L) (hB : 1 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T μ : ℝ} {γ : ℝ → ℝ → ℝ³}, 0 < T → μ ∈ Icc 0 ((4*B)⁻¹) →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      Bounds n (scaledAnnulus ×ˢ Icc 0 T) (biotModel L (fun x c ↦ scaledTail (x,μ,c)) γ)
        (fun _ ↦ C) := by
  obtain ⟨D,hD,hd⟩ := uniform_tail_jets (H := ℝ³ × ℝ) B (by linarith) n
    (A := max (5/4) B) (by positivity)
  have hB' : 0 ≤ B := by linarith
  refine ⟨(1/2)*L*(‖Field.cross‖*(2:ℝ)^n*B*D),by positivity,?_⟩
  intro T μ γ hT hμ hγ
  let S := scaledAnnulus ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := scaledAnnulus_open.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hf s : JetBound n S (fun z ↦ (z.1,μ,γ s z.2)) (max (5/4) B) := by
    have H := JetBound.linear (N := n) (ContinuousLinearMap.fst ℝ ℝ³ ℝ) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ).trans (by norm_num : (1:ℝ) ≤ 5/4))
      (fun z hz ↦ hz.1.2.le)
    have hμB : ‖μ‖ ≤ B := by
      rw [Real.norm_of_nonneg hμ.1]
      exact hμ.2.trans ((inv_le_one_of_one_le₀ (by linarith : 1 ≤ 4*B)).trans hB)
    exact H.pair ((((JetBound.const μ).mono hμB).pair
      (freeze_jet hT (hγ.of_le_order (Nat.le_succ n)) scaledAnnulus scaledAnnulus_open s) hS).mono
        (max_le le_rfl le_rfl)) hS
  have hm s : MapsTo (fun z : ℝ³ × ℝ ↦ (z.1,μ,γ s z.2)) S (tailBox B) := by
    intro z hz
    exact ⟨⟨mem_closedBall_zero_iff.mpr hz.1.2.le,fun h ↦
      (not_lt_of_ge hz.1.1.le) (mem_ball_zero_iff.mp h)⟩,
      hμ,(freeze_jet hT hγ scaledAnnulus scaledAnnulus_open s).mapsTo_ball hz⟩
  apply biotModel_bounds hL n hT scaledAnnulus_open hγ
  · intro s _hs
    exact Bounds.ofJetBound (hd hS (hm s) (hf s)).1
  · apply scaledTail_smooth.comp
    · exact (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (contDiffOn_const.prodMk
        (hγ.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
          (fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩)))
    · exact fun z hz ↦ tailBox_subset (by linarith) (hm z.2 hz.1)

theorem biotModel_regular_bounds {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ : ℝ → ℝ → ℝ³}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      Bounds n (Metric.ball 0 R ×ˢ Icc 0 T) (biotModel L (fun x c ↦ regularKernel ρ (x-c)) γ)
        (fun _ ↦ C) := by
  obtain ⟨D,hD,hd⟩ := uniform_regular_jets (H := ℝ³ × ℝ) hρ (R+B) n (A := R+B) (by linarith)
  refine ⟨(1/2)*L*(‖Field.cross‖*(2:ℝ)^n*B*D),by positivity,?_⟩
  intro T γ hT hγ
  let W := Metric.ball (0:ℝ³) R
  let S := W ×ˢ Icc 0 T
  have hW : IsOpen W := Metric.isOpen_ball
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  apply biotModel_bounds hL n hT hW hγ
  · intro s _hs
    have hX := JetBound.linear (N := n) (ContinuousLinearMap.fst ℝ ℝ³ ℝ) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ).trans hR)
      (fun z hz ↦ (mem_ball_zero_iff.mp hz.1).le)
    have hc := freeze_jet hT (hγ.of_le_order (Nat.le_succ n)) W hW s
    let N : ℝ³ →L[ℝ] ℝ³ := -ContinuousLinearMap.id ℝ ℝ³
    have hN : ‖N‖ ≤ 1 := by
      change ‖-ContinuousLinearMap.id ℝ ℝ³‖ ≤ _
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    have hh := hX.add ((hc.clm N hS).mono (mul_le_of_le_one_left hB hN)) hS
    have hf : JetBound n S (fun z ↦ z.1-γ s z.2) (R+B) := hh.congr (fun _ _ ↦ sub_eq_add_neg _ _)
    exact Bounds.ofJetBound (hd hS hf.mapsTo_ball hf).1
  · exact (regularKernel_smooth hρ).comp_contDiffOn
      ((contDiff_fst.comp contDiff_fst).contDiffOn.sub
        (hγ.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
          (fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩)))

theorem biot_cutoff_near {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T G : ℝ} {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      Bounds n (Metric.ball 0 R ×ˢ Icc 0 T) (uncurry ζ) (fun _ ↦ G) →
      (∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0:ℝ) 1, ρ ≤ ‖x-(γ s t+σ • g s t)‖) →
      Bounds n (Metric.ball 0 R ×ˢ Icc 0 T)
        (uncurry fun x t ↦ ζ x t • loopBiotSavart L (γ · t) x) (fun _ ↦ C*G) := by
  obtain ⟨C,hC,h⟩ := biotModel_regular_bounds hL hρ hR hB n
  let I : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := ContinuousLinearMap.lsmul ℝ ℝ
  let D := ‖I‖*(2:ℝ)^n*C
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro T G γ g ζ hT hγ hζ hsep
  have H := h hT hγ
  have he := (cutoff_eq (L := L) hρ hsep).1
  have hS := (Metric.isOpen_ball (x := (0:ℝ³)) (ε := R)).uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  refine ((hζ.bilinear I H hS).congr (fun z hz ↦ he ⟨mem_univ _,hz.2⟩)).mono
    (fun _ _ ↦ by change ‖I‖*(2:ℝ)^n*G*C ≤ D*G; dsimp [D]; ring_nf; rfl)

end GPFilament.FarPhase
