/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseFamilyBiot
public import GPFilament.Approximation.SlowSourceKernel

/-! # Joint bounds for the regularized phase rate of the seed curves -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.FarPhase.Bounds

theorem seedScale {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set H} {f : H → E} {B : H → ℝ} {n : ℕ}
    (h : Bounds n S f B) (hS : UniqueDiffOn ℝ S) (a : ℝ) :
    Bounds n S (fun z ↦ a • f z) (fun z ↦ |a| * B z) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hn : ‖L‖ ≤ |a| := by
    change ‖a • ContinuousLinearMap.id ℝ E‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact (h.clm L hS).mono (fun z hz ↦
    mul_le_mul_of_nonneg_right hn ((norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) z hz)))

theorem seedRestrict {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Q} {W : Set (EuclideanSpace ℝ (Fin 3))}
    {n : ℕ} {f : EuclideanSpace ℝ (Fin 3) × Q → E} {B : EuclideanSpace ℝ (Fin 3) × Q → ℝ}
    (h : Bounds n (univ ×ˢ K) f B) (hW : IsOpen W) : Bounds n (W ×ˢ K) f B := by
  refine ⟨h.smooth.mono (fun _ hz ↦ ⟨mem_univ _,hz.2⟩),fun k hk z hz ↦ ?_⟩
  have he : W ×ˢ K =ᶠ[𝓝 z] univ ×ˢ K := by
    filter_upwards [continuous_fst.continuousAt (hW.mem_nhds hz.1)] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _,h.2⟩,fun h ↦ ⟨hp,h.2⟩⟩
  rw [iteratedFDerivWithin_congr_set he k]
  exact h.bound k hk _ ⟨mem_univ _,hz.2⟩

end GPFilament.FarPhase.Bounds

namespace GPFilament.SeedFamily

open FarPhase FarPhaseFamily PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def rateModel (L : ℝ) (K : ℝ³ → ℝ³ → ℝ³) (γ v : ℝ → Q → ℝ³)
    (z : ℝ³ × Q) : ℝ :=
  (1/2:ℝ) * ∫ s in (0:ℝ)..L, ⟪Field.cross (v s z.2) (K z.1 (γ s z.2)), tangent γ s z.2⟫_ℝ

theorem rateModel_bounds {L K₀ B : ℝ} (hL : 0 < L) (n : ℕ)
    {S₀ : Set Q} (hKC : Convex ℝ S₀) (hKu : UniqueDiffOn ℝ S₀) {W : Set ℝ³} (hW : IsOpen W)
    {γ v : ℝ → Q → ℝ³} {K : ℝ³ → ℝ³ → ℝ³}
    (hγ : JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B)
    (hv : JetBound n (univ ×ˢ S₀) (uncurry v) B)
    (hk : ∀ s ∈ Icc 0 L, Bounds n (W ×ˢ S₀)
      (fun z ↦ K z.1 (γ s z.2)) (fun _ ↦ K₀))
    (hks : ContDiffOn ℝ ∞ (fun w : (ℝ³ × Q) × ℝ ↦ K w.1.1 (γ w.2 w.1.2))
      ((W ×ˢ S₀) ×ˢ Icc 0 L)) :
    Bounds n (W ×ˢ S₀) (rateModel L K γ v)
      (fun _ ↦ (1/2)*L*(‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*K₀)*B)) := by
  let S := (univ : Set ℝ³) ×ˢ S₀
  let U := W ×ˢ (univ : Set Q)
  let I := innerSL ℝ (E := ℝ³)
  have he : S ∩ U = W ×ˢ S₀ := by rw [prod_inter_prod,univ_inter,inter_univ]
  have hu := hW.uniqueDiffOn.prod hKu
  let F (z : ℝ³ × Q) (s : ℝ) := ⟪Field.cross (v s z.2) (K z.1 (γ s z.2)), tangent γ s z.2⟫_ℝ
  have hP : ContDiff ℝ ∞ (fun w : (ℝ³ × Q) × ℝ ↦ (w.2,w.1.2)) :=
    contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have hm : MapsTo (fun w : (ℝ³ × Q) × ℝ ↦ (w.2,w.1.2))
      ((W ×ˢ S₀) ×ˢ Icc 0 L) (univ ×ˢ S₀) := fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩
  have htan := (spatial_deriv_smooth hKu hγ.smooth).comp hP.contDiffOn hm
  have hvec := hv.smooth.comp hP.contDiffOn hm
  have hF : ContDiffOn ℝ ∞ (uncurry F) ((W ×ˢ S₀) ×ˢ Icc 0 L) :=
    (I.contDiff.comp_contDiffOn ((Field.cross.contDiff.comp_contDiffOn hvec).clm_apply hks)).clm_apply htan
  have H := Bounds.integrate (S := S) (U := U) (convex_univ.prod hKC)
    (hW.prod isOpen_univ) (he.symm ▸ hu) hL (he.symm ▸ hF)
      (fun s hs ↦ he.symm ▸ (((Bounds.ofJetBound (freeze_jet hKu hv W hW s)).bilinear
        Field.cross (hk s hs) hu).bilinear I
          (Bounds.ofJetBound (freeze_jet hKu (spatial_jetBound hKu hγ) W hW s)) hu))
  rw [he] at H
  have J := H.seedScale hu (1/2:ℝ)
  refine (J.congr (g := rateModel L K γ v) (fun _ _ ↦ rfl)).mono (fun _ _ ↦ ?_)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),sub_zero,← mul_assoc]

theorem rateModel_tail_bounds {L B : ℝ} (hL : 0 < L) (hB : 1 ≤ B) (n : ℕ)
    {K : TailData → ℝ³} (hK : ContDiffOn ℝ ∞ K tailDomain)
    (hj : ∃ C ≥ 0, ∀ {S : Set (ℝ³ × Q)} {f : ℝ³ × Q → TailData},
      UniqueDiffOn ℝ S → MapsTo f S (tailBox B) → JetBound n S f (max (5/4) B) →
        JetBound n S (K ∘ f) C ∧ JetBound n S (fderiv ℝ K ∘ f) C) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {μ : ℝ} {γ v : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → μ ∈ Icc 0 ((4*B)⁻¹) →
      JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B →
      JetBound n (univ ×ˢ S₀) (uncurry v) B →
      Bounds n (scaledAnnulus ×ˢ S₀) (rateModel L (fun x c ↦ K (x,μ,c)) γ v)
        (fun _ ↦ C) := by
  obtain ⟨D,hD,hd⟩ := hj
  let I := innerSL ℝ (E := ℝ³)
  have hB' : 0 ≤ B := by linarith
  refine ⟨(1/2)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*D)*B),by positivity,?_⟩
  intro S₀ μ γ v hKC hKu hμ hγ hv
  let S := scaledAnnulus ×ˢ S₀
  have hS : UniqueDiffOn ℝ S := scaledAnnulus_open.uniqueDiffOn.prod hKu
  have hf s : JetBound n S (fun z ↦ (z.1,μ,γ s z.2)) (max (5/4) B) := by
    have H := JetBound.linear (N := n) (ContinuousLinearMap.fst ℝ ℝ³ Q) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ Q).trans (by norm_num : (1:ℝ) ≤ 5/4))
      (fun z hz ↦ hz.1.2.le)
    have hμB : ‖μ‖ ≤ B := by
      rw [Real.norm_of_nonneg hμ.1]
      exact hμ.2.trans ((inv_le_one_of_one_le₀ (by linarith : 1 ≤ 4*B)).trans hB)
    exact H.pair ((((JetBound.const μ).mono hμB).pair
      (freeze_jet hKu (hγ.of_le_order (Nat.le_succ n)) scaledAnnulus scaledAnnulus_open s) hS).mono
        (max_le le_rfl le_rfl)) hS
  have hm s : MapsTo (fun z : ℝ³ × Q ↦ (z.1,μ,γ s z.2)) S (tailBox B) := by
    intro z hz
    exact ⟨⟨mem_closedBall_zero_iff.mpr hz.1.2.le,fun h ↦
      (not_lt_of_ge hz.1.1.le) (mem_ball_zero_iff.mp h)⟩,
      hμ,(freeze_jet hKu hγ scaledAnnulus scaledAnnulus_open s).mapsTo_ball hz⟩
  apply rateModel_bounds hL n hKC hKu scaledAnnulus_open hγ hv
  · intro s _hs
    exact Bounds.ofJetBound (hd hS (hm s) (hf s)).1
  · apply hK.comp
    · exact (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (contDiffOn_const.prodMk
        (hγ.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
          (fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩)))
    · exact fun z hz ↦ tailBox_subset (by linarith) (hm z.2 hz.1)

theorem rateModel_regular_bounds {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {γ v : ℝ → Q → ℝ³}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ →
      JetBound (n+1) (univ ×ˢ S₀) (uncurry γ) B →
      JetBound n (univ ×ˢ S₀) (uncurry v) B →
      Bounds n (ball 0 R ×ˢ S₀) (rateModel L (fun x c ↦ regularKernel ρ (x-c)) γ v)
        (fun _ ↦ C) := by
  obtain ⟨D,hD,hd⟩ := uniform_regular_jets (H := ℝ³ × Q) hρ (R+B) n (A := R+B) (by linarith)
  let I := innerSL ℝ (E := ℝ³)
  refine ⟨(1/2)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*D)*B),by positivity,?_⟩
  intro S₀ γ v hKC hKu hγ hv
  let W := ball (0:ℝ³) R
  let S := W ×ˢ S₀
  have hW : IsOpen W := isOpen_ball
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod hKu
  apply rateModel_bounds hL n hKC hKu hW hγ hv
  · intro s _hs
    have hX := JetBound.linear (N := n) (ContinuousLinearMap.fst ℝ ℝ³ Q) hS
      ((ContinuousLinearMap.norm_fst_le ℝ ℝ³ Q).trans hR)
      (fun z hz ↦ (mem_ball_zero_iff.mp hz.1).le)
    have hc := freeze_jet hKu (hγ.of_le_order (Nat.le_succ n)) W hW s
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

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem rateModel_shifted {L r : ℝ} (hr : 0 < r)
    {γ v : ℝ → Q → ℝ³} (z : ℝ³ × Q) :
    loopPhaseRate L (γ · z.2) (v · z.2) z.1 =
      (r^2)⁻¹ * rateModel L (fun x c ↦ shiftedKernel (x,r⁻¹,c)) γ v (r⁻¹ • z.1,z.2) := by
  unfold loopPhaseRate rateModel
  change (1/2:ℝ) * (∫ s in (0:ℝ)..L, _) = _
  dsimp only
  rw [mul_left_comm (r^2)⁻¹ (1/2:ℝ)]
  apply congrArg ((1/2:ℝ) * ·)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change (‖z.1-γ s z.2‖^3)⁻¹ *
    ⟪Field.cross (v s z.2) (z.1-γ s z.2),tangent γ s z.2⟫_ℝ = _
  rw [← real_inner_smul_left,← map_smul,← inverseSquare]
  change _ = _ * ⟪Field.cross (v s z.2)
    (inverseSquare (r⁻¹ • z.1-r⁻¹ • γ s z.2)),tangent γ s z.2⟫_ℝ
  rw [← smul_sub,inverseSquare_scale (inv_pos.mpr hr),map_smul,real_inner_smul_left,← mul_assoc]
  have H : (r^2)⁻¹ * ((r⁻¹)^2)⁻¹ = 1 := by field_simp [hr.ne']
  rw [H,one_mul]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem rateModel_moment {L : ℝ} {γ v : ℝ → Q → ℝ³} (z : ℝ³ × Q) (w : ℝ³)
    (hc : ContDiff ℝ ∞ (γ · z.2)) (hv : ContDiff ℝ ∞ (v · z.2)) :
    rateModel L (fun _ _ ↦ w) γ v z = ⟪momentRate L (γ · z.2) (v · z.2),w⟫_ℝ := by
  let I := innerSL ℝ w
  let X (s : ℝ) := Field.cross (tangent γ s z.2) (v s z.2)
  have hc' : Continuous X :=
    (Field.cross.continuous.comp (hc.deriv' (n := ∞)).continuous).clm_apply hv.continuous
  unfold rateModel momentRate
  rw [real_inner_smul_left]
  apply congrArg ((1/2:ℝ) * ·)
  suffices H : (∫ s in (0:ℝ)..L, ⟪Field.cross (v s z.2) w,tangent γ s z.2⟫_ℝ) =
      I (∫ s in (0:ℝ)..L, X s) by
    refine H.trans ?_
    rw [show I = innerSL ℝ w from rfl,innerSL_apply_apply]
    exact real_inner_comm _ _
  rw [← I.intervalIntegral_comp_comm (hc'.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [inner_cross_cycle]
  change _ = (innerSL ℝ w) (X s)
  rw [innerSL_apply_apply]
  exact real_inner_comm _ _

end GPFilament.SeedFamily

end
