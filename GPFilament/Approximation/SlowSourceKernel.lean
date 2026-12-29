/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhase
public import GPFilament.Approximation.FarSourceUniform

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.SlowExterior

open FarPhase PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def rateModel (L : ℝ) (K : ℝ³ → ℝ³ → ℝ³) (γ v : ℝ → ℝ → ℝ³)
    (z : ℝ³ × ℝ) : ℝ :=
  (1/2:ℝ) * ∫ s in (0:ℝ)..L, ⟪Field.cross (v s z.2) (K z.1 (γ s z.2)), tangent γ s z.2⟫_ℝ

theorem rateModel_bounds {L K₀ B : ℝ} (hL : 0 < L) (n : ℕ)
    {T : ℝ} (hT : 0 < T) {W : Set ℝ³} (hW : IsOpen W)
    {γ v : ℝ → ℝ → ℝ³} {K : ℝ³ → ℝ³ → ℝ³}
    (hγ : JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B)
    (hv : JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B)
    (hk : ∀ s ∈ Icc 0 L, Bounds n (W ×ˢ Icc 0 T)
      (fun z ↦ K z.1 (γ s z.2)) (fun _ ↦ K₀))
    (hks : ContDiffOn ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦ K w.1.1 (γ w.2 w.1.2))
      ((W ×ˢ Icc 0 T) ×ˢ Icc 0 L)) :
    Bounds n (W ×ˢ Icc 0 T) (rateModel L K γ v)
      (fun _ ↦ (1/2)*L*(‖innerSL ℝ (E := ℝ³)‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*K₀)*B)) := by
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  let U := W ×ˢ (univ : Set ℝ)
  let I := innerSL ℝ (E := ℝ³)
  have he : S ∩ U = W ×ˢ Icc 0 T := by rw [prod_inter_prod,univ_inter,inter_univ]
  have hu := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  let F (z : ℝ³ × ℝ) (s : ℝ) := ⟪Field.cross (v s z.2) (K z.1 (γ s z.2)), tangent γ s z.2⟫_ℝ
  have hP : ContDiff ℝ ∞ (fun w : (ℝ³ × ℝ) × ℝ ↦ (w.2,w.1.2)) :=
    contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have hm : MapsTo (fun w : (ℝ³ × ℝ) × ℝ ↦ (w.2,w.1.2))
      ((W ×ˢ Icc 0 T) ×ˢ Icc 0 L) (univ ×ˢ Icc 0 T) := fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩
  have htan := (spatial_deriv_smooth (uniqueDiffOn_Icc hT) hγ.smooth).comp hP.contDiffOn hm
  have hvec := hv.smooth.comp hP.contDiffOn hm
  have hF : ContDiffOn ℝ ∞ (uncurry F) ((W ×ˢ Icc 0 T) ×ˢ Icc 0 L) :=
    (I.contDiff.comp_contDiffOn ((Field.cross.contDiff.comp_contDiffOn hvec).clm_apply hks)).clm_apply htan
  have H := Bounds.integrate (S := S) (U := U) (convex_univ.prod (convex_Icc 0 T))
    (hW.prod isOpen_univ) (he.symm ▸ hu) hL (he.symm ▸ hF)
      (fun s hs ↦ he.symm ▸ (((Bounds.ofJetBound (freeze_jet hT hv W hW s)).bilinear
        Field.cross (hk s hs) hu).bilinear I
          (Bounds.ofJetBound (freeze_jet hT (spatial_jetBound (uniqueDiffOn_Icc hT) hγ) W hW s)) hu))
  have J := (he ▸ H).const_smul hu (1/2:ℝ)
  refine (J.congr (g := rateModel L K γ v) (fun _ _ ↦ rfl)).mono (fun _ _ ↦ ?_)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),sub_zero,← mul_assoc]

theorem rateModel_tail_bounds {L B : ℝ} (hL : 0 < L) (hB : 1 ≤ B) (n : ℕ)
    {K : TailData → ℝ³} (hK : ContDiffOn ℝ ∞ K tailDomain)
    (hj : ∃ C ≥ 0, ∀ {S : Set (ℝ³ × ℝ)} {f : ℝ³ × ℝ → TailData},
      UniqueDiffOn ℝ S → MapsTo f S (tailBox B) → JetBound n S f (max (5/4) B) →
        JetBound n S (K ∘ f) C ∧ JetBound n S (fderiv ℝ K ∘ f) C) :
    ∃ C ≥ 0, ∀ {T μ : ℝ} {γ v : ℝ → ℝ → ℝ³}, 0 < T → μ ∈ Icc 0 ((4*B)⁻¹) →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B →
      Bounds n (scaledAnnulus ×ˢ Icc 0 T) (rateModel L (fun x c ↦ K (x,μ,c)) γ v)
        (fun _ ↦ C) := by
  obtain ⟨D,hD,hd⟩ := hj
  let I := innerSL ℝ (E := ℝ³)
  have hB' : 0 ≤ B := by linarith
  refine ⟨(1/2)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*D)*B),by positivity,?_⟩
  intro T μ γ v hT hμ hγ hv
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
  apply rateModel_bounds hL n hT scaledAnnulus_open hγ hv
  · intro s _hs
    exact Bounds.ofJetBound (hd hS (hm s) (hf s)).1
  · apply hK.comp
    · exact (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (contDiffOn_const.prodMk
        (hγ.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
          (fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩)))
    · exact fun z hz ↦ tailBox_subset (by linarith) (hm z.2 hz.1)

theorem rateModel_regular_bounds {L ρ R B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T : ℝ} {γ v : ℝ → ℝ → ℝ³}, 0 < T →
      JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) B →
      JetBound n (univ ×ˢ Icc 0 T) (uncurry v) B →
      Bounds n (ball 0 R ×ˢ Icc 0 T) (rateModel L (fun x c ↦ regularKernel ρ (x-c)) γ v)
        (fun _ ↦ C) := by
  obtain ⟨D,hD,hd⟩ := uniform_regular_jets (H := ℝ³ × ℝ) hρ (R+B) n (A := R+B) (by linarith)
  let I := innerSL ℝ (E := ℝ³)
  refine ⟨(1/2)*L*(‖I‖*(2:ℝ)^n*(‖Field.cross‖*(2:ℝ)^n*B*D)*B),by positivity,?_⟩
  intro T γ v hT hγ hv
  let W := ball (0:ℝ³) R
  let S := W ×ˢ Icc 0 T
  have hW : IsOpen W := isOpen_ball
  have hS : UniqueDiffOn ℝ S := hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  apply rateModel_bounds hL n hT hW hγ hv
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

theorem rateModel_shifted {L r : ℝ} (hr : 0 < r)
    {γ v : ℝ → ℝ → ℝ³} (z : ℝ³ × ℝ) :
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

theorem rateModel_moment {L : ℝ} {γ v : ℝ → ℝ → ℝ³} (z : ℝ³ × ℝ) (w : ℝ³)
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

theorem vector_localBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {n : ℕ} {W : Set ℝ³} (hW : IsOpen W)
    {f : ℝ³ × ℝ → E} {B : ℝ} (h : Bounds n (W ×ˢ Icc 0 T) f (fun _ ↦ B))
    {x : ℝ³} (hx : x ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ B := by
  have E : W ×ˢ Icc 0 T =ᶠ[𝓝 (x,t)] slab T := by
    filter_upwards [continuous_fst.continuousAt (hW.mem_nhds hx)] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _,h.2⟩,fun h ↦ ⟨hp,h.2⟩⟩
  rw [← iteratedFDerivWithin_congr_set E k]
  exact h.bound k hk _ ⟨hx,ht⟩

theorem vector_weighted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {n d : ℕ} {f : ℝ³ × ℝ → E} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hnear : ∀ k ≤ n, ∀ x : ℝ³, ‖x‖ ≤ R → ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ B)
    (hfar : ∀ k ≤ n, ∀ x : ℝ³, R < ‖x‖ → ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ B*(‖x‖^d)⁻¹) :
    ∀ k ≤ n, ∀ x : ℝ³, ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k f (slab T) (x,t)‖ ≤ (2*R)^d*B*(√(1+‖x‖^2)^d)⁻¹ := by
  intro k hk x t ht
  have hs : 0 < √(1+‖x‖^2) := Real.sqrt_pos.2 (by positivity)
  have he : (√(1+‖x‖^2))^2 = 1+‖x‖^2 := Real.sq_sqrt (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hs _)]
  by_cases hx : ‖x‖ ≤ R
  · have H : √(1+‖x‖^2) ≤ 2*R := by
      nlinarith [sq_nonneg ‖x‖,sq_nonneg (R-1),mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ R+‖x‖ by positivity)]
    exact (mul_le_mul (hnear k hk x hx t ht) (pow_le_pow_left₀ hs.le H d)
      (by positivity) hB).trans_eq (mul_comm _ _)
  · have hx' : R < ‖x‖ := lt_of_not_ge hx
    have hr : 1 ≤ ‖x‖ := hR.trans hx'.le
    have H : √(1+‖x‖^2) ≤ 2*‖x‖ := by nlinarith [sq_nonneg (‖x‖-1)]
    calc
      _ ≤ (B*(‖x‖^d)⁻¹)*(2*‖x‖)^d :=
        mul_le_mul (hfar k hk x hx' t ht) (pow_le_pow_left₀ hs.le H d) (by positivity) (by positivity)
      _ = 2^d*B := by
        rw [mul_pow]
        have hn : ‖x‖ ≠ 0 := by linarith
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) hB

end GPFilament.SlowExterior
