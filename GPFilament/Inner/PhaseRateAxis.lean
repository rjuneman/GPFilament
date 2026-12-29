/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Expansion
import GPFilament.Inner.RelativePhaseJets
import GPFilament.Phase.TemporalCorrection

/-! # Bounds for the curvature, logarithmic coefficient and loop field -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.PhaseRate

open PhaseKernel RelativePhase GPFilament.Field

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

set_option maxHeartbeats 800000 in
theorem loop_jet {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) (N : ℕ) :
    ∃ B, ∀ {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
    JetBound N (univ ×ˢ K) (fun p ↦ loopField L (γ · p.2) p.1) B := by
  obtain ⟨C,hC,hb⟩ := boundedFamily_jetBound (H := Q) (E := ℝ³) (N+5) M
  let T := Metric.closedBall (0 : ℝ³ × ℝ³ × ℝ³) C ∩ {q | m ≤ ‖q.1‖}
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
  have hTV : T ⊆ jetDomain := fun q hq ↦ norm_ne_zero_iff.mp (hm.trans_le hq.2).ne'
  obtain ⟨D,hD,hcomp⟩ := compose_compact_model (H := ℝ × Q)
    (isOpen_ne.preimage (continuous_fst : Continuous (Prod.fst : ℝ³ × ℝ³ × ℝ³ → ℝ³)))
    hT hTV offsetSource_smooth N hC
  refine ⟨(L/2-0)*D + (0-(-(L/2)))*D,?_⟩
  intro K lam γ e₁ e₂ hK hu hf
  let S := (univ : Set ℝ) ×ˢ K
  let a := L/2
  have ha : 0 < a := half_pos hL
  have hc : Convex ℝ S := convex_univ.prod hK
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hγ := hb hf.curve
  have ht := spatial_jetBound hu hγ
  have hq := spatial_jetBound hu ht
  have hw := spatial_jetBound hu hq
  have hAvg {f : ℝ → Q → ℝ³} {j : ℕ} (hj : N ≤ j)
      (hf' : JetBound j S (uncurry f) C) (k : ℕ) (h : ℝ) :
      JetBound N S (fun p ↦ Field.average (f · p.2) k p.1 h) C := by
    let A (t : ℝ) : (ℝ × Q) →ᴬ[ℝ] (ℝ × Q) :=
      { toFun := fun p ↦ (p.1+t*h,p.2)
        linear := LinearMap.id
        map_vadd' := fun p q ↦ by change ((q.1+p.1)+t*h,q.2+p.2) = (q.1+(p.1+t*h),q.2+p.2); rw [add_assoc]
        cont := by fun_prop }
    let F (p : ℝ × Q) (t : ℝ) := t^k • f (p.1+t*h) p.2
    have H : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ Icc 0 1) := by
      let J (q : (ℝ × Q) × ℝ) := (q.1.1 + q.2*h,q.1.2)
      have hJ : ContDiff ℝ ∞ J := by unfold J; fun_prop
      exact (contDiff_snd.pow k).contDiffOn.smul
        (hf'.smooth.comp hJ.contDiffOn (fun _ hp ↦ ⟨mem_univ _,hp.1.2⟩))
    have HB (t : ℝ) (ht : t ∈ Icc 0 1) : JetBound N S (F · t) C := by
      let B : ℝ³ →L[ℝ] ℝ³ := t^k • ContinuousLinearMap.id ℝ ℝ³
      have hB : ‖B‖ ≤ 1 := by
        dsimp [B]
        rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ht.1 _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
          ContinuousLinearMap.norm_id_le
      exact (((hf'.of_le_order hj).affine (A t) hs hs (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
        ContinuousLinearMap.norm_id_le).clm B hs).mono (mul_le_of_le_one_left hC hB)
    change JetBound N S (fun p ↦ ∫ t in (0:ℝ)..1, F p t) C
    simpa only [sub_zero,one_mul] using jet_integral hc hs (by norm_num : (0:ℝ) < 1) hC H HB
  have hSlice (h : ℝ) (hh : h ∈ Icc (-a) a) :
      JetBound N S (fun p ↦ offsetSource (axialData (γ · p.2) p.1 h)) D := by
    let d (p : ℝ × Q) := axialData (γ · p.2) p.1 h
    have H₁ := hAvg (by omega) ht 0 h
    have H₂ := hAvg (by omega) hq 1 h
    have H₃ := hAvg (by omega) hw 2 h
    have hData : JetBound N S d C := by
      have H := H₁.pair (H₂.pair H₃ hs) hs
      apply (H.mono (by simp)).congr
      intro p hp
      simp only [d,axialData,dividedDiff,dividedDiffDeriv,Field.average,
        pow_zero,pow_one,one_smul]
    apply hcomp hs _ hData
    intro p hp
    exact ⟨hData.mapsTo_ball hp,
      dividedDiff_bound_below hm hf _ hp.2 _ _ hL (abs_le.mpr hh)⟩
  have havg (h : ℝ) (hh : h ∈ Icc (-a) a) :
      JetBound N S (fun p ↦ axialAverage (γ · p.2) p.1 h) D := by
    let G (p : ℝ × Q) (t : ℝ) := offsetSource (axialData (γ · p.2) p.1 (t*h))
    have hm' (t : ℝ) (ht : t ∈ Icc 0 1) : t*h ∈ Icc (-a) a := by
      apply abs_le.mp
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_le.mpr hh)
    have hG : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc 0 1) := by
      let f (p : (ℝ × Q) × ℝ) := axialData (γ · p.1.2) p.1.1 p.2
      have hf' : ContDiffOn ℝ ∞ f (S ×ˢ univ) := by
        have H₁ := param_average_smooth hK hu ht.smooth (w := fun t ↦ t^0) (by fun_prop)
        have H₂ := param_average_smooth hK hu hq.smooth (w := fun t ↦ t^1) (by fun_prop)
        have H₃ := param_average_smooth hK hu hw.smooth (w := fun t ↦ t^2) (by fun_prop)
        exact (H₁.prodMk (H₂.prodMk H₃)).congr (by
          intro p hp
          simp only [f,axialData,dividedDiff,dividedDiffDeriv,Field.average,pow_zero,pow_one,one_smul])
      let J (p : (ℝ × Q) × ℝ) := (p.1,p.2*h)
      have hJ : ContDiff ℝ ∞ J := by unfold J; fun_prop
      exact offsetSource_smooth.comp
        (hf'.comp hJ.contDiffOn (fun _ hp ↦ ⟨hp.1,mem_univ _⟩))
        (fun p hp ↦ norm_ne_zero_iff.mp
          (hm.trans_le (dividedDiff_bound_below hm hf _ hp.1.2 _ _ hL
            (abs_le.mpr (hm' _ hp.2)))).ne')
    change JetBound N S (fun p ↦ ∫ t in (0:ℝ)..1, G p t) D
    simpa only [sub_zero,one_mul] using jet_integral hc hs (by norm_num : (0:ℝ) < 1)
      hD hG (fun t ht ↦ hSlice (t*h) (hm' t ht))
  let G (p : ℝ × Q) (h : ℝ) := axialAverage (γ · p.2) p.1 h
  have hG : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc (-a) a) :=
    axialAverage_smooth hL hm hK hu hf
  have H₁ := jet_integral hc hs ha hD
    (hG.mono (fun _ hp ↦ ⟨hp.1,(neg_nonpos.mpr ha.le).trans hp.2.1,hp.2.2⟩))
    (fun t ht ↦ havg t ⟨(neg_nonpos.mpr ha.le).trans ht.1,ht.2⟩)
  have H₂ := jet_integral hc hs (neg_lt_zero.mpr ha) hD
    (hG.mono (fun _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans ha.le⟩))
    (fun t ht ↦ havg t ⟨ht.1,ht.2.trans ha.le⟩)
  apply (H₁.add (jet_neg hs H₂) hs).congr
  intro p hp
  change loopField L (γ · p.2) p.1 = (∫ t in (0:ℝ)..a, G p t) + -∫ t in -a..0, G p t
  rw [← sub_eq_add_neg]
  refine Eq.trans ?_ (spatialRest_axis_integral hL hm hK hu hf _ hp.2 p.1).2
  unfold loopField
  apply intervalIntegral.integral_congr_ae
  have hn : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := ae_iff.mpr (by simp)
  exact hn.mono (fun h hh _ ↦ (spatialRest_on_axis (hf.framed _ hp.2) p.1 h hh).symm)

open NormalKernel in
theorem coefficient_jet {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) (N : ℕ) :
    ∃ B, ∀ {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³},
    UniqueDiffOn ℝ K → IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
    JetBound N (univ ×ˢ K) (fun p ↦
      (normalCurvature (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1,
        (Real.log (L*lam p.2)-1)/2)) B := by
  obtain ⟨C,hC,hb⟩ := boundedFamily_jetBound (H := Q) (E := ℝ³) (N+5) M
  let V : Set CorrectionData := correctionDomain
  let A : Set CorrectionData := Metric.closedBall 0 C ∩ {p | m ≤ ‖p.2.1‖}
  let f (p : CorrectionData) : ℝ² × ℝ := (kAt p,(Real.log (L*‖p.2.1‖)-1)/2)
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_snd.fst.norm)
  have hAV : A ⊆ V := fun _ h ↦ hm.trans_le h.2
  have hf : ContDiffOn ℝ ∞ f V := by
    have hn (p : CorrectionData) (hp : p ∈ V) : 0 < ‖p.2.1‖ := hp
    have hv : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ‖p.2.1‖) V :=
      contDiffOn_snd.fst.norm ℝ (fun p hp ↦ norm_ne_zero_iff.mp (hn p hp).ne')
    have hden := hv.pow 2
    have h₁ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ⟪p.2.2.1,p.2.2.2.1⟫_ℝ / ‖p.2.1‖^2) V :=
      (contDiffOn_snd.snd.fst.inner ℝ contDiffOn_snd.snd.snd.fst).div hden
      (fun p hp ↦ pow_ne_zero _ (hn p hp).ne')
    have h₂ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ⟪p.2.2.1,p.2.2.2.2⟫_ℝ / ‖p.2.1‖^2) V :=
      (contDiffOn_snd.snd.fst.inner ℝ contDiffOn_snd.snd.snd.snd).div hden
      (fun p hp ↦ pow_ne_zero _ (hn p hp).ne')
    let B := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hk : ContDiffOn ℝ ∞ kAt V := by
      refine B.contDiff.comp_contDiffOn (contDiffOn_pi.mpr ?_)
      intro j
      fin_cases j
      · exact h₁
      · exact h₂
    exact hk.prodMk (((((contDiffOn_const (c := L)).mul hv).log (fun p hp ↦ (mul_pos hL (hn p hp)).ne')).sub
      contDiffOn_const).div_const 2)
  obtain ⟨B,_,hB⟩ := compose_compact_model (H := ℝ × Q) correctionDomain_open hA hAV hf N hC
  refine ⟨B,?_⟩
  intro K lam γ e₁ e₂ hu hTube
  let S := (univ : Set ℝ) ×ˢ K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  let T (p : ℝ × Q) := deriv (γ · p.2) p.1
  let D (p : ℝ × Q) := deriv (deriv (γ · p.2)) p.1
  let F (p : ℝ × Q) : CorrectionData := (0,T p,D p,e₁ p.1 p.2,e₂ p.1 p.2)
  have hT := spatial_jetBound hu (hb hTube.curve)
  have hD := spatial_jetBound hu hT
  have hF : JetBound N S F C := by
    have Hz := JetBound.const (N := N) (S := S) (0:ℝ²)
    exact (Hz.pair ((hT.of_le_order (by omega : N ≤ N+4)).pair
      ((hD.of_le_order (by omega : N ≤ N+3)).pair
        (((hb hTube.fst).of_le_order (by omega : N ≤ N+5)).pair
          ((hb hTube.snd).of_le_order (by omega : N ≤ N+5)) hS) hS) hS) hS).mono (by simp [hC])
  have hmF : MapsTo F S A := by
    intro p hp
    refine ⟨hF.mapsTo_ball hp,?_⟩
    change m ≤ ‖T p‖
    rw [show ‖T p‖ = lam p.2 from (hTube.framed _ hp.2).speed _]
    exact chord_speed_lower hL hTube hp.2 p.1
  apply (hB hS hmF hF).congr
  intro p hp
  simp only [Function.comp_apply,f,F,kAt,T,D,(hTube.framed _ hp.2).speed,normalCurvature]

end GPFilament.PhaseRate

end
