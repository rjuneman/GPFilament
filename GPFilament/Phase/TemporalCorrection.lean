/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Correction

/-! # The bounded part of the temporal homogeneous model -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.PhaseKernel

open NormalKernel (columns columns_apply rotR)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def timeModel (L lam : ℝ) (e₁ e₂ X : ℝ³) (k z u : ℝ²) : ℝ :=
  -⟪X,columns e₁ e₂ (modelCorrection L lam k z)⟫_ℝ -
    (⟪k,u⟫_ℝ/(2*‖u‖^2))*⟪X,columns e₁ e₂ (rotR u)⟫_ℝ -
    ((Real.log (L*lam)-1)/2)*⟪X,columns e₁ e₂ (rotR k)⟫_ℝ

abbrev TimeModelData := CorrectionData × ℝ³ × ℝ²

def timeModelDomain : Set TimeModelData := {p | p.1 ∈ correctionDomain ∧ 0 < ‖p.2.2‖}

def kAt (p : CorrectionData) : ℝ² :=
  let v := ‖p.2.1‖
  !₂[⟪p.2.2.1,p.2.2.2.1⟫_ℝ / v^2,⟪p.2.2.1,p.2.2.2.2⟫_ℝ / v^2]

def timeModelAt (L : ℝ) (p : TimeModelData) : ℝ :=
  timeModel L ‖p.1.2.1‖ p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 (kAt p.1) p.1.1 p.2.2

theorem timeModelDomain_open : IsOpen timeModelDomain :=
  (correctionDomain_open.preimage continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd.snd.norm)

private theorem kAt_smooth : ContDiffOn ℝ ∞ kAt correctionDomain := by
  let v (p : CorrectionData) := ‖p.2.1‖
  have hp (p : CorrectionData) (hp : p ∈ correctionDomain) : 0 < v p := hp
  have hv : ContDiffOn ℝ ∞ v correctionDomain :=
    contDiffOn_snd.fst.norm ℝ fun p hp' ↦ norm_ne_zero_iff.mp (hp p hp').ne'
  let B := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hs₁ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ⟪p.2.2.1,p.2.2.2.1⟫_ℝ / v p^2) correctionDomain :=
    (contDiffOn_snd.snd.fst.inner ℝ contDiffOn_snd.snd.snd.fst).div (hv.pow 2)
      (fun p h ↦ pow_ne_zero 2 (hp p h).ne')
  have hs₂ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ⟪p.2.2.1,p.2.2.2.2⟫_ℝ / v p^2) correctionDomain :=
    (contDiffOn_snd.snd.fst.inner ℝ contDiffOn_snd.snd.snd.snd).div (hv.pow 2)
      (fun p h ↦ pow_ne_zero 2 (hp p h).ne')
  refine B.contDiff.comp_contDiffOn (contDiffOn_pi.mpr ?_)
  intro i
  fin_cases i
  · exact hs₁
  · exact hs₂

theorem timeModelAt_smooth {L : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ ∞ (timeModelAt L) timeModelDomain := by
  have hm : MapsTo (Prod.fst : TimeModelData → CorrectionData) timeModelDomain correctionDomain :=
    fun _ h ↦ h.1
  have hC := (correctionAt_smooth hL).comp contDiffOn_fst hm
  let c (p : TimeModelData) := ‖p.1.2.1‖
  let X (p : TimeModelData) := p.2.1
  let u (p : TimeModelData) := p.2.2
  let k (p : TimeModelData) := kAt p.1
  let e₁ (p : TimeModelData) := p.1.2.2.2.1
  let e₂ (p : TimeModelData) := p.1.2.2.2.2
  have hc : ContDiffOn ℝ ∞ c timeModelDomain := by
    have H (p : TimeModelData) (hp : p ∈ timeModelDomain) : p.1.2.1 ≠ 0 :=
      norm_ne_zero_iff.mp (show 0 < c p from hp.1).ne'
    exact contDiffOn_fst.snd.fst.norm ℝ H
  have hX : ContDiffOn ℝ ∞ X timeModelDomain := contDiffOn_snd.fst
  have hu : ContDiffOn ℝ ∞ u timeModelDomain := contDiffOn_snd.snd
  have hk : ContDiffOn ℝ ∞ k timeModelDomain := kAt_smooth.comp contDiffOn_fst hm
  have he₁ : ContDiffOn ℝ ∞ e₁ timeModelDomain := contDiffOn_fst.snd.snd.snd.fst
  have he₂ : ContDiffOn ℝ ∞ e₂ timeModelDomain := contDiffOn_fst.snd.snd.snd.snd
  have hrot {f : TimeModelData → ℝ²} (hf : ContDiffOn ℝ ∞ f timeModelDomain) :
      ContDiffOn ℝ ∞ (fun p ↦ columns (e₁ p) (e₂ p) (rotR (f p))) timeModelDomain := by
    have hf' := rotR.contDiff.comp_contDiffOn hf
    let P (j : Fin 2) : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj j
    simp only [columns_apply]
    exact (((P 0).contDiff.comp_contDiffOn hf').smul he₁).add
      (((P 1).contDiff.comp_contDiffOn hf').smul he₂)
  have hu' (p : TimeModelData) (hp : p ∈ timeModelDomain) : ‖u p‖ ≠ 0 :=
    (show 0 < ‖u p‖ from hp.2).ne'
  have hA := (hk.inner ℝ hu).div ((hu.norm_sq ℝ).const_smul (2:ℝ))
    (fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hu' p hp)))
  have hlog := ((hc.const_smul L).log (fun p hp ↦
    mul_ne_zero hL.ne' (show 0 < c p from hp.1).ne')).sub (contDiffOn_const (c := (1:ℝ)))
  exact (((hX.inner ℝ hC).neg).sub (hA.mul (hX.inner ℝ (hrot hu)))).sub
    ((hlog.div_const 2).mul (hX.inner ℝ (hrot hk)))

theorem timeModel_dilate (L lam : ℝ) (e₁ e₂ X : ℝ³) (k z u : ℝ²)
    {e : ℝ} (he : 0 < e) :
    timeModel L lam e₁ e₂ X k z (e • u) = timeModel L lam e₁ e₂ X k z u := by
  unfold timeModel
  congr 1
  congr 1
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg he.le,
    map_smul,map_smul,real_inner_smul_right]
  by_cases hu : ‖u‖ = 0
  · simp [hu]
  · field_simp [he.ne',hu]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 3000000 in
theorem timeModel_symbol {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hρ₁ : ρ ≤ 1) (M : ℕ → ℝ) (N : ℕ) :
    ∃ B, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³}, UniqueDiffOn ℝ K →
      IsTubeFamily L (N+5) M m K lam γ e₁ e₂ → IsBoundedFamily (N+5) M K X →
      IsTubeSymbol N B ρ 0 0 K (fun s v z ↦ timeModel L (lam v) (e₁ s v) (e₂ s v) (X s v)
        (normalCurvature (lam v) (γ · v) (e₁ · v) (e₂ · v) s) z z) := by
  obtain ⟨C,hC,hb⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+5) M
  let A := Metric.closedBall (0 : TimeModelData) (max 2 C) ∩ {p | m ≤ ‖p.1.2.1‖} ∩ {p | 1/2 ≤ ‖p.2.2‖}
  have hA : IsCompact A := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst.snd.fst.norm)).inter_right
    (isClosed_le continuous_const continuous_snd.snd.norm)
  have hAV : A ⊆ timeModelDomain := fun _ h ↦ ⟨hm.trans_le h.1.2,(by norm_num : (0:ℝ) < 1/2).trans_le h.2⟩
  obtain ⟨D,hD,hbound⟩ := compose_compact_model (H := (ℝ × P) × ℝ²) timeModelDomain_open hA hAV
    (timeModelAt_smooth hL) N (show 0 ≤ max 2 C by positivity)
  refine ⟨D,?_⟩
  intro K lam γ e₁ e₂ X hu hf hX
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}
  let f (p : (ℝ × P) × ℝ²) :=
    timeModel L (lam p.1.2) (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2) (X p.1.1 p.1.2)
      (normalCurvature (lam p.1.2) (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1) p.2 p.2
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hT := spatial_jetBound hu (hb hf.curve)
  have hQ := spatial_jetBound hu hT
  let data (p : (ℝ × P) × ℝ²) (w u : ℝ²) : TimeModelData :=
    ((w,deriv (γ · p.1.2) p.1.1,deriv (deriv (γ · p.1.2)) p.1.1,e₁ p.1.1 p.1.2,e₂ p.1.1 p.1.2),
      X p.1.1 p.1.2,u)
  have hEq (p : (ℝ × P) × ℝ²) (hp : p.1 ∈ S) :
      f p = timeModelAt L (data p p.2 p.2) := by
    simp only [f,timeModelAt,data,kAt,(hf.framed _ hp.2).speed,normalCurvature]
  have hData {U : Set ℝ²} (hU : IsOpen U) {w u : (ℝ × P) × ℝ² → ℝ²}
      (hw : JetBound N (S ×ˢ U) w 2) (hu' : JetBound N (S ×ˢ U) u 2) :
      JetBound N (S ×ˢ U) (fun p ↦ data p (w p) (u p)) (max 2 C) := by
    have hs := hS.prod hU.uniqueDiffOn
    have hT' := lift_jetBound hu hU (hT.of_le_order (by omega : N ≤ N+4))
    have hQ' := lift_jetBound hu hU (hQ.of_le_order (by omega : N ≤ N+3))
    have h₁ := lift_jetBound hu hU ((hb hf.fst).of_le_order (by omega : N ≤ N+5))
    have h₂ := lift_jetBound hu hU ((hb hf.snd).of_le_order (by omega : N ≤ N+5))
    have hx := lift_jetBound hu hU ((hb hX).of_le_order (by omega : N ≤ N+5))
    refine ((hw.pair (hT'.pair (hQ'.pair (h₁.pair h₂ hs) hs) hs) hs).pair (hx.pair hu' hs) hs).mono ?_
    simp [max_comm]
  let Z : ((ℝ × P) × ℝ²) →L[ℝ] ℝ² := ContinuousLinearMap.snd ℝ _ _
  have hZ : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.2‖ ≤ 1*‖w‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _
  have hj : JetBound N (S ×ˢ V) Z 2 :=
    JetBound.linear Z (hS.prod hV.uniqueDiffOn) (hZ.trans (by norm_num))
      (fun p hp ↦ hp.2.2.le.trans (hρ₁.trans (by norm_num)))
  have hsm : ContDiffOn ℝ ∞ f (S ×ˢ V) := by
    refine ((timeModelAt_smooth hL).comp (hData hV hj hj).smooth ?_).congr (fun p hp ↦ hEq p hp.1)
    intro p hp
    refine ⟨?_,hp.2.1⟩
    change 0 < ‖deriv (γ · p.1.2) p.1.1‖
    rw [(hf.framed _ hp.1.2).speed]
    exact (hf.framed _ hp.1.2).pos
  refine ⟨hsm,?_⟩
  intro n k hnk s v hv z hz hz'
  have hzV : z ∈ V := ⟨hz,hz'⟩
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  let e := ‖z‖
  let B := dilateAt e z
  let U := (B ⁻¹' V) ∩ Metric.ball 0 (1/2)
  have hU : IsOpen U := (hV.preimage B.continuous).inter Metric.isOpen_ball
  have h0 : (0:ℝ²) ∈ U := by
    refine ⟨?_,Metric.mem_ball_self (by norm_num)⟩
    change z+e • (0:ℝ²) ∈ V
    simpa using hzV
  let u₀ := e⁻¹ • z
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne']
  have hb₀ (p : (ℝ × P) × ℝ²) (hp : p ∈ S ×ˢ U) : ‖p.2‖ < 1/2 := by
    have H := hp.2.2
    rwa [Metric.mem_ball,dist_zero_right] at H
  have hq : JetBound N (S ×ˢ U) Z 1 :=
    JetBound.linear Z (hS.prod hU.uniqueDiffOn) hZ fun p hp ↦ (hb₀ p hp).le.trans (by norm_num)
  have hu' : JetBound N (S ×ˢ U) (fun p : (ℝ × P) × ℝ² ↦ u₀+p.2) 2 := by
    have H := (JetBound.const (N := N) (S := S ×ˢ U) u₀).add hq (hS.prod hU.uniqueDiffOn)
    apply (H.mono (by rw [hu₀]; norm_num)).congr
    intro p hp
    rfl
  let Z' := e • Z
  have hZ' : ‖Z'‖ ≤ 1 := by
    change ‖e • Z‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg hz.le]
    exact (mul_le_of_le_one_right hz.le hZ).trans (hz'.le.trans hρ₁)
  have hw₀ : JetBound N (S ×ˢ U) Z' 1 :=
    JetBound.linear Z' (hS.prod hU.uniqueDiffOn) hZ' fun p hp ↦ by
      change ‖e • p.2‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg hz.le]
      exact (mul_le_of_le_one_right hz.le ((hb₀ p hp).le.trans (by norm_num))).trans (hz'.le.trans hρ₁)
  have hw : JetBound N (S ×ˢ U) (fun p : (ℝ × P) × ℝ² ↦ B p.2) 2 := by
    have H := (JetBound.const (N := N) (S := S ×ˢ U) z).add hw₀ (hS.prod hU.uniqueDiffOn)
    exact H.mono (by linarith [hz'.le.trans hρ₁])
  let Ddata (p : (ℝ × P) × ℝ²) := data p (B p.2) (u₀+p.2)
  have hj' := hData hU hw hu'
  have hmap : MapsTo Ddata (S ×ˢ U) A := by
    intro p hp
    refine ⟨⟨hj'.mapsTo_ball hp,?_⟩,?_⟩
    · change m ≤ ‖deriv (γ · p.1.2) p.1.1‖
      rw [(hf.framed _ hp.1.2).speed]
      exact chord_speed_lower hL hf hp.1.2 p.1.1
    · change (1:ℝ)/2 ≤ ‖u₀+p.2‖
      have H := norm_add_le (u₀+p.2) (-p.2)
      rw [show u₀+p.2+ -p.2 = u₀ by abel,norm_neg,hu₀] at H
      linarith [hb₀ p hp]
  have hJ := hbound (hS.prod hU.uniqueDiffOn) hmap hj'
  have heq : EqOn (fun p : (ℝ × P) × ℝ² ↦ f (p.1,B p.2)) (timeModelAt L ∘ Ddata) (S ×ˢ U) := by
    intro p hp
    change f (p.1,B p.2) = timeModelAt L (Ddata p)
    rw [hEq (p.1,B p.2) hp.1]
    have H : B p.2 = e • (u₀+p.2) := by
      change z+e • p.2 = _
      rw [smul_add,smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
    change timeModel L _ _ _ _ _ (B p.2) (B p.2) = timeModel L _ _ _ _ _ (B p.2) (u₀+p.2)
    conv_lhs => arg 8; rw [H]
    exact timeModel_dilate _ _ _ _ _ _ _ _ hz
  have H := scaled_mixed_bound hS hV hp hzV hsm n k hz
  have hp0 : ((s,v),(0:ℝ²)) ∈ S ×ˢ U := ⟨hp,h0⟩
  have H' := hJ.bound (n+k) hnk _ hp0
  rw [← heq.iteratedFDerivWithin (n+k) hp0] at H'
  rw [iteratedFDerivWithin_congr_set (show S ×ˢ (B ⁻¹' V) =ᶠ[𝓝 ((s,v),0)] S ×ˢ U from by
    filter_upwards [continuous_snd.tendsto ((s,v),(0:ℝ²)) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))] with p hp
    exact ⟨fun h ↦ ⟨h.1,h.2,hp⟩,fun h ↦ ⟨h.1,h.2.1⟩⟩) (n+k)] at H
  have H'' := H.trans H'
  simp only [zero_sub,zpow_neg,zpow_natCast,pow_zero,mul_one]
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hz k)).mpr (by simpa only [mul_comm] using H'')

end GPFilament.PhaseKernel

end
