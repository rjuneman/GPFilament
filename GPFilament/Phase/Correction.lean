/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SpatialBounds

/-! # The smooth, finite-radius correction to the angular model -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open NormalKernel (columns columns_apply accel_eq cross_tangent_columns rotR rotR_apply)

def modelCorrection (L lam : ℝ) (k z : ℝ²) : ℝ² :=
  let a := lam*(L/2)
  let d := modelDistance ‖z‖ a
  let c := (d*(d+a))⁻¹
  (-c) • rotR z +
    ((Real.log ((a+d)/(2*a)) - (a/d-1))/2) • rotR k -
      ((c * ⟪k,z⟫_ℝ / 2) * ((a/d)^2 + a/d + 1)) • rotR z

theorem modelCorrection_zero (L lam : ℝ) (h : 0 < lam*(L/2)) (k : ℝ²) :
    modelCorrection L lam k 0 = 0 := by
  have hd : modelDistance 0 (lam*(L/2)) = lam*(L/2) := by
    unfold modelDistance
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq h.le]
  have hr : rotR 0 = 0 := by ext j; fin_cases j <;> simp [rotR]
  simp only [modelCorrection,norm_zero,hd,hr,smul_zero,zero_add,sub_zero]
  have h₁ : (lam*(L/2)+lam*(L/2))/(2*(lam*(L/2))) = 1 := by
    rw [← two_mul,div_self (mul_ne_zero (by norm_num) h.ne')]
  rw [h₁,Real.log_one,div_self h.ne',sub_self,sub_self,zero_div,zero_smul]

theorem modelIntegral_eq {L lam : ℝ} (hL : 0 < L)
    {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) (hz : 0 < ‖z‖) :
    let k := normalCurvature lam c e₁ e₂ s
    (1/2:ℝ) • (∫ h in -(L/2)..(L/2),
      modelIntegrand (columns (e₁ s) (e₂ s) z) (deriv c s) (deriv (deriv c) s) h) =
      columns (e₁ s) (e₂ s)
        ((1+⟪k,z⟫_ℝ/2) • ((‖z‖^2)⁻¹ • rotR z) + ((Real.log (L*lam/‖z‖)-1)/2) • rotR k +
          modelCorrection L lam k z) := by
  intro k
  let E := columns (e₁ s) (e₂ s)
  let a := lam*(L/2)
  let d := modelDistance ‖z‖ a
  have ha : 0 < a := mul_pos hf.pos (half_pos hL)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hn : ‖E z‖ = ‖z‖ := hf.normal_norm s z
  have ht := hf.tangentB s
  have he (v : ℝ²) : Field.cross (deriv c s) (E v) = lam • E (rotR v) := by
    rw [← ht,map_smul Field.cross]
    change lam • Field.cross (framedTangent lam c s) (E v) = _
    rw [cross_tangent_columns hf s v]
  have hQ : deriv (deriv c) s = lam^2 • E k := accel_eq hf s
  have hcross : Field.cross (deriv c s) (deriv (deriv c) s) = lam^3 • E (rotR k) := by
    rw [hQ,map_smul,he,smul_smul]
    congr 1
  have hin : ⟪E z, deriv (deriv c) s⟫_ℝ = lam^2*⟪k,z⟫_ℝ := by
    rw [hQ,real_inner_smul_right]
    congr 1
    change ⟪E z,columns (e₁ s) (e₂ s) k⟫_ℝ = _
    rw [columns_apply (e₁ s) (e₂ s) k,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have H := hf.normal_coeffs s z
    rw [show ⟪E z,e₁ s⟫_ℝ = z 0 from H.2.1,show ⟪E z,e₂ s⟫_ℝ = z 1 from H.2.2]
    simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  rw [modelIntegrand_integral _ _ _ _ (by rwa [hn]) (by rw [hf.speed]; exact hf.pos),
    hn,hf.speed,he,hcross,hin]
  have hm : L*lam = 2*a := by dsimp only [a]; ring
  have hp := model_polar_factor (r := ‖z‖) ha
  have hg := model_log_factor hz ha
  have hj := model_angular_factor (r := ‖z‖) ha
  rw [hm]
  simp only [modelCorrection,map_add,map_sub,map_smul]
  let r := ‖z‖
  let b := L/2
  let v := ⟪k,z⟫_ℝ
  let A := E (rotR z)
  let B := E (rotR k)
  change (1/2:ℝ) • ((2*b/(r^2*d)) • (lam • A) +
    ((lam^3)⁻¹*(Real.log ((a+d)/r)-a/d)) • (lam^3 • B) +
    (b^3/(r^2*d^3)*(lam^2*v)) • (lam • A)) =
    (1+v/2) • ((r^2)⁻¹ • A) + ((Real.log (2*a/r)-1)/2) • B +
      (-(d*(d+a))⁻¹ • A + ((Real.log ((a+d)/(2*a))-(a/d-1))/2) • B -
        (((d*(d+a))⁻¹*v/2)*((a/d)^2+a/d+1)) • A)
  have he₁ : (1/2:ℝ) * ((2*b/(r^2*d))*lam) = (a/d)*(r^2)⁻¹ := by
    change _ = (lam*b/d)*(r^2)⁻¹
    field_simp [hz.ne',hd.ne']
  have he₂ : (1/2:ℝ) * (((lam^3)⁻¹*(Real.log ((a+d)/r)-a/d))*lam^3) =
      (Real.log ((a+d)/r)-a/d)/2 := by
    field_simp [hf.pos.ne']
  have he₃ : (1/2:ℝ) * ((b^3/(r^2*d^3)*(lam^2*v))*lam) =
      (a/d)^3*(v/2)*(r^2)⁻¹ := by
    change _ = (lam*b/d)^3*(v/2)*(r^2)⁻¹
    field_simp [hz.ne',hd.ne']
  simp only [smul_add,smul_smul,he₁,he₂,he₃]
  change a/d - 1 = -r^2/(d*(d+a)) at hp
  change Real.log ((a+d)/r) - a/d - (Real.log (2*a/r)-1) =
    Real.log ((a+d)/(2*a)) - (a/d - 1) at hg
  change (a/d)^3 - 1 = -r^2/(d*(d+a))*((a/d)^2+a/d+1) at hj
  have hpolar : (a/d)*(r^2)⁻¹ = (r^2)⁻¹ - (d*(d+a))⁻¹ := by
    rw [show a/d = 1 + -r^2/(d*(d+a)) by linarith only [hp] ]
    field_simp [show r ≠ 0 from hz.ne',hd.ne',(add_pos hd ha).ne']; ring
  have hang : (a/d)^3*(v/2)*(r^2)⁻¹ =
      (v/2)*(r^2)⁻¹ - (((d*(d+a))⁻¹*v/2)*((a/d)^2+a/d+1)) := by
    have H : (a/d)^3 = 1 + (-r^2/(d*(d+a))*((a/d)^2+a/d+1)) := by
      exact sub_eq_iff_eq_add'.mp hj
    conv_lhs => arg 1; arg 1; rw [H]
    field_simp [show r ≠ 0 from hz.ne',hd.ne',(add_pos hd ha).ne']; ring
  have hlog : (Real.log ((a+d)/r)-a/d)/2 =
      (Real.log (2*a/r)-1)/2 + (Real.log ((a+d)/(2*a))-(a/d-1))/2 := by linarith only [hg]
  rw [hpolar,hang,hlog]
  module



abbrev CorrectionData := ℝ² × ℝ³ × ℝ³ × ℝ³ × ℝ³

def correctionDomain : Set CorrectionData := {p | 0 < ‖p.2.1‖}

def correctionAt (L : ℝ) (p : CorrectionData) : ℝ³ :=
  let v := ‖p.2.1‖
  let k : ℝ² := !₂[⟪p.2.2.1,p.2.2.2.1⟫_ℝ / v^2,⟪p.2.2.1,p.2.2.2.2⟫_ℝ / v^2]
  columns p.2.2.2.1 p.2.2.2.2 (modelCorrection L v k p.1)

theorem correctionDomain_open : IsOpen correctionDomain :=
  isOpen_lt continuous_const continuous_snd.fst.norm

theorem correctionAt_smooth {L : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ ∞ (correctionAt L) correctionDomain := by
  let v (p : CorrectionData) := ‖p.2.1‖
  let a (p : CorrectionData) := v p * (L/2)
  let d (p : CorrectionData) := modelDistance ‖p.1‖ (a p)
  let k (p : CorrectionData) : ℝ² :=
    !₂[⟪p.2.2.1,p.2.2.2.1⟫_ℝ / v p^2,⟪p.2.2.1,p.2.2.2.2⟫_ℝ / v p^2]
  have hv (p : CorrectionData) (hp : p ∈ correctionDomain) : 0 < v p := hp
  have ha (p : CorrectionData) (hp : p ∈ correctionDomain) : 0 < a p := mul_pos (hv p hp) (half_pos hL)
  have hd (p : CorrectionData) (hp : p ∈ correctionDomain) : 0 < d p := by
    exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (ha p hp)))
  have hv' (p : CorrectionData) (hp : p ∈ correctionDomain) : p.2.1 ≠ 0 :=
    norm_ne_zero_iff.mp (hv p hp).ne'
  have hvsm : ContDiffOn ℝ ∞ v correctionDomain := contDiffOn_snd.fst.norm ℝ hv'
  have hasm : ContDiffOn ℝ ∞ a correctionDomain := hvsm.mul contDiffOn_const
  have hdsm : ContDiffOn ℝ ∞ d correctionDomain :=
    ((contDiffOn_fst.norm_sq ℝ).add (hasm.pow 2)).sqrt
      (fun p hp ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (ha p hp))).ne')
  let B := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hs₁ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ⟪p.2.2.1,p.2.2.2.1⟫_ℝ / v p^2) correctionDomain :=
    (contDiffOn_snd.snd.fst.inner ℝ contDiffOn_snd.snd.snd.fst).div (hvsm.pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hv p hp).ne')
  have hs₂ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ ⟪p.2.2.1,p.2.2.2.2⟫_ℝ / v p^2) correctionDomain :=
    (contDiffOn_snd.snd.fst.inner ℝ contDiffOn_snd.snd.snd.snd).div (hvsm.pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hv p hp).ne')
  have hksm : ContDiffOn ℝ ∞ k correctionDomain := by
    refine B.contDiff.comp_contDiffOn (contDiffOn_pi.mpr ?_)
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  have hden := (hdsm.mul (hdsm.add hasm)).inv
    (fun p hp ↦ mul_ne_zero (hd p hp).ne' (add_pos (hd p hp) (ha p hp)).ne')
  have hquot := hasm.div hdsm (fun p hp ↦ (hd p hp).ne')
  have hlog := ((hasm.add hdsm).div (hasm.const_smul (2:ℝ))
    (fun p hp ↦ mul_ne_zero (by norm_num) (ha p hp).ne')).log
    (fun p hp ↦ div_ne_zero (add_pos (ha p hp) (hd p hp)).ne'
      (mul_ne_zero (by norm_num) (ha p hp).ne'))
  have hRotZ : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ rotR p.1) correctionDomain :=
    rotR.contDiff.comp_contDiffOn contDiffOn_fst
  have hRotK := rotR.contDiff.comp_contDiffOn hksm
  have hCorr : ContDiffOn ℝ ∞ (fun p : CorrectionData ↦ modelCorrection L (v p) (k p) p.1) correctionDomain := by
    have H := (hden.mul (hksm.inner ℝ contDiffOn_fst)).div_const (2:ℝ)
    have h₁ := hden.neg.smul hRotZ
    have h₂ := ((hlog.sub (hquot.sub (contDiffOn_const (c := (1:ℝ))))).div_const 2).smul hRotK
    have h₃ := (H.mul (((hquot.pow 2).add hquot).add (contDiffOn_const (c := (1:ℝ))))).smul hRotZ
    exact (h₁.add h₂).sub h₃
  have proj (j : Fin 2) : ContDiff ℝ ∞ (fun t : ℝ² ↦ t j) :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff
  exact (((proj 0).comp_contDiffOn hCorr).smul contDiffOn_snd.snd.snd.fst).add
    (((proj 1).comp_contDiffOn hCorr).smul contDiffOn_snd.snd.snd.snd)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem modelCorrection_symbol {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (M : ℕ → ℝ) (N : ℕ) :
    ∃ B, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}, UniqueDiffOn ℝ K →
      IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
      IsTubeSymbol N B ρ 1 1 K
        (fun s v z ↦ columns (e₁ s v) (e₂ s v)
          (modelCorrection L (lam v) (normalCurvature (lam v) (γ · v) (e₁ · v) (e₂ · v) s) z)) := by
  obtain ⟨C,hC,hb⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+5) M
  let A := Metric.closedBall (0 : CorrectionData) (max 1 C) ∩ {p | m ≤ ‖p.2.1‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_snd.fst.norm)
  have hAV : A ⊆ correctionDomain := fun _ h ↦ hm.trans_le h.2
  obtain ⟨D,hD,hbound⟩ := compose_compact_model (H := (ℝ × P) × ℝ²) correctionDomain_open hA hAV
    (correctionAt_smooth hL) (N+1) (show 0 ≤ max 1 C by positivity)
  refine ⟨D,?_⟩
  intro K lam γ e₁ e₂ hu hf
  let V : Set ℝ² := Metric.ball 0 ρ
  let S : Set ((ℝ × P) × ℝ²) := (univ ×ˢ K) ×ˢ V
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hu).prod Metric.isOpen_ball.uniqueDiffOn
  have hT := spatial_jetBound hu (hb hf.curve)
  have hQ := spatial_jetBound hu hT
  let Snd : ((ℝ × P) × ℝ²) →L[ℝ] ℝ² := ContinuousLinearMap.snd ℝ _ _
  have hSnd : ‖Snd‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.2‖ ≤ 1*‖w‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _
  have hZ : JetBound (N+1) S Snd 1 :=
    JetBound.linear Snd hS hSnd fun p hp ↦ by
      change ‖p.2‖ ≤ 1
      have H : p.2 ∈ Metric.ball (0:ℝ²) ρ := hp.2
      rw [Metric.mem_ball,dist_zero_right] at H
      exact H.le.trans hρ₁
  have hT' := lift_jetBound hu (V := V) Metric.isOpen_ball (hT.of_le_order (by omega : N+1 ≤ N+4))
  have hQ' := lift_jetBound hu (V := V) Metric.isOpen_ball (hQ.of_le_order (by omega : N+1 ≤ N+3))
  have h₁ := lift_jetBound hu (V := V) Metric.isOpen_ball ((hb hf.fst).of_le_order (by omega : N+1 ≤ N+5))
  have h₂ := lift_jetBound hu (V := V) Metric.isOpen_ball ((hb hf.snd).of_le_order (by omega : N+1 ≤ N+5))
  have hData := (hZ.pair (hT'.pair (hQ'.pair (h₁.pair h₂ hS) hS) hS) hS).mono
    (show max 1 (max C (max C (max C C))) ≤ max 1 C by simp)
  have hmapping : MapsTo _ S A := fun p hp ↦
    ⟨hData.mapsTo_ball hp,by
      change m ≤ ‖deriv (γ · p.1.2) p.1.1‖
      rw [(hf.framed _ hp.1.2).speed]
      exact chord_speed_lower hL hf hp.1.2 p.1.1⟩
  have hj := hbound hS hmapping hData
  have he (p : (ℝ × P) × ℝ²) (hp : p ∈ S) :
      (correctionAt L ∘ (fun p ↦ (p.2,deriv (γ · p.1.2) p.1.1,
        deriv (deriv (γ · p.1.2)) p.1.1,e₁ p.1.1 p.1.2,e₂ p.1.1 p.1.2))) p =
      columns (e₁ p.1.1 p.1.2) (e₂ p.1.1 p.1.2)
        (modelCorrection L (lam p.1.2) (normalCurvature (lam p.1.2) (γ · p.1.2)
          (e₁ · p.1.2) (e₂ · p.1.2) p.1.1) p.2) := by
    simp only [Function.comp_apply,correctionAt,(hf.framed _ hp.1.2).speed,normalCurvature]
  have hj' := hj.congr (fun p hp ↦ (he p hp).symm)
  exact vanishing_symbol hu hρ hρ₁ hj' (fun p hp ↦ by
    rw [modelCorrection_zero L (lam p.2) (mul_pos (hf.framed _ hp).pos (half_pos hL)),map_zero])

end GPFilament.PhaseKernel

end
