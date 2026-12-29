/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualWave
public import GPFilament.Approximation.StageResidualNorm

/-! # A smooth phase drift for multiplication by the cut amplitude gradient -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace GPFilament.StageResidual

open PhaseKernel FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def inverseAway (s x : ℝ) : ℝ := Real.smoothTransition ((2*x-s)/s) * x⁻¹

private theorem inverseAway_eq {s x : ℝ} (hs : 0 < s) (hx : s ≤ x) :
    inverseAway s x = x⁻¹ := by
  have H : 1 ≤ (2*x-s)/s := (le_div_iff₀ hs).mpr (by linarith)
  rw [inverseAway,Real.smoothTransition.one_of_one_le H,one_mul]

private theorem inverseAway_smooth {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (inverseAway s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
      (show (0:ℝ) < s/2 by positivity)] with y hy
    change y < s/2 at hy
    have H : (2*y-s)/s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    simp [inverseAway,Real.smoothTransition.zero_of_nonpos H]
  · have H : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.smoothTransition ((2*y-s)/s)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact H.contDiffAt.mul (contDiffAt_inv ℝ hx)

def regularReciprocal (s : ℝ) (z : ℂ) : ℝ := inverseAway s (‖z‖^2)

/-- The regularized reciprocal has polynomial jet bounds when the carrier values stay in a fixed ball. -/
theorem reciprocal_jet (n : ℕ) {s B : ℝ} (hs : 0 < s) :
    ∃ C ≥ 0, ∀ {T D : ℝ} (_hT : 0 < T) (_hD : 1 ≤ D) {U : ℝ³ → ℝ → ℂ},
      JetBound n (slab T) (uncurry U) D →
      (∀ q ∈ slab T, ‖U q.1 q.2‖ ≤ B) →
      JetBound n (slab T) (regularReciprocal s ∘ uncurry U) (C*D^n) := by
  have hf : ContDiff ℝ ∞ (regularReciprocal s) :=
    (inverseAway_smooth hs).comp (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ))
  obtain ⟨C,hC,h⟩ := compact_model_bound isOpen_univ
    (isCompact_closedBall (0:ℂ) B) (subset_univ _) hf.contDiffOn n
  refine ⟨(n.factorial:ℝ)*C,by positivity,?_⟩
  intro T D hT hD U hU hval
  have hS := Wave.slab_uniqueDiff hT
  refine ⟨by positivity, hf.comp_contDiffOn hU.smooth,?_⟩
  intro k hk q hq
  have hq' := mem_closedBall_zero_iff.mpr (hval q hq)
  refine (norm_iteratedFDerivWithin_comp_le hf.contDiffOn hU.smooth (by simp : (k : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hS (mapsTo_univ ..) hq (C := C) (D := D)
    (fun j hj ↦ h j (hj.trans hk) _ hq') (fun j hj hjk ↦
      (hU.bound _ (hjk.trans hk) q hq).trans (le_self_pow₀ hD (by omega)))).trans ?_
  gcongr

/-- Where the cut amplitude can vary, the smoothed reciprocal gives the original drift. -/
theorem cutDrift_eq {s T : ℝ} (hs : 0 < s) {U : ℝ³ → ℝ → ℂ} {H : Field}
    (_hH : Smooth T H)
    (hz : ∀ x t, t ∈ Icc 0 T → ‖U x t‖^2 < s → (H · t) =ᶠ[𝓝 x] fun _ ↦ 0)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪phaseGradient (U · t) x, gradient (H · t) x⟫_ℝ =
      ∑ i : Fin 3,
        (regularReciprocal s (U x t) *
          (conj (U x t) * fderiv ℝ (U · t) x (EuclideanSpace.single i 1)).im) * dx i H x t := by
  rw [FarResidual.inner_coords]
  by_cases h : s ≤ ‖U x t‖^2
  · apply Finset.sum_congr rfl
    intro i _
    rw [grad_coord,regularReciprocal,inverseAway_eq hs h]
    change _ / (‖U x t‖^2) * _ = _
    rw [div_eq_mul_inv,mul_comm _ (‖U x t‖^2)⁻¹]
  · have he := (hz x t ht (lt_of_not_ge h)).fderiv_eq (𝕜 := ℝ)
    have hzero : gradient (H · t) x = 0 := by
      change ((InnerProductSpace.toDual ℝ ℝ³).symm) (fderiv ℝ (H · t) x) = _
      simp only [he, fderiv_const_apply, map_zero]
    simp only [← grad_coord,hzero, PiLp.zero_apply,mul_zero,Finset.sum_const_zero]

/-- The spatial derivative of a complex carrier is a joint-slab derivative in a coordinate direction. -/
theorem carrier_dx_jet {T D : ℝ} (hT : 0 < T) {n : ℕ} {U : ℝ³ → ℝ → ℂ}
    (hU : JetBound (n+1) (slab T) (uncurry U) D) (i : Fin 3) :
    JetBound n (slab T) (fun q ↦ fderiv ℝ (U · q.2) q.1 (EuclideanSpace.single i 1)) D := by
  let e : ℝ³ := EuclideanSpace.single i 1
  let v : ℝ³ × ℝ := (e,0)
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    refine (A.le_opNorm v).trans ?_
    have h : ‖v‖ ≤ 1 := by simpa only [v,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg e)] using (EuclideanSpace.orthonormal_single.1 i).le
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans_eq (one_mul _).symm
  have hS := Wave.slab_uniqueDiff hT
  have hD : JetBound n (slab T) (fderivWithin ℝ (uncurry U) (slab T)) D := by
    refine ⟨hU.nonneg,hU.smooth.fderivWithin hS (by simp),?_⟩
    intro k hk q hq
    rw [norm_iteratedFDerivWithin_fderivWithin hS hq]
    exact hU.bound (k+1) (by omega) q hq
  refine ((hD.clm L hS).mono (mul_le_of_le_one_left hU.nonneg hL)).congr ?_
  intro q hq
  exact (StageRegular.space_direction isOpen_univ hq hU.smooth i).symm

/-- The regularized drift of the compressed carrier uses only its first spatial derivative. -/
theorem normalized_drift_jet {s B : ℝ} (hs : 0 < s) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε T D : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (_hT : 0 < T) (_hD : 1 ≤ D)
    {U : ℝ³ → ℝ → ℂ}, JetBound (n+1) (slab T) (uncurry U) D →
      (∀ q ∈ slab T, ‖U q.1 q.2‖ ≤ B) →
      ∀ i, Bounded T n (C*D^(n+2)) (fun x τ ↦ ε * regularReciprocal s (U x τ) *
        (conj (U x τ) * fderiv ℝ (U · τ) x (EuclideanSpace.single i 1)).im) := by
  obtain ⟨C,hC,hRecip⟩ := reciprocal_jet n hs (B := B)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let P : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let C' := (‖P‖*(2:ℝ)^n*C)*(‖Complex.imCLM‖*‖L‖*(2:ℝ)^n*‖Complex.conjCLE.toContinuousLinearMap‖)
  refine ⟨C',by dsimp [C']; positivity,?_⟩
  intro ε T D hε hε₁ hT hD U hU hval i
  have hS := Wave.slab_uniqueDiff hT
  have hU₀ := hU.of_le_order (by omega : n ≤ n+1)
  have hc := hU₀.clm Complex.conjCLE.toContinuousLinearMap hS
  have hi := ((hc.bilinear L (carrier_dx_jet hT hU i) hS).clm Complex.imCLM hS)
  have hRec := hRecip hT hD hU₀ hval
  have hJ := hRec.bilinear P hi hS
  let E : ℝ →L[ℝ] ℝ := ε • ContinuousLinearMap.id ℝ ℝ
  have hE : ‖E‖ ≤ 1 := by
    rw [show ‖E‖ = ε from by simp [E,norm_smul,Real.norm_of_nonneg hε.le]]
    exact hε₁
  have hJ' := ((hJ.clm E hS).mono (mul_le_of_le_one_left hJ.nonneg hE)).congr
    (g := uncurry fun x τ ↦ ε * regularReciprocal s (U x τ) *
      (conj (U x τ) * fderiv ℝ (U · τ) x (EuclideanSpace.single i 1)).im)
    (fun q _ ↦ by
      change ε * regularReciprocal s (U q.1 q.2) * _ = ε * (regularReciprocal s (U q.1 q.2) * _)
      rw [mul_assoc]
      rfl)
  refine ⟨hJ'.smooth,by positivity,?_⟩
  intro k hk x τ hτ
  refine (hJ'.bound k hk (x,τ) ⟨mem_univ _,hτ⟩).trans_eq ?_
  simp only [Pi.one_apply,mul_one,C',pow_add]
  ring

/-- The wave budgets bound both cut residual components in normalized space. -/
theorem cut_wave_of_carrier {s B : ℝ} (hs : 0 < s) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε T A G D B₀ B₁ : ℝ} (_hε : 0 < ε) (_hε₁ : ε < 1) (_hT : 0 < T)
      (_hG : 1 ≤ G) (_hD : 1 ≤ D) (_hB₀ : B₀ ≤ A*G)
      {U : ℝ³ → ℝ → ℂ} {χ a b : Field},
      let c := FarResidual.scale ε
      let S := (univ : Set ℝ³) ×ˢ Icc 0 (c*T)
      let H₁ := CycleWave.realResidual ε T c χ U
      let H₂ := CycleWave.imagResidual ε T c χ U
      let F := CycleWave.source ε T c χ U
      let Uₙ (x : ℝ³) (τ : ℝ) := U (ε • x) (c*τ)
      ContDiffOn ℝ ∞ (uncurry U) S → ContDiffOn ℝ ∞ (uncurry χ) S →
      (∀ x, ∀ t ∈ Icc 0 (c*T), U x t = 0 →
        ∀ᶠ q in 𝓝[S] (x,t), uncurry χ q = 1) →
      (∀ x t, t ∈ Icc 0 (c*T) → ‖U x t‖^2 < s → χ x t = 1) →
      JetBound (n+1) (slab T) (uncurry Uₙ) D →
      (∀ q ∈ slab T, ‖Uₙ q.1 q.2‖ ≤ B) →
      IsOuterWave ε T (n+1) A B₀ B₁ F H₂ a b →
      Square T n (C*D^(n+2)*G*A/ε^2) (scaledSpace ε H₁) ∧
        Square T n (C*D^(n+2)*G*A/ε^2) (scaledSpace ε H₂) := by
  obtain ⟨J,hJ,hDrift⟩ := normalized_drift_jet hs (B := B) n
  let L : ℝ := 8*(n+2)
  let C := 24*(L+30*(n+2)+2^n*J*L)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCL : L ≤ C := by dsimp [C]; nlinarith [show 0 ≤ 2^n*J*L by positivity]
  refine ⟨C,hL.trans hCL,?_⟩
  intro ε T A G D B₀ B₁ hε hε₁ hT hG hD hB₀ U χ a b c S H₁ H₂ F Uₙ hU hχ hz hsmall hUn hVal hw
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  obtain ⟨hCut,_,_⟩ := cut_source_smooth hε (mul_pos hc hT) hU hχ hz
  let K (i : Fin 3) (x τ) := ε * regularReciprocal s (Uₙ x τ) *
    (conj (Uₙ x τ) * fderiv ℝ (Uₙ · τ) x (EuclideanSpace.single i 1)).im
  have hK := hDrift hε hε₁.le hT hD hUn hVal
  let H (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) χ U x t).im
  have hH : Smooth (c*T) H := Complex.imCLM.contDiff.comp_contDiffOn hCut
  have hHz (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 (c*T)) (hx : ‖U x t‖^2 < s) :
      (H · t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hu : Continuous (U · t) :=
      hU.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ ↦ ⟨mem_univ _,ht⟩)
    filter_upwards [(isOpen_lt (hu.norm.pow 2) continuous_const).mem_nhds hx] with y hy
    change ‖U y t‖^2 < s at hy
    simp [H,cutResidual,hsmall y t ht hy]
  have hEq (x : ℝ³) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      scaledSpace ε H₁ x τ = (ε / √2) * scaledSpace ε (rate T H₂) x τ -
        ε^2 * scaledSpace ε F x τ + ∑ i, K i x τ * scaledSpace ε (dx i H₂) x τ := by
    have Hreal := cutReal_eq hε hc hT hCut (x := ε • x) hτ
    have Hdrift := cutDrift_eq hs hH hHz (ε • x) (FarResidual.mul_mem hc hτ)
    have hcomp (i : Fin 3) :
        fderiv ℝ (Uₙ · τ) x (EuclideanSpace.single i 1) =
          ε • fderiv ℝ (U · (c*τ)) (ε • x) (EuclideanSpace.single i 1) := by
      let P := ε • ContinuousLinearMap.id ℝ ℝ³
      have hu : ContDiff ℝ ∞ (U · (c*τ)) :=
        contDiffOn_univ.mp (hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun z _ ↦ ⟨mem_univ z,FarResidual.mul_mem hc hτ⟩))
      have hf := ((hu.differentiable (by simp) (P x)).hasFDerivAt.comp x P.hasFDerivAt).fderiv
      change fderiv ℝ (Uₙ · τ) x (EuclideanSpace.single i 1) = _
      rw [show (Uₙ · τ) = (U · (c*τ)) ∘ P from rfl,hf]
      change fderiv ℝ (U · (c*τ)) (ε • x) (ε • EuclideanSpace.single i 1) = _
      rw [map_smul]
    have hd : (H · (c*τ)) = (H₂ · τ) := rfl
    change H₁ (ε • x) τ = ε^2 *
      (slabRate T H₂ (ε • x) τ / (√2*ε) +
        ⟪phaseGradient (U · (c*τ)) (ε • x), gradient (H₂ · τ) (ε • x)⟫_ℝ - F (ε • x) τ) at Hreal
    rw [show scaledSpace ε H₁ x τ = H₁ (ε • x) τ from rfl,Hreal]
    change ε^2 * (slabRate T H₂ (ε • x) τ / (√2*ε) +
      ⟪phaseGradient (U · (c*τ)) (ε • x), gradient (H · (c*τ)) (ε • x)⟫_ℝ - F (ε • x) τ) = _
    rw [Hdrift]
    unfold scaledSpace
    have hSum :
        ∑ i, K i x τ * dx i H₂ (ε • x) τ =
          ε^2 * ∑ i : Fin 3, (regularReciprocal s (U (ε • x) (c*τ)) *
            (conj (U (ε • x) (c*τ)) * fderiv ℝ (U · (c*τ)) (ε • x) (EuclideanSpace.single i 1)).im) *
            dx i H (ε • x) (c*τ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold K
      rw [hcomp i]
      change _ * fderiv ℝ (H₂ · τ) (ε • x) (EuclideanSpace.single i 1) = _
      rw [← hd]
      have hi (u v : ℂ) : (u * (ε • v)).im = ε * (u*v).im := by
        change Complex.imCLM (u * (ε • v)) = ε • Complex.imCLM (u*v)
        rw [mul_smul_comm,map_smul]
      simp only [Uₙ,hi,dx,slabDeriv]
      ring
    rw [hSum]
    change ε^2 * (rate T H₂ (ε • x) τ / (√2*ε) + _ - F (ε • x) τ) = _
    field_simp [hε.ne',show (√2:ℝ) ≠ 0 by positivity]
    ring
  have hReal := realResidual_square hε hε₁.le hT hw hK hEq
  have hImag := square_scaledSpace hε hε₁.le hT
    ((outerImag_square hε.le hT hw).mono (by omega : n ≤ n+1) le_rfl)
  let Q : ℝ := 2*(2*(n+2)*B₀ + √2*ε*(n+2)*A)
  have hQ : Q ≤ L*(G*A) := by
    have hA := hw.rate.2.1
    have hAG : A ≤ G*A := le_mul_of_one_le_left hA hG
    have hSqrt : (√2:ℝ) ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
    have hq₁ : 2*(n+2)*B₀ ≤ 2*(n+2)*(G*A) := by gcongr; simpa only [mul_comm] using hB₀
    have hq₂ : √2*ε*(n+2)*A ≤ 2*(n+2)*(G*A) := by
      calc
        _ ≤ 2*1*(n+2)*(G*A) := by gcongr
        _ = _ := by ring
    dsimp [Q,L]
    linarith
  have hD₁ : 1 ≤ D^(n+2) := one_le_pow₀ hD
  have hAG : A ≤ G*A := le_mul_of_one_le_left hw.rate.2.1 hG
  have hAGD : G*A ≤ D^(n+2)*(G*A) := le_mul_of_one_le_left
    (mul_nonneg (one_pos.le.trans hG) hw.rate.2.1) hD₁
  have hReal' : Square T n (24*ε⁻¹^2*(Q+30*(n+2)*A+2^n*(J*D^(n+2))*Q)) (scaledSpace ε H₁) := hReal
  have hImag' : Square T n (ε⁻¹^2*Q) (scaledSpace ε H₂) := by
    simpa only [Q,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1 = 2 by norm_num] using hImag
  have hM : 24*ε⁻¹^2*(Q+30*(n+2)*A+2^n*(J*D^(n+2))*Q) ≤ C*D^(n+2)*G*A/ε^2 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ 24*ε⁻¹^2*(L*(D^(n+2)*(G*A))+30*(n+2)*(D^(n+2)*(G*A))+
        2^n*(J*D^(n+2))*(L*(G*A))) := by gcongr <;> first | exact hQ.trans (mul_le_mul_of_nonneg_left hAGD hL) | exact hAG.trans hAGD
      _ = _ := by dsimp [C]; rw [inv_pow]; ring
  have hM' : ε⁻¹^2*Q ≤ C*D^(n+2)*G*A/ε^2 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ε⁻¹^2*(C*(D^(n+2)*(G*A))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact hQ.trans
          (mul_le_mul hCL hAGD (by positivity [hw.rate.2.1]) (hL.trans hCL))
      _ = _ := by rw [inv_pow]; ring
  exact ⟨hReal'.mono le_rfl hM,hImag'.mono le_rfl hM'⟩

end GPFilament.StageResidual
